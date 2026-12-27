import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s26721 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 7010483411371519295630) (lf 1135020364117164076) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15638143177) (lf 1022435875957178438) (lf 15638143177) (lf 15638143177)) (node (lf 1958063) (lf 1153040264211398712) (lf 1958063) (lf 1958063))) (node (node (lf 1384601) (lf 8053424135) (lf 1384601) (lf 1384601)) (node (lf 11879653541) (lf 9298077849736501100602) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 999900281875922958) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 11879456909) (lf 981896878013235276) (lf 11879456909) (lf 11879456909)) (node (lf 837768498751226002) (lf 1022399588314824718) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8120901705) (lf 999907978994302998) (lf 8120901705) (lf 8120901705)) (lf 3293449)) (node (node (lf 14563877015) (lf 9297969747952281223198) (lf 14563877015) (lf 14563877015)) (node (lf 3825606689) (lf 124805307924512) (lf 3825606689) (lf 3825606689)) (node (lf 57731273252903) (lf 1153030367264423972) (lf 57731273252903) (lf 57731273252903)) (lf 3211591))) (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 138546787581996) (lf 11208532131) (lf 11208532131)) (node (lf 51132458688525) (lf 127558584352872) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248886993) (lf 17181425756) (lf 17248886993) (lf 17248886993))) (node (node (lf 13624270987) (lf 918833288956182580) (lf 13624270987) (lf 13624270987)) (node (lf 12550758563) (lf 9372080998813587701818) (lf 12550758563) (lf 12550758563)) (node (lf 1728707) (lf 140752387686414) (lf 1728707) (lf 1728707)) (lf 13872496543863466164280)) (node (node (lf 14161207443) (lf 113258758340686) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1022399588717477908) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126021967331868826) (lf 855785094605373466) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3293461)) (node (node (lf 14698143899) (lf 9298185920734395400222) (lf 14698143899) (lf 14698143899)) (node (lf 112713432342723) (lf 1022413883576811558) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500754985) (lf 104464745463846) (lf 66527500754985) (lf 66527500754985)) (lf 3424599))) (node (node (node (lf 1351813) (lf 927828393717252126) (lf 1351813) (lf 1351813)) (node (lf 1026919682362613892) (lf 1135006070465806388) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1062963875027697860) (lf 140750240186380) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1007667) (lf 1153040265822011472) (lf 1007667) (lf 1007667))) (node (node (lf 81604190059559036492267526) (lf 112159112134710) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 1144027563506466894) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098997070428668052) (lf 140750240251924) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 139105000128748)) (node (node (lf 12147957909) (lf 119855828107354) (lf 12147957909) (lf 12147957909)) (node (lf 101716906541208) (lf 1022405086409916438) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699579551) (lf 1153018272367902752) (lf 140202699579551) (lf 140202699579551)) (lf 3309861)) (node (node (lf 87971266199692) (lf 1035926877187244076) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217785703672605851654) (lf 124806381666352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 104465416552496) (lf 1941731) (lf 1941731)) (lf 3440993))) (node (node (node (lf 204817) (lf 98965106622508) (lf 204817) (lf 204817)) (node (lf 1035923583015338118) (lf 981896874993221686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609573945543) (lf 6493974567954688507918) (lf 122609573945543) (lf 122609573945543)) (lf 1859763)) (node (node (lf 1187857) (lf 918836587491065914) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 1022401787203895308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 6789149499130388987926) (lf 135804250415255) (lf 135804250415255)) (lf 9408965512754617893054)) (node (node (lf 963857191877664902) (lf 139647037456504) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389091373) (lf 1022425977399590938) (lf 8389091373) (lf 8389091373)) (node (lf 843875) (lf 999913477223612448) (lf 843875) (lf 843875)) (lf 3522871)) (node (node (lf 122606352326811) (lf 963872580610506796) (lf 122606352326811) (lf 122606352326811)) (node (lf 5973286983) (lf 124807858864198) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 882809992917844024) (lf 7315497005) (lf 7315497005)) (lf 3359083)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 8191210140627843072142) (lf 117655797940268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6107553867) (lf 140750776721478) (lf 6107553867) (lf 6107553867)) (node (lf 17114718415) (lf 1153049060304551992) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 139646903238700) (lf 1138699) (lf 1138699)) (node (lf 15637815465) (lf 927843785873408058) (lf 15637815465) (lf 15637815465)) (node (lf 12396576851988690042896) (lf 104463134851086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121147447)) (node (node (lf 14027202705) (lf 112159112495180) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 1022413881966198798) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384921) (lf 999917874599100438) (lf 14564384921) (lf 14564384921)) (lf 3244301)) (node (node (lf 12416458905) (lf 1134993975837900830) (lf 12416458905) (lf 12416458905)) (node (lf 13356277955) (lf 140754333990944) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 1153049058962374692) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440973))) (node (node (node (lf 1597579) (lf 9060139013) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 1135002771930923054) (lf 12013854883) (lf 12013854883)) (node (lf 51132458639373) (lf 140754334580840) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153052362330144976) (lf 1153035866970128452) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1155085) (lf 963869285364187188) (lf 1155085) (lf 1155085)) (node (lf 3288703013) (lf 9298140910026889052236) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 855766402504769556) (lf 14430134419) (lf 14430134419)) (lf 1024123)) (node (node (lf 1220629) (lf 981902375571374166) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1022408384810631188) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 122058542628890) (lf 6241869901) (lf 6241869901)) (lf 3227927)) (node (node (lf 14698111115) (lf 837765192095219756) (lf 14698111115) (lf 14698111115)) (node (lf 15369543875) (lf 1022424878693253158) (lf 15369543875) (lf 15369543875)) (node (lf 15638257893) (lf 999913477626265638) (lf 15638257893) (lf 15638257893)) (lf 3211609))) (node (node (node (lf 188423) (lf 981871589245796382) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 9298077846437966217268) (lf 30239724199971) (lf 30239724199971)) (node (lf 1062962225558880396) (lf 140746884349964) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 1153049061915164752) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044522893318) (lf 117656804573238) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458762415) (lf 1135024762164019286) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106488855) (lf 140752387735572) (lf 48934106488855) (lf 48934106488855)) (lf 210015244730486)) (node (node (lf 47832447000599) (lf 125353252028516) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276699) (lf 1022418280549646358) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144036915530088606) (lf 8560118000500578123808) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3260711)) (node (node (lf 10335977612) (lf 102258474139692) (lf 10335977612) (lf 10335977612)) (node (lf 118211393151171) (lf 140752723509296) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 1153030368069730352) (lf 1958091) (lf 1958091)) (lf 3391845))) (node (node (node (lf 1106053) (lf 102263641554988) (lf 1106053) (lf 1106053)) (node (lf 3825541159) (lf 1135020364117164086) (lf 3825541159) (lf 3825541159)) (node (lf 122609439695047) (lf 720654011879129102) (lf 122609439695047) (lf 122609439695047)) (lf 8389599349)) (node (node (lf 5435957263) (lf 963872583899070522) (lf 5435957263) (lf 5435957263)) (node (lf 3288719377) (lf 1022413881831981068) (lf 3288719377) (lf 3288719377)) (node (lf 122609976533143) (lf 855785094336938006) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 2214797335) (lf 86865042833438) (lf 2214797335) (lf 2214797335)) (node (lf 8389042221) (lf 1044959918455324698) (lf 8389042221) (lf 8389042221)) (node (lf 1859747) (lf 122056528855072) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 105014166282383) (lf 102262634922028) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973352521) (lf 15235530942) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 104465953423416) (lf 16980484325) (lf 16980484325)) (lf 3506539)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 2214846481) (lf 119854821228588) (lf 2214846481) (lf 2214846481)) (node (lf 13758980235) (lf 124809469624400) (lf 13758980235) (lf 13758980235)) (node (lf 16040927409) (lf 972891881472720976) (lf 16040927409) (lf 16040927409))) (node (node (lf 1812062219) (lf 981880385338818606) (lf 1812062219) (lf 1812062219)) (node (lf 3154485291) (lf 9298122885732774887482) (lf 3154485291) (lf 3154485291)) (node (lf 14027432137) (lf 1153029266276384782) (lf 14027432137) (lf 14027432137)) (lf 7986798679)) (node (node (lf 1812127763) (lf 1144026464598868044) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 1022425976594284558) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388745191374874) (lf 140752387751958) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3211535)) (node (node (lf 50029859659787) (lf 837756400163045406) (lf 50029859659787) (lf 50029859659787)) (node (lf 14161633475) (lf 124807321780260) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 855785095410679846) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490127))) (node (node (node (lf 7158066364012550996100) (lf 86870344433694) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 9298122879135705120814) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827939107644646129676) (lf 1153003977374351372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1153052362061512880) (lf 1153035867104346182) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 9887797121270329483268) (lf 1035926879402246196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1433647) (lf 1144026463994839116) (lf 1433647) (lf 1433647)) (node (lf 14564352149) (lf 6789122476433113088020) (lf 14564352149) (lf 14564352149)) (lf 2072827)) (node (node (lf 1243022085866012676) (lf 1135024762768031830) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 66524279136297) (lf 1022425976996937748) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610245099727) (lf 140752387784730) (lf 122610245099727) (lf 122610245099727)) (lf 3162395)) (node (node (lf 102815008776331) (lf 1144009971319816236) (lf 102815008776331) (lf 102815008776331)) (node (lf 8412634141899923931268) (lf 124809469280294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 140752387883046) (lf 909421) (lf 909421)) (lf 3391835))) (node (node (node (lf 1237127) (lf 86870345056286) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 981883682867068980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523106831) (lf 6789077437138304417806) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 17181687900) (lf 2007219) (lf 2007219))) (node (node (lf 113810124955787) (lf 125353386082358) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105904783) (lf 1135026961187274842) (lf 105015105904783) (lf 105015105904783)) (node (lf 12618104419557713690646) (lf 1153006177068728342) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 141304358953183)) (node (node (lf 84022336846697872777953286) (lf 1135032459483644004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126004372998013082) (lf 1022435872735952918) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241853473) (lf 972881983854805024) (lf 6241853473) (lf 6241853473)) (lf 3457327)) (node (node (lf 18144022454287) (lf 119852807667756) (lf 18144022454287) (lf 18144022454287)) (node (lf 7896134315035445444742) (lf 1022425979412856888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 1153035865627951152) (lf 2056363) (lf 2056363)) (lf 3408231))) (node (node (node (lf 1646727) (lf 113258757996588) (lf 1646727) (lf 1646727)) (node (lf 7046766629) (lf 1135026961187029046) (lf 7046766629) (lf 7046766629)) (node (lf 131405532684431) (lf 1153011674090078222) (lf 131405532684431) (lf 131405532684431)) (lf 8389566517)) (node (node (lf 3288604689) (lf 1035930177937129530) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1022425976460066828) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1153022669743390742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479)) (node (node (lf 3825410069) (lf 981871586225520670) (lf 3825410069) (lf 3825410069)) (node (lf 140200551768223) (lf 1022408385615937568) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076771388835266596) (lf 1153012775078117412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522881)) (node (node (lf 122606218076311) (lf 981896874993221676) (lf 122606218076311) (lf 122606218076311)) (node (lf 14027399367) (lf 1022425980218163268) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 7969885253729721565240) (lf 7449927759) (lf 7449927759)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 10805829785) (lf 1135032458745249836) (lf 10805829785) (lf 10805829785)) (node (lf 14698504387) (lf 1044959922616074328) (lf 14698504387) (lf 14698504387)) (node (lf 15906709681) (lf 118760007237720) (lf 15906709681) (lf 15906709681))) (node (node (lf 11476770955) (lf 1135002772669693998) (lf 11476770955) (lf 11476770955)) (node (lf 3959808043) (lf 9298185936127558189114) (lf 3959808043) (lf 3959808043)) (node (lf 6107619411) (lf 1153040261392826382) (lf 6107619411) (lf 6107619411)) (lf 17114783959)) (node (node (lf 12013707411) (lf 981897977524863054) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 124809469083662) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245066955) (lf 720660608948895770) (lf 122610245066955) (lf 122610245066955)) (lf 3178773)) (node (node (lf 10404368998033136959498) (lf 9298122870339612098590) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11953832472922519257092) (lf 124805576359972) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 8560118003799113007142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260753))) (node (node (node (lf 303109) (lf 86870478733342) (lf 303109) (lf 303109)) (node (lf 810740302977712260) (lf 1135002771931463726) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306155323589) (lf 999895883695128588) (lf 130306155323589) (lf 130306155323589)) (node (lf 958547) (lf 140750776664134) (lf 958547) (lf 958547))) (node (node (lf 1171471) (lf 1135006071204577332) (lf 1171471) (lf 1171471)) (node (lf 11142328842871013457934) (lf 1026933972792016974) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16443285653) (lf 1153018271562596372) (lf 16443285653) (lf 16443285653)) (lf 2072701)) (node (node (lf 1220755) (lf 1026940570868416602) (lf 1220755) (lf 1220755)) (node (lf 12416614568) (lf 1044959918052671508) (lf 12416614568) (lf 12416614568)) (node (lf 122610245034143) (lf 1153012774809681952) (lf 122610245034143) (lf 122610245034143)) (lf 3408159)) (node (node (lf 10805797013) (lf 927840484519739436) (lf 10805797013) (lf 10805797013)) (node (lf 47834057990211) (lf 124807321878576) (lf 47834057990211) (lf 47834057990211)) (node (lf 909355) (lf 8560118009296671146032) (lf 909355) (lf 909355)) (lf 3539291))) (node (node (node (lf 204807) (lf 1144001175697211422) (lf 204807) (lf 204807)) (node (lf 783718705347707014) (lf 9372080995515052818484) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12322920481182758551566) (lf 1153003977508569102) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2056419)) (node (node (lf 7600770206283894702214) (lf 9060679734) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715651750) (lf 1135033558257041510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 720658409925640214) (lf 122610110881991) (lf 122610110881991)) (lf 9445881521099734106334)) (node (node (lf 118208171532435) (lf 1135033558995271782) (lf 118208171532435) (lf 118208171532435)) (node (lf 483373) (lf 140752723296278) (lf 483373) (lf 483373)) (node (lf 193520221224992) (lf 140750240350240) (lf 193520221224992) (lf 193520221224992)) (lf 3408183)) (node (node (lf 1288047087694594062) (lf 138546787041324) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 8486466157489704943750) (lf 1044959920468590648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693645) (lf 122057602596912) (lf 7315693645) (lf 7315693645)) (lf 3539303))) (node (node (node (lf 1646725) (lf 125353251864620) (lf 1646725) (lf 1646725)) (node (lf 11342766245) (lf 1135033558256894006) (lf 11342766245) (lf 11342766245)) (node (lf 8781587041621250719886) (lf 855780695753490446) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980549813)) (node (node (lf 10805715087) (lf 1135009369000722439) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 124809469067276) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 1044939577221775382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761)) (node (node (lf 5973155865) (lf 9297942726354516951070) (lf 5973155865) (lf 5973155865)) (node (lf 139650795946142) (lf 1022424878290599968) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074085041039229124) (lf 7674674287159932289060) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227973)) (node (node (lf 105014031999119) (lf 981897974504865836) (lf 105014031999119) (lf 105014031999119)) (node (lf 14564270277) (lf 124809469526084) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 999913478834225208) (lf 7449731119) (lf 7449731119)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 8191075032088930599054) (lf 981902372551442476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 124807858061382) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 122058139467832) (lf 17114718439) (lf 17114718439))) (node (node (lf 1646745) (lf 9060679724) (lf 1646745) (lf 1646745)) (node (lf 12416524453) (lf 7896134307331279798330) (lf 12416524453) (lf 12416524453)) (node (lf 5436465229) (lf 8560117990604973473806) (lf 5436465229) (lf 5436465229)) (lf 8523817079)) (node (node (lf 14026940557) (lf 1026932874152804428) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 1022405085873045518) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 1153030366324899862) (lf 8120901657) (lf 8120901657)) (lf 3326217)) (node (node (lf 10805780629) (lf 837756396002263070) (lf 10805780629) (lf 10805780629)) (node (lf 175925618933792) (lf 124809469231136) (lf 175925618933792) (lf 175925618933792)) (node (lf 65427854647335) (lf 1153035864822644772) (lf 65427854647335) (lf 65427854647335)) (lf 3227975))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 139646433427500) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140421) (lf 17181728990) (lf 51132727140421) (lf 51132727140421)) (node (lf 17248886961) (lf 127558248546408) (lf 17248886961) (lf 17248886961))) (node (node (lf 11476885643) (lf 918833289090400308) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 9298086866831360507980) (lf 12550758539) (lf 12550758539)) (node (lf 1728659) (lf 1153049057485979662) (lf 1728659) (lf 1728659)) (lf 13872496543863466033208)) (node (node (lf 12013756563) (lf 1135020364721520718) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695334) (lf 1022401787740766228) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1126021967331803290) (lf 999900282681229338) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326229)) (node (node (lf 12550627475) (lf 9298194927933650157598) (lf 12550627475) (lf 12550627475)) (node (lf 13490495683) (lf 1022418281623388198) (lf 13490495683) (lf 13490495683)) (node (lf 13282128667113555558440) (lf 122058542727206) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473751))) (node (node (node (lf 1613957) (lf 963857190602063902) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 7600896326860307644468) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 1153029266142167052) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 122059750080592) (lf 811091) (lf 811091))) (node (node (lf 81605370651179753903570950) (lf 112159246352438) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 9298140915524447191126) (lf 105015240155303) (lf 105015240155303)) (node (lf 134154513055892) (lf 1153035863748902932) (lf 134154513055892) (lf 134154513055892)) (lf 2089087)) (node (node (lf 1482901) (lf 1135026961925505114) (lf 1482901) (lf 1482901)) (node (lf 1531963) (lf 1022407285433204758) (lf 1531963) (lf 1531963)) (node (lf 140202699514015) (lf 855785095008026656) (lf 140202699514015) (lf 140202699514015)) (lf 3162407)) (node (node (lf 87971266199692) (lf 98964099989548) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217821732469624815622) (lf 124809469362224) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 122058542809136) (lf 1941707) (lf 1941707)) (lf 3473761))) (node (node (node (lf 335889) (lf 9060139052) (lf 335889) (lf 335889)) (node (lf 1384489) (lf 1135019264605519926) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 6789122473134578204686) (lf 114912858267791) (lf 114912858267791)) (lf 1728691)) (node (node (lf 1140973581) (lf 918836587625283642) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 1022405085738827788) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 1153012774138593302) (lf 122609976631495) (lf 122609976631495)) (lf 17249067261)) (node (node (lf 963857191810515078) (lf 1144052852743716988) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 434221) (lf 1022431474957811738) (lf 434221) (lf 434221)) (node (lf 1876195) (lf 1153035864554209312) (lf 1876195) (lf 1876195)) (lf 3391803)) (node (node (lf 88521357582479) (lf 981886979388424236) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047028807) (lf 124808529952848) (lf 7047028807) (lf 7047028807)) (node (lf 1941733) (lf 891817192172601400) (lf 1941733) (lf 1941733)) (lf 3391851)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 8191210140077751713934) (lf 1135024762163740716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893214411) (lf 140754334302278) (lf 13893214411) (lf 13893214411)) (node (lf 17114718383) (lf 140750643249220) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739467) (lf 139647037456428) (lf 1006739467) (lf 1006739467)) (node (lf 15637881001) (lf 9298086856935755857978) (lf 15637881001) (lf 15637881001)) (node (lf 14027448525) (lf 122058542530574) (lf 14027448525) (lf 14027448525)) (lf 8523800679)) (node (node (lf 1204243) (lf 112159246712908) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 1022418280012775438) (lf 3557072917) (lf 3557072917)) (node (lf 119311374549144) (lf 1153040261929697302) (lf 119311374549144) (lf 119311374549144)) (lf 3260685)) (node (node (lf 14563942553) (lf 7600896314765679738910) (lf 14563942553) (lf 14563942553)) (node (lf 13624713411) (lf 1022408385884373028) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 6789194543922755797030) (lf 128108608413863) (lf 128108608413863)) (lf 3457357))) (node (node (node (lf 1335443) (lf 126452897726469) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 9297996778346138517550) (lf 12013887651) (lf 12013887651)) (node (lf 59929625468941) (lf 5903597691702104670220) (lf 59929625468941) (lf 59929625468941)) (node (lf 1153052362330144944) (lf 140750642446404) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 9887652990688889487364) (lf 981883683739484212) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 9298185946023162839116) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 7674521155976508391444) (lf 14698569923) (lf 14698569923)) (lf 1040507)) (node (node (lf 10182836929063844724740) (lf 1026938371845161046) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655861) (lf 1022413882368851988) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 140750240301082) (lf 8389369947) (lf 8389369947)) (lf 3277079)) (node (node (lf 14698373275) (lf 963865983540641836) (lf 14698373275) (lf 14698373275)) (node (lf 13758963909) (lf 1022431475763118118) (lf 13758963909) (lf 13758963909)) (node (lf 15638257865) (lf 1153035864956862502) (lf 15638257865) (lf 15638257865)) (lf 3227993))) (node (node (node (lf 319495) (lf 1026907585385365534) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 8486430114392524308532) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062963875027648652) (lf 140752387670028) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056437) (lf 122060286951512) (lf 2056437) (lf 2056437))) (node (node (lf 113810124972175) (lf 119855693643830) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221903) (lf 8486529214475047567450) (lf 131403519221903) (lf 131403519221903)) (node (lf 47834326425623) (lf 6789095455934860443670) (lf 47834326425623) (lf 47834326425623)) (lf 210015244730478)) (node (node (lf 30238650327059) (lf 125352379449351) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015911211163) (lf 1022424877619511318) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144036915530023070) (lf 1153022670414479392) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3309863)) (node (node (lf 10738630796) (lf 112155286749228) (lf 10738630796) (lf 10738630796)) (node (lf 127007486173379) (lf 140749300523056) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 7969930285327948841008) (lf 1958059) (lf 1958059)) (lf 3424613))) (node (node (node (lf 1187975) (lf 112159112134700) (lf 1187975) (lf 1187975)) (node (lf 7046766631) (lf 1035945568885194806) (lf 7046766631) (lf 7046766631)) (node (lf 113813078204559) (lf 999887087736193038) (lf 113813078204559) (lf 113813078204559)) (lf 8121131109)) (node (node (lf 2214731789) (lf 981886982274367546) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 1022418279878557708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068439) (lf 7674674279463350894614) (lf 135804653068439) (lf 135804653068439)) (lf 3227907)) (node (node (lf 3825410071) (lf 837756396002181150) (lf 3825410071) (lf 3825410071)) (node (lf 105015911243935) (lf 140752723329050) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876069) (lf 140748226527264) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 122606352326799) (lf 1135009369000722476) (lf 122606352326799) (lf 122606352326799)) (node (lf 7047094345) (lf 127558584090728) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 122058542874680) (lf 15906676941) (lf 15906676941)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 270367) (lf 1135026961187029036) (lf 270367) (lf 270367)) (node (lf 13893198019) (lf 1044959922079203408) (lf 13893198019) (lf 13893198019)) (node (lf 17248936145) (lf 114361960726608) (lf 17248936145) (lf 17248936145))) (node (node (lf 2885902347) (lf 1026916381612605486) (lf 2885902347) (lf 2885902347)) (node (lf 3020251171) (lf 981886981401952314) (lf 3020251171) (lf 3020251171)) (node (lf 14027432081) (lf 1153030365788028942) (lf 14027432081) (lf 14027432081)) (lf 7986798647)) (node (node (lf 3422740499) (lf 963883578881130574) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 1022431474152505358) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388745191309338) (lf 1153049058022850582) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3244303)) (node (node (lf 50031738740763) (lf 9297996769550045495326) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 1022424878559035428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 7305739406784581795878) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178833))) (node (node (node (lf 1089541) (lf 86870478651422) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 9298140893534214635566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082885) (lf 7674566187574735667212) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153051262549885104) (lf 999917877820325958) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 13758472331) (lf 98964972961844) (lf 13758472331) (lf 13758472331)) (node (lf 26941189316623) (lf 9372081008709192351820) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443449541) (lf 855771900062990356) (lf 16443449541) (lf 16443449541)) (lf 2089211)) (node (node (lf 1243022086067363844) (lf 1135024762902249558) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 8120639541) (lf 1022431474555158548) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 999889287967440928) (lf 140202699612375) (lf 140202699612375)) (lf 3195163)) (node (node (lf 120409073901723) (lf 98959670804524) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 1044959919260631078) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 855785096081768496) (lf 893003) (lf 893003)) (lf 3440987))) (node (node (node (lf 1368199) (lf 86870479274014) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 9298140896832749518900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 43435743043599) (lf 855766402102116366) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023651) (lf 140753058463836) (lf 2023651) (lf 2023651))) (node (node (lf 113811198697611) (lf 126452763508790) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105872015) (lf 9372081016405773746266) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419007622332438) (lf 6789122477532624715798) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304358953151)) (node (node (lf 84023517438318590189256710) (lf 1144039658738401380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126002723126591642) (lf 124804636835862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241787937) (lf 104464342810656) (lf 6241787937) (lf 6241787937)) (lf 3522863)) (node (node (lf 18144022421519) (lf 125351036895276) (lf 18144022421519) (lf 18144022421519)) (node (lf 8486430125394151096454) (lf 1022431476971077688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 972874282710007856) (lf 1663147) (lf 1663147)) (lf 3424615))) (node (node (node (lf 1187973) (lf 117656804573228) (lf 1187973) (lf 1187973)) (node (lf 3825606697) (lf 1035953265466703926) (lf 3825606697) (lf 3825606697)) (node (lf 131406606491791) (lf 6789149494732342476814) (lf 131406606491791) (lf 131406606491791)) (lf 7852564533)) (node (node (lf 5436088337) (lf 102263642062906) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 1022431474018287628) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 936853186164686870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795)) (node (node (lf 5972893717) (lf 1026907583170314270) (lf 5972893717) (lf 5972893717)) (node (lf 105015844126878) (lf 1022413883174158368) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132933) (lf 6789194542823244169252) (lf 130307766132933) (lf 130307766132933)) (lf 3547567)) (node (node (lf 105014032031887) (lf 1026932871938015276) (lf 105014032031887) (lf 105014032031887)) (node (lf 14564270279) (lf 1022431477776384068) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 999907981276004408) (lf 7449927727) (lf 7449927727)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 10805829777) (lf 1144039658134208556) (lf 10805829777) (lf 10805829777)) (node (lf 14698504331) (lf 140752723837016) (lf 14698504331) (lf 14698504331)) (node (lf 17248919761) (lf 122060287754328) (lf 17248919761) (lf 17248919761))) (node (node (lf 13624254603) (lf 98964972421172) (lf 13624254603) (lf 13624254603)) (node (lf 11745452195) (lf 9298194943326812946490) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 122055320895502) (lf 6107586579) (lf 6107586579)) (lf 16577781975)) (node (node (lf 14161191059) (lf 1026933973664432206) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1044959917650018318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066907) (lf 999887088541499418) (lf 122610245066907) (lf 122610245066907)) (lf 3195157)) (node (node (lf 10671579283) (lf 8412697169198452523038) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 124809469263908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1153022670817132582) (lf 1908841) (lf 1908841)) (lf 3342673))) (node (node (node (lf 565253) (lf 837756401035460638) (lf 565253) (lf 565253)) (node (lf 1026913085091496068) (lf 9372080992216517935150) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 1153018271025725452) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 140752388145222) (lf 958515) (lf 958515))) (node (node (lf 43432789811215) (lf 1144013270325116980) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142328842320922066958) (lf 9298185947122674466894) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134154915823812) (lf 855785094202720276) (lf 134154915823812) (lf 134154915823812)) (lf 14020088513050675347548)) (node (node (lf 12147925139) (lf 1035947769988956250) (lf 12147925139) (lf 12147925139)) (node (lf 12416614552) (lf 140752723279892) (lf 12416614552) (lf 12416614552)) (node (lf 140202699612319) (lf 855780696961450016) (lf 140202699612319) (lf 140202699612319)) (lf 3522847)) (node (node (lf 10805797005) (lf 963869282075574316) (lf 10805797005) (lf 10805797005)) (node (lf 56630151012419) (lf 1022424879364341808) (lf 56630151012419) (lf 56630151012419)) (node (lf 614443) (lf 1153022671488221232) (lf 614443) (lf 614443)) (lf 3318163))) (node (node (node (lf 335879) (lf 1144001175831429150) (lf 335879) (lf 335879)) (node (lf 8486285992611741450374) (lf 927843783054671926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920480632667160590) (lf 6789095451536813932558) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2056403)) (node (node (lf 7600842263877932630150) (lf 138547391594550) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 1022395190134030348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653084887) (lf 999887088273063958) (lf 135804653084887) (lf 135804653084887)) (lf 9445881521099734106302)) (node (node (lf 711652314142883974) (lf 1144040758250029158) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1024059) (lf 1022405086678351898) (lf 1024059) (lf 1024059)) (node (lf 193520221159456) (lf 7969885240535582031904) (lf 193520221159456) (lf 193520221159456)) (lf 3424567)) (node (node (lf 88521357615255) (lf 139646432886828) (lf 88521357615255) (lf 88521357615255)) (node (lf 1646665) (lf 140749837197368) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 140749300269104) (lf 7315693613) (lf 7315693613)) (lf 3211625))) (node (node (node (lf 1253521) (lf 125353386082348) (lf 1253521) (lf 1253521)) (node (lf 11879653543) (lf 138546787582006) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125297806) (lf 7674638246268285353998) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007269)) (node (node (lf 11879456911) (lf 1135009369739460666) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 1044959917515800588) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 140750240268310) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 10268893333) (lf 810734797969588254) (lf 10268893333) (lf 10268893333)) (node (lf 466993) (lf 1022425977802244128) (lf 466993) (lf 466993)) (node (lf 9003074085041039229092) (lf 7969822192339821985828) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260741)) (node (node (lf 122606218043535) (lf 1026933971449659436) (lf 122606218043535) (lf 122606218043535)) (node (lf 15638012101) (lf 1044959921273897028) (lf 15638012101) (lf 15638012101)) (node (lf 1958119) (lf 1153035866164822072) (lf 1958119) (lf 1958119)) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 1026938369496236076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302231115) (lf 124809469542470) (lf 5302231115) (lf 5302231115)) (node (lf 16040911055) (lf 140749837140024) (lf 16040911055) (lf 16040911055))) (node (node (lf 1646761) (lf 138547391594540) (lf 1646761) (lf 1646761)) (node (lf 15637749925) (lf 8043708259921224646714) (lf 15637749925) (lf 15637749925)) (node (lf 5436465225) (lf 1153022669206519822) (lf 5436465225) (lf 5436465225)) (lf 8121147495)) (node (node (lf 11879587985) (lf 1026932874287022156) (lf 11879587985) (lf 11879587985)) (node (lf 3825639461) (lf 1022407284896333838) (lf 3825639461) (lf 3825639461)) (node (lf 12691900403601495359512) (lf 999913476552523798) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3178765)) (node (node (lf 12416393365) (lf 981871586225602590) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 1044959918857977888) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 140748494962724) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 1144052852273938476) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 17181925598) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638077617) (lf 17181687998) (lf 15638077617) (lf 15638077617))) (node (node (lf 13624369291) (lf 927840488210939956) (lf 13624369291) (lf 13624369291)) (node (lf 837765199679471754) (lf 9298122895628379537484) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698602707) (lf 5903633724897170210836) (lf 14698602707) (lf 14698602707)) (lf 13872496543862660726840)) (node (node (lf 14161240211) (lf 1135020364855738446) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 1022405086275698708) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1126020317460381850) (lf 1153022670011826202) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162391)) (node (node (lf 14698111123) (lf 1134993975838441502) (lf 14698111123) (lf 14698111123)) (node (lf 13758931139) (lf 828753599156125734) (lf 13758931139) (lf 13758931139)) (node (lf 108807751456828358694338600) (lf 140750240399398) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490135))) (node (node (node (lf 1105927) (lf 963857190736281630) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 9297996781644673400884) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707800064226900869260) (lf 1153035863212032012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 140751447752784) (lf 679987) (lf 679987))) (node (node (lf 81605370723237347941498886) (lf 113258757996598) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 9298185951520720978006) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154915709076) (lf 1153040261795479572) (lf 134154915709076) (lf 134154915709076)) (lf 1720444884832141422)) (node (node (lf 1237015) (lf 1144034161180262490) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 1022408384944848918) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144036915530088654) (lf 7674674284960909033504) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3211559)) (node (node (lf 10738679956) (lf 1135006070465789996) (lf 10738679956) (lf 10738679956)) (node (lf 98531217821735768226848774) (lf 1044959919931719728) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941675) (lf 140750240481328) (lf 1941675) (lf 1941675)) (lf 3490145))) (node (node (node (lf 598033) (lf 102263507337260) (lf 598033) (lf 598033)) (node (lf 2751782949) (lf 963883575726948406) (lf 2751782949) (lf 2751782949)) (node (lf 122609573945487) (lf 855771899660337166) (lf 122609573945487) (lf 122609573945487)) (lf 9224480056518695862450)) (node (node (lf 2214731791) (lf 927843786880041018) (lf 2214731791) (lf 2214731791)) (node (lf 3288719405) (lf 1022407284762116108) (lf 3288719405) (lf 3288719405)) (node (lf 118211661586583) (lf 855780696290361366) (lf 118211661586583) (lf 118211661586583)) (lf 17249059068)) (node (node (lf 1253401) (lf 1144052852877934716) (lf 1253401) (lf 1253401)) (node (lf 1024053) (lf 124804905271322) (lf 1024053) (lf 1024053)) (node (lf 1892579) (lf 999917875270189088) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 105014166282391) (lf 1026922976333217836) (lf 105014166282391) (lf 105014166282391)) (node (lf 5436416069) (lf 124809066823768) (lf 5436416069) (lf 5436416069)) (node (lf 2072813) (lf 936853188446388280) (lf 2072813) (lf 2072813)) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 1026940568519524396) (lf 1318945) (lf 1318945)) (node (lf 13758980291) (lf 1022435876628267088) (lf 13758980291) (lf 13758980291)) (node (lf 16040714415) (lf 122059079794758) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812045835) (lf 810743599498428462) (lf 1812045835) (lf 1812045835)) (node (lf 8560118009301034123428) (lf 8043744288718243676218) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858316945) (lf 1044939576684904462) (lf 114912858316945) (lf 114912858316945)) (lf 8523800663)) (node (node (lf 1543675923) (lf 1135019265209892940) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 124807321600014) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 122055857766422) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 14564139161) (lf 7896044219945569435678) (lf 14564139161) (lf 14564139161)) (node (lf 13624729795) (lf 1022413883442593828) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 8560081975002093977638) (lf 131407143297191) (lf 131407143297191)) (lf 3440975))) (node (node (node (lf 1597587) (lf 9060679685) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 9298077843139431333934) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947140) (lf 7674485122781442850828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1071986469257216176) (lf 140752388128836) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 9887797105876965343236) (lf 981883683873701940) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702989) (lf 9298194953222417596492) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 1153003977911222292) (lf 14698569875) (lf 14698569875)) (lf 1007707)) (node (node (lf 1243006692703223812) (lf 1035945571099918422) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136309) (lf 1022418280415428628) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 1153040262198132762) (lf 68725718605901) (lf 68725718605901)) (lf 3293463)) (node (node (lf 102815008776339) (lf 1026916379263352876) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369576645) (lf 1022435873809694758) (lf 15369576645) (lf 15369576645)) (node (lf 15638257833) (lf 122056931508262) (lf 15638257833) (lf 15638257833)) (lf 3277145))) (node (node (node (lf 581639) (lf 1035914784640122910) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 9298086853637220974644) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 855765302590472206) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 140751984623704) (lf 2007267) (lf 2007267))) (node (node (lf 113811198713999) (lf 119855827861558) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904807) (lf 9298185953719744233562) (lf 105015105904807) (lf 105015105904807)) (node (lf 12618104419557713788998) (lf 855768601662275606) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1720444884832141422)) (node (node (lf 47832446984211) (lf 125353386246244) (lf 47832446984211) (lf 47832446984211)) (node (lf 1126004372998078634) (lf 1022425977131155478) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1144036915261587614) (lf 891817190561988640) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3408175)) (node (node (lf 1302559) (lf 113254932594732) (lf 1302559) (lf 1302559)) (node (lf 127008023044291) (lf 140754334122032) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 936845485690978352) (lf 1859787) (lf 1859787)) (lf 3457381))) (node (node (node (lf 1253511) (lf 112159246352428) (lf 1253511) (lf 1253511)) (node (lf 3288670245) (lf 1135024762163740726) (lf 3288670245) (lf 3288670245)) (node (lf 122609439694991) (lf 1153009475066789902) (lf 122609439694991) (lf 122609439694991)) (lf 8121131061)) (node (node (lf 3288473613) (lf 981886982408585274) (lf 3288473613) (lf 3288473613)) (node (lf 97318457376912) (lf 124807321583628) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804116066455) (lf 999900282412793878) (lf 135804116066455) (lf 135804116066455)) (lf 3260675)) (node (node (lf 5972893719) (lf 918821190502809630) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866543) (lf 140754333941786) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 140752387833888) (lf 57731139018789) (lf 57731139018789)) (lf 3408193)) (node (node (lf 122608365609119) (lf 1144016568389681196) (lf 122608365609119) (lf 122608365609119)) (node (lf 7047159881) (lf 17181728958) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 140750240546872) (lf 16980484301) (lf 16980484301)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270361) (lf 1035953265466703916) (lf 270361) (lf 270361)) (node (lf 14698537163) (lf 124809066020952) (lf 14698537163) (lf 14698537163)) (node (lf 16040730801) (lf 122059750883408) (lf 16040730801) (lf 16040730801))) (node (node (lf 9597722763) (lf 1035923580867362862) (lf 9597722763) (lf 9597722763)) (node (lf 3959791659) (lf 9298140900131284402234) (lf 3959791659) (lf 3959791659)) (node (lf 941365585509941392) (lf 1153035863346249742) (lf 941365585509941392) (lf 941365585509941392)) (lf 7986667575)) (node (node (lf 10134659219) (lf 963883579015348302) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 1022435872199081998) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 104576584816600607743361050) (lf 6789122479731647971354) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260687)) (node (node (lf 50031738707979) (lf 8043699237328807100446) (lf 50031738707979) (lf 50031738707979)) (node (lf 1613893) (lf 1022425978070679588) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 828753597075750950) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211601))) (node (node (node (lf 106501) (lf 810734803271188510) (lf 106501) (lf 106501)) (node (lf 88255274414891845003001860) (lf 9298185929530488422446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082829) (lf 999889286625263628) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 1153040265150922822) (lf 974965) (lf 974965))) (node (node (lf 13758505101) (lf 98964099989511) (lf 13758505101) (lf 13758505101)) (node (lf 25841409253391) (lf 963883578008715342) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564237461) (lf 1153009475469443092) (lf 14564237461) (lf 14564237461)) (lf 2056411)) (node (node (lf 10268876947) (lf 1144031962157006934) (lf 10268876947) (lf 10268876947)) (node (lf 8120639529) (lf 124804502618132) (lf 8120639529) (lf 8120639529)) (node (lf 122610245099679) (lf 6789149504627947126816) (lf 122610245099679) (lf 122610245099679)) (lf 3244315)) (node (node (lf 120409073868947) (lf 837768490630152236) (lf 120409073868947) (lf 120409073868947)) (node (lf 47834058006599) (lf 140754334040102) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 7674674293757002055728) (lf 892971) (lf 892971)) (lf 3473755))) (node (node (node (lf 1630343) (lf 1134993976442454046) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 8486529193584326639668) (lf 96218610196643) (lf 96218610196643)) (node (lf 12322920481182758551622) (lf 7305586271203111387150) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023635) (lf 140753059430504) (lf 2023635) (lf 2023635))) (node (node (lf 113811198828687) (lf 126452897726518) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458745999) (lf 9298194966416557129828) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110882003) (lf 855771900197208086) (lf 122610110882003) (lf 122610110882003)) (lf 141304358756543)) (node (node (lf 84023517546404981246148614) (lf 126452897874022) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227823600260169882) (lf 124809469149206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973352481) (lf 122058542678048) (lf 5973352481) (lf 5973352481)) (lf 3211569)) (node (node (lf 17044242358287) (lf 126450682740780) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486466154191170060422) (lf 124806918537272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 999917876343930928) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457383))) (node (node (node (lf 1253509) (lf 119855693643820) (lf 1253509) (lf 1253509)) (node (lf 7046832169) (lf 1135032458745249846) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297862) (lf 7305658328797149446158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980549861)) (node (node (lf 5436219409) (lf 1135009369000722437) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 1022435872064864268) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 104463671722006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)) (node (node (lf 3825475609) (lf 86869472018462) (lf 3825475609) (lf 3825475609)) (node (lf 139650796044462) (lf 1022418281220735008) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644005) (lf 999895885305741348) (lf 134705812644005) (lf 134705812644005)) (lf 3178821)) (node (node (lf 122606218076303) (lf 112158239719468) (lf 122606218076303) (lf 122606218076303)) (node (lf 15638012103) (lf 1022435875822960708) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 1153030368606601272) (lf 8523735119) (lf 8523735119)) (lf 3506547)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 88521290481808) (lf 1135033558256893996) (lf 88521290481808) (lf 88521290481808)) (node (lf 8043708269824413548682) (lf 15235530844) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248919729) (lf 140751985426520) (lf 17248919729) (lf 17248919729))) (node (node (lf 10403045515) (lf 98965106638900) (lf 10403045515) (lf 10403045515)) (node (lf 12550791339) (lf 1135009369001230394) (lf 12550791339) (lf 12550791339)) (node (lf 1761491) (lf 140747018567694) (lf 1761491) (lf 1761491)) (lf 66527500640313)) (node (node (lf 10403111059) (lf 1035941173053407310) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 140752723230734) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 120410684874907) (lf 1153009475872096282) (lf 120410684874907) (lf 120410684874907)) (lf 3227925)) (node (node (lf 10671579275) (lf 9298140884738121613342) (lf 10671579275) (lf 10671579275)) (node (lf 11953940559313576148996) (lf 1044959919126413348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 936853187238428710) (lf 66527500755045) (lf 66527500755045)) (lf 3359063))) (node (node (node (lf 1155205) (lf 837756401169678366) (lf 1155205) (lf 1155205)) (node (lf 8412526037914533249156) (lf 837768490630168628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323533) (lf 7969822179145682452492) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 1153049061244076102) (lf 974931) (lf 974931))) (node (node (lf 43432789794827) (lf 1144013270459334708) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318524510375) (lf 9298194954321929224270) (lf 97318524510375) (lf 97318524510375)) (node (lf 118761350267028) (lf 1153022669609173012) (lf 118761350267028) (lf 118761350267028)) (lf 1153060609606975724)) (node (node (lf 12147957909) (lf 1035947770123173978) (lf 12147957909) (lf 12147957909)) (node (lf 101716906541208) (lf 140754333892628) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699579599) (lf 7674638256163890004000) (lf 140202699579599) (lf 140202699579599)) (lf 3178789)) (node (node (lf 10403094669) (lf 981883680853491756) (lf 10403094669) (lf 10403094669)) (node (lf 56630687948871) (lf 1022431476434206768) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 891817191635730480) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375457))) (node (node (node (lf 598023) (lf 95666571690028) (lf 598023) (lf 598023)) (node (lf 1035920284480454790) (lf 981886979388424246) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122609573945547) (lf 855768601125404686) (lf 122609573945547) (lf 122609573945547)) (lf 2056371)) (node (node (lf 7600842271574581174406) (lf 138547525812278) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651726) (lf 1022398488668962828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881943) (lf 1153009475603660822) (lf 122610110881943) (lf 122610110881943)) (lf 9445881521099733975230)) (node (node (lf 7895918115861830975622) (lf 138547391594616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857197) (lf 1022407285701640218) (lf 3959857197) (lf 3959857197)) (node (lf 193519952724000) (lf 1153030366995988512) (lf 193519952724000) (lf 193519952724000)) (lf 3473719)) (node (node (lf 88521357615247) (lf 918836583665713196) (lf 88521357615247) (lf 88521357615247)) (node (lf 4899528773) (lf 140752723574840) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 140752387964976) (lf 8389501005) (lf 8389501005)) (lf 3260777))) (node (node (node (lf 1384593) (lf 126450682658821) (lf 1384593) (lf 1384593)) (node (lf 12416524455) (lf 7896125300132025040954) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125265038) (lf 1153018271159943182) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443547829)) (node (node (lf 14026940559) (lf 1144016568994218042) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 140752723214348) (lf 12550824099) (lf 12550824099)) (node (lf 8120901719) (lf 1153029266813255702) (lf 8120901719) (lf 8120901719)) (lf 3227913)) (node (node (lf 10805780631) (lf 6862999530218191224862) (lf 10805780631) (lf 10805780631)) (node (lf 466977) (lf 1022431475360464928) (lf 466977) (lf 466977)) (node (lf 9003074083391570215076) (lf 1153022670682914852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342661)) (node (node (lf 122608365592727) (lf 1035941170838618156) (lf 122608365592727) (lf 122608365592727)) (node (lf 14564335817) (lf 140752723673156) (lf 14564335817) (lf 14564335817)) (node (lf 2089199) (lf 972878680756518968) (lf 2089199) (lf 2089199)) (lf 3424633))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 8191210140627843104910) (lf 1035945568885194796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6107537483) (lf 1044959921408114758) (lf 6107537483) (lf 6107537483)) (node (lf 16040911023) (lf 140752388030520) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379454317793767374980) (lf 138547525812268) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416589993) (lf 8412643141396086767674) (lf 12416589993) (lf 12416589993)) (node (lf 5436465169) (lf 936853185627815950) (lf 5436465169) (lf 5436465169)) (lf 8121147479)) (node (node (lf 14027071633) (lf 1035940073541779532) (lf 14027071633) (lf 14027071633)) (node (lf 3825639445) (lf 1022408384407977998) (lf 3825639445) (lf 3825639445)) (node (lf 14564384969) (lf 1153035863883120662) (lf 14564384969) (lf 14564384969)) (lf 3195149)) (node (node (lf 14563877013) (lf 86869472100382) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 140752723378208) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 140752387866660) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663))) (node (node (node (lf 1335435) (lf 86870478536709) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 9297969756748374245422) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140365) (lf 140753059471464) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248690353) (lf 140753059168360) (lf 17248690353) (lf 17248690353))) (node (node (lf 7453250302387237781643) (lf 927840488345157684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020251173) (lf 981896877006602316) (lf 3020251173) (lf 3020251173)) (node (lf 14430134467) (lf 6789077440436839301140) (lf 14430134467) (lf 14430134467)) (lf 13872496542763149099064)) (node (node (lf 7748434236364146507923) (lf 981902375437156438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 1022407285298987028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956382669815962) (lf 972881983452151834) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211543)) (node (node (lf 12550627467) (lf 810743593928343596) (lf 12550627467) (lf 12550627467)) (node (lf 125907840311491) (lf 124807321796646) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196222757233557544) (lf 1153030367398641702) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3539287))) (node (node (node (lf 122887) (lf 981871589111578654) (lf 122887) (lf 122887)) (node (lf 56628540153895) (lf 8043699249423435006004) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062963875027697804) (lf 999917873928011788) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111830139851395718072385586) (lf 140752388227152) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723245044590043142) (lf 117656670355510) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155279) (lf 9298194958719975735382) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 140747421220884) (lf 1761367) (lf 1761367)) (lf 1720444884832141422)) (node (node (lf 30238650343447) (lf 1035953267681312868) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276715) (lf 1022413882503069718) (lf 105015911276715) (lf 105015911276715)) (node (lf 1004422578034032798) (lf 999900283083882528) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227943)) (node (node (lf 10738679948) (lf 1144013269854748716) (lf 10738679948) (lf 10738679948)) (node (lf 127008023060679) (lf 140749300326448) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958115) (lf 1153029268558086192) (lf 1958115) (lf 1958115)) (lf 3514795))) (node (node (node (lf 79791760605869320014184452) (lf 102258474057735) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288670247) (lf 113257751363638) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967695) (lf 7674566188674247294990) (lf 131405666967695) (lf 131405666967695)) (lf 2007157)) (node (node (lf 3288473615) (lf 963872583764852794) (lf 3288473615) (lf 3288473615)) (node (lf 3288719401) (lf 1022408384273760268) (lf 3288719401) (lf 3288719401)) (node (lf 135804653068487) (lf 1153018271696814102) (lf 135804653068487) (lf 135804653068487)) (lf 3162371)) (node (node (lf 1677910037) (lf 810734797835304990) (lf 1677910037) (lf 1677910037)) (node (lf 1024045) (lf 124809469181978) (lf 1024045) (lf 1024045)) (node (lf 1859779) (lf 1153040262600785952) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 122606352326807) (lf 1035930175722176556) (lf 122606352326807) (lf 122606352326807)) (node (lf 7047028805) (lf 15235268700) (lf 7047028805) (lf 7047028805)) (node (lf 1941709) (lf 972881985465417784) (lf 1941709) (lf 1941709)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 2214846489) (lf 1035947767908483116) (lf 2214846489) (lf 2214846489)) (node (lf 14698520779) (lf 124808529150032) (lf 14698520779) (lf 14698520779)) (node (lf 16040927441) (lf 140750777466950) (lf 16040927441) (lf 16040927441))) (node (node (lf 2885787659) (lf 95666571755566) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 963872582892437562) (lf 1400875) (lf 1400875)) (node (lf 14027448465) (lf 140750240202766) (lf 14027448465) (lf 14027448465)) (lf 8523800631)) (node (node (lf 1812111379) (lf 1135019265344110668) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 1022424877082640398) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388745191374922) (lf 140747555438614) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3162383)) (node (node (lf 1269787) (lf 8043618172535514284062) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1022418281489170468) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1153018272770555942) (lf 135805189808295) (lf 135805189808295)) (lf 3457359))) (node (node (node (lf 1597603) (lf 138547525812229) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 9298086850338686091310) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 1152999579327774732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153052362329948336) (lf 999913479773749318) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 9887797121270128132100) (lf 1026919677798285319) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3020201997) (lf 1135019264605880396) (lf 3020201997) (lf 3020201997)) (node (lf 14564352197) (lf 6125039689778361270292) (lf 14564352197) (lf 14564352197)) (lf 1007675)) (node (node (lf 10182836929063844724740) (lf 117656804851798) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639543) (lf 1022424877485293588) (lf 8120639543) (lf 8120639543)) (node (lf 8389369933) (lf 140747823874074) (lf 8389369933) (lf 8389369933)) (lf 3326231)) (node (node (lf 120407194820755) (lf 1135002771930857516) (lf 120407194820755) (lf 120407194820755)) (node (lf 15369609413) (lf 124805710577702) (lf 15369609413) (lf 15369609413)) (node (lf 1049465172316979368) (lf 140748629180454) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359067))) (node (node (node (lf 1171591) (lf 1035914784774340638) (lf 1171591) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 9298122882434240004148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523139599) (lf 1153002877996924942) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007251) (lf 140752388292696) (lf 2007251) (lf 2007251))) (node (node (lf 96217938911371) (lf 125353251864630) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 9298194960918998990938) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419557713788950) (lf 999883789738131478) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 141304358953199)) (node (node (lf 47832447049751) (lf 1135032459349426276) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004372998078618) (lf 1022431474689376278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241853521) (lf 936853186835775520) (lf 6241853521) (lf 6241853521)) (lf 3440943)) (node (node (lf 18144022454295) (lf 117653515976748) (lf 18144022454295) (lf 18144022454295)) (node (lf 127008023109831) (lf 124807321944120) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 999913478297354288) (lf 1859755) (lf 1859755)) (lf 3359079))) (node (node (node (lf 1384583) (lf 113258623778860) (lf 1384583) (lf 1384583)) (node (lf 3825541157) (lf 119854821228598) (lf 3825541157) (lf 3825541157)) (node (lf 122609439662223) (lf 999889286759481358) (lf 122609439662223) (lf 122609439662223)) (lf 8389566565)) (node (node (lf 5435957261) (lf 1026922978682372154) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1022424876948422668) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 8560117995003019984918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293443)) (node (node (lf 2214797333) (lf 963857187447603230) (lf 2214797333) (lf 2214797333)) (node (lf 140200551866527) (lf 1022407286104293408) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280612) (lf 8560036937906308562980) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961)) (node (node (lf 105014032031895) (lf 963882476215304236) (lf 105014032031895) (lf 105014032031895)) (node (lf 13490512069) (lf 17181925566) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 1153029269094957112) (lf 8523735143) (lf 8523735143)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 270353) (lf 125352379449388) (lf 270353) (lf 270353)) (node (lf 13893197963) (lf 124809469689944) (lf 13893197963) (lf 13893197963)) (node (lf 15906709713) (lf 140751448555600) (lf 15906709713) (lf 15906709713))) (node (node (lf 10403029131) (lf 1135002772535476270) (lf 10403029131) (lf 10403029131)) (node (lf 3154468899) (lf 8486529196882861523002) (lf 3154468899) (lf 3154468899)) (node (lf 1728595) (lf 999917874062229518) (lf 1728595) (lf 1728595)) (lf 17114783975)) (node (node (lf 10403094675) (lf 981897977390645326) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319140) (lf 124804099964942) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765696388194831515674) (lf 855771900465643546) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293455)) (node (node (lf 10404224882845061103626) (lf 9298077834343338311710) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55530505150531) (lf 1022431475628900388) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076843046387410583718) (lf 999900283486535718) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244369))) (node (node (node (lf 172037) (lf 86870344515614) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 9298194936729743179822) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713566560397) (lf 1153011673955860492) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 122059078991942) (lf 958563) (lf 958563))) (node (node (lf 918813498284261508) (lf 1135006071070359604) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11142328842871013457958) (lf 9298140911126400680014) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16443449493) (lf 999890386673778708) (lf 16443449493) (lf 16443449493)) (lf 2056379)) (node (node (lf 12147925139) (lf 1026940570734198874) (lf 12147925139) (lf 12147925139)) (node (lf 101716906541208) (lf 124809469132820) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699612367) (lf 855775199403229216) (lf 140202699612367) (lf 140202699612367)) (lf 3277083)) (node (node (lf 8043618172539877081226) (lf 918833285130780716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630151028807) (lf 1022418282294476848) (lf 56630151028807) (lf 56630151028807)) (node (lf 909387) (lf 999900284157624368) (lf 909387) (lf 909387)) (lf 3490139))) (node (node (node (lf 139271) (lf 1134993976576671774) (lf 139271) (lf 139271)) (node (lf 127005338427555) (lf 1135006070466347060) (lf 127005338427555) (lf 127005338427555)) (node (lf 12322785372643846045710) (lf 999881590177972238) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 2023603)) (node (node (lf 6420178585566483398790) (lf 8053506055) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 1135032458745413732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 7674566193072293806102) (lf 119311441748119) (lf 119311441748119)) (lf 140204310257855)) (node (node (lf 118208171548823) (lf 1135033558256893957) (lf 118208171548823) (lf 118208171548823)) (node (lf 483381) (lf 1044959918186889238) (lf 483381) (lf 483381)) (node (lf 193520221225040) (lf 1044939577892864032) (lf 193520221225040) (lf 193520221225040)) (lf 3359031)) (node (node (lf 1288047087694594070) (lf 8053506092) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 8486466157489772093574) (lf 124809469427768) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501029) (lf 1153040263674527792) (lf 8389501029) (lf 8389501029)) (lf 3506535))) (node (node (node (lf 1384581) (lf 119855827861548) (lf 1384581) (lf 1384581)) (node (lf 7046897705) (lf 126451891093558) (lf 7046897705) (lf 7046897705)) (node (lf 8191291231262545068174) (lf 1153012773601722382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2072821)) (node (node (lf 9731956877) (lf 1135009369605242938) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 124803965747212) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 122058542596118) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3383707)) (node (node (lf 5972959257) (lf 1134993975837818910) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044446) (lf 124807321747488) (lf 139650796044446) (lf 139650796044446)) (node (lf 128108474179749) (lf 1153018272636338212) (lf 128108474179749) (lf 128108474179749)) (lf 3195205)) (node (node (lf 122608365592731) (lf 1135019264605519916) (lf 122608365592731) (lf 122608365592731)) (node (lf 14027399365) (lf 124807723843652) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 936849883737489464) (lf 8523735087) (lf 8523735087)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 1144040757645852716) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 127558583386204) (lf 1679437) (lf 1679437)) (node (lf 15906513073) (lf 14899724380) (lf 15906513073) (lf 15906513073))) (node (node (lf 11476787339) (lf 837768495797583924) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 1144016568390189114) (lf 11745452171) (lf 11745452171)) (node (lf 1794259) (lf 1044957168870948878) (lf 1794259) (lf 1794259)) (lf 13872496543863466164312)) (node (node (lf 12013723795) (lf 113258624122958) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 140754333843470) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1126021967331868874) (lf 1153018271965249562) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277077)) (node (node (lf 12550660251) (lf 8486529181489698734110) (lf 12550660251) (lf 12550660251)) (node (lf 11953940561512800755716) (lf 140752723410980) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498665) (lf 972881984257458214) (lf 57731273498665) (lf 57731273498665)) (lf 3408215))) (node (node (node (lf 1220741) (lf 918821194462494750) (lf 1220741) (lf 1220741)) (node (lf 1026919682161262724) (lf 981883680853508148) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 1153022669072302092) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 999917878491414608) (lf 974899) (lf 974899))) (node (node (lf 43433863667727) (lf 102263641554998) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155307) (lf 1135020364117508174) (lf 105015240155307) (lf 105015240155307)) (node (lf 134154915823764) (lf 122058542579732) (lf 134154915823764) (lf 134154915823764)) (lf 140754468946164)) (node (node (lf 1253525) (lf 119855693889626) (lf 1253525) (lf 1253525)) (node (lf 12416516248) (lf 1022401787874983958) (lf 12416516248) (lf 12416516248)) (node (lf 122609976598687) (lf 999895885037305888) (lf 122609976598687) (lf 122609976598687)) (lf 3260709)) (node (node (lf 10805747853) (lf 1026919677798285356) (lf 10805747853) (lf 10805747853)) (node (lf 98530627489893313900199942) (lf 1022435874480783408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 972881984928546864) (lf 1958125) (lf 1958125)) (lf 3408225))) (node (node (node (lf 335877) (lf 98964972404780) (lf 335877) (lf 335877)) (node (lf 1035923583082487942) (lf 1135009369000722486) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 1153006176531857422) (lf 114912858300559) (lf 114912858300559)) (lf 1859795)) (node (node (lf 7600842271574514024582) (lf 139647037456438) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715618958) (lf 1022399588180606988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441649815) (lf 999889287296352278) (lf 119311441649815) (lf 119311441649815)) (lf 9445881521099197104318)) (node (node (lf 963853893275631750) (lf 138547525812344) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389091381) (lf 1022424877887946778) (lf 8389091381) (lf 8389091381)) (node (lf 827491) (lf 936836689597956128) (lf 827491) (lf 827491)) (lf 3506487)) (node (node (lf 105014166282395) (lf 927843783054671916) (lf 105014166282395) (lf 105014166282395)) (node (lf 5436416071) (lf 124807724646468) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 1153049059767681072) (lf 8389500973) (lf 8389500973)) (lf 3309929))) (node (node (node (lf 1646737) (lf 8926461996) (lf 1646737) (lf 1646737)) (node (lf 15637749927) (lf 918836586618650682) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092016033906830) (lf 855785093800067086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007221)) (node (node (lf 10805715085) (lf 927853682484691020) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 1022398488803180558) (lf 12550824083) (lf 12550824083)) (node (lf 5973401625) (lf 7674737329858134196246) (lf 5973401625) (lf 5973401625)) (lf 3260681)) (node (node (lf 12416393367) (lf 810734802398773278) (lf 12416393367) (lf 12416393367)) (node (lf 401441) (lf 1022435873407041568) (lf 401441) (lf 401441)) (node (lf 1892455) (lf 140750240383012) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 122608365592719) (lf 113257751363628) (lf 122608365592719) (lf 122608365592719)) (node (lf 15638077641) (lf 1022431477910601798) (lf 15638077641) (lf 15638077641)) (node (lf 1958095) (lf 999917876880801848) (lf 1958095) (lf 1958095)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p26721 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19940938fac9f63173c15182a10cca3ebe25384a900613eb62e785cd014e3b827d5c1cb038a025c05b45878bde161a7d4c0fd08be3e9e05080d89f4b1ab43578a949f47101424184589f43381c1c08d6c9f3f323c1598da49f3b17dc2f78a369ec700a420b8f629f3712742604f998bfe102c23d4f9780de008411e4f959a9a31942288d4e9f27346466c81d518d13e462ff848b0c5d3e3e2b085f30d2609342c34f8d86520c527c5c5fb0c551e3e3f6878e9f13172c3174f878cc613023b2c7510ec93e161328bb29f070b0416383549ed3019c7b480b09f0301cc03b82ec9eff17f436d4f7d8bf6164a7bdcd7d0ada37ba7bcc5411e413dde24f84c28f5f1ebc40d87bd0aad3dd62a58f73842635b23e6c7ed0f993dc62f785848dfb1fdc37e80668f2f1e5c03347cb8f961ffc408425b8586096a392c8070e493dbe3ea87b49817062460547f1901e1fc43234f6d8a563bba478c8f106be22c237fc6ff00cd1c6e404871a9ed7019c0558f698e0e1bea7b3c10d02a53d960c0815a9ec70f5423f42f385e60bd45204f61864a207c3adc7ff0eb51fce3ff87f30c8d1eae3fb87aa8e1f201c3874ed38d22133476985848e0f20243834c298316302e0828086976b30a45da858118153d7e083808692731c1c4048726926f24e449b80868c97196c32584be8dff1bfc09687eb0e3d1e5e37e87f70f2d3d7607e80869eb706340434e618d623982262c4a5071e0f4225ec4bd0c9e13127acc38f071212ea7abc2ff05fa3b9277ac6b30c163bd23b4c7690ee61ee27aac6b30d2e180c36d4f538d5e1ec27a8c55b1d273a4c3d74f378d2a3cda767c6b51d9d3d3e3588ece9e9b041410e4f239e461b6a3d0c7ff0f413d2e24f851e8f231f1c3c84f498212021a7a3c7730ed13d163ae87d58fda1f527a1c5e50ea51b2635586c89e8312642874f3f8d5e064c2894f3d8f7a156a76ac5611da93cee07d80d89e73173432f85249e6f053c1934f35877a1612799c6f71dc53cc61d280309e5f122c23c4f2d87f6021a72fc6b71cba0d4c72f82fd05fe3ba2795c3af0916110273fc6b71cfd1cc640387309d8f3b1c0334e5d8d6e174c15082a31cb93ca62008086899f12642674f278d6e0db436f4f258bce18a2791c65706991f9e3f385bc9e4317f436c4eff882a3bfa78fc60105b13c760a78d109e371a6436c4ee78d6e198c17e82ff1dce149a406c6b70a42198c1aa46f18de2203276ec6ad080e177476e4f19853a175278bc40b1e2b035423d4f138ca2198c25f4f1190361eba771c6ad0a2614442db8ee28d971aac3654f0f8cee1afa360c6b70cee179436048198bea1b2a3e2c5fd0dbd1ec634786c88def1aa440c881d0dee1bc440587b11e1d1bce37987c49e1f144c28885b30c721aea3a9c75314ad3c3608e816286a31adc1a84f0b837e111a784c6e51ca13c1e1268da29e0b128425180309e071adc1b786e089ef0a2417644f189ee19542784f018bee1b3277fc5ff0ba93bf620b841300613bee35586bb13861b1e355868b0bde1b1a2c4c5610b113be62b28605079e1a6c2cc4ef78dc61b6a77ac36d0db53bce2b2856904b51f8637b87e10b791f8e2de82b70fc6203c3a647b78de61eda778c5dd0a5a3bbe3558eed0d76202c37b87af10323a02776c4090bea1aac31a86390d8a3a442874eeb901e1ec2774c41b1dcf10640184ee5882210340184e919d221ec21c8c0a50722049401847d38fa6207a771c63d0d893b862b3856900613b7e34686c48f171fb43c54edd903a1bc43d888190dee202c29686bb0c72143a76dc22904c13b2e14e82dc93873b2c40c475386ce270a37ac6f50ea53b661bd83228fa71ffc3e94ed785320ada19dc33b0b793b561de85889da71f543f687a29da30a6417a83448d8b1aac3624ecf8cee1af2766c7af1d97206c40547518fda1d42764c2590c0e0972763c7eb0dfd3b161c483d2863f010413c822104790c5618a8651063d3b0e029827b0586096208dc4a50a41046608d81190cc9017e031805f011a02aa760c2f706993afe32b866309dd3af626a84db0cc93aee01f8185010d3ae6110823a9d6f0a142d74eb58cfe0c62759c055071a102c1e84eb196f60f7c5be446988d20e341e84ead9d5a3abc1eb83d508c20e242204eaf87de0fc42204ead88d23962752c0531d493aae029827d010d3aa61b9860b06ed3a9e20785d49d4b097401783d49d47139c27186649d4301541fa80869d3f159435986970cc93a760df831c9d2f014c74b4e9984f23a6274dc18904393a66029822104b93a5e12e801b010d1dfe403877e8d9b1aac34786cc9d2b39ec2ab4e9390361ef2748c6f1103910be2418405085d396e72d85269d1f120c2ad4e8d85ee0c72745c6b10d8115e62b185789d131ca43fb87129d0f127c742c6b5081e1492741c14303893a0635585f508121b1431e850e9cff17b473047718dea1dc273ec193068939ee73187bc9cf3053c0eb4e778d6a129429884150a3d39d635a84a50a6210542934e738ac60ebc2be4e71903a1d8e40787629cdf120c2ab4e6d841a1572735c6ab0f5e1ec437b86f11016207435d85b10d8939a62de881d0677203c3f143398676020419c4e6789fa1a1c732c66d06661a8a731c81b1031398633b86c09cbf149433183529cbb149472dc4ab095a00c272cc38d07b1395e20283bd08a9) (q (ReplayFast.packedGroup 6 0x133a837c18102c141b62058546a0d709f412f50698b960d32833c60b053a1ff2832c1ab06ed418e03f821ca0c319fc0a184bea0bf12fc25e905d8cf60ec282dc49d097d41660c4833ea0af1bcc401505585ee0c62829c4831c85414668481d3192d413e0be815aa09b16cc35d504b8356397a824c1ab1d09411e3648e7b0ab14116261818b07f2142a821c2f70cc941061a9903f853a0de23cbc797091140f63db88230d9139ae34186691cd5400609f9000a077175c33786baa0730a8481bc2a31e0940d61d984eea0670f3c23a5031881e3d2a813d0270ab140be2948e50a05b1a5c30186d89cd739ac28785b30b6e1aec4e186c4a0570a3c1a2502989fa1562813c7bf0f7a40963788e6320471aec2d886c4a0430ecc266501f8f6e144280ec4fb0d3d406e1c483d09fcb127c7f28f35075e1004285818709853efe2978fd709063efc40a4f3182860be479884c2a03320543798f70a02f127425d5015839e33ea809cd631aba1144636501184fe0962807c185066d4036775850ea0170e643b580668f8f1f1c3fc50098b361a7a803c213200b359c6ae84c919b9191e3db8646a007027406b5001822a056a7ffc6f10ff53ff6141833e9ff705fc0ad4ff9831a142a7fbc66b0b3a1a827fac77d0f651f4620484990fa21f5c77587910f4a145c22d81d509a53fce16e82df053609727f8c4cd1fdf1e843d94fed853a0d327d0c09d01bd3cd62f58f349cfb3e846ee4e559cfa39527f5c77707313fa620a8f4a9fcf09dc13485869fcb127c1d784ba9fc7055439286ec9fc319ec2bc4fdf813a03627eec40f0a3d3f6e29484070fb93f662948f829faf14bc7eac5dd0d753d062f58f409fa713f471a47ef89061fba7e8c6691f9f17742968fb71f9b3b3435d4fcb81fa03727e4c78f0f693f1e3048f1a9f8b13f47274fc38bda3d3a7e0c4d90a153efe37985569f7b084c6364fb7893214b47c1c4070a1d3de678887bd1ee3084c2ac4f698812143a7b3c11d02b53d8e20385129e8319ec79ac3af0af13bee2ee852f1df53c8e14082389def182436c478d8f1a1e842664ed381f60372756c2910fbd11de2e484769cfb381c34e8e4e9cb70e241ea4e578b3a1a7a373c6e70dd9302e01a8f689037013c7db480f803a3d8a404c5611da5201e35a8e5a8fff1a4479a47fd8d663c8a3fbc0551d591fd63578e7c8fdf17c472b45878ac2161a3f6c6b71f051fae0248f668fd315847b847e78d663de212dc05304b51f961438c0a8fbb1ab47a047cf8d663bda3d8c6ab0f6116162b08584846b00e411a4233807208ca1cdc03b07350e6601d8398873b00ec1ce40af806a02ba055c035015502b601a80ac816300d40584155809205520a9c04902a505460248150825f00dc09740c1808e0302062c0470189030e02380c28193011c06440c7808e031a128c04b04a1093e025824e826700dc099439f80760e7a129c04b04a504c601b8130825b00dc09643c1809a0f021e1c04d07850efe02683be878b01341e247c9901e1f22381c81b0e051f1e40d87ce8f3b206c3ce475790361d5a00ac7eb00291dee3f5877a8e931fac3a4473f8fd61cfa385c7eb0e151e663f587dc8e2b1fac38a47858fd61e623c1c7eb0f091bae3fb86ea8ef31fdc3bc47478fee1d1a394c7f70e511c763fb871c8ee71fdc3c147618ee61d8239dc7730e751e963e387a48fbf1fb43f3477d8ffe1ff23b5c76b0ef91e6e3b5879a8f0f1dac3c347bb8f761f7a3a5c7bb0e951d063dd87408dd32024374477790121dda399c8090e651b9e40386e68e87201c3a146478fea191a381c7ef0c8d16f63f485bc8e031f942de40678e06019a37dc70100cd1be637d80668ddb1be403340158dda0052377c6ef00291bae37580148dd31ba400a48198d5620621a2c6af06891aee35486ba8a271ab428945178d5a145a287c6ad0a1d144635685108a2b1ab428a456f8abe15ba2b8c55f0ae13e9e0278fa69ecb01447b24f7f8d663dfa79dc04f1e753df62b28f7c9f33122c7cc4f918bce3e42262c05509891f1635987c49e431acc7904f278c163c9a78dc6b31e353b6e0298eda9d93014c7644f0f8d623c3a762c0551d893c360288f0c9f7717d476f411b8d6a046a760c6b71d8111a602a84689d7309e475c425980a6096212ec05304b90986029826087ab01541ea43d980aa0f621e9c05507a50f4602a83d087af01541eb4e5980aa396236ec6b30db91b6e35986da8dbf1acc36f46d98d661b62370c6b30dc1097e029825e8477010411d45238d6a148a290c6b50a410d5635b83548a4f1ad4293451f8d6a147a292c6b50a493d2e35a8f4a8d7f1ac435f422d8ad208b21c9c5670725036e02780da81bf013c06f45998aca16620aec05102b9057e028815e82c701440b1416180a2058206ec04f01b9035e02780d681b3013c06c40b7807a02da0adc05102b515ee2b1857a8b2f15942cb45958aca16522c9c5650b2516462b285908473010411c42418082090211ec041047908fe020823e8763010c1d8434d8d6e0d321a7c6b7069d0d4e35b83528afb158c2be46bd8d621af27d4c04f1f513e963548fa49f2f01047cb4f398d6a3ce2779c0531de530de15682a9186d3ee61098d588ecb13f434f46e78dce005215dc76505753ede06b809f01421752095c06702561c6c37d4fb587aa159c1c786649f67) (ReplayFast.packedGroup 6 0x324445a84b90612313a88cc1812231235e0268c93010a020446b8c9909be0f54016815e91af012c63b827d190a09fc65184ed0d3a22d419588d689db013464984ed09d23282276c58d234e19fc0258c77009a324c58f8b1d09d916360be818118da163464c4059809a324c02c805d098e137c2828c98a34f050c0268c9307e60fbc041867f09821274251815ea34b1a742b6894a915f0c242b688ae89db057c01681210b1e0f52272c4e509da1992752c08301023a92889c27d04b916360258c77009a324c58f8b1d0aaa325465083f108c2444c274846907ae00b4017858b0b1a057c040807b04b212542f3862b057a465a87bc49921ed468e17e82a1069946862cc90110b21467e2be82850af1467608081090889466e24980ff088d466607c9002a32f187c30a85d49dcf198c77348078ba60a841518806a32b126428b50798f620cbc83c881ea327053c68650338816122c819519185060902852c49d2149463e3fc86a28c6712648c746318c6616fc31847ff8ac21ffa28dc6630a3639741aa4ecd9d9a14528c7c52b231b1aec7668f68a31718242a18f02a3131a1c29584fd0d763ffc34f5187879e428c8bf84f90b323d9413f802b04b1461629986e0a3070fc41eb518182fe0582773c52708363b9a8bfc3cf0d3613ba72fc51b1cbd45f62028454a2f7270c40c5179903e1df434f51659cc61b1a739c67b1ce51f1e2ed8333046245923aac28105d90bae13a80ed01560bac38387548b0b1a7c3e38584a2ef1a6c2c851758b5217ec31451738bfa3c6a866d0cd0d891c0e1788702a2e30ef47dd88210f1e11528b7c3bd101145b62cd8f40a2d7088412c516985160cfa81bc663229640dc1a95167881e10641d851658ade1f243504f35875e3cd425e84c30802458e24e850a8f931f243fd51618316457e083821ca2bb0bec09b8318a2b7127c830515983563a1a729c5811ca5455e1d784c2a2ab06ac8a9c4a51d0945460ea9100a29f0c24119514d82be0486090811f0cc945168a286ec8897043409744438896170c221514b85fa0a841a9472387ba0e1c09687230731006e145801aa2931604128514782fe09f419e51458e4a1d0c0a8824f039a0ac406b4f2981d600d4024810d0dfd1e1e0c480f91e59006e010801b031a3ca22b9c3fb0bce15ca397c5e30b5d11f63c3872e88ef11dc23e51438c061b828a0c3990ed61c32867c085219d44fe03d850aa27b0214040850aa2770544008c011049d44e6391812ca26f127c0d08520a26b393c2a78e50a2670fd41eb51318c92195425f512f8c160dc436f512d8b7e1724223512b830612fa391c76b0e4544a60c5850aa24f05cc88a5125831a0cfa891c11d1ec919e633c8e8aa24310d421e85d4896712bc25986648ae715cc1d850df81ee437a88fc71d0e25048e0918664a23b0434096511b89be142a88cc4df02bd445e85a812ca22b043c096511388c213a41e851118fd6443e393910d8e3604b239ec7430e7944060459100a2171c1c3885109825e42fc0a9510780f61252882c08b0189440606191010e21440e088819902a61ca439a51018e0e02b287fc09501ee036287ec67f028643ee18c831d050608ea876c1d302d2439408887130e52054a796c0431e59004e76380670e561e1c0aa8013077d1ac635b89b50d6e1ac487690ef948a0d644e250ed8d6e1ac4875c36306ae27aa86fc095016d431e87690c6a1af0dd406a8376a18f17fc245840b21d611ec2f390df0baa11d4877862d07ea0a2c02a90c7088d200e3d28802a1ab435486b50f78d0e43da87cc35b219143d61b389e0a18f03dc75d85e7218e43d287bc4fd099943d604f83390cfe12fc3318f0504460c72879c6890d0e29b2878c7030ff143be2ff848b081643ac23d8287219543b635886b30dc943ae36a85e71cc21b92874c11102a1439e07380e51a79439604880c298c303cc0748c60a1c71ca40a850df8816179c24585650ac6437c2ff848b0bce18b414385690ac608ec330864d21c30ce419f81850639437e14585af07f6110286ec07d00f60d0286dc17f067d436686a8a2121af0d6c4f450d586ce0d6454e50d38d161b1c3e987e8a1a3049c01850cf81060cfa72dc3ef1cb543363be881ea1970b1c07d82eca1930d6450549b586ce0d6c1b289b4a18f010c01e8444a18b05f40b050c381f20372860c12f217f1c6c39350bd83aa319285dc29d1d8142e61b6829d1dea195c1aa50b7869e0d4432b85cb0db542d6385871ea1670a741aa50b18d061b22855c14f0d2a42aa833c36d20cd42be08e815ca15b18f42db850ea1570cac178832485730a4415c50a99046205436586c90b6218d435d50a7829e0c92852c67f0cc918fe3dc87b71e8e208c31f50a38c0a1a6c1e78590a14308c4339856ea13f16ec1a2463f8d961b242dc863f0689427607580b0a137182c1b686e0a0830bdc8209080a133050c75a5097865e1a8a84ac4071e7d3cde1268f36a1273bf42ea50918d76270c364508f9f620d4a834c6dd0dbe195c83450338c0a40ca846c67d0af1422e1268322a113025401850878bbe1aea842c24d056d420e7a28322a1030bdc1a7507f8dee1b22756c5f91d5941f633f8143098141ee1518350a0f31df435142b9817e17e415c507782c63c3408f834ea0eb09346d25073817e17e47d150718cd23f5a267c14f0d2a))) (q (q (ReplayFast.packedGroup 6 0x4a060b7812ca203038c880478785161e1a8a4c26b2291453e137914e9fef1a147fb521b850a486a936c46524d947661fd91d888e31054238451583ea14523ffc5f10ffd45d62f19174a20b038c882516b850208ea873c0e921cd318607a8c609fcf1a2c7f345878d16161a3f5c1670fd51fa634587e88fcf1a643f3425b84f6096a3e7c5fd0f9d3b463578ed084f309e48b54059808e01628d2c0f72349450e34b9142a4ff17b4730501b87de406a762c3ef1d893ae60208eb8a4fb1a5c8d04e698ac239a4363527b83a6320292ac2fb24a949e67728f5703460d4a93bc32f0d4149d610d8219010d49ce20785229d23144c74886c49eb70a1c7ad52718c0e16523f8c3b1005202da3acc7f10eb20c8a3edc7770fb549be1f8846107ad486e1fd921a8b2f1324088815480271a6c2cb4005809a1324009800500061cac0aa526d83f63f2a935c04902da1bf2846c239211a08ea934c0fd08ca07d47ef52678b8611ea932c277073305e437e400980761de437e80090731498e07d9002a4c3172c2e9847ea4bf0b442ea525d83a2470292dc71d2229496607e80daa4af029405185d4a45319ec914525585f200c2929c02f047549460848494a49f119407e8494a49b17fc205924b8bce17520dac1b5006110b62ee84070a5a10b27afc17d1ebd492634c8f7ea0871adc82152478c160dc436d524585f20bec77e5243834e068c7705241859603ec40d523f880a10b291ec5670aca197c32984ef24770fc41e9510da3a60444886513f8e1e1c94061800b02a10b7e03f913e85af0b7c2e582d680bb17a402e52398a461494252854ca46f03e47ef5235894a14cc28f4e338bce0a243128f2d0881325e64b8e3f08a238ca919c5fb0b2148c61de859d10113e160868f84a45f059c88e522d89d20572915c707241148a62f1857a8467020403e821c824b1cfc1194123824a048a913c427244b022c9124e738bd639ca912c0e30159488e10f824ea4430e1c1ee83988033007c00c818707fa021a8ebc09123ad46d6046803501e605a40e780490dda1be43988707032e0d648da48b583f622d290fc3f108c60f4290ec46f03d643fa8a0c4252282483a88dc1812235443674481508f53141488687a8a43715dc2d74ec984ba3b242c85219831a485e200850a863f19fc18f5215821a059c2639110a42707ac10e521188761252907c0ef084a02b2906c1db02b5482e07784272413023405652078d3214f48e552058516021a901c49f0a4948060c580f90439443e0c5821c9f0b059c8878f84a3ff062c8f451fd83c208728fdc08b01c6030a8fcc1cd043947de2f1862aa3eb1b5437251f38302142a8f8c18d1d5547be1f983d090b7127c290485990b6216404351ed8c121b7a8f5c28b068147a61fe850aa3cf006400f80868627005c00e8086861b0c4c1868664a15f07c485751e5885202b28f1c3fd23c3041c24a438b87160ec28efc04d070e402a8eec28b0b5d476e0b791148137026404d85d4a15f137485751d98aee0ec28ebc451018547560ea82b30181474e0ea90e48dff00dc37f43c1870e16041e051d183e6400a857c181215d473e24e84f888bf117c23385d4a39b0f741c383bf07321ddc3c051cb8c121b827e3c53d1f8d11c629c851e88d711ac23885d485970b0416585d48aeb13240a94435820610d404d80b6863f15d418f51c9843e1d2c3a0823305ca093a831c18b20c644a211ac265043e08d28e3c28b050615ea28ac46f1fbd00163c18ec7000a0efa089c1110226191c28a51c5892a470e2f38448a383024406051bf813a3b82876c0e521d946f6028811d1dc206740ad51b1a3622e3c1858b2ca377039458951b99cc61b228d7c30702e204ba7c2c10d02a12e768d78f85173946de07b809501ad46d6075808d015546ce0f582e0a3630c1c1828b26a35f09c41358b8aa35b11343cc51a9a3521be28d5c0eb01e62bca8d4c71b0265469e188858ea34b025406d4bc5a34a2f141338bb2a34b09d41358ba091030fcc4405147810602141a0511981c63b1a2c7c5630ad2163a752c56d16f1328e0b48152992301340248b4c982f194c32f85650ace13d4279846107a52f766138c1b0d3a2f72606c0cb08f5252e4a585550aa630524a5cc0f0aa2303246bc5630ad20a1411e48b588ca43fa457c4990a2122062b2856709b20f523d6c3f70761139601f84e48ed72e7459c830917b1019e033876b073d1e6608184948b4b1d0c376458f850608f22c6cb7516de0c2459244ed980a305c2648b5489cb045c04b8ee089731b8c790405d8cea3a2a02dc1a9034a00c202cc04918b22c7458f804b18ee013464984e50b1e12e409080592232326202cc8810ad613b40258c77228e321458e8b1f009a324c272858f097204842c58ca30afe017402d869d0b4a1e643d680590b1a057a440c4ed009631dc8a38c85009a324c272858b19460c7c63888af19321a7445a894b04622202180c229060122be0258c77163a2c7c0268c9309ca163c25c8121223112e60268c93009631dc272858b1946163c2768b1f163a194433d9147063e321463884b9193212cc25b8c91115e313a272c04b18ee01346498b1f163a235c12e802b045246942728ea502bd46960268c93009631dc46b825d0056446464c8e9918e213b433d9147190a12e465183f50b5d12e633d91a50d3a) (ReplayFast.packedGroup 6 0x38948f09365a6ca26828f0ce77023612948f08e1d269a4d9e0a18cc1098e137467d810d245e059c38c872502a64d9619782131bda35649508e9aa3c319ec71084fb0a9e154425d8e171ab20eb48f053638bfe11e29adc66b26b54d861fe935f85be12529abc6391fb14d4e335877d0eb61a247fb83230d42287412193568cfb3d0433e859b23be27122ddc5bb26a516d634482f50d5e127c8ad81430cfe130c1fc838b1ce216d49ad8f52a2fb120c8be535d8a5614bc4f84f358b6a39c233ec67d02860ebc79a84c3097a06343318318a6b719fc0a1855f1042207c3e6877d0fe6125c83084c309f60e549ad50258ff640943fc501d8cf63d041d7859b203a12ea9adc5710d4608bc7c650938bfe424a848c52b21211bbe01c86ef04694d3e33f84bb097e0eac9a753598bce12441d5862d080212f284fd09f0a2d4b162ee92c4a38f19ec0a1813f238e0cf29abc59b26794d561d884c2a6a7100c73851df8cda477a9a8c4fb09753a461fc84c28b730d142dc85bb1d214d3e0a080869d1304440e68ded1c0e15140ff84c7190a328c74491c0a69b0ce49a5c32f1bd94d2619783248b6f3d1c41287670f6e126436285b70a2d4d1e279869b1d894d1676284c0a6871bcc7375341879e13e299fc5c30b9218aa99ec69b0c0e164a2cac5fb0b2916ae80d8594878f16ac34d85fb078e164299dc0b3033a071a99cc0b30822111a0bdc17b02bd45de3039176a66f17ec34d85a90b214cd617a8344a65317ec9945333879a166297cc3510b964be283bc1f120ed0e8624883a108814cc61e48392a65f010c01e84489ce30bd4292818f1ce21b22996c12102c53c5678a87a2a653178c99451238342448a738ce710689448e34d83cf22fe448c27c532b865a38122f6c5ed1d153b7e06a860d1dbe174c16e53298b5218aa3f0c5f9080a1f82961c409258515e62f18578874f0e9c1c953278352106c29353258bea1b12991c1c50396025c0db532181f2036236ec699248e1b7208dc1a102354c7e34c86648dbb1b747548f1a8a47105429146bd8bca1b8c35e45238a72148a08dc53502354c762fe86e0a10b0a441729084a63712942998526a633174c2925317808200fc18e51858d3246120aec17b02b93396192814509e531e669d8ce503a631e215cc2e505714c562b085f3049a1f8a989c5e51d154c462d490a2a61f035416b530d8bfe122c31651b9a3721fe2985c0d51f314c2605981c2a60f124c75553058412081404e80daa607180478c43d389e613c425383d2a6031acc3058f18a5ff06ac84046dd8d3214cc36e52fd9932074c6854ef78a6e3bda97dc5410db93c6e2998f1aa53b14ec1b781b325394be634c85411e054ae629d81a124e512b62078e851e7212ac25692b90ba94ace2f3848b25653c5e2fe854309163c5a644cc8919ea074c6a944458916102c2224fff9ffe425a6e5c5531b954bde10086d504054af6086816725794bd61b8854323954bce10681c28e07425c38187f89fdb0db47f647038d121c0a878c6af05ea1a248789096a5e3180c2c852ef890211da96dc6990c164b6a976c5410dc14bae2a19142a5b7150496d52e9808601042be52e784260e0a972c36d21754b8e1b792d0a5c31a6427752df81f2206a96ec60b25b70dc437050978d12425a96cd27b0daa4b5e6a18c7f03a633a296ad12324f54b4e32d865f24991b9e1dd86e6a5a3067c8404ee99dd24b3e2e686649dd30be477452cda4aa1992965c4150a454b2617b8352a14f1a5485352c786d60d42962c4050fbd4b0e2fc87de8e93014c02a8598849f093c3a4872a8e671ccc0cb52c19cb611d295fc3811aa54af68608150a57727844f390a313bd4ae614f829b00614ade2b085f10fbd1d062f686788ddf1d0437752b58c061a5c2c947d1877a1f443ff52b38816111a958c123036d4abe1ac8a12a55b264c1ac89769d4f179c75352ab8d363df2954c0bf19014a9e040807b05d94a9608080b6a5470a1c176527b9a8e49ec67652a180fa01ec19f5295a52a295c1958a7aa52b0cbc94a529f86da3b9e14e8350900f201c7738352a53b0d542e585d30dc219542934979934626241268978887f10dc21f85d4a1670db485947598ac21a4c1268758a53736cc1bf8d428eaf1d5c3fc5299850e0cfa94bc36b21750f3602a83cd00613f7e2e4852685b30b6416b860d1fbd203640685d30a453cee16c8f3b05c14a561998a40a33f201c7738354a01b15f48cf82389e2b1f542c44edf8c1a3c523aecedf0932403440e475185320bd412682b786460adc3a8875ca52735fc1578c408197032c23b415d822a0572262c4c508d21492948c5b90d894a3e2cd82e30c6115be2eb866f0add3ba633182fb1dd2149a946d28b00b6148429184ad083600c2945c4ab0832147a93bc68924ed4a268708316a50f00c402a927ca50b00bc1c7927c9f1f0934841859d1f1d4a0e1fa83d0a3bf0cb434486a08227126c089508f8d6e423a734c6ab1cd100161f08004a39309bc8e447a982e61ea283cc3dd23bd1f1e34190788ce719cc3e34f358cf63cd27d8c6b71f613ed602a8fb4a4cb0fb4932510d83aa44328dac1112369475604891d4a2a3038c8a84f2982d23ca28b8c5f522e1435635c90d49fcb19ec7f2527d8c0649f22cbc16d0b2d3d7e0288f5ea3af03a48eb43c187ce0f022bac16d0ae9)) (q (ReplayFast.packedGroup 6 0x23cc28586830a6214fc476883d0a52411a797c5ff00aa013c2058f2e9caf23cc72b86690b6a23ea72bc06d00e2142c4798e5709f63e3447d8fbf11c63d042cd93bd11fa1a0c8bc9324a77b166c479932f0a6615044f388ed107a1a14295869f26ef415c7b84f8d80ba395e477806d00e213ec9de88fb0cde23cc2858f8d1022202c3be8e63264a23f499789e70d0a395a992c5f526ed3e36477866f004201bc81d852b11da14cc47e886904761a0c9928369103e227c3be81431f1a1a8a9ded3bd11fa1b8c997844d00de01c42d78fc30bca17f492853bd91de13ec479866b27771f1c45f53b980da01c4285532f8c061a5c3a4531b8bfe170c22e8628a53b014402a84f89fbf06cc94e86570cc63f7a948c2cb10353b662648d109daf05b488146f58bf20bd434a824d1daa1f6437a87611db23b5a891c5d30b8a4cba7b7c4a5224539a620487dd1ede3b522f7c5ef052a17847344fd58a5a3f522dbc60908fd0d1624c85b70cfa0d1440e92908b0f1b1c3e98586a59f0fc41ea4ed58d223b52966c67f0d6a173420d92cc8a4f1ad496785269dd319fc35a84a50a661a64774931aa76f105429b8f4aa76b159434d83cf0c0a2b14332859902420c029d9c0b308914ec62b285630b5d16f62af85d9080a16f21c6c5990b260e3494153af850a08ea17ec2fd05420d529d6c67f063a0c641419058a62b0a441729314a7570ea42614ed58be23b529d4c4090a254e9e13c8f2aa07b025c0184c0da07a144a246c48d18194e960cf92c8a62f19fc98b52318be248c2884c40b22114e8e6428cf103a6352a792c5fd1e493f7e7ef86e0a7431a1c1de85f10b094e7e6a98d6b0daa35a23b2c6870ec946862fd91a08bb7157c2ed539d84460a92928c62924a218aa7bdc32f1ef54e6e6e3856d1aed48de0ee9236a733037463553978b360ecc8b847e98b3a1fa29caca95024a29c22c2c59d0b0915be137856e9d5b0d6c54245db8bb63ab298cc3c908e916960d59319259113de9ad92b31f22040427b42538b4a094a9c9c6c713cd4b7629d92dca183020c10e4f15821a059c86044d39e2a134a3e8c6910fa14e463008ea6a30f18148c346198c3217529c7c5e725f54e369538f4ca0e741cc3e1538b81f2035a823c213208d4e261098e8e861b0c347a55351a6a2155a7e6c5dd0a5218f431a8fcd1fb142a676e90a90d921edc31e8fd8a70f1efc3de8eeb1cc63f6431e86c8a563495c9585385a16a48ba9c1c4fd1c9948161ff9204a70332840e98d10a6ff0ccc33686a0a6eb1a349ba52ef8aae0ecc977537d8bca1b8c7a7537b893e11c29bcc1a11d0d4dde34186c499cb1a24197881110161d6c3be8f11212e3da427d864519c93cae33d857a9537178c2058f2a93cf16d454d836713cd4dd681e8fdaa6e718b431885e50dc90af613d8227057a096289dc7290e8e44ea9b8c08b01814dbe1fc8043009e03ec7ad536d842612042ae46478d5a3f6c24c8646a6d7005439b8196a58f0a740cf92c6a6d319fc18e53658286415633f9054a6b7122c2ff8f24a6a712647b447cb8ade1f2c81d534d821a1bfa9a5c5b5144947861ad91e0a6831274830531389fa425a981c39509f6125c83e43a1881a0e8297dc6b726053a9e35a8ea6a3ab039c8ea52f18d324bea222c5e7088942862ed90a08f0f013c3c34ea19d42021c0278476a28b012c8a24f318ca23cc28f0c1250b6a4782974c5e70c5549c62d48f409fef176c2ce90a10f923fda51bca31146e0ef451750738f1e41ca8f0c359144940862cd9020a38f0ff424a51718d2e4bc2884c48b08e9408634b902125e1432677587dca13f17a49744f5380ee010401f8075067e0c5279ac483247d3afe3df85569d131acc34c866509f23afc0c0812102b539c61098d6697db04348844ac58d364d022dac67726250c362e18e60824b3d4c09293130cee04961ad881f103a0d6418681251dd61df486484fd1fb6425c33585b48fe70e241d8467d8ec63bac84f45bb86ae2712186c359061a049424e85bb09f641822ddc81d1dd6207c3be90970c7219ac7ec85b5943219f44fb430d8d861b94092850d103e1d6c34482f506860ce49a6837706ea0ac419783251c0e14fc0fb81ed1a4a352c10b8e88824b16d409292af0d861b941a18375269a127c0a1867f22b6130c1fc850b031a4d2a092c6c30dca0d0c2da8375269a0c0c5f78bed103e1d6c34482f523c228cc1978359064a0c8c6f68245049a092424e8143159e330434d922f061a1c7c0928d7e8b6b39c495785bb0d5e0bd440f866b0d12157c3f984970ad61df43618343158a16d49ad840f1e692b163728339269a0ddc0d0885b03da0cbc84b8e050aa2352a2ddc6c30dca0d0c24f85bb1d0a3f940d0837726c916ee344849f0b76207c3be875b10421e3c36182f506864d4c0d085230a4214948e38aab158a2aec19784fd0bea120c8b8845506461a9456a83b30486166c93851c78b92174c2e186c30dca207c3ad868905ea0cbc19182432366071c21a91c6a36707b48d951c7838a471c9b3ce051bf6154c6a55353893e1b941bb9365269a19ec8ad814320c60b7c26180431f5539c640f82f51ce20cbc1ac9352a3c30d0c36186e502360ddc712934d26ce456a738d2af0d861b9440f877d0d120d0c25291e1081e046c7388377052a19f49b251e18d861b941a1811b06ee) (ReplayFast.packedGroup 6 0x173c33085630ad227e45fb8ead03764e4c0df8353164643f411f8b5d149b0c2c5218a4d06c226e2779c65f0ac6159c326905307613ab62e685630b82159c22383b100e245945fdc139277d2fde5ad8bf7090217342b185c10ace111c1d883f90a9e2dfa5fbc5cd0b8e02e42408479008617042b485670c9a3a2c5fb89251de6016c0cd8b8316ee2fe45c34bf78b9a171c05c848108f215a42b38bfb00b614ac5fb4bfb8b9a171c05c84790ac61594038806f00a624742d793e897ef24649218eac93f317341d985c70172120423c865f031e14945fb852b13f2173c330835306c22a125fbc65f0b9a063c29283b30b8e02e424084790b8219345fb8e8b156d2fde1ef80e90a5212240c785cd0766171c05c848108f21e4c38791d703262fda5fcc6d50a952fde2e7866127260d4c5454bf189ba151a5efc6db0a892ea619088c89727158c2b383f727912de6608845118092d7e028811d1de52d2e32f864d097d2c3e88580aa8e2b1c549f14aef8ca6197c415c05100aa13d238acbdf098e2fe42b2888109ba2fc46488b4b0e2a013c0298b0f17522bbc5bc816927ea03945c98bfb07c61604135882b109e1bb4a0e872516be2fd6088815297271c54597c06f00e24ec2577c71500a62ea4037807117f22fdc4408bf128262cbc2e6865f0b82159432681b90a4a3a2c5fe858127622fea38acbdf17f22fdca098b2f007e1704326941f0272141c77093b30e2a2de40df93bf15de3a2c9278b9327ae2fce9ae89f68e2b504c597803f02723b840448bdf17f213745a5941f17ee131c0b493f517ea2d7c088910302a61c9c383871515de03ac29480ac8e2b2f7c5fc84dd169605a426393f5283e504c597803f02723b845fa8b5f0222054c39587152766141c4408bf1012a2c3c8eb90ed235a2fca5facbf728262cbc2e0864d037a06747458aef172625dc295897097bf504c5978bf502ba2d2c01f8bdf25023ce40de81b915de2de45c993f510652ff649e852b12b12f7e5fc8bf50a922ff436a8bdea83f504c597803f250150765fc81f717bd2fd65fc8bf503da2f7a844c04f21112fd65bc8bf728262cbc2a9855117e62fd4a0dc18723d14fd6a098b2f039e074c5af903d161d4b3e08a8ee0a07b013c9fa4bbb8aca159c9674b93855e0ab45dd926717253bce2b48567007a40f2162c27b058a3bcaa0cc08b0155474616391d0a82f1c6c8ed5415884e02c2a09c129278d50160879404a8230a1c82c540f83c60872a06c0ef0df15026028811528124efaa05c105266f05f499b412b821a04aaa01c1b9022a500aa04c1e31e99501e2e685c10882437aa02c16f025d500e0288faca803067477053ff81ca03c458453bf807e4efa77dc27f1df54fde9fb81cf03a22c029fec5c70b9e4fee027805305c14fe62b2856904f609729fbcb4103aa2c0a9fac03f0ad2159c04e811700614fce5a28b570b022d329f8c32b04622e3a3a8c6930be61d429f7cb83166e2be47948b54a7d74fac5ff53e9a7d22dea60cc3e307c230629f6c65f20c14fae609858117554fa65b8858117094f9e1419124a7cb15942b49112a7c7197c32684ba973f309c5fe856d173d4f867528b84a783173c33093c0a7bf07dc1a953dd83d23a6a9ecc40127b14f6e1458efaa7b30a249d853d795de109c5f953d58cc2158c2b490fca7a7158c2b2828b07f616ba9e8cae316e60aac5b753cf84f63bca512ca2506b22a829e6cbc117320aac57b53cb84de09cc5c653c988760ec29e3c65f0c9a130a9e2cc030aa62ffa9e1c5650ace137c1ea53c1a4860d4a752cea516dd4efe0df81b91f594ece2e685c127654a062b4856725014eee07b8086a72717043268e8a97932e7c5e482ab15f94cde0f2821ca66709fc779528180b63ce2933c5630ad245aa8dfcb990ada2fda8b2c65f0c9a414e1fc84bea013002c9404f5d823a46fa77dc3ff27613bbe2e285cb0c553afe08292a29d030ff47ae4e6b9ad639342aa8e449c8316fc9334e378aa623f62a88e408ebb126473547419c86326c2288e36861b391c71d8451194101a60348ebf11f901a603680710a1613ec3ae88fb00d21d04479889f0cda4eea034c75d11f601a44718e810a520c344764e8191c601a402884fb1dde23b477d87bf0f7a3a047758e6311ca3f643638497158a279a77dc055009e155c737848108ee2392777c8e300d201ac0388f4b082a239424a90528ebb01a402a80510eba23b475f88fd2772129427c869b13ce23cc33490311df6238a75fc06922f123be34c84a5253916de20a85b68ebb3afc471852b00d2015402784fb0eba239423b840b090211fc2ab86090c0a1ef48b288fc8ebb3afc471852b00d2015427d840922f223f42fa875d1dde3bb447485d711de4cdc4f386c70d16207c3be8f41201223ca8bcc06d00e2395c2854e818812015402887bf0f7a3bac7318f690fba3a0424b88e911fa1a6427c4ebf80d2015402784fb1d7e11dc4728f8d8906136a75fc4fb0902136a72bc699093a4a7226dc52b277a3afa034ce5711ca17fc72b88e51f1a23ec8bc88ed1e5e238c029801f003a01a40108edd277e202c7888fb711d214f426d9333272623f29dfd07111e54ef677586f11fb218e47ea51799cae2394036807122f145968b289e6a2f314c42854f9384263e4a7c6ce5711ca01b403884fb1e5e238c33b86bd11fa)))) (q (q (ReplayFast.packedGroup 6 0x2e849b941db8e2a0e6432f864d097e076c0838b9313fa01bc2b185690476197c32684bf031601bc19f8107031608740e6805310ba07b45aa8b3717ae2ec41908f8490bb1984326831b020e2172447c16717d921769fe805300de0bb442e8bb905662e9a42ec56310ba224c44693f1111d27f632f864d097e062c05c80430ca6198432c8fb310e70f1410e41db87ee041c0c58b9310e6076c10e487380a2062c05c80431f5a44a40ac821c8d7b079c5f843998e2a2e4c05c804328061c5425a85630ace0fdc1d8841f172615942268ec50172194c2e6865f0c9a13d41cc8709244a2bc457a8adf15ee132457c81b90a4a2b842a2809103aa3b5c35e852b12662fea1ccc715096a15942268ec5073213b432f865309ea02e42b1856917f6050c037892b047a22a4439823117350e66394871d096a1594762865f0ca613d40c183f7172602e402185c70b9a06e429285450a8e07b436d8bfb0286188403781cd06820e645708af116462b7a1ccc047006a038c5f2839917a24994603439981c600d40c18107008e02e42e385cf07c227f493583991692469c7558b43168a087c526862505160b6c5a3808705560acc42e4a4d968a1d1c5ab914905664a645a349fd8306041c2b1856904c6021c02989fd173a050c11e49fd84c64ec2098c565089a3b145bd845116fa2e0c2b1856707ee0ec420f8b9315c64894384871d0cbe19340988b25097e070c91790af168104c65c98ae301c600d41fb80430ac615a425a814316fe0f840988b4124d6098c11e8b6f276209c45c24131827204fc05c8051237a3eb2062c7150aca03140988b7b1d8a27f4525c461170527f62b28ec50172171c2e68b7d08f622045bf859f8a9e2e02098c7150ac6159c09883f717260ec420f859f15e244040e6810713fa2d340be821c93fb4894384871d22a248bc5b081b91661167e1fb8b93020e02e4021859f13f30154329865f0cc219643268fad027212fc9e18fb28b3f015482983c583365002098c0b90e2a171c2e6865f0aca19340988715078a02e42e685c708f2158c2e786610ad219345d18ead16624ebc0dd9393172a3a741a98a4c878b02e45d183c50172171c2e6865f0b9e19842b1856513f211e46038b3116ba3bcc20f81bb272614945b083531496167c55e89e706c227f2525cabb13f60d84543459f806e0fac07480470b3e12243cb879302ce05cc3878b4d180243940e68bf1180927e62e385cd0cbe15943268ec508f6220425f43c58172171c2e6865f0aca19345ff81319d8a11ec4408ba3097d031605c871513f20f1409880c514962e8e0df8eac949704c406283b317c62ccc2e685c7017211e433085650ad21934575825b27d62e8c5e99267172e0c6c1848a4a9747159448e804322ca1f92575c5c70b8218b2062c65f0ac6159c32683f7020e0ec420f80c522020734575910f097d2bae06285630ace0fdc1d8841f2202073408380c983060872062cb93008e2bec1f180c915d2039c13a80c515d605f40ed915e95d72e4c56f81b915ba1c5e0b3934c818b039c1fb8b9300862b840628adf03aa474c389871d0e522c8a062cae1012209d407383e3020e011c05c80511ebe05f47d6810b022a2b7437f817115d63aac1418ae715ca0acc10f80c522921d2c38b40c997262bec1fb80b900862e8c57080911756032403080c30e261c743948b2315be01447d687e5022a2bac0b88adc81932e4c083804301920ac49e78ae70b022bb499b8ae1175602e4329865f0cc219642b2864d15f207b44278f4d03063eca5d1cb931746078457c40c9972602e40218ae11756024406487130e3a1ca45918adf00a23eb40858115025a2b725d5c10703aa2bb499b8ade9747041c8294131876604c407180e717462e4c3128ae88263158c2b383fb0762107c1d981310e121c4c9128ba3020e2e4c3128ae9175603140638091039a2b84829c65f0c9a08740dc8bad831612fa5d5c2b105664ccc5734ba381722eaa098c5630ace0fec1d8841f076602e42e385cd026207348808ba31726188457e4b23a45e044456e8575175904c638e8563076602e42b48b230016022c0488bab17262b840dc8add27b604c49d791b0964702e41d98b230ac6159c1fd83b1083e159406287110e0e02b45d58107043a02042d74bad896a2bd25d5c5c70b9a2e8e23c8af30b9e19842b185690c9a06ec9c981bf275e0d4c18e8b33149a2e5a591c5630ace0fec1d882b126662c8c5d582b3177a0a245d0c5cd0b82111c07f82ec96470ac49998b930c4a2c8c01a8ae705662ba2591cb23020e0ac4999804717422edc5d182730732443c5d64bb7820e3a6a591c107008e0acc3128b231d362eda591c2690732443c5df439987c20e621e2c5630ace2df41fb8b9307622b8c20f80350116038c05691010e121c140e6870f018a0ac41e2933316e20acc3128b72878b1c743b98047170a0f8c5918b7f096a2c949178b41078a2dd40b882770df90f169f28b8507c60ecc9f483c5098e4602591c3e3008e197c32684fb24ca12fc5ba91a716de09c49359001168127e659189f917012c8e4fc8b230e29305660a84c916a52c8e2e683b30b8e02e4240847916463ab25fbc25d17392d7605c8eac9647173c33085630ad219340dd9393037e0d4c59a90fb0ac615a411f8a4d173127e62e683b30b8e02e424084790e2a) (q (ReplayFast.packedGroup 6 0x15942b492250e121bf41318bf6851b04d432f864d097e04e409f80af0e2a2e4c1fb8565182e396c1e28475051a02bc07580350aca1c541fb8c171cb632442b185670762107c5c980430ad2013c07e8031010e022413184f88a0b03c40758ae889f30e6437c8707015a11d657a855115ed0f1660c8c0107da301a1ccc17702d22d42146cb150aa22c5a0acc4070bdd04ee60a8c02826b252c0574131807200d457240f781e646ea062c03700722c9a058c38117a502be38a8131015e02c406280f7026a060c07c821d27ba07ac5f440f7827615a402780f901ee04d40c1856327da08fc02185650ace05640438139051a00c410e80cf04c1056609d85c10b8e0fdc316413b81ee04d431389fd009e03e40c180430ad2159c04282ed027200c4067821c826b2d2c07bc0f9031603dc10e412f96ae0f8c5a640f78316013c02180f907f2021c13184b51de617342e0856503c607ac1cc84470f0e32443138c0516aa308459b8af917860f8c0768716818b02c405780c50e2a03dc097865f0c9a2eb2097c12f15fe08740e6813500de01440298b01160e4f547c28321066e2c2a09ac12f043a010c4398ef30086197c33081c901663b8409381e7163104be2b1856700fe13e207bc0430b8219345d181b91e7206fc1fb8e8b17f627e442e40b1815e04c438a80b101ee18845d140f78e2a031405780b116960fec2b385630762062c23a821d161a07b458c40b18e2a0fec2b18567076202bc02185cd0b8203e405880f7025e062c2238399043904be38a80af0162293207bc3fb096a27f2058c621026102be09880c50e2a197c3268b03015e02c431193d301ee224c25f40f78e2a04c40628b03016202bc1fd93b116ea2dcc1398b7d01ea2c940b880370ace158c1fd83b1009e010c2e685c10ad209fc1428b7116de163402580f716fe111c04a8031021604bc38f87211d8e4724758832127862d0207bc4fb169502c62b18567015e0fec1d8804f008617342e08569096a2dfc0588b7d088e0fa407b80950062042c08a813502762d0479688d702da098c145827f05122dbc5ba8b7116e600e4190821f01ea4512058c621015f056431383f7172614145b7865f0c9a4f4405780b1097d02be5c98ae316e603b428293d1170a15943c38b7b07c601342b1856707ee0ec420f80fd16de09c402184b5207a2dfc0578b5b16ea02340c28c0b015a3aac0b6870916e24fa45a08747043e0944158926d170505660ac84b516fe167c5be4159970a2df41f58b2502b22b8c0778aeb078a05c40b98b7526de2dfa1e2c50516de0b145b8804b170a09c401c86f90e360f1488a8b5a878b03ec8e88b7682b32c940ac816502ce05cc5a08b7f07f2142c26e8b8282b32df42c780f516e605641638b7682b3013c2b385690086025401880f70cbe19848d280d702b20f1409341598b8e17342b281fb02b24b022c7cb850a0a2dbc1388b7d07d6163c02785670ad2010c04a803102161bfc592458f8cbe1934026804916f62d041f793c3097d14165c2850524ce2baa282c04f0086197c2b1856707ee03f41d885050506163c043818d269d14165c98ae30a0a499c1568b728a0b2dd413b85650f0e2dec1f1804d0ac6159c1fb83b1083e2e4c57180af096a2c94933817116e603b460540af8ac6159c1fb83b1083e2e4c571865f0aca19345bf84bf07da05e434e903d16b63a1c04680af0e121eac28284c71706396c2328b7b0a8e13240fd8b40826303140988b86816312d459285630ace0ec420f8ae300862a1c38f870b0e7e02c405780ed001a2dcc8a7936f16e92a1e592804f245e2d047ae81c294cb0a2c75d489397260fdc312889315c62dcc07685630ace0ec420f84b527b62c945ba817101621c2438e81330606235c2c648938ac615a49d793d089f30ec423ac5cd0b82466a1ccc5690ace013c04a839882631c540988475020e062c8ff821d163a194c32f856503d6078c27c878788c63b1223ac3f9096a3bcc02185cd0b8211d42234399873200c223ac0ff0b8e173432f86610ad2159c8948b1d009e0254018839901b206ec09393c309ba11d21ccc65f0cc2078c0ee812682631c540988893149a0e643c38b1c8733159c2b183fb0762197c32684bf0306041c02185650b5e3bec245806f1d8a2fec10e839903c648f42768b5514ca2f5c1908bb0949b0fec4fe48938e2a224c58e8c2303d603e486089fd8b9a197c2b185c10ace19341d88f0b097d224e38a813107ee197c32684bf0306158c2b383b1020e010c2e385c10aca122c3158ec5163a013c0ed87e517ba0e64a0484ed156904c60988893163a0fdc083844d0ac6159c1d8865f0c9a12fc0c185651d8a010c02783991845224e0988565089a3b140c5810723fe076c58e485d8aca013c0298b1116362c5c583858117f9076e329865f043a07ac0f184f88263113402185cd0cbe19842e085690ace04c425a8ef3088e2c7402790ff012a078c0ee90d082632c7407c865f0c9a44ac10e81eb1845031638a80c503b604c21ccc6530b8e197c10e887303ce07b474284f517bd076e38a80b903b62e8c32f864d097e15942268ec507322de235ecc1308a2301a1ccc65f0b82158c2b383f90762173422381bb0cc2149435e812701fe062c0218569267200c40378053073208740c585410a150e662e385cf0ac615942a591b30b5e) (ReplayFast.packedGroup 6 0x2a5a031c1cd01ae0b1c5f44019803207340e790ff08ca2d9a00cc0b1012a013c01e8ee1058a038403180db089a119423180191761031606281528033197c3308145024e042c058806101c204c4651815109da0c8400c828717ad04c6058872b0f06301405783c10c4a3082031c0b1012a013c01e8ee10cbe19840a28127058e018c08580b1058a013c0308ca302a2131c5dd8ba706422f845e78575050e06147408be480c702c416382b1009e0b142b4856322d6018c396874b02622e9c2b4856322d600f403180e106422e445e7821f050e18940c28251010e2fac1f8858117c104c63a58b9124462e9a097c24f02a103163958783077d02c628293ff009e00f404a8ee1015e0e5432f864d0272130a057c715015e0314058850517261632058c0af0e2a04c425a80b10b823bcc2e68447041e05bc062841f0ac615a4146812f04c604d439084750e2e1c2438e8133245e0c0c39f823d0c422e749f2876a88eb098c13a827108e904d62e08715026212d477985cd088e0314574827502690a36058820f0e2a04c425a8ef3083e02bc146872115f22204578428d815e1c5409884b501620a3439385c11de61734223820f083e15942c78747021a48bc0e9871f19461c2c26392251cb62bc23a3c71502620fe43a38c0527862d523a3c881169a42bc5b0412f815e1c5409884b501620a342e08ef30b9a111c107816f006e107c02683b30df20f8c09a87210e2e1c2438e922f0e7e18845b48c21215e04ba39fcc2316b242bc5b54717815e1c5409884b51de6107c10785c10b9a111c09a8721018a158c2b49225213a1c5c31093af17911c5e5b48b1b24d2308209acafd0c422bea058c0af041e031438a813107f22e4c38b93c316be4f143a3804d23b61c7c09a855301622ef209ac7150262083c0578b930e2e2d7c3a391db0e3e0a3438883f927864f14026818100a205bc01b8043181e0f7c09a8ec7162e098c9dd47178e2a2e4c057820f02de00dc06281310e7e1c7c38b8c0f17822d4c0248c1d11024f141ef8ec704ea09cc60f93d317a91c5e38a8b930e7e1c7c05780c50262154c5de8b4f1822012444093c5016302c4057820f02de00dc38a93d318261c5c2f7473f841e02bc39f8553245e2d3a39fc20f245e2d4a146c7150262083c057871b23b612d4779841f051a48bc39f8b930e8e2d7c5a7855316a51d1e0578b630aa62d9239fc13115c22b7c8578af8851b1c1c38d828c8e2f03142b2856904c609745e2458d818a02bc07980f11779083e38a8131041e12d44408b36841f1c5409884b5015e2cd4598858d015e031438a8131096a2cac1078b3927b60e04596420f8e2a04c425a8b9315ba00d4057804d018a2cac0788ef3083e09d41f1873f165a4f9438b8b2901fa2bfc91282b30e121c1437e870f041e4dc239fc0c50e2a04c425a8b2b070202ba38bc3e3018a1c5409884b5165609d45c98add015e01340788ef3083e0834021818d0e2e2bfc0278e8105062c9c1558c0b038605a47ae8b208e2f1c5409884b507f206340218eab1652160456e80c516563bcc20f85c70b9e159405c922505660b6c38488950e8e021c8a48283043e2c9a2c7c1310e2a159438b87870b1e2d8238bcb110dff220458c458f8aca1e1c9348c04818b1c5409885c1096a3bcc2e680c5088e1894057820d008615942c7804f0f0e0b149338b9d0e2e49a47ae8c21180a0f8c9f7458f8dfe163c38b472181d6476c85a92088e2f1c5409884b5018a4bcc05746ff8b821c5409884b51de6173406284470c4e308a2c7c58f0e2a04c41fc85c1096a3bcc2e680c5088e189408480af0086220485786ff15b62c6c5888b0107c63ca413b826b161647c458346ff8b1e1c5409885c1096a3bcc2e680c5088e189420f80af01ca1bfc91287090e3a48bc3138b588dff324457d8af115be0f8c38b826b0b3f4fe4573458f8b821c5409884b51de6173406284470c4e2cea2c6c5531665031608085690ac645ac38a8b9302620fe4021858d018a4dbc7ad85cd0b8e015423c8053008a014405780f702de1c5409884b50c9a198418e8565278a163c5cb8b13169e0c2c0e98bed11620ef4453458f815e154c1ef8b9916a62ebc1328716818b02bc2c6816f0e2a04c425a85690ac645ac06291b102661c7c2cf858f0aa62e645ea8c1d04de2204601804d07be3b1a2c7c0af0e2a2e4c2c745ef87c63b1a2cfc217015d163e1be8bd28b1b02bc38a8131096a2e4c5998553166913e62b18569178a45ac5ce44758ac615a411d8b8c878b03ec8e84399a4561be2146d009015908fe02892ce826b07448eb4131815e1c540988b93129504c609885670e2a158c1fd83b1015e17342e084470c4a04d45df8551178104d6098871507f617042b1856707621734223865f0c9a12fc09c813f008608fc38a804302620fec2b185670762197c32684bf027e418446b85c10b9a111c1e28135015e1894282841f0aca305c1cc8e5b051a188460d43c58c4a4f2c1368267171e4c1c5c5428d851a0aac2a88b98851b324460583e10aa2300a09ac475015d04c638a80430cbe193409a8b93097e04fc09c8131047f159c2b48051006246f40ad815f1f5a03440fd923c826304d432f90610ac615a4146823f015e159438a83f7182e396c1e2839919222e4c23a8715172604c405780e50ac6159c1fb83b1083e))) (q (q (ReplayFast.packedGroup 6 0x15f600b90a311ce0494463456786b2279a127c01707de1a0c364829d0a52005c20380f707de19ac341803f0086207c40e877d1dd63f642898497031e0d5432882f7098213ec12786a28a4f141412888848a0b03dc00b85d907de1a0c335909087df005c36182510dca00f4128895d121214bc0208d8501ee21fc1188f53116503de07b84e5129103de27280f6832b1a0c01f80430cd241c4408880b0efa3c4434f876509f6130424b849f093a3f6449340f7807a240c07b8251129d03de838880b1cc6005c3d888ce807b005c36182510dca005c12880411ce601d4021807701ee141401e894f11b60cfc7bd403d802e03dc282859b008239cc01e819507de0d9c43c43ef8082010c5cf860107de0d9c43a41958cd2005c34181950bae42420cac017123606547b6403d807a010c2224505807a010c222825112ba010473989490bae01cc01e804300f2247c7b6893f081e471422140f7802e09440208e73007a010c03b80790c02111407b894912ba247c2eb8f6d127e0fbc9d88c2681ef01047398251007a010c2228505032a19a4341803f01ee0cb6196869e81ef19a401e8043088a1fec3fc86f11cc61aec29580f7224619347539325122d1416341803f0086253c44289230cd64c94410881f0f9a1df4850869f0eca22dc27d89310cfe3e6a128c075007e010c03c867704a1005e00b80f70cfe19dc45d850512c5094625e9163098503de03a803f008601e412880f68a0b005c1b4888889cb0104021867b08fb178c2be43efa2463a9a1dfc49f007e010c33b84c2873f01d401f804300f212f473b850a865b13ec25e42c5855a35d200bc075007e010c03c801704a312741624017802e03de01f80430985005e00b839f04a201d401f804300f219fc196883506d220c200bc03f008619dc7bb867704a201d401f804300f2005c42392db06e2142c26086550f9d005e33b80f704a200fc02183bf10a2212c00b855f0cd620ec1f78475893a130a1f7c84309fa12648788836877f01d401f804300f20cb21cfc25100ea00fc021807910aa0cb696d82c58a1612f2146c1d519b5096e1098d4a84a3073403a8073007e00f410e81ca849f0cbc199889a847f198c26140178c1601d4039803f002e010c03b8079053a0db425e823f1dea426c285853d09b2036479d82dd0c46164474b423f807e010c11ec6490caa130a10fcd170daa346a107cd17217a33520edc2131f2902c6058872a832b175c2ef887882a319a48c4413791b622dc196895c826b14dc06c41318116038c5879370821719ac2c240f78cea427a070c053009e174c2e482e0818b0fbc3f940b1806a011c88c4063896212dc33240618a7a45fa02bc019015e0e5432f864d00c2015c5a081bf0985015e030801900ca06fc02b8b7d01d2031202bc01900c201940df85690ac603848b58b6f037a2d6c08886610b9e0d4c2e0864d1d16015c05783950aca18949f08063160602440588b7b070e03dc9fc8b7127d2087c4f3835f0ddd03de5ad93f70ac615942b489a115aa080412d93e881630064525819480c715a42b1916b015e0e540df862527c219840de85cf06a617043268e8b0aca0b14058806327d204dc4f38a5506be2b52070c06100ca00640df8b7301ce03165818139016300f42b485672111018605783950cbe193425d8061016203bc00c8b7d0316038c58980e1043a07a45f140b181c202bc1ca85cd07fa4714058806101da038c5848465178502c603080e301c202c406280630dfd0316062862527f203dc58d8b110b022c1a062c62507fa4fe4a0880c501ef062c1fe81db2251031605785630aca2c0458d8b0716160c8446a8a7311a615b46148281160902c603080ed00322dcc3138b86812b02bc1ca93e280c3018457880af072a197c32684bb11022be2030c06100cb02bc1ca93c680c32b7c03084c709922be457a806515b603a4a0d8af280c301845798af901d22b6c032c01915c6060c070921280c3006457180af070e2b7c0308065012a2b6c0738ae90c4a2bec0dc8ae102222eac0a9872b0f060f0c2c0859e812b006457180af070e2b7c070903d15c204440588095089a02bc1ca85cd0cbe1704326844923c612ea058c18323f1006603280e1015e03ac07280b1003246ac56d8625058a2bec573806315e20e1c2c080c515be03dc5708111039e042c1e1847d1945042e0318af1015e0e542e684c915f22bd423283fd238903de9348af8818b006407580b101ca2b6c8d58aed058e49b457c4019803203dc0578395280d006607280190162189c58e409580c20194062406388c6065200cc0190c9a02bc1ca804f09ca197c2614019809e00f404a8ee101620b1431285690ac645ac02b80e10cc2006403180db05620b1c3f68135032a042c0a88b908217042c05785cd0cbe159459f8b43168a2d349f9821f070e45244f3852502621d120cac5650ace48ea0a8c135012a00f411f88b5166e02bc2b6804f007a0254770810b00c2019407080b7083e44e41cf80ae826b02c43128627184d018e00c804f007a0254770810b016218942b4856322d61134232846300c504c6057803b0ac6159410f856d0dd2065456540638cc21934329865f0a4e02c4162805701c202bc01d85cf0ac615945d88b9b16ce2d546028c21043e018c1c3856d0b020f044cf8acb0f0207e43748355032a) (ReplayFast.packedGroup 6 0x245e4fd82b112e602fc48b8c851f42037c06e8d25004a01ec07c815b1a96073c678491792e64a8406e8e9b1f7923ae4e989130a6e3f1c50688eb1409244e48988ef93ca3c3c477491393a6285c19791730f8a28141b78973029e34448c08e06921b274c0928a169213068490149038a7644da449c419112523de37188ef86b62862475c2b1065e239c4b9836f0a864bac6f58a1520d63c1a473c32f09fa1a549be84cf14321e74334918e8977199425d8395015d144642a906083af053c24c81d70e723bac7ed851113e614ac7e18a1891c30bfc0d6834e919f3ae44678e9891b70a14145831a8ceb19d431748d7840e082c10c815e91a71d244aa48cf8b5215e2465ce91097d231e2308544910b04348d7451581f21452298c5311ce91b2e08881d5033115be0d58884825f407c2d840c18b621b2436587b72159003613b856e8017099c89d87130182002c006812e918307b47a648bb85020c5a399c4d90a8916c62da8823216216c43998a7a8b63208c85888150a561b2436587b10c6a16c435d8a7a8e67208c3d847118e661c4245bc4071faa14b476648b5813602da459c65520c122ae2068392914b36246c085811ae11f2e3e587fe90fb21f42da8956914314dc818487d86ce21f244dc32125791e3634883bd0be2102424c878d08a9005e00b8e80912f005c9e04895802e3ba2449c0172599222600b9274910b005c8cf4881802e3a8243fc0172125201e00b8806895b005c2564879802e412a1e6c017079921d600b928c90e7005c943486f802e49e2435c0172489219600b925490bf005c7ad405b802e016a28dc0170a35217600b903890ab005c81b4851802e397a426c017211d212e00b8fae908f005c7984843802e3ec241dc0171f550e4600b83908fcb005c3f24837802e397241ac0171df920c600b8ee48fe7005c78247ed802e3aaa018c0170061021e00b8086814b029420e47d3802e4f0439647d18d664c7a3e7c19f06de4be23e5c7d31f75196e32f86550cb6193c99647c9802e0ff47a444d78312135a1a2c68d06891eae33593a08f0f1a249a441b5814606d23c1c0f927b90e362e4838c8a6314c47b7448d881612323c0c5f10fa1112e0b3844a882f043c8d7433d81fa0cf2047c417011d1dae13292228e97039492e474786de3f7a3a2c4a7266116de29b85b68e7f038c9b843a18bce0e82396c67f20850c5e33f83168e5707748cc47218a6623ba381c66d0e051c5e3498f8e82271ab408947158d36461a37fc6a9258900fe35692c2801f4afc6e0400582da0012004c03b20f1001e21280090e1202b4003800f007d026695284350132465a377d2ad06b60d9c4b546eb9a1e32740e98d6a8c7f064c31f8f3e8dd31a6c3a446758b7e170c23c464791f617a64af812511b9173e08681670e45167e035801d016d163e472836110e116362f486788b0b34042288d048afb01b4035821c8acf212429588568a4f153c6b0450587f60ebc2d745019fb63f243f741b5802e0a840da44e5a6b63e44144848b0bce102c959844102020e5405792fb05d90c6e33f831a89af437410e446381f23a6a22cc17f02b60584275812087df16b47c540d99f52037406c8495013e180492543bf802e48121ccc03507310e7e0e78152873b0e1c1ee839c861f09f40c2830f066d0cf623180d8865b0ef487b431d870236f218cc18109ae142a149c0170cba3d5c78c42519ab20e046f6424f8cfe0bec18e419582fa047490640f782da054a047c29f01a6029a020c017028619fc18c915d0cc63cc201fc03b084a0f948054017807e005c0208864807f0d6c01f404186ce00fa00bc08f002d00fe00b867f007e0104746825111ee0d64442407789fa379a03acc7f0566364200bc01704a222dc1b3885e802f0d94128801709ca253a00bc25112ba0ccc03b80750682094400b8897110a005c02082e504623e046b9407998760abc6bb40738d0e191a02fc67f1d19010e0af8208807b19bc7eb403390021a8a00bc03d00660fbc00b88c1024a238404788a104a224341b4886a80670944019805f0b3603dc1f7859d00e601d401f804300f212f41cf850b214624ea09bc0491fc501ce07b83ef007a01cc03c84951ea6005c03a804100ee06541278885124608c4241833d026e35e2127c01720e2202c731932506d221ba0cac8a5116e4c944e1907080bf00cc00b83ef0d0603dc02f824f264a245c43783bf124614bc0ca87cb0cfe08c4452424f80660fbc07b8017073e21d4465812511d6023c45590a10f92477a047c2f7262d017e335803f0086207c3be832c8067101c07b85d907de157c00b86ab056200cc2948505049e149c27d84fd0a02140c2b385f509064c94410881d10461e2c3c787df1dd61bcc217923f08aa11640478fd90a263a3c0758397009a497424d87130e221bac37e87070526017a2b3c03f0086248c48986771f35149e127801707de1414294852704a2248a293ce6f1cf64c92127c5050a52005c07b83ef0d0601d401f804300f2149c12786c9270e159c410881f103a0dac3e6877d1dd63f6424b858d0b3616742be84c109f6142c2ac90a3042621322bec3630b09093e12785678a4e005c07b83ef0a0a1a0c3648821103e20743e6877d1dd63f647ed84970b1a166c2ce857d0acd1636335803f0086428434f84fb0982161633f8677116d)) (q (ReplayFast.packedGroup 6 0x2b8e2369290932f2b8c4cb8c5f03a633425a0d39b1bbd265e0e881cf18b1265658589970a56265259cc16b1671104604b80b6814f104405347ef9d321fbc18d4b3f8b3249f41148e9e967717042e6844085770aec75a43a590620e94591491fa346238448f42bb85760c52535c6870d121a145354b398642002a592c1e71e99279602489e4801f003c6f44b09831a2c92583cb09160d09ee13d87ee9663127c945903126a92b2e3f98b30922f2b2c48b4b3787e60f5a353c3f907611a9635286350d4d2cd66e183811aa92cce33d93aa966319ec9d58030965b14ac3214b2ba3ce0c4c0db4b2986c627da523ca490a56291a593c96b06be25da592d1470a152c8e01887f307252a9e295852f154d0136026804b008e31d2590c27d0fdd2c760e98c8696330fac57d49e5809a279248bc917194a05ac6584b178a8214cc0db493184c6097c4984b1586921992589c3f31f812c466f28cf306423672587d1b70a86469211fc651047d2c36251849f26452c2e294852f13392c261be837f1b692c1e69e837b1a8929ce23d847708260f52078c0f114e52c168a1860b1fe527ee4fd8a729607073c6944acb82de2b2a4fdc0f513f5019e01c856d07ce019a580cc7d1a3e07546734aff8aaa375257ecc8f1ab2074c67d4afb806e46a257cd11f0e952a5e04e81f3036d03ce0798a9687cb0f948a0491782e205bc0b38cd2841f083c48b428d84260a3257bcd4115eb0df46dd4af18a9e375a576cea924be0dca575caeb1c920f8c7184aeb87d60f7c71e4ae9a44e376a573cae715d203bc0748c2a95d330cc0718c6695cf03ac07980e518592b8e68e8c6d03aa3372570d2691bb92b7664a81d31a0d2b2e0ba8169194d2ad63318f4104760c6a54bc0e519292a1e71085531c2d29ce8738c6118f5295652a8dcb1ba529562aa85511b9926864d08c4c93f3050c4fc909891fb44d472888fd1ac529362a88dda949715446eb4a1ba24a0c6a50ccddb142f154c6e84a15831a45a2506c06d067d28166788d2503aa32124fec37f06f6352a439c6b30c06495c43949fb81ce319a4fcc28326d126b602989ac93e707448fd49e5808e31524e9c10d02a9270e6628551198d0e3e80d83d1071e130a4dfc2ad283126b6432803104424da24d0c1d31951267e0e98cf892e73ff49b445ef809a17ba0afc11d02bd258e169827883df07bc786495d89d2058a4abc17d01f2503a4a7d2150a151fae3f590bf245d252e1f9911a929300ec805493f8642235249dc6b30d6a15220bdc11502f524c6498893b04ea099c6cc493b9262362c1358db8926309a413b82731b19249e89080b6924709ec12c491fa0f600c248dc4fd099d245e6668d1703a63172107c20f03a2073c629400b8566002a146cd1b051a31aa055d3850155109648b84251892108c6214425884a109c71549179c5231142148e44922731f42288dc8800f0f940034079986e01e2486c6090a7a4c6247bc4830aae1f043df877d1dd64d5c35147af89fa1ebc9a948ef8a5242523efc59b22e10e961d280308c87177c14886a9081217e432187df0f6a204c7b48639210d190e3218637231923ae2f8916e91cf12647f893528e0713f4381463f880e18fa440c189020e0efa149c661052521ee2949224802f013c00b45c78b9a171c23c48058aee494c8ec4001809244fc06180010dd91fd608183f724211ea6264810d0f510a360e8828c8fdf08a412e47d9819622023ebc05304fe021a14ac29526690b1616282a9055e30e2162c2c5186916fe2e285bf27f50b461688fa90ba91f4e7888fda8d83101c294851283af075c50687d30fad134641186f31d1d075e3e989e503ae1b0450c41d783ae286c2d887b70fa627942688f33031e0d944df82f70fb24b223e9c1d7121a286a269c419083600c215dc2f90475075e0eb86e3057627943e984d3137e0bdc76087d9854243f23e9c7d9141a0aec4f281d710f61b4c1b789d312e6285c26988e7137e281424e87d28fb30aec3ebc9e510f621e23d2c7bf2711134e1b28a1889a314ac2948a191cfe27ca15dc8f703af075c34c82bb09a226b20ebc2bb135a075c50a869709a33bd447741d7940a274c48981d7141a14ec4b9814f0a6e27ec34a83bd09a6166c3ff87d70f4a134427e8a1689a7281450b891303ae283429b89fb077a274c29d8973029e1a5427e84d10f461e843c787c10fde27cc9b68f2483af126448984d3142a075c4b9854313f6285c2f88501077a13f44f9878d10121d7e240859b1e49075e15d89ad13a6084c0eb818f032642e44f244d3857626b44e98697248e3bd44b989e50426064c0eb42bb92260aec2a189fb0a8228144e98a1711d6279440286f50ebe285215dc9d312e61f644fd80bf0fea28542698a0d0576245c4f247f585623d5448b83728fb325cc4e989130a6e3f1c5068a0511ce285a269c9d3049a1a4c2f989130a6614dc50289fb029e3b541de84d30fb219143b08f36857709342f9829905ea0aec3fa48059226150c4fd8541140a274c40286f5142920164e989130a82281434a853b141a1a5c30192b50b32166c1d98a17065e13f487b88030d491d7e7aa89d30562244c1218a170d120cbc47589e506e60bd42a0853b06462814506875f0ec213f424c87a5100a40843524917942e23ae4e982b1065e23ac48b836f1eaa37b450a906b20e9) (ReplayFast.packedGroup 6 0x8240af820697fb19542604bfb8cd21a7a5fbceaf07ad181e30382570b312fce1788bf2888b111472d8b8097e319ec2bc45eb8bd62fc25f9c695049a420c76a4bf1875e19ec80646e7876e1b9a25dc65309752fb62af866b21e12fae01785e3046e1754739841c8d4b0c8c12192b50b361a925f4c29d05d92f965f084409627061c5894be39bd62f8c67b4bdf988237140768bde97c70c846d14b3981ce2ce25f0c5c30b9218a25efcdc519f6323c6f68b391b492f7698d936294fb2e9c894498794fa3552330c3330656261a28dc51b0a4912ee32686610cbe12ea5ebc9e909fa27825a6cdc106f637a21a3c08d012230ba093d14b068e0a8c093803086bb0d745a640a7853e029a5e9cc8b1a52075467b4bd1a0363acc8e14b938bce2e4a5e7c48b0bfe47dc3d64bb19c2e153c71043819bce35441c08dbe96070cf4014921e94fb29f45818cce973317142e5862c971f0dfc6e24b2786fe377253ec1cf19ed0e2e08088b486bb2c9c1ae83691325000e1c58a7c800344fc00086ed0e26000c8714b8b9c9a343c2648e3896e731bc66f81d31a652d169ae8b4517e529f6062847e8c3f29f430f854f0aa2353a5b3c3f707e20e4a2efc5df171d2ca62ea809b273929f630f8e110aa6354252aca81155e0494531461f9c32384c2aa8d528c2b1a0c86686a08b771fd425e4097812a025a117c22f0b75145e24c812e812f16d404b44ad86fa46e435142178a2e39aa04cc2171ca1025e04b887901310b5e74c822305ae0a9204cca5501321b94735409994aa025c35a86e51ad60dfc1be82131bb63814377861f0212185495181a1095a02640e345bb8b7635a252ac09710f229f4117809714fa085c52a86ef06ee2e62586c4930922021a53ec6e50a2e025c53e81a1038e10d49014a7d8a2e1534377848b091e1184109883b02ba359c66e8d5d099243e4548852f14f92a86041910694ab1ad40d081c71d0e231e3098a548b77390c2aa8e4a8a43127c5b985208ae338742a88d588a4f4a6c1bd8d3a8a2f38dc6b3854f1ac508be11785271ac908be2a885531c7d025e2b8822f012e1adc1a185170a9215145b381cd258e11342ff81c7038a05ec86f88c714aa16ec68c8c6919b2357c074809121ca1c46088871094ab186c33145bb86fe16ec0808a548a2f145c7284663820622d22b8c097045e1b942b845bb86fe0df452a92a31bee15546fe457189ca151472845179c9635a42aa837f1c860d163138dd8845f025c11786e5042e15141b384e526b908be11780970dca085c5b38e8314260d8c529422f8dca14a404b82170a8a13945b38e831652291a10bcd6d0aa2393a04bcb8b042e08bc5508a91152a025c9ba8a80845f29141b189ea812f41840a18e830cc6128c25084bd03964da404b80310876088c96985451761085e5c590f90dca08bc56891e109fa393c6b38e1d0a92151410a821703ee07f40ff844d1a5a342c8868c98845f28942dd868d0d9220843e685b10f6e0d6424c906102863a0c3318b0d097a063c9b4819d072a0d1428b822f0fe618ec2d982370ae2075a2ddc3590b752e2e5e786e5118f35ac72685551c42391472888c70a92151471c81f703fa07fc2268d0f09922e2a5e7c52b17930d6c1b389e2978b2a2c2418a809777184c5dd4bc38b8617243174b95815e019c0048b94973b17fc2458b9d1f212efe890862e977b1a6c8d04af3815e10a42118af281b303f406c4bbb8c361752493c103124d2ee66818d130b02338a5d8c6e516e92eb62f39339108d2eae6658c5b03a634522d6c40107fa18b22c8c5fb0b5a164223fc5ff08fd2b4e568939515a5095616b860104ae09547f94ba788020ff43184ba39c56473471c4ba1815e0f9c1ee8c06973f16b48514b9da48211e25cdc04f00aa11da5ccc2131aa92e5e71c8e531b5d20d641a847a912b068444a4b93a25a18b25c8c5e726192e3e2eb81d685973e9c1654b8da44a442c39f4b8b993a343c69790ed1ad50c4e0c58f4c84f7182c14e827b05c10b26283850906250afe15f82c90ba92e1e6b48d0d03a6326a3bfcc8f19f6075469543c38efe0f0a1cfc111073d03be9c08d6c800f03bc003410b8d0a042a5c1c1ef20ed2cce077941489a741ac2694b2582fa2c92506c06f14190e7e0b4839e93a7059c4e9490d89422cca209c413121920161428804874f10341d34b818bfe442244ac72111291d1e29d87468e8b104c3a24b7f8a7e4ed2423c663108d0e660758398895b1ad4256486f8ba621ba5becd3919c6074c63b4b7596ea39425bdc69925d92de610084dd040d0c2666483091c0d09461288dc48d9702443654b77999248bc6884b759ada154c72343098612361a5b9c5490a9a2dc620a920296df19ec8ab4b6b93da47844ed4b69966a37aa5b3c19f16cb06ac2a444d384f2098417c83168577134c9014241857609025b1c0fd20052d8607f910e81eb03a407a8c7c96bf03b40778dd092e725cc75a4b5196a2369a5aec16f02d232b25adc31123212d66432936896ab320c0e98cee962b1b5c58a4b518642340a56ecadd1ac52d3e207906c969b26044b3836112f927ee4fd8dde82eb05a40ba8cf093f7363c2c08dc8816b02d410d81c681e303c44fd400b81ce002a5a5c3211bd92d261be8e04968f243c2948942968b14a450942c7858e3b4a57bc9fd15ed2d0e6ac90151a55))))) (q (q (q (ReplayFast.packedGroup 6 0x362574c17119ce04440868c291a3d05c60be8dc503ca30740be89571b8a079499b915f1ba231f407f8c3b02e21c245744171985a32e46e281e50466436c6dd817124b530b680081e71bb91f5e1ff87d68bdf09dc2f74c2b81d6039461d90df18f930a60dc8cb8984f445c9134c2188c2406a60fc1f71b8930767b38d1e982b05a40b78ce7200232e2525cbcd020610ec1fb8835906a178c3f84939987610a46e384b5149503de07b893910f52dae5b58dfe8b0b161462b4c138a9e393a608d0010395301e2aa8dfe9807083456e855525f92fde1d5844297d709341728291056d2f9e429892f0f0225025eecf9319120d2c5954bd982021d525e8c1ab05752f3e6828df9064236a25e0cc77064231625dfc18f132d2eee0908f64976734d463981d319c12ebe090816292ff25fc9394ba193ee0d6c4ee4b9d86f20d4258dd2a110752a960b1811f163527be2da89ef15492e5629586f693df0d9c4f743d5a5d6481c1ea4439887210cc2b64b8582da04348884b6b899237ca5abc5ff08f52d4e5d3872e94e717fc5394b3b877a239a597c67f25112ca615f862e963740048c08eb4962b4a9c8b59299062d2bce1b2836713792bbe2d7862895c7178c5714aed82f63ad22c4cf450b1122de33f82f70baa213424b88b695cb027492c4ae3851e15b216acfcb05aa0b42236c1450f0d0006000846c8c23000430841d18002074256fc00125bd2b6e0008c1488d70004235499b80022faa1c5c001071524ae0009390924f00045ce46638002198a491c001177524160008b28918f000446342bf80020afa47bc001124d22d60008bbe912f0004571487f80024532439c00110e5211e0008aec85a300041684835800222d222cc00108b110fe000843e903700049c740d9800203623e8c0010fa1018e0008062901b000495847a980023a22396c00110fd1af600092fa8ccb000492b465f80024c0232cc0011d4d1936000924c8bab0004396409b8002026a22fc00108bd048e00081228b9b00048cb45c780024292090c001024112ce00084b28b83000440d4119800204622d0c0011d45167e0008ebc8adb00042ea456980021992216c3950859159624b903488fb19fc11b847c85d70d9c17545638c1220d228dc3a9047513e600086b3162906c68d181b0866b1a1419a85a10d4113b60a78f0d19b50b2e769800101f60b2a25dd0511ac90966491825888932f7423b43c39cb22fda09dd2b317a102be28d880c812b2f3c31840039f32000a032c2bd1821015e29488f680770bec423401987c21ea2000c64d0b82173405783950002225c0328019037206fc7458f3908922d1a00cc001012a062c01d8c1f00ca06fc00c8be71182307201dc5630aca4f6420091dd1781006635e91a71781000605783950ac615942b4889700de014c02a8b2f00024fa45c2894704763a92000c897165e0154029804500de02bc1ca85c10ad2000401d841f09f2423400c403b8076225c2b1800109da01ac027805100e202bc1ca85cd0cb2197c2948429097601940a193b91f2e015c5798adf15b6471457281d31cee14fc2b6899a80af167c44b403b912e04ec01d8009898e4ee2000c897165e0154028805700d6014c03880af183e2d5c60385c702d200042268495083e13e40044001965e01445ab804f1636074c0b48053176601545d0805700da011403784f900020c8419f8bd880772cbc02a8ba100a2015c0298045015e00ec5a98baf1806307c0b4826b070e16041e186ec912f01940a188970c9a17047458c1a8d7b02bc1ca91bf172904ee5778b2f00aa014c0288565183e2ebc601813b16d5197e2b185651216241c2ce89048b8f013c02a85c7015e0e5459d8b2f18262c6c21186bd11fd194e2be85410dc913b6597805500a2194c32f85630aca4a749dc84ed125e24ac496859d18412f5608483fd10bd2d1e5a3852b0a5e24025e0cbd506f62f025cac563279a075a00cc019042a2e52611c4e902c1306e4da90eb21dd30661428316982f2e9c28548cf8cfe014c4678865062d2dae2c0892c92772dac511472f8bfa1cba3d6c49f208a2fca3cbc4510f2d18665e1936288db11b42ff8465248218ba308c6110c31074649d81d08ae7178c2f385730f5a18c260ac67f0cae4532137c27704d209bc6b74c118b8a089c12c4bab8fe612fa4bfc54b22a615324bdccad03a6313a330c66112f60cbc4bf41d18a923bfc2a641cf9756073c63181d519a5073e0e881cf18a12d565aa8d48981f36945a58cfa933f32344cf8d568e5f18c4397862e97632ec470e4a5594aa2aca1fdd05f07f612f25fec5472492152a59cc64917f9247e0328b388363247c0d8803098171a0c86686a2869b4f7c1a644c1875e19ec26049b19f3e371212cc9b104b130162e28f88943f17fc720862e93630fbc13042719362276c1268a1e80cf09c40334a778d061a3c53b464f8c92193c2794a778d1629da235c0db054a11aa366c68f1ec21b32600c49d268a4b825f9c49f097d2ce621f84bc8b670dd471244d189a23eea0a8c76502a21fec2d990c8966f4e5c3b24a6f8b360ecc8b889e687b32cdc1ec479787be1e5a528cdb11c0e328459c8d10947f29bc51f832f14a122de0c788b687b33d641ec4a579592295c55f8a3915b229ec94a8bf297ff17cc8424a6f866629441958a6e840f27d409289ca82bf) (q (ReplayFast.packedGroup 6 0x19c6f740e39a4233a40ea8c7e81932dfc77c90a305f24042063d04f218a1a6409040c39776138483740ad8dc63b3a053c0b3014d02ae0e6857c801300245068c8480f332742a88c988013014c0288c591782002405580ad00f2313a056c1430156014c0288bc1113902ae010806f06060c1411c8c70812b0dec003400980a2316402a8c930992002464c408983da15f203ccf1513a5011e1348321026d00e62ff8798802f1324464401586c60d944bb40078072005c00a8d41008e05c40038b0101f20322023c0151a8205c400380391602339c68f8dc50f0636ec6ee80171972011c61d921d236e372416988851b1e1c6419087250b2e48046eb4047997200546a08171000e00e468f8ddd160203e400b8bcd221e376c10e8dd7224e020c38f80d90e16482c6e840399bba376c01c80151a8205c46738017046606e40dd8cb91876059c096871f0e16011c63e808b01c6309c91280ab23ca374420f80791b8e457c5db8aa1100a09041d48094808f00546a080171bb648049348dd70a9e374201cc01515d23502003c0151a8205c467380071bae05b457480391972377402384c91b92376c0448d1f0376145461d80ad0185022600a8d4102e2339c0038dd702da2ba401c8cb9025a1c64398870f008e13246e484c71bba005c06385470a1a06643658089264231f2063c46f01e9011e01c8cb9002a35040038dd702e22e146734039802a350400b81830072011a056c0151a82041c0b88ce7098e13246e483f108c2308423491c48073376c57880079bb600546a0818b002e457c00380151a82005c01c8dd11bba109c05684d9018e31f44899100818f00546a08017240102b600a8d41000e005c16f8e9a800f36ec00a8d41031605c46738017000e32e4183888511361c7c6e28d8f0e1602b46e880c716c230ea063c0a91666489c03c896318f902b600a8d41002e457a003c0151a822ba46dd800702e2339c0b58017179a06fc0dc8c3b1a3e023406385291bba043426381530e4e1c1c43d80ad18fa03645af410d9e1e07fa063c017002a35040df8c3b0372347c0468ae90316066439b84b50e16371c9078046800f00546a0817119ce05ac1fe83f908020fcc6e88dc71bbe372421182770b9e32e40df80071875030e6e88c2718f9011e8af8dd0807330ec07f8e9a802b28645268dd707fa00e461d80eb006a011c68f8017182a084c5e68bcb178e376c6ee90af01b2339c02c8c7d0116031c65c810d245e1fac7c280ab0e321c7c387870b01861cfc91285f9002a0a44210842b0fc5031e01c8c3b008e347c5268dd7002e084c0638b8d05622e3c25b86bf096e12c40a1835d09f20de2063cddb127200e60238d1f00722b8450c4039818e00e46ee40c7818e11340238d1f149a375c1098017035628641fe87991f861bba063cddd008e347c0de8c7d149a375c8578ce7007206ac65c80e5002e3054109911d0e321c3c06382b106e62e3a01cc0471a3e06f465c8a4d1bae42bc6738ddb002e084c50b83e71b8e00e42a384611b92173c7878b0a808f29346eb80471bb6285c0bb941a83ff14342a38f91132905de6ed8ddd149a375c02384b51b8e05dc63e8091002e305410984c709ba13646738dc90222054c881838707ba1c9c2948fea82ef28645268dd7002e2f341fe80d91bb9011e65c810f23b61c643878731008e376a01cca4d1bae084c26384dd0071011e5268dd70426005c5e68a1707fa377406c8c7d01221d2c0cb82b106860dcc6e240398fd6339a00bc0171bae30745268d40802f30746a08a19183a011c63e8039002e0634128804718fa07fc6ee4047808e347c0bb81f71bb905de0238d1f02ee339c0f88ddc82ef011c68f8c1d0172051460f8208808f05dc0a1804682ef30746a0804707de2bd2023c3c11972043c60e8d41012203940e683e30e261cd40618197008e505c393404782ee0a642fc8c1d021e35040b780370122039402381cd073e0e6c34a82f506ae501438f801506fa0ada00ac4c7089a09141248ec7002a0f6c1da838507a237220bbcc1d1a821d2c389871d02ee0e641e18039061e0fbc1888b2e87870f0c6c783eb1b760c841e043eb983a35043a583eb02860fbe0c28039066d0fae38983e38e3a30740bb8d408787073460e8d410e961c4c394839b0783339c6148dc4873705a487440f598fa113423090e501ea37421cccc1d15ed05de8ed8cb8807300e460e8d40807300e4025c20d06522bda01ccc1d1a8228646dd828b07320f8c60e8d41050635dc01c807d010a02043f68d8f0096098c1f38dc7168205dc3cc841f087a4ba46ed83ef0c02469463e80e5078248ec1e18385073615443bb8dd70df2137c0b48ce68783377c6e489fb070e168c3ed839a82ef36ec1cc83e7183a35040e6844d05060a2c6e383e31aee00e403e808501021fb46c7804b1bbe098c7c884111856437c68f8c7d21ca1c4c3b986fd078205a40bb8dc919ce252c6eb43e78fea17fc52543e39bbe0fac1f383e31ba2371c6e487f5071202521cccdbb183a35041418d77007201f404280810fda363c025828b1bbe30ec6e28c2d1bba07f40fb81ff19ce347c63e839907d60fb41f383e31ba2375c6e38dc909b230821ccc0eb04c601f404286ed236a0e643878dd1083e27cc2268494985b35040b48ce7185307f46ee4c1d9b8a07b46ee40d988ca) (ReplayFast.packedGroup 6 0x90c10e8857042609fc29e850b126613f46a8427f80aa013c7ca892484874cbc4ac806d00aa01bc03885410a864b442858933124a22e41a084fd077a0ccc6f841db8dca4cbc36a895903b6250c12185410a8624cc49284fd09321e3424185f1077a48c4487880922da2542121c06d00d6013c028806f00e2087442b8b2b041d076e036806b00aa013c29d85b7043a215c0ed892484571a0c82342278b6a257a0fcc055009e378c2288c7e802f07cc2da804f00aa11dc0288017124a07e4420857d051a089c47281ab123214ac5c3422780a2013c02a847710820a34036801f003a01c41a181b70e422454462814f09da34142aa850b097507e6027805508ee005c2da892503e6395c2c7801f009e0dbc0cf88d6802f013c02a80510b0a07cc036805300de45e42788c97067e07e47178bcf002d07e602780550a9e1d020f9c5b50dc90176010802300e216340a1805d047e43f209bc54b1df21522085c04f00a2083c4cb91f5051903467a584152062127c09b90012262416c25e84ef0cf60312066c1b92261032e85184011df209fc34d86050e9212745628181010e034423b80cb019a1c52068c49d158a0604851869b0c0a1d242008ef904fe123c04340c9955e2b247ed8ad080e716a495a401b8a8618243598073091a3c5c7cc85e70c9a2e04068810b0dc60a54235822b0036032460d415f865e0cac0b8401b80e63c5c2a18f9901a21acc304848d1702179c085829508d600bc95190cf00362e42085c0730a86089a00dc3d50036431a064d39d062d01ce9be81f900e61acc14a825502164b6c34c8c1b21b20cbc064835b06b226bc3a88a1c8217057c03982550a860a540fc8243065e0d645d08c1b21f20d6c4d78fe902861d445098a1d021607cc9754243852a43620afc07304aa150c14a81f90c124bd41b8912f01aa1a0434b815f041a090c19790d884870bd41c1876f0eda1d6c3b1832506460514121820b05c2063c8154255852a01cc12a82b705560c3c1b3825482bf03540af8083010229cc3138ff28557095415b807305560a540fc82d705bb0d9c4ee42d78cd20cbc3448c1b06ce278c7ea88131022205c3c5877d0ee21a8c1c184fb0aaa1274216907c856f095414a90d484ab150c14a807315022a744f58255240e472c9758a910caa279c23885e11f4a2a54203810b262a0354515425584aa0aae2a18fe884ab0a541b88a2b150227ac12a86d30bc201cc2a18a9d0d663e9454a8407262a279c60d80c915222a04182810a84ab17840398543052a2a7419786890c121b64816912f0caa279c51585f317d619042389315080e2a520fcc543056e472c32b92eb240e07e414a82e300e60dfc1558a211416287419784fd04aa26bc1268c1b2132134c1248d9e84ab150c975920701aa4c3c5828255222644f46f342ab86fe150c15b91ed25d6481c0fc829505c601cc30486b305ca0d645488a2b153a13f406a82dd261e2c1476f832f04aa0a7c16b9113227a231c6bd82ab18790dfe1b382b7240e07e414a807317420d6c4f489e105d319a427e82f2856f0dc40fc82950a8601cc60d90d905d20dfc15b8ba102863fa40f9810b14250dfe26390d906ce0d6c187c66917422f5c179cfff1fad0ba60fc829521b207e414a8c1b05e60d9c1ad82e913b90bce0fc829518360dc41798305828607ca174c07306060dfc1b88543089a1acc1b3835b20e219a44f089a910ce204434c82e905ce1df493b90970b3613ec28183ed093a032495d84f315f6134c12681e5028632ba179c0730d120dec2a1829518361acc15b89eb135e282c44382f50d3203242e38a1d10d617cc126847f06460ecc2c442b786b20b9451541f3a1be07a40f981c0819319fc2e3849d019107e637185430972192435f41af8d2e2cfa039c54300e644bc371854300e64bd432a80d525b60c3c53d8a6d1e2e298c15b810b89fa3f6c29487b31e221e843de92ef21ed01ce18785430c121acc03981af0816122c2f38f991702089c371829514f20bcc903869903f2111c51485f314f60ecc4828e73093a29d427984fb02150bce5148a790be629ec5c083b30bce102c2228a6d120a13f40858e7314e9089e7cc860926b61b7c7c88289219506be9be81af044e150c1878a63205e0bca113c30f14c61b4c1878543044d0bce7f48a70844f3fa453885291c3d06be2a1830f0c123c0c25c8a5f06b22762039c6090d2e01cc2f185a9274e164a039c543205a1b8c187822714c629ec34b8a750abe19ac0d78a7100e60f1c5cf83cf214612748e784ef0c4206043ec4073a5d60dbc1878a5f14da3f6c03987b305de0c1417942278a8640b4371830f206629b45c083cb07663e6406892eb03e629ec1b78a5f265e0d5c520886524e229d47438a7121ee1e7433587f9044d0c3e14a8367060f0d6c4e443058efa089e34b868709fa1d94351859b06523df413c8316835f150c8a1902d0d2e1acc20a92cb03e606bc5ab85b70c42186c49183cb1efa089c43942d38cfe21942b442b788e229c214ad18b0523195c1b7819f069d092689e9124848b17f432c42419cce1d5c8554209a0e64e220ffd17b1fad066645c835b113d05de80081c882e33d0c7308752826f13c4327849d268e405a096cd4f163a33ca090c19311de1da414a405da4fe01741d8410d8426149a047c09b011d03d607f821c80cf))) (q (q (ReplayFast.packedGroup 6 0x24074805119f603cc008844b0e3e1e140aa84888227001400b8e1700aa383c027800901d2014c6d2805119f603cc022802100de044c660803702ce05543cb8265047235fa0aac52f1c41044e00280171c2e015470783df009e00240288cfb002205540898e0b096a2ec20aac0e909121e4c3ca870f0e0e474c9128d2b037a3102089c4231c4103ce00280171e1e23740298da500a233ec036806f067e2d2a008c005002e01540278009001b385c2288e0e800b005c002800d00223c3c4924011801a005c008820e808f256444c824d11b9008e7878964801b003401183671115008e00280170046240c390806f00e24cbc3978047122a07e449040478e424cbc0368055009e01c4186853b1e9a142c0ed8853108a213c1de8fd2804701bc00b8071265e1cbc35c800500da0154029804f00a2008c3f38f4d02aa404c07981db1092213c2b382351c62341c6d583b7042a214c2b08409104e131c33486850226011c0bc4235809e002402a84511c71076e0278055202600240288add03a61144681415580da3d3400b804f00a22464420852b0dd5008e00b800503b6008c490815503f32104462806d00a201bc197814f067e33c20aac36f0b1d008e00b800500de01c4997872f03b6008c792806b02aa0dc417641558b364cbc0aa8be712a90556997859b02aa20e4466878111a90556027800900da0154037833f02a9076e027800900da0154037892f122a0cfc4648155865e07e2011c06f00e24cbc39786b30d52013c004806b00aa014c00e802300a210740aa892f122a27bc494892d0cd210142ee852d1faa204c40592b71e220a3c28986111772075417683711089055699786b9009e01540288155121623fc48089070d0e0c341de8d031c62076c41f81ed168e404c2aa88e683b7053c4614155803a008c20e932f00aa055448c893d077a120c71841558bfa4cbc3598fd11f9e3edc49089550c6e19bc3da85f10dfe2b8c4a64005801a005c0368055009e01440388449173617fc79793630b3619d4201841502aa076c997853d0a862304285800504fe300c802400580da01c4285844d009e002402a805113de24bc494892d108a19a49de82131ce22b743fd8cdd1aba03a493b83350009076e797806d00d6013c028806f00e2258448889450cd23f4429688c11faa24d4405853f1e2221645df851282ab013c02a85ff0cea2e6c787806d00aa014403889650a7a150c460850b1266401c42b400d802e013c02a800d173617fc79793630cea100c20a8f0f02aa257c8588683103a3bac4a1806d009e01445a388c10fba3034499818f0a7e265c42b41559e5e013c02a84490b364d8c20a8f0f0bfe055485886830cd2207c40e877d0de21a840ed8b47210e21b20edc3291dba0ccc1ad88ad26ca23b20aac94112163b7436386c90d02234a006c0171e1e0032008c0171e1d003600b804f0012014c02881db1032208440f881d0efa00440bc8155001a08d42288d071b560c8446e423580aa014c0288b5111b9003634187cd0bea1aac00b804f00120154029805100de01c411a800d0b3616bc5fd85fb0dd2094c22883e91812369c5a8826911a220a42eb824284a7015402980511c62341c6d584c9175100362fa86ab00aa014c0288aeb0b2a21f44a3855f0bae00341218d07127e36aa121c04f00120154029804500a203a4228844f1a06369c5a8833b02d60ad412942358faa1aac00b804f00120154029806f00e215fc2d78243046a0a34718844f00aa014c010806f0bbe08ec0eb92b7054e2292146c4510b0236aa11ac23521a5090e2ce87e9046b11447244155802e05e40aa895e8023005c008820f92be083c0bcc055009e05e4004420f865e2372008c01722ea00444aa8669041e0cbc46a420f8bc617d4027800900d6015430a81f90b3618c431486012545004600b804f00120154008815502f328340fc41558652220c1b0836911e64d940b840118bc6206440f877d10421f5400b804f001201ac037866902aa0044158820f05da166c00382b30b0d05562fa86150b36083a008c0171fce1a2c2f191750ad6013c0048051041e166c3e590d317f6161c22881791a0e4dfc19082351b06486c71480110eea0e72008c7250e8600440aa4235846a1cf43b5420f80d60154029806f0c622ed45f082bf05d907e66fd84511be9076e1468924802f076c35c80170dc904361ad86c7172a23b200bc017021a01b4035853b043a14cc36a80710a16187a086c0170daa4cbc0ed8053008a01441218a0d021a15040fc882d12aa250449788d9124214ac34883bd162239a49a988e7090e121412387b50f6e13fc37d87d5102a1eec3ff903b0b4d07e600b81db048604342a086d5141a4cbc0298051041e2c4419781f9051b0d9c438420f94d6232446288d5119a0ef427e852b11cd043636a8a0d021a214c420805300a220e419781f916210436036806b043a007c00e804f00a201bc10781b7051a2fa419f810c851b007400f806d00d608740278051041e06dc760828d00de01b41a0804f00a228fc96c428d80da01ac10e804f00a214ac644424383b61ae400b86d500da01ac02780510a7a150c797821d168e090c644884484871ae45a3806d00d60874121827f90a620fc7e888488487013c0288c88844f057c96c41db802e089c2da86e503b601b403580710daa) (ReplayFast.packedGroup 6 0x3a1c451401d80de01b4007834100221b0c372805500a60d940b8889d0d0619a40af90251b3637d4350859b0b021654458401780da013c02881cd22be265a009c06d00a6014403786e5067e303a007c00f0022191c007801101c20d9c43481251105003e008806b00164204964806f17d20d0c3619041039a003c04486e500a6013c02880091a62001c6d88d1101221c448ea400f8d8601b403786e5001d002e00886c3000a01b4010800b0026005c02e801d0916007c02281ab033e0bdc8af854b008e43f43108f40808f2c9c6b6404591f601a4295915b11d9007e002800b0026005c02e801d003e00440c7806b00aa014c03786250b2a0bb4023881b0089011e002802100de10cc8468143047e4da2022c8fb00d2279c8ad810c803f002c009801700ba179c00e40178026002c00b889f035622b42958529117239fc45140178b6a002c009801d1e5e0044361800500da0084027805100de08e400b81ab033e457c2a585eb06ca221c4a8885704622dca00ecb47035623ec29788e28027004c002801d1e1e186c33c401d808a0042009c35706b22182007c33f15ed002e00e819f0342002c0c78011001e004c476835b1285004e00988fb0dee1ec445f401386b616c428b87b7126614fc009400f801600740fb801f0bca0014036806f0cf20d0400786271e9d007600e800b031e00443618053008e212409b884f0d8e207437b8eeb10ae144c33b84070bda20fa023c1ab107a0d64419401f80da01ac8fe401d80da01ac0e6821d039a0044361804f00a200740d58377191100760e6800b00da01ac0378071165601bc03581cd00a201b4027807117ba1adc00886c3000a152c22e89230dd5002e005801d00a2013c5c3401d8156002e036806b0016387c0ef821c8017002c00886c3003a21240d583771c3d0076005818f002204bc31e907f0b6a215a005c18f0022015402881a1033e002c03488ed09e2145c474400b8342063c00e800a80274ea4009401d9e8e20940088005003a1b1c49e801f1ca100767a388250ece1edc771400b80220014029804f00a2007402280471e1e36b46868c9b1ad205a40058344808f004434782f50b7101161ad85e8803b0d6443b401386b62492008c0110026001400e895b003f015402986210b290076008896100260014372861b0c420084037867700ba222c11c88bd0af60ccc7fb895280230044009801d0dc6005a00ec6e3000a1884023867f000a01b4035802100de01c48ad8143003a006c24a833f156a12fa00ec06d00d6007c00e821d036e0112023c6e300da007c00e91e922f22c5c3298541008b042c3774011802601b4037802300224cbc002806d00aa014c027805100de189c3718337008a256446e88b9008e22644af929505e2362c6708d930cda2e943ac8075092e132c36a86d3253a24ca022c06f00da0cdc3718343000a01ac0388045092a095410e80bb017a03861b38862817b013c028822681770d9c4194045800a122c008915906ca22b4453888d165a2182011c33f26c900461b68010802f066400b835711f5005e1b281988027004c02a804f004616dc7e38017000a1204245801b1e1e013c0048051121e24cc4a18b4710ae3f6c6878f1103a63cf2011c017265e013c004806d00d60154029804500a24df4492882f12b2008c42b80bb017a087446e821316fa33746ae824b048e051c0a586e680474cbc4ac805500a61f9c49983bd1b4e011c1b88e0e802f4cbc0278009000a1204035805500a6014403880171f8e1c8434c849d092a20ac3f384fb004636bc6878e390aae1f043df877d1dd61bc481d80e101d2247449085830b022fea074c4531ed2144c31c863d03aa213c42985810d3d0386036806b00de01c449e8941126e160c334901c80471ae4027800900da01ac028806f00e214ac2b38919017e224477a91611656265a00bc017265e00140368071125a142c0118f2f122a0384295892922b2456c474835f1151038620f804f00120154029804500a201bc6d78d0f1c722e5c72683bb076e1894282816d000e38ac07382671291008e00b800500d601c424a89ef003614bc0748844802f001403684c7004647a400b4023898e001403691e90a560014036805500a2008c6818d0b0aa23b6466e80e1265e0014036806b00e2125408992b922bd008e29586b9265e001403580710046132472780f3092a044c8ac915b02aa0ef4478415591ca0d7c4534113927a0ef448c40f38a6e3cbc5a3402380aa014471a855109fa38ec011900481c3150c8af40238156214c29d8940802f01540288b8a8027005c4a28f0f12ca14ac002848100da008c0708935093a004c4b080f309f6418446f88bd23d64caa079c93512c219a429580130b36015426d855712221f043df83af0efa3bac5d1869f0c7a3da2070c005002e251478789650a56015471c80511a1e120426384c91ca2136c2a28f2f1221008e295806d00e2258401189350a164e0a011c06f00e2004c2d7860f0dd1004e02a805300262e5c4ad40178046001400b848b12220384036806f00d601c429c88590a5e03a6027800500da01448af86ea81c33fa400bc00500d601c424a937912fe06ac036806f00d601c442c804f00a208741bb8afc802303842df865e800b001400b81130022050c660401182260c0c00280171c2e015470783df009e)) (q (ReplayFast.packedGroup 6 0x9547ec8a5d065e127400280d084ab125c32284f3000a0514068878704a905a6069816884870994125853d0a6609a41218a8884d3092c299853d04ca0ac40c8d071102e1dc440a86f310163c44408877d10261e2c24e86690a5e177410982430ab22a1427d84070a2606441b28a4320fa296c1ca832f24ee10c417592e684cb092c96d852f0bba1ae44c89071102620443c5875b0efa099429e85331316263c24e84831f1a48fc27d839520fa0d72132d2db132219a434c86b31306425c1b284fb12fa12742e384f305de11b2125c24b21e9094e25293270009092e125807504a63f4486a42538a5e2a4c4c784fd203241c2125c01b21aa19a427e9071048e20443be909714b5090e29793890f7e0d9c9de89e282cb0594897853b1e1e090a0b2c25304960594787826514be0cbc263823320c613f482c8e0084cb264c52f814f098e13f41098d6720de337212ac3331479094e1258f0f1539092e35c80750485091e33484fd1f7d090e12190d51539090e06182431fa20592121c165152a0ba452e416582ca3c3c0614211865e38120b2c165151e14bc96d86dd1f8e26445498a89277a1e920b2d0f525b61b747e386690bba14bc83888131022202c3c5877d1e2205944c18365131e262c84b897d1fb24c0c79a4165a0e2205c3b888150de620443be852f0cd24e241098a5b0ab60cbc93b8481251e0e0a0aec15d20de058c0b0865b097e12f4016808320b9030e03a8a95153a14a4061801b1326059454884fd1ef23f6a0b2c01b153a1acc24e86991f8e14f452f832f01a219fc2e3806f05f61ea417c83c90042034c14f892316ad034619c8e02818701d454a8a9d01862a4496d89930d321274545841f178a14a420393890f861f043df878f0eb61df4775850f0a2618e43228a5f212e1e1c27d814503aa13d41d984568187107c5e28a8b015b14a43d74075883e240c9db80d100ea14cc9be8993153a2a445e2868709fa02b452282131cca415c2ae40ada76e2f145488a9d11f22a2c4818993093e1acc181867f0286456c465838f0f5a030c16f8a5f0a16471c0a78165031a335c6758cab19fe084419883b515f501d67a585c3015a306c0a1849f0cfe232c8ad8f4b00ea2cc405d82f9046e1a64124831a81a3435435c93b7093e240c12180d115061a6491a80bb1835034648193b7048641c440a86f30a5e091c27d80d127122632123c6691f7d090e83888150de619a429784fd1f7e3dc44c5423f81463a1a11ac2350b6a28aa11ac367135108c601d859e845b13ec7df422782fa3d3210acaa122bd007600e8d46841f2c1c1c085550a4d024e0498299052e4daa0fcce932711076e0be915e836b30140af8eee81970f3c06541b18b96171407e85c082a314ac3348150835b3f6c7fa8e6681a314cc0684005800a0b4a0ccc00517a1065e00288b682f300140d84169800a158a0b3c00517a9057e002888082ab00145d54127800a049a057c005015d025e0028096829700145d64147800a0aea09bc00516b104be0028b22824b00145654123800a0e92089c0050a210436002856e821700140da40f3800a0a4a074c0050f910106002804081c300141df40bd800a299205dc005112502ae00288888137001443c4089800a1cb2043c005100d01d6002887480e30014437406f800a21aa036c00510c901ae002885e80d30014719405b800a016a032c00510b90176002885480ab00144284053800a212a01dc005007501460028842809f00143f24045800a20da018c0050fe500860028030802f00140434013800a004c00b86d50da2175442e8ec0802f0bdc35980170b8e17f400b8f030bce426c3599365254217047cc90cf0baa0bdc33f8021250a0f442cc859104f24382010c5e70baa4a8474d906b0042001417b885d094615b4418822d0622072a010c0050bce4a842e08f99219e0f5c835824905ee026c24f885d09460e944cd822d16b6247a00fcaff1b9d00766038df8802f1a64459913d224a4d92009c2f70d66004c00b86990b8d004e00285fd05ee19fc2f386b30c5618bc1ff8493002645cc34c88430fa221342d0856d116a10e42538665072211f400e88cf062e166475b401d800a0a2c82c8a650395004e00285fd1f22179c315862f07fe1acc00987c51efe3d5485b87fd234619548998665003e47741d381b5006206b45fe4013800a17f42f3862b0c5e0ffc24982f70cfe0dbc0098e9f003a007c53284c123b9007e00282f71d6a0c5c142813d16190076124941b1d69004e00286551e4221440094017800a0bdc7f685fd0bce005c8a5835304b24a9c58a85d3253201cc18b828105da2c348ce921b0c51005e00b867f0bce17f4359834b0cca19342b6840d003a1a5c1c68123028626b200ec6b30bfa179c1a5856d081a199417b8fed000a179c95392991d6a0c5c08b828100620bb4586823700fe2bba00bc7c525c64bfc009c5e70d66151c5a7892710361acc32682a100ca4d6c1fa8f910bce004c34b87f680270bdc33f86b31f6a01cc58a4011950e3562007c5fd0ad9002e7278ed91c7500162da800480133a543624005801e007445c801100161b0c002806d00aa013c028806f066e237419586e512be004c00480171a4a33c46fa866d024a215c088809111f6065c1b5873511321ca42fb857518150076005800f003a0d94295852f115a) (ReplayFast.packedGroup 6 0x49e73b822d1512049c560422d9fae204c3c5852f0bba3cd41ca822d0979051e1038e77028e3f5c4058e6304a5051e103852f1cee1ad433386350cde19c45f9824f02e213ec17d82f9028e06a4364812510464d0c55c425390321ec453341278a66049c1294207893a0a1423a8207075e0a2c4fa836114fd0a562998126851716940b8836913e90a1633f817106d20a148aa89f4850b19fc4da42078d6a127423a88cb22ce2cc491a8525049e06a40d58285136a00ec53f8361040d0a1654f8ab10076094e1af8170849f167c5f941858426061209ac53b0269090e1ca83e526a108ee2948f511fb108867288e47084638b20e0c6011651033e99e917704ae0f32053c19d019e029a0d8c6911675065676887692329061617a8499032619f439c8e7882ef06540bb417f828612f20abc3ff020e005a0a0c0250469049e34c928b04a5045e194837d0a4d042e0dc80a481fb182c76540bd96d633b2052c2f7275902766918c8103aa33b204bc3e924d5023e8db82c121fe193486f4037802e0cdc1ed8303006d007e00f8d3e810f0adc57640858c1a023a03ec5b514ea01561b381d6808f0c5c1458b2e8047010c17b867f008e18c402a802302824da482d84bd012e004c402402385ee010c02386310046021403e808711b501560a18054810f005c05e8c1880ab0bdc75a8043008e18c446d9124808f050c17b80471fda0bdc75a833100a9011e17b9369008e0d4c14e8bd90381011e17b8eb50662011c85d8055a54e0cfa023c67f008e416c17b8054808f0bdc023805586620bdc8928eb4808f0d2c17b804311fa0d345b240438086011a029c0e7137d010e02a804905ee4e940298eef07fe011c08381b5275a010c18b40478006011c19a809680ab041c8af8e9b0689014635b8fa901fa1af415d4049800607ca021c2850485003e0a18cc88007003c17b80030da6420402181b92759010e00780030da63b0415185d323464204368861b0c420bdc7f686970caa004c0238335008606c402492611cb641f2024caa10092008408b809d067e3ad2024cb67092a01f40288b2e80870a544708ae51542010a001d2e30286003c17b8eb525424da47f680490d2e195402392a300061b5c9378ec12346174c1518eef24360e4c0d180208007003c17b8eb5219e4a847f6804916c6011c34b85fd00260cd424a880f05ee3ad49b4828303462ce4001820b046e0082024c04905ee17f400986b706a617140298eef0cc60ffc57b92a1017a0702024c2f7054e4eb409e915e801f0bdc00983350cfe1adc2b4805500ba019425080871e42029400785cd0ae601240dc84bc814b117405240498d6e19fc17b856900ca004c02a805d010e01241718af72542050c41d410986ce2822024c2f71fda1adc33f856900ba01940098055010e050c9b48049000d021e33f85690942248c05289f90286426424790591075015602a84ab1e42021c085861b0a3a003a023c2f70cfe0c3c02381430675027608b824f05063ad2029c2f702120cc45f4405184164232023c2f70cfe020403d81f3013a174c15182a1053a0144029869b008e055c0bf834b165e2fa4777921b068a06140c481270e8a0e4c92c84e7040505fe0ab82f70cfe014434d82a30542014c14e85d300f605a41109055062e060c024817e8443055c34d85d300f6020433f818921c24a8c0bfceef24361d141c984e72609011e17b867f013a014434d82a30542014c14e85d303e601ec040817f21020d140c490e125463bbc90d81a300420e4c273804682ff40fc04ed3a5013a0de4760409d85ee0d4c0f98081066a1adc94b8b2f044204f43008eb5031205fc04e82db0b9a10d40e5409da4d2027419e84f084433b0416182211d324ca411d4345827a41521a0c1431d6a063419dc2f712e504be2e982a3054204ba19ac2f70257050c0954331850e22ea095ceb527ce4da2024c1090ea900de024803702550cae660830b1afd09a60bf8268864b050c2f383af1e822dbc23e8621267200c2190c66106230ce4702430f893a1f42186c811103e408a182cdd906f6380a175c19f038d06560ca8c1085d31bac1e28e2085c3179c1fc840117c9003e359800e801b003464740f38bfa03ca16bc4fd26ee399a169c66902a218cc2cd8f410bbd0b462cc92830b250aee06e85ff0b81094e35a8252835f180c0d7414b85f6052a07dc47301f50a9e1b782a6811f199404740c78d66031a0d8c5d10361030e35b80c2856f197456d40cb819645fa13dc36d04f50aae325891e824f0d2c09340fb81f6225a153d06903c242da0adc19502b50a5e6f68e1d0d3a389a0b0c6511f0d056e1a782ff209d047e0ad81610952047c3e8429388ce0b440d8845e851f368467a83211bd10a3657c91da84ff09948f2426988b219fc324827d1ff6308c8f5802b1d9109963848779244109560b9803707d25032125c4e10b8d090e0c18016841700bc28d403988760fdc0818039106903ce7f685e701e506462ea8376801314bc00486351f7d05e682687dc82d323840bc4165975e41bc800913081b7082c10280f901b5030e25182ff0ad101d696a801c804f0a8c0d38350804b00943718164804b030c86a9071102a1bcc4058f1110221d6c125824304ca14bc15880750322084c2ad82550902009c012816884ab1a6410986b30ab6156424084fb0826)))) (q (q (ReplayFast.packedGroup 6 0x94646591f28183094406086d10dae0c5c97183391bd90c5e971841c84a3030436886d70d32195c32483bf062e031c08f8f0d010201ec1aa8be904a10c5e1df80c10da21b5c34b8657181e3a6418b8390877f030436883a786724a8474d8022872310746f640c182ba1a6432480c10da60dbc1c884fd079e084c0a78d6d018e34421c8ce4f04924d9420e8e06818317f40ae86970d32195c060801b033e4b8c85983550672107421985c5054613f406d8dff067744f416f91f305da16b2060c15d01820f3c109814f06750306086815d0d2e13f41c883a7077e158435684990e060e0497284d30182368a1c8c15d0d32053c1c8906f1c350e46684824926ca1074676433b8c9233dc0638d5482bb1a5c34c833b07224b8c0ae83ee87231a6419d837f86fe0d8c183433b8d320cec1b5c36706ca26ea19dc3670d2e1a64971896f02bb05741ff8367139d057697284d3042605741c883ed049a0cec1a8c143014905760ae801313dd057629792e509a6084c0e6836702ba0cbc1b58351067608cc82c8d9486d74b944d54351849a281a19dc33b1a6d05761b3815d14110cee3698d3882bb07345528367042605740a7833b0dae1b4c688433ba102042c66a42dd8bf6178c33d85791e5609e495585aa82f314ac7b887bf1dd61bc40bc41518a5612647b487b30f42054487b832d14dd04be16e833a80ff04bc03f81830a1507566988d1103aa3282097c4b506d6060c0dc850b07e604e4224812f06a1112e04d829286d7050c225910f227a0bb41b582928897443c225836f0891112e0c181f3182d11260a182928083179c0a19099008219740a580b30c2619940e4438b8b8a172c1c58b9886f30ddc40d8378888f146405d41478b6a051a064c5b5019100562da8014888b16d452a443d8b6a289221ac5b515a510ce2da8a56886316d45a2442f8b6a291a216c5b523e910ae2da86ee884716d451b44218b6a4ab220ec5b5252910562da90f2882716d47ce440d8b6a3e92202c5b514f1100e2da8a5e880316d453843ff8b6a29b21fbc5b514650fd62da8a2687df16d44cc43ed8b6a28c21f5c5b515150f9e2da898887cb16d456b43e38b6a28821eec5b5155d0f562da8abe87a316d456443cf8b6a26921e6c5b515390f2e2da8a90878f16d452243c58b6a23e21e1c5b511e90f062da8ad0877f16d44ce43bb8b6a2a521dcc5b515850ede2da8ace876b16d451443a98b6a29a21d3c5b513450e962da8ad8873f16d453d439d8b6a28e21cdc5b515790e662da8a2e872b16d451d43918b6a2b1a1c6c5b515650e1e2da8ab6870b16d452043838b6a29621c0c5b513010dfe2da8a4e86d316d452943618b6a27121afc5b515450d762da8a2c869b16d455443458b6a298a19ec5b514910cee2da8a80866f16d455643358b6a27da198c5b5135d0c362da8a12860f16d450542ff8b6a2802171c5b512ed0b6e2da89ea85af16d450e42d58b6a2b32169c5b514690b0e2da8aba858316d455542bb8b6a2a6215bc5b515a902be0768f6a808b011417e80af06aa106420d82ff00410a9e0f68e9a84d724ac05b4243a0020712118c5b5255d07fe33f81430f5a07120e9c27704d62eca092c5b506ce2692060c5b512f101568618c7e801316d4004815d0d3227641ad89c9093a17541b289b2801316d44ec81d313b604944e48055139e03044e88e77139a206440e86f12076075c1af89b3094a41840a184fb16de00244e541d38b6a04944e489d903a60d7c4d9867f00aa273c06089d1094a1ad42978e77139625fc7ee9061035208c20e9c055139e030408d89d0824b01544e780c113a21294092881d0de2074c82489ca83a716d44ec907113ad049602a89cf018227444ed86c713aa14c440c89cc818316d44ec852b13b60304405903b03ae01544e7849d024a273454d89cb1dba1b1c98889d4818316d44ec852b1cc60302092c5b513b214ac7b68eed1de2177c4e5927114ee275c186877d203901562da89db13b201544e8852b0eba275a02ac9db03a616d435a868d098e276402a85ff082a480c0d581a9034a27241af86c9136620740a186f12076075c2f1890d024a15b4111813683a716d44ec852f13964564183415d83a627440ae89d683a716d44e789d903fe272c0e989cd05a6275a0ffc5b513b23f444eb41d3939e275c2da801b12d2276429582d706b626cc00989c882bb16d44e784fd13b205744e5852f048e41c44e6881500361bcc7b8896882bb057445089cc82bb05742da8e87093e27648ac81a913920d7c4d9867f00763a7a0aec5b5139e27644eb8247139613f44ea87ab1fca075a02ac5b5093e27344e789d902ba276c0e989cb1d0e45647f281a9139201544eb835f09fa26cc3d5867f00763a7c4ea41d38b6a0a9c4ec415d939e273436181ff0bea3eec4b4854d104240c43c789cb02ba13447d181d31a1907fe0d081ff0a4627320ffc5b513b217d47dd882110461e2c3c786f3093e4de44e5852f03fe177479a917d1f4610bc33383b904850a9e12389d6854319fc0a1803109850a4e2da8c1a851705ec10042438116090a142c4fd212e200c48d425389fa1a1c3d18801166e1332116c29305a9045e08b929a840f060443f41478dca1a6498e41278d72081c29781270d86051c7844009890617d40044127840e026c093867102e20a5454f83611445) (q (ReplayFast.packedGroup 6 0x4bc426381cd002e0a0c19483390606010c0a189f919820bbc6bf888f055224ec00486cd0056104a092d16100cb062c03292a1043901960328a150c62092410d850700d50196043818b03e64a842fe80650439017e083805e810f062c19c867f010e2854950910f03e610b499b833f0da609f489e92b50286473c00d8ec508e9032e17f82e50ea1030e015839a810f0ce495082a7031608740e693370492131c82c82830286021a05ec2310775021e6648d111b0e0c2c4474073805600241ac840280cb2dec1244061a542125202fc10501f2287a02ec49d0195007e2d4807304f248a2001c42105c6007c0018001028617540328ec10daa0294011401f86c60e02001c0bd079e0464000867f0026050c17b85d526ca0294187800300ba092495092a307de1044171801f09fa0ab4623403d82fa021a015c02b00be00f40b1405f86ca04940a8814f024e00f60a8812500560d941b38179007a05c40a789bd20e2204440588150eb63c443798fdb06d61f3c4b38f631f063dc49c48fcd031e125c32284fb13724a7c03089a700122704197908a807b00ac9718179000204941b3803d12ea25c43349071032e202c3e9896e807b05e4297802b000217540928367042600f45089071102a1bcc814849d140500f6109852f0056175424b867f0d6e0d9c7c1823b0f6e120c40a9071007a27fc0eb8143018601942f1805f046e02220bcc02b0002054409286b706ca0d9c4db89f113ea0bdc971866912da171c4f784fd02f105460158151002600ac0a8816385ee07cc0a193ad0045057689284be82a30494015836506ce26f4295815112ce084c0ae81f31ca213942a5415d82e2057407989a682bb0ac49cf938d09ae2d3418286d5042200220a8c36500560d9c09289bd0a5605c40048339065e05441b78de882a307cc702414f8a5e10ba095c53d08f5049e092836506ce26f44db90a9138d049604d802a823f2d246b5402b823e0d6c1b389b50cfe050c092852b13c61ad424f852f025e179c818802b26f22dbc127936921fa088c0e84125823e0d6c1b389ed024a2f2409389e10eba4352093c11f06b60d9c4f689b5268213ec4f486690d0612b4813412586b60d9c4da8143023e27b48ad84fb024a046c093822b12d504968ad84fb13c21a34823842b034207fa08fc36706b604944b58213025627740a0852f0412277c2978025276e2f249de87bf0ab2047c5eb412b86b60d9c092896b04261acc4da867f028604ac5e4852b273e053c34c85c720b645840a5414f92d627840048aa5029e464c687842d19e904ae8ad802b0255049686a835b024a04bc95c815d02a21a642a087e70cd226d41b38bc9001214ac192849d0bbe339435d415182ba0d6c092812f25720d9c5e4815113c105761ad801b06ce277a092c36706b6049448189e2824b04941ad836713d219a47ea880b1e2214b4203835b06ce1f7487a81410d3215040ae801b13bd05764058f1110261e3c20384830bf23da42b28454824b26d41ad84fb024a43543348fd510221df484b801b1f1a296a092c903152613ec0b18125276e05720b1c89502bb19a41798a5c824b240c54282471519047e1b992068233000484d410982120f4208bc10d16f64b8c1b5410d96f60dfc97183cb01df0d6418340db96f610541ff83a92572399c27e84010ff212643ce84cd065a0ecc2028697246649c42cd807d0ce60022066c31d1a9903061ac83e2817b00541c0406d8b520b72024c229093e12fc8ad811903320c02023c2fb05f201b41c4812280573a1c0d4803a803b0c4c53e4001803a0024000802b02ba13f41b3839e805700ac72786d71c3900ae36886d31c350006023801d0d32012400083e70492418c9b28213083a352a000c6990092011c16f913d00020924831802b0dae06ac0224001808e012400e8699017a41bc16f913d0d2e1acc124906300561b5c0608b4315fa49a40008b530bce0ba4297852b14c103064c293650a560c8205ec69920de0b7c89e86970a8e3c9c12f82ed01ba4494831800701de2942024c047003a002427d815d0d2e1d1c00d8367009102067a0807c8093101420083a9093214043c688eb0ebe0d12023c69904921b4c368801d26ca02048318049083a011a040c6d30d9e1b4434c86570036067c85983550b8a0a8c19d80da80930d9c004401d82ba1a6406083170522007427d8249227a0b7c837906326ca00ac369810d0092053c4c38ced031e28fc29584cf1fde22ba024c661008f2da46a386271bf2154c701402b9e4e0bb473e401d85220c5c0ae801d0da6011c0158f1c808f0074369829102ba011c27e832f074e3802023c12512e900ae369815d0d3219240bd811f02c6460482a8081005608e47e2830902e1007632b801d019a0d3a00ec01d062e47b411780490c4e0ce408b401d8cae3fb418b8291077e02f40d181a7021a030434b83f3008e0074119810b04be0a3c2958af2808f1a5c34c86550cae0ce48678ec107ae468c83485c50b96174c0108393009218b48ee8577008d007634b801d2346098200ec31702ba1a5c34c8c0f003a012410743f385220c5c95387c51e9a189c11740bd8cae0d3a00ec339166a00748c180bc877f1a6432b8649018e047c8c08f0d010201ec85982ed16d10c5e36886d70d2e1a6432a86571fda468c1a78b8304c2303c12490610671) (ReplayFast.packedGroup 6 0x1be00180a3276e1004109839f019a0374369806f0baa004c24e834501760ffa037c00304260e7c3598403032603c41a288ef0a5202ec3dc8f1107fe1cec3de85c703b2156c03780b909020412078c40b1f32179c42340dd8006028c109839f240e0ffc27e8d5520c6386a066c67f00061004109839f0c121acc29e86d50da20ffc27e80bb068a102c009848b0bce1104201814b101a12cc0c98d26817712642948f831d2640a2051c0a300e70d0c03940a3806e00ac20183a90002000c10985fd01461b6c8338009076a0b9405f8007058e4e3463640a38006000410980a3073e1004004805505720e143a680130baa3bac1a284971fb1028e1da836d00d642ec1c240878a5207e4360406b86c6002202ac003017e0ac4181833300d6015426b90dd01ba319202ac0551a8501ae00180bf05622fe403592a92186351a035c4d721ba4e6202dc03703e501361b1830c806f112c01b86990cae192424f85fd0286456c46584c300d63fe418d81ff0416016c11b82230cb21a9a01bc0370d66127c33d85690896127c05d82f90286480c486805a80934a940e140478b8603ec0ae40378896050c01b849f0cfe130a01bc49f0176480c24f86b30cfe15a417c8037275e050c8ad8a15062900de2fe86b3093e02ec024856d0cfe15a402380c5246a0be41819171006e248c30e89030286016c8ad81a92516059400188cb0f5a092416f913d0daa245c09a87f104ba0b640a7812d126227944cf8ae7163100de0d485fd1e363dfc0f780490286456c24f85d51efe17f436c853b06e61acc33f856905f60be401083a300063c6c77b8047018a45c418187ad04920b7c89e8917026a1254135825d041601345738087006e2bac57d408783a609bc5aa40498d66127c33f8569008e031417d82f90bfa171405180210746021c0248ef724a1012602486b3093e19fc2b482fb05f2028c01083a3008e0c0c9db89030286456c14a928b0006081c124912905be44f436a8917026a125412e92d7029e04b4026899f07162b9c13b8b18810f1acc24f867f0ad2011c062804905f60be4051802107461754152849f0d6619fc2b482fb0176175496e808722b614cc89e85ae8093028c359849f0cfe15a417d82f90176175418185fd0b3249f48b88591057a4b7416682cf0006021c8c28f550286012485787ad0c42053c892812d18f2279448b80f125ae09cc57d83df0199011e023823f048904c62a08b0f051500660988019028e0542098c1310032000c10c8151263a05c432a9061067204546f54153822207cc00b8ded02d6440c0a9808d0e4e310438d81bf082e33020a3c003028e4bc20b8c07f263a142c1fc823c803300640a8c1f31c490066712813117a603e40e6910f0032188470f81711c3500660e6813117a603e4887821d010605440c184631c3e386c67b8e231bd632fc34e80191c1a2c0c0b8c54f1c29059e11780990c3608b2028c61b00a105767d48bc2829f268465940898d6e10b42a391a3011104c64c382050005042e24982c8802b0bdc33f830e800700ac21080150702000c0f990410216008a092c4e50525044e0158331024a0bdc0cf8341022504961ce812507ee1d1c0a78394824b0e741fa819f02620fb40ae839500360dbc17e8e67035a20043fc835d0f9a1e7487b83b308461f7c092415d873a053e09883ed07ea0ed433684fd0f8d04c6047836307e904ae2a88e04824b0fd419885eb21420b4a08ecaf306d10456015841c8213053c09241058c1204aa080c3fd05c103f61b680fc81db07343f540af8d262faa04bc1ab0a41017629e805c811f19fc17b849d2132050c4fc815c810f147c0db406b8d3244f2029c6830d1a042201bc97b19690036006802b17de025c6ac837d1bda01ac02981bd006e023c991811d010d023e5f781a51ff6021e210808f15f9014e04b81cb0286014a035c0530286330400680971ab20df46f68e2103960404043806b0ae1021e7108053039a003404b8d5906fa37b41438303010602bc67d81f1010d02be44785531c2e0ff41f88e1d0992383a04bc09703c2389204bc00d00a606e40828e9b06263c4c75a4053812e06e40294097801a35641be8ded050e403c029c293006f003401580370722003401b91a300560a1c11c832b06c24a4c08084112546179c03886bc806f415485d8ebf004500360578007006e3104076803502ce2e3c6ac80171c3a06245f78e9b176e03e470b8059191e014c38487050e1a1c1c387879b1c4a04c4226800d02e2095404b8cc119f60454916417197de09b413a82671afe389c6d2831f0b1644cc59085a082630fa400380ed006a441417389b10912025c13484271a1d02be003803718820ab40b38b8f1ab2086c71281cd188200d400b8e1d0312001c0f081eb03ce34ac02c8c8f068e33ec098816d05ce26c405783db0fd900de0b38b8f1ab2005c70e8189000e03fc07a81cd037e06ec6608d2b02e6449c38c870f1c4a07ac0f38c8f19f6039c8e082e7136209f401b4167812a37b20a8d143240e1a641e9412780020dbc98e4125867a14a41b441078a8a381a07dc0fb059503a60bd8250810f02640748b7480cb14bc2948434808b2a9c1e0852907b9010e0d98044802f049403283fd010e44a400b81f30c262dea00bc12500ca0ff4894810703161fb40b3815f010e06d49558f1f000e))) (q (q (ReplayFast.packedGroup 6 0x15c0574061828619fc043800325b6028c00a8541180213ec0308095873a0e64197809480c3021c0018541028619fc60084fb0d321acc2e392db1db60bd400a80a30a52131c030832f07aa0e942418693049a155c65b87c101da1d6c1934061810e000c2a081430cfe300428384fb0d321acc2e392db1db6028c00a80b507aa0e94241824d1b2e01846d440b58d12015c065839a815f0d6417f40a38d5e00dc1e0840107ee0e1c19782f5053217e41ab836901460edc057830c81471a6435985c705f200dc2008689070e0fdc00a849d00da2ef416a80c50abe19ac2ec907d0fc213ec8c74087816a00dc0e680a304260d0c043823103260d5c05b835906c102de34c85fd006e1acc33f8089101a08cc10f4087810e005205ac1cd068600dc05182130d3217f43598087002a08c40c982930cfe022440682331a39021e01b8231039a01ac0c98121010e0bfa051c0370bce00541ac830d05fe064c043409d8a5e14a41dc40958d12015a044c49d0d321acc2e390610296042c01d4067896a110c033407f89222fda03dd01b027612442214039828600be08a83391a9604ac7004001802a00041b785fd0d6612f401c81df0bce07240598437087e0a94482802f026e0a4a034c3d5073e0f3437a83a480b71a5c2c84039897a00e421d81ca807308bc2168216800300542fe82df227a000403f80ab05da4d62000c01500720924020800080731acc08091290a16061c0e281f71e42072c5ba8039047901465e48230805b07f40be8957044e00b42ff8051184611e2016c02d03fa089c2a581ab2472016c5e1402d83fa05f407a82270bfa1b54827862f005a179c2b98067884a0052028c42d1785007612b82d0802b00ac033838d003a27bc034812f002a00ac028406980560d6419a401d8056019c1c68037069a01a4001801d07ba01c648d8285065e1e9c31d8761214d01a60158067071a01a409792e300a101a60158067071a006c0158067071a00dc1a684990bfa131c1af840900d20f7427e8071066e48c419683bd0f1a06c42f888eb05821e8c3cf84810aa6166c2f1878f1dd618b433d92291fc2116c8ca828107b20eb405c818f01564bdc8f98d5a80e300ac033838d098e01c416085e30b5245c480d8fe080e3019c015838d07ba13f401b834d0932157c33590f1068901a6015835f07ba00ac033838d068a00dc1a6849909fa01a419b8697248e007c5f682c080d300ac27e8067071a00dc1a684990bfa48c43c688eb058212042cd85e30c51019e01586c3088a0144361816280b30d440114051867a0d8c19a404d8056013408e403f804e07cc01f829301360164028809500060a4c9c684e51ee901461498027007e026c0288059065207cc1bd8007271a047a02cc1f306720a4c7028e070a961394028403f8052009c149819f067204548a581f300b23214702809b1bda01ec02882930136067c8a581131b360acc0038f231afa4a9c15a8ded17b61ac420f80b500e2139403481071c124aac01f82af187e381c0f681fd26ce352c0ba803901ca019a01fc271001239cc780824d03ae208406182d7141e175c01f407b9d8609e40038d7d055209642f3843080ab00ac1c18363269500a6014802705260154395807b2716027c5ce407b80aa009c0f981eb00eb0ce4031c1151c0d015601381f300520a4c02a8339022a0bac9b391a508ca381a02ac02703e600a403192632006001c86e89fc8053009c14992c706720454001802903e6096a014c0f90526045419c92c7004e1ac40f99201043a38040418e050a9e381c06c8dfa804f0a4c0008027033e06e4014872b24023c4c7f640298526009c0cf81a3034e00dc014811920ce3fb414e80fd0c3a188c13d80cf011100a608a80010526009c0cf938d00520154015833080ab00041498027033e135c00181bb041a00dc035802b07c60d84120830700ea0bfc05f8055190901d601b92b3086214f418240298002009c149819f09ae4e34015836307ea0b946d98007085a36da013c001052617f4358914b253e0ce408a8075000608cc9c682390056009c014807b03b6031c0be90c50ca203d41a985d3180a041421682c506624aa417f407b80ee000a014c0f915be4e2c900821d0b8a178c2f38029010604fc1a983b102c101de502842d0139009e001802702b64e2c071407585264a7c8a5800106de1f3c0138169069e194403a81c900fe3d6493e829300360dbc08a83390bfa00ac2198077022d01d610d8219037e02dc1d0850b02a90006149800106de049c963819f038a04c417540018526000494f8339022a090c00181cf00c746dc0e34001852600dc031800101e60ce408a8de900a304241b1843080030a4c0d381a300c6468c00085fd0dc201447d080030672045496b81771ece257403d8123016d01461498063000217f436d81a70006481c19c81151e1a4b5c028807524c6083a03ac0d701be481c16f40638526045419c836d06960d240d38003000217f435880a3085a018c0e591b711ee01d2031c0032002018c0b3927a8147000c05181cb02ee018c10b8b632745028e47b936680df186c720406b8056007605186b300060e7c10993b7080201ac7e383ff09fa02ec1a2801d0cfe050c245864d26b63e4454d84f702960a7c14d8289275e286c0aa401d86720454700801d1a9501ae037806b0709) (ReplayFast.packedGroup 6 0x9c0168025000207cc00981fb003631b40fe802f00f1009600081f30026009c016801b19ba009400081f30026009c094801b038600b60f881f518b1009e000801303e6009c0fb81f119f5009e00080b90252006c00981f3004e00b401785bb042d00ce20d840f00924cfa017c00104022de40c08545242e47a45f08908805b04a400d81c2804f0004094801b002607cc0fe8cdd038600960008cd1021e04a45ae8d0f0aa615446838d0b0fea040c8e383fd19fa107c3918d030e661364262401f8026151426380ec8037000400981e703da07340f9801f0a8a131c00d8cfb0fd6330200dc001003e151400981eb03ce07840f681cd000206fc26381f3003634ac67d8e211882024408880251c3a03dc76b4025800206fc0f98c41098e054c26c84b50a5221ec70782651c15007e00981ed00860a4c009811b03c207fa009c00103e6007c012801301360ddc013802d001a00042a6800324721dfc2758446805b000435a9237008e48e2013c001003e026c1bb800303e63ee2009c001003e00942a686b5000607cc0098027005a011c4cb84dd005d00b600f9203004f009c00f4013803e004c013c1ab0525004e00084d7003e0094001897f042a0a4c01f80291dce04540168012804b000400f81f31c4a419442d801f803e00042a581f31c4a00040f9854b004e00cc6258ca10466000c012841f0bce4894384871d006e172401d81d51a2206e46649059110a381a01dc1db281618ba01bc00106f1009e00081f30a9630948619321013e18040a880a1004a179c2b64025800207cc2a58c25002a08547238027004a430c163815d0381009600081f3004a00ce000800303e603d40dd817d03a9009e0008215002a152c0f985e3004e03d407f822101061fc2013c00103e6391c00a80259896109c728401f800207cc2a58f73000500760008376803700040f98c8e8013025c000c01d00020dbc9688026800300ac00d8009000205040128403009e01043a780330576007c4f38bff05b500ce004801b003a100c02780410f661e2400080370776101c1e183c5079a00ec0198141081a07342af85d90e2e279c02e83eb0bf23cd47b486c10e020e5c24d8092809f1a6435982ef05e2171c1e340418eb600241e6801d0036100c3448541093a1a6401d800102821e1c1918145049a13cc4f384fb00ad006e004801d000200dc01583cd07760f2c039801b07d500ee004803b0056100a01dc037001200040198141003a0cbc1e68a93003627a43218a88803b000420f8009006e009c0a1803b0066007201dd055014a2c6a00ec027000600040048141041200ac0358003001200dc1e683bb07d601c400e83ca806714bc29483ba80030004013401380ee038a000c00100d6000c01580150bce00242fe80370d6619fc0a18013079a0eec03883cb0d32171c044880d007608cc9844001804e17f40008b7b002a006c015800900260f342018033009e08d2019c009005600dc00a80130776006c1f58409079a0cbc16d85fd00022dec1e5840d010e0ebc15d85db0cd620049894001802a006c0158009006e0dc41b78235081a0f341dd840307d60cbc3448409000212743f3804120c20c9416d84fb0576176c335803280830dbc149400186e200040a18026801300ac0044031814e00ea004c00900360d64018835706c100c6001806b06b200241a1803700a2007633f86b3093a481c7e3853d061e1ea41b982fb05f20f24010808501a601ba004c041073e010403580610bfa00dc35980690d2e016c00483a908020ed40398371002a036c0538385007619fc2b484a1003a00c2004c0410752016c034869700820184357806d2466406c5f883b3006e100403e840921ee00243d1406d80b600dc03480410d5e16a4200807d0812126433582530013176c00440698082018403484fd07fd01a6030804107fe0ea4034806d080901ce24180ac80db126428087ab11d600542cd808080d300dc2004041806e010411840578d121d6c3be86a48083010400a80c100ae016e03080ee80af1a2419784fd00ad0106020800300c200dc1ac805184620614183404180da107c03083430bfa050c028807305620004086805b07aa01a42048f55032a063c02081c504923c4c9d6405b80a217f420f8061028601cc1588001021a126433f832f09fa021c1d783ab20362fb416186f5056e3d540d7805b22e212bc05586210c3d01ce06080510286107c030832f009e00041f6849909fa021c1d78bed05a5013e19781430cfe17f43598371014e043401d84fd00e6021c80d804f20c23a7c2b48249227a03a43f78ded0da22f8a027c3ab0bfa1acc32a8031095e0a6c3038de708720aac8ee861f009e2e4a043c1430cfe107c359823d098612f4250824923de081c6f18ce9197637840a4814d0e4501ce73983af046e0a82028c343006e0142030c08700064b6c030835906610186043800300c201cc3f3849d068602541ac8ed106ae063c1b0814320c2010400b81c4812b0a4c3b386f3093a1a64359867f0286171c8308475029600ec27d87f50902067473681c280db0d0c149406180e60054043800325b6028c294854100c210740684061810e000c96d80a3002a127434c86af0d66171c17c806100da2ef41d980c520fa13ec04a8299016a0cbc05740b587aa0f942fc85bd0f2245f2057c68900af)) (q (ReplayFast.packedGroup 5 0x40108143014a005c011401983c607ac0ee81e9003100060008054804b00040c84021800210f200fc00123c1006e00090d6802f00040f9400b80021522002c001000a02a400d801303e6005c00f807f00f639440058b751c8e44a4609400b800207cc71d80a900fe107c89b8021013202ac1318e251c76393c1f081cd03ca077c0f48d11001634c4650816d01622fd2010c00103e602a401a802523fe47cc28581c31ada2ddc5ae818d033e066c075871f1c0e389438585ef00962a5c9128625193d007e00080170026006c89b800503e60054728809d008a109c7e293611c8d005e000801b002607cc00084c7039a01d40a18cc90fd6344424e9137184a394404790610496001c01880650029001e00085b2800b000400d81f31896007c0df8027014a00040f9801f0376006c6988e51004e06fc00284c70026001c00b8e4f0a9e391c3fa817e800f00046648303039a381c18a8eb5082e00f411287191a221c3c44d8e251b6207a41ba8ec319420ac400380e72381007e000801b03e602640008005098e07cc00d8c4b003e2c24031401f800219fc181801f098e006c0f98143199205bc099871f0ef62dd404c87f502060ff48e38e2d071e107c9108e3a803f000400f40058002006c0f980051ada009c00080290036004c0e681f30606312c68881bf004100a600d801300520794000815080530004002801f803607cc6b64005803e0004106801b03e62dd404c83fd18961fd43cc80b3184a34444a591f3063222ac270800500e9007e000801b03e6007c01481bd189500a600f8013033e000400d8013039a07cc14983030043223c664401f828a083400d8013040608340e281430051006e00080210036004c0e681f3005a007c01785450066141c284894f198e154c66180370cfe11d43fa81c303ee330201bc001002607344a781f3022a0ce465e4033800200bc2a284c7003e00b40108013039a07cc3f589c2805f0004016801b002607cc29a81a1093e4de4484841b083200cc02483fb174e4d7c5e1401f800200b400d801303e632d400f81a10a6a07fc24f93791212106401983fb243200ba00fc001003e0082017c1151a9500b60a1802780260a4c963803e804b506c03340218002006c00981f3004a00840f8802d19ba32b40de8c311a1e022c01740218002009400d801303e6009c66e8cad006e343c2a985511a0e342c3fa810328362c4c26a91c7115604e499d80210286452c1494037800200940f98027195a334400d8cdd18620234687802f81d615446858b13096a340c67e842904fd009e00081f30026006c0fd81fd005e00040f9803903890096000801303e6) (ReplayFast.packedGroup 4 0x2e00ac0008009009a00040028125002a14a408a831080030024000800d00a61b2440e8eeb000a000c0058023017a001c0a1800f002a03249ba83cb003e0ffa007c5e71f22122c20584f700220ac406a81f7057e2e2459e8b1f051a2db2006c0050006002c004853f000f008c00080bd0b6238946b680070f6e006c158930b19420054360828d001d000e00580230006084c00e8d5880170024000800d0026000c002935b002a006409e8189031641540058e5507820f34022863e8017004c004800b001a006400290a3000204f40c4905503164d6c00a8021003a0a5a00cd15f1e9a18c2009c005001200349ad80150032004c96880bc802707b400940198a5239440f68e20801b00240028019004e0094712800b001a2c9427489570c31003600680030efe48045d84025800a00a410e8f4d00be03e430c800b09ce138c0124029827a062482a801c804f00640018233000a055c0af81db027a415400e800d1c4a11943bf4019801200142ff81cd0436086400c9217004e07ac0f381ed17de2ec4245861701c218943eb866317bd009e00480130009006629f801380b2006405e8f99205e0052004c013000a4dec5b88009003a0032009c11b1cee004a010c3e307820f340ac83a48003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26721 : (runProg 6 (evenMask 217) (s26721,get4 s26721 0) p26721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  intro h30 h31 h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26721 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z752,(R Z5146 u86 86),Z752,Z752⟩,⟨(R u68 Z1864 68),Z6634,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7726 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4179 u86 86) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1008 68),Z5530,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2030,(R Z6989 u47 47),Z2030,Z2030⟩,Z2999⟩,⟨⟨(R u68 Z372 68),Z4484,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),Z6034,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u48 Z2259 48),(R Z7275 u47 47),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3357⟩,⟨⟨(R u68 Z581 68),Z4950,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1623 32),(R Z6334 u110 110),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2623,(R Z7551 u64 64),Z2623,Z2623⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z5190 u86 86) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1933,(R Z6702 u47 47),Z1933,Z1933⟩,⟨(R u120 Z2902 120),(R (R (R Z7793 u31 31) u64 64) u110 110),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4266,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1067 117),Z5586,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7035 u47 47) u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4544 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z6102,Z1349,Z1349⟩,⟨(R Z2344 u110 110),(R Z7344 u31 31),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3418⟩,⟨⟨(R u78 Z629 78),Z5045,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1739,Z6402,Z1739,Z1739⟩,⟨Z2675,(R (R Z7601 u31 31) u110 110),Z2675,Z2675⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4080,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z916 u86 86),(R Z5325 u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1971 u110 110),(R (R Z6855 u31 31) u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2925 57),(R Z7836 u64 64),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z302,(R Z4322 u91 91),Z302,Z302⟩,⟨Z1158,(R Z5751 u124 124),Z1158,Z1158⟩,⟨(R u106 Z2186 106),(R (R Z7144 u31 31) u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u106 Z482 106),(R Z4640 u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6174,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2446,(R Z7433 u64 64),Z2446,Z2446⟩,Z3495⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5083 u86 86),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1788,(R Z6478 u110 110),Z1788,Z1788⟩,⟨(R u117 Z2738 117),(R (R Z7656 u31 31) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4128 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z969 u91 91),(R Z5446 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2008,Z6934,Z2008,Z2008⟩,(R u121 Z2943 121)⟩,⟨⟨Z334,Z4374,Z334,Z334⟩,⟨Z1181,Z5966,Z1181,Z1181⟩,⟨Z2225,Z7216,Z2225,Z2225⟩,Z3263⟩,⟨⟨(R Z544 u91 91),(R Z4728 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u30 Z1509 30),Z6266,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7476 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3579⟩,⟨⟨Z735,(R Z5106 u86 86),Z735,Z735⟩,⟨(R u4 Z1827 4),(R Z6574 u31 31),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),(R Z7697 u31 31),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z756,(R (R Z5162 u86 86) u124 124),Z756,Z756⟩,⟨(R u53 Z1885 53),(R Z6649 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2846 117),(R Z7732 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z175,(R Z4186 u86 86),Z175,Z175⟩,⟨(R u68 Z1015 68),(R Z5539 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2053 u56 56),(R (R Z7005 u31 31) u110 110),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z379 68),(R Z4502 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,Z6054,Z1302,Z1302⟩,⟨(R u106 Z2272 106),(R Z7284 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3375⟩,⟨⟨(R u68 Z589 68),(R Z4964 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),(R Z6348 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R Z7566 u64 64),Z2639,Z2639⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3914 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z5220 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1942,(R Z6712 u64 64),Z1942,Z1942⟩,⟨(R u120 Z2906 120),(R Z7807 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z228,Z4280,Z228,Z228⟩,⟨(R u30 Z1087 30),Z5685,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2125 121),(R Z7044 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z440,Z4592,Z440,Z440⟩,⟨Z1394,Z6118,Z1394,Z1394⟩,⟨(R u48 Z2350 48),(R (R Z7367 u31 31) u47 47),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3425⟩,⟨⟨(R u78 Z634 78),(R Z5059 u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 Z1746 106),Z6418,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2693 120),(R Z7620 u47 47),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4092,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z928,Z5361,Z928,Z928⟩,⟨(R Z1975 u110 110),(R (R Z6880 u64 64) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2930 121),(R Z7842 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z307,(R Z4336 u91 91),Z307,Z307⟩,⟨Z1164,(R Z5814 u124 124),Z1164,Z1164⟩,⟨Z2198,(R (R Z7171 u47 47) u64 64),Z2198,Z2198⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨Z503,(R Z4682 u124 124),Z503,Z503⟩,⟨Z1485,Z6190,Z1485,Z1485⟩,⟨(R Z2450 u112 112),Z7442,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3503⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z5088 u86 86) u91 91),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1802,(R Z6490 u64 64),Z1802,Z1802⟩,⟨(R u117 Z2744 117),(R Z7672 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4136 u86 86),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u4 Z978 4),(R Z5462 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2014,(R Z6942 u110 110),Z2014,Z2014⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z341 4),Z4388,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1190 32),Z5982,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2233,(R Z7239 u31 31),Z2233,Z2233⟩,Z3319⟩,⟨⟨(R u4 Z551 4),(R (R Z4906 u86 86) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u30 Z1518 30),Z6286,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7483 u47 47) u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩,⟨⟨Z739,(R (R Z5112 u86 86) u124 124),Z739,Z739⟩,⟨(R u4 Z1836 4),(R (R Z6590 u31 31) u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),(R (R Z7701 u31 31) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 Z767 48),(R (R Z5169 u86 86) u124 124),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u117 Z1907 117),(R Z6662 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2892 120),(R Z7782 u31 31),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u1 Z186 1),Z4224,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),Z5557,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u120 Z2068 120),(R Z7015 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z398 1),Z4512,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,Z6074,Z1328,Z1328⟩,⟨(R Z2318 u47 47),(R (R Z7291 u47 47) u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3384⟩,⟨⟨Z614,(R Z4976 u124 124),Z614,Z614⟩,⟨(R u65 Z1703 65),(R Z6366 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z7579 u31 31),Z2660,Z2660⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4050 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,Z5283,Z882,Z882⟩,⟨Z1949,(R Z6763 u64 64),Z1949,Z1949⟩,⟨(R u120 Z2910 120),(R Z7822 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z254 u14 14),Z4296,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1129,(R Z5706 u124 124),Z1129,Z1129⟩,⟨(R u106 Z2166 106),Z7071,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4614,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1403,Z6142,Z1403,Z1403⟩,⟨Z2438,(R (R Z7396 u47 47) u64 64),Z2438,Z2438⟩,Z3441⟩,⟨⟨Z639,(R Z5072 u86 86),Z639,Z639⟩,⟨Z1761,(R Z6438 u47 47),Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R (R Z7631 u47 47) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4110 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,(R Z5394 u124 124),Z940,Z940⟩,⟨Z1984,Z6906,Z1984,Z1984⟩,⟨(R u121 Z2934 121),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z322,(R Z4348 u91 91),Z322,Z322⟩,⟨Z1169,(R Z5835 u124 124),Z1169,Z1169⟩,⟨(R Z2214 u47 47),(R Z7187 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3243⟩,⟨⟨Z514,Z4688,Z514,Z514⟩,⟨(R Z1497 u94 94),Z6214,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 Z2467 48),(R Z7456 u31 31),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3540⟩,⟨⟨Z707,(R (R Z5094 u86 86) u91 91),Z707,Z707⟩,⟨Z1813,Z6506,Z1813,Z1813⟩,⟨(R u117 Z2750 117),(R Z7677 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4148 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z986 4),(R Z5486 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2022,(R Z6958 u64 64),Z2022,Z2022⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z351 4),Z4404,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),Z6002,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,(R Z7247 u64 64),Z2237,Z2237⟩,Z3331⟩,⟨⟨(R u4 Z560 4),(R Z4913 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1599,Z6298,Z1599,Z1599⟩,⟨Z2585,(R Z7500 u64 64),Z2585,Z2585⟩,Z3619⟩,⟨⟨Z744,(R Z5130 u86 86),Z744,Z744⟩,⟨(R u68 Z1851 68),Z6602,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),Z7713,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z785 78),(R Z5181 u86 86),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u117 Z1914 117),Z6682,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2898 120),(R (R Z7787 u31 31) u110 110),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z207 65),Z4248,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),Z5575,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),(R Z7030 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z421 65),Z4524,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u94 94),(R Z6090 u47 47),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2332,(R Z7303 u110 110),Z2332,Z2332⟩,Z3412⟩,⟨⟨(R Z621 u14 14),Z5027,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1734 u42 42),(R Z6386 u110 110),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,Z7586,Z2665,Z2665⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4064 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z911 u86 86),(R Z5310 u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1962,(R Z6826 u47 47),Z1962,Z1962⟩,⟨(R u57 Z2917 57),(R (R Z7829 u64 64) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z281,Z4308,Z281,Z281⟩,⟨(R Z1153 u31 31),(R Z5740 u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 Z2182 106),(R Z7117 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3158⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4628,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6162,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2442,(R Z7422 u64 64),Z2442,Z2442⟩,Z3462⟩,⟨⟨(R u78 Z679 78),(R Z5077 u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1776,(R Z6458 u31 31),Z1776,Z1776⟩,⟨(R u53 Z2729 53),Z7641,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4118,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z964 u91 91),Z5417,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2001 u47 47),(R Z6916 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2939 121)⟩,⟨⟨Z329,(R (R Z4360 u91 91) u124 124),Z329,Z329⟩,⟨Z1177,(R Z5866 u124 124),Z1177,Z1177⟩,⟨Z2220,(R Z7198 u110 110),Z2220,Z2220⟩,Z3258⟩,⟨⟨Z532,Z4704,Z532,Z532⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z6230 u64 64),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R Z7460 u31 31) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3574⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R Z5100 u86 86) u91 91),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨Z1817,Z6526,Z1817,Z1817⟩,⟨(R u53 Z2759 53),(R (R Z7682 u47 47) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4166 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z999 68),(R Z5501 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2026,(R Z6973 u31 31),Z2026,Z2026⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z365 68),Z4415,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R Z6018 u47 47),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R Z7263 u31 31),Z2241,Z2241⟩,Z3351⟩,⟨⟨(R u4 Z566 4),Z4935,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6318,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2607,Z7516,Z2607,Z2607⟩,Z3635⟩,⟨⟨Z748,(R Z5140 u86 86),Z748,Z748⟩,⟨(R u68 Z1859 68),(R Z6618 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),(R Z7720 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z753,(R Z5157 u86 86),Z753,Z753⟩,⟨Z1871,(R Z6638 u110 110),Z1871,Z1871⟩,⟨(R u117 Z2843 117),(R (R Z7727 u47 47) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4180 u86 86) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1010 68),Z5533,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u48 Z2032 48),Z6990,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z373 68),Z4490,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z6042,Z1288,Z1288⟩,⟨(R u48 Z2261 48),(R Z7277 u64 64),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3359⟩,⟨⟨(R u68 Z583 68),(R Z4952 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6338 u47 47),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2633,(R Z7556 u64 64),Z2633,Z2633⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R Z5191 u86 86) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1935,(R (R Z6706 u47 47) u64 64),Z1935,Z1935⟩,⟨(R u120 Z2903 120),(R (R Z7794 u31 31) u47 47),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4268,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),Z5661,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7036 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z430 65),Z4546,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u31 31),Z6106,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2345 u110 110),(R Z7350 u47 47),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3420⟩,⟨⟨(R u78 Z631 78),Z5049,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u106 Z1740 106),Z6406,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2689 u56 56),(R (R Z7602 u31 31) u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4086,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,Z5329,Z917,Z917⟩,⟨(R Z1972 u110 110),(R Z6862 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2926 57),(R (R Z7837 u47 47) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z303,(R Z4324 u91 91),Z303,Z303⟩,⟨Z1160,Z5794,Z1160,Z1160⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7162 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3211⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4644,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1447,Z6178,Z1447,Z1447⟩,⟨Z2447,(R Z7435 u31 31),Z2447,Z2447⟩,Z3498⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5085 u86 86) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1789,(R Z6482 u47 47),Z1789,Z1789⟩,⟨(R u117 Z2740 117),(R (R Z7657 u31 31) u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4132 u86 86) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z970,(R Z5452 u91 91),Z970,Z970⟩,⟨Z2010,Z6935,Z2010,Z2010⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z335 4),Z4376,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,Z5970,Z1182,Z1182⟩,⟨Z2226,(R Z7226 u64 64),Z2226,Z2226⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z545 u91 91),Z4730,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6270,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7478 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3591⟩,⟨⟨Z736,(R Z5107 u86 86),Z736,Z736⟩,⟨(R u4 Z1828 4),(R Z6578 u31 31),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7698 u31 31),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z757,(R Z5163 u86 86),Z757,Z757⟩,⟨(R u117 Z1900 117),(R Z6652 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2847 117),(R (R Z7775 u31 31) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4188 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1016 68),Z5540,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u120 Z2059 120),(R (R Z7006 u31 31) u47 47),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3010 57)⟩,⟨⟨Z387,(R Z4504 u124 124),Z387,Z387⟩,⟨(R u30 Z1305 30),Z6058,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7286 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3376⟩,⟨⟨(R u68 Z590 68),Z4968,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z7567,Z2649,Z2649⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5233,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1944,Z6716,Z1944,Z1944⟩,⟨(R u120 Z2907 120),(R (R Z7814 u64 64) u110 110),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z249 u14 14),Z4282,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1088,Z5696,Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z7047,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z461 u14 14),Z4600,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1395 32),Z6122,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 Z2351 48),(R (R Z7369 u31 31) u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3427⟩,⟨⟨(R u78 Z635 78),(R Z5064 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u106 Z1749 106),Z6426,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2698 120),(R Z7622 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4098,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z932,Z5368,Z932,Z932⟩,⟨(R Z1976 u110 110),(R (R Z6882 u47 47) u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2931 121),(R (R Z7843 u47 47) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z316,(R Z4338 u91 91),Z316,Z316⟩,⟨Z1165,Z5823,Z1165,Z1165⟩,⟨Z2204,Z7177,Z2204,Z2204⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨Z505,(R Z4683 u124 124),Z505,Z505⟩,⟨Z1487,Z6202,Z1487,Z1487⟩,⟨(R Z2451 u112 112),(R Z7443 u64 64),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3505⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z5090 u86 86) u91 91),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1803,(R Z6491 u64 64),Z1803,Z1803⟩,⟨(R u117 Z2745 117),Z7673,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4142 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z980 4),(R Z5476 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2016,(R Z6943 u47 47),Z2016,Z2016⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z345 4),Z4390,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1205 u56 56),Z5986,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2234,Z7242,Z2234,Z2234⟩,Z3321⟩,⟨⟨(R u4 Z554 4),(R Z4907 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1593,(R Z6290 u64 64),Z1593,Z1593⟩,⟨Z2560,(R (R Z7485 u64 64) u110 110),Z2560,Z2560⟩,Z3613⟩,⟨⟨Z740,(R Z5113 u86 86),Z740,Z740⟩,⟨(R u4 Z1837 4),(R Z6594 u31 31),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),(R (R Z7702 u31 31) u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z5170 u86 86),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u117 Z1909 117),Z6666,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2893 120),(R (R Z7783 u31 31) u110 110),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u1 Z192 1),Z4232,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u53 Z1030 53),(R Z5563 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u120 Z2072 120),(R Z7021 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z401 1),Z4518,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1329,Z6078,Z1329,Z1329⟩,⟨(R Z2319 u47 47),(R Z7292 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3385⟩,⟨⟨Z615,Z4977,Z615,Z615⟩,⟨Z1706,Z6370,Z1706,Z1706⟩,⟨Z2661,Z7581,Z2661,Z2661⟩,Z3689⟩⟩,⟨⟨⟨Z35,(R Z4052 u86 86),Z35,Z35⟩,⟨Z885,Z5290,Z885,Z885⟩,⟨Z1951,Z6787,Z1951,Z1951⟩,⟨(R u120 Z2911 120),(R Z7824 u47 47),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4302 u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1135,Z5707,Z1135,Z1135⟩,⟨(R u106 Z2176 106),(R Z7073 u31 31),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4616,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1407 32),Z6146,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2439,(R Z7408 u47 47),Z2439,Z2439⟩,Z3443⟩,⟨⟨Z641,(R (R Z5073 u86 86) u91 91),Z641,Z641⟩,⟨Z1765,Z6442,Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R Z7634 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4112 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z942,Z5395,Z942,Z942⟩,⟨Z1990,(R Z6908 u31 31),Z1990,Z1990⟩,⟨(R u121 Z2936 121),(R (R Z7851 u64 64) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z323,(R Z4350 u91 91),Z323,Z323⟩,⟨Z1172,Z5837,Z1172,Z1172⟩,⟨(R Z2215 u47 47),Z7191,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3244⟩,⟨⟨Z515,Z4692,Z515,Z515⟩,⟨(R Z1498 u94 94),(R Z6218 u110 110),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u48 Z2469 48),(R (R Z7457 u31 31) u110 110),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3543⟩,⟨⟨Z710,(R (R Z5096 u86 86) u91 91),Z710,Z710⟩,⟨Z1814,Z6510,Z1814,Z1814⟩,⟨(R u117 Z2751 117),(R Z7678 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4156 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z987 4),(R Z5494 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2023,Z6960,Z2023,Z2023⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z352 4),(R Z4412 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z6006,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,(R Z7259 u31 31),Z2238,Z2238⟩,Z3337⟩,⟨⟨(R u4 Z561 4),(R Z4915 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6302,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2598,Z7501,Z2598,Z2598⟩,Z3620⟩,⟨⟨Z745,(R Z5132 u86 86),Z745,Z745⟩,⟨(R u68 Z1853 68),Z6606,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R Z7715 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z786 78),(R Z5182 u86 86),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u117 Z1917 117),(R Z6686 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2899 120),(R (R Z7788 u31 31) u47 47),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4254 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1062 117),Z5579,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),(R (R Z7031 u47 47) u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z422 65),Z4530,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,Z6094,Z1338,Z1338⟩,⟨Z2334,(R Z7304 u47 47),Z2334,Z2334⟩,Z3413⟩,⟨⟨(R u78 Z626 78),Z5030,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1735,(R Z6390 u47 47),Z1735,Z1735⟩,⟨Z2666,(R Z7587 u64 64),Z2666,Z2666⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4066,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z913 u86 86),Z5312,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1963,(R Z6828 u64 64),Z1963,Z1963⟩,⟨(R u57 Z2918 57),(R (R Z7831 u47 47) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z290,Z4310,Z290,Z290⟩,⟨(R Z1155 u31 31),Z5741,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7119 u31 31),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u106 Z476 106),Z4630,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6166 u64 64),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2443,(R Z7425 u31 31),Z2443,Z2443⟩,Z3467⟩,⟨⟨(R u78 Z680 78),(R Z5079 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1777,Z6462,Z1777,Z1777⟩,⟨(R u53 Z2735 53),(R Z7642 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4120,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z966,(R Z5420 u91 91),Z966,Z966⟩,⟨(R Z2003 u47 47),Z6921,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2940 121)⟩,⟨⟨Z330,(R Z4362 u91 91),Z330,Z330⟩,⟨Z1178,Z5954,Z1178,Z1178⟩,⟨Z2221,(R Z7199 u47 47),Z2221,Z2221⟩,Z3259⟩,⟨⟨(R Z540 u91 91),Z4708,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z6234,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z7469,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3575⟩,⟨⟨Z732,(R (R Z5101 u86 86) u91 91),Z732,Z732⟩,⟨Z1818,(R Z6529 u64 64),Z1818,Z1818⟩,⟨(R u53 Z2760 53),(R (R Z7684 u64 64) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4168 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1002 68),(R (R Z5506 u91 91) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2027,Z6976,Z2027,Z2027⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u68 Z366 68),Z4416,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z6022,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R (R Z7264 u31 31) u64 64),Z2242,Z2242⟩,Z3352⟩,⟨⟨(R u68 Z574 68),(R Z4937 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6322,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2608,Z7517,Z2608,Z2608⟩,Z3637⟩,⟨⟨Z749,(R Z5142 u86 86),Z749,Z749⟩,⟨(R u68 Z1860 68),Z6622,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7722 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z754,(R Z5159 u86 86),Z754,Z754⟩,⟨(R u53 Z1874 53),(R Z6642 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2844 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4182 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1012 68),Z5534,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u48 Z2035 48),(R Z6991 u64 64),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z377 68),Z4492,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 Z1299 30),Z6046,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2266 u42 42),(R Z7280 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3372⟩,⟨⟨(R u68 Z586 68),(R Z4958 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1659,Z6342,Z1659,Z1659⟩,⟨Z2634,(R (R Z7563 u64 64) u110 110),Z2634,Z2634⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z5192 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R (R Z6708 u47 47) u64 64),Z1937,Z1937⟩,⟨(R u120 Z2904 120),(R (R (R Z7795 u31 31) u47 47) u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4270,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1070 u86 86),Z5678,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2121 121),Z7038,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z431 65),Z4548,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u31 31),Z6110,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2346 u110 110),(R Z7352 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3422⟩,⟨⟨(R u78 Z632 78),(R Z5054 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u106 Z1743 106),Z6407,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2690,(R (R Z7604 u31 31) u64 64),Z2690,Z2690⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,⟨Z922,Z5338,Z922,Z922⟩,⟨Z1973,(R Z6873 u64 64),Z1973,Z1973⟩,⟨(R u57 Z2928 57),(R (R Z7839 u64 64) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z304,(R Z4328 u91 91),Z304,Z304⟩,⟨Z1161,Z5805,Z1161,Z1161⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7166 u64 64),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z493,Z4648,Z493,Z493⟩,⟨(R Z1473 u31 31),Z6182,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2448 u112 112),Z7438,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3500⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z5086 u86 86),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1790,Z6486,Z1790,Z1790⟩,⟨(R u117 Z2741 117),(R (R Z7659 u31 31) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4134 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z973 4),(R Z5455 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2012,(R Z6937 u31 31),Z2012,Z2012⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z339 4),Z4380,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),Z5974,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2230,(R Z7229 u31 31),Z2230,Z2230⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z546,Z4732,Z546,Z546⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z6278 u110 110),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7480 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨Z737,(R Z5109 u86 86),Z737,Z737⟩,⟨(R u4 Z1831 4),(R Z6582 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7699 u31 31),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,(R Z5166 u86 86),Z758,Z758⟩,⟨(R u117 Z1903 117),Z6654,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2848 117),(R (R Z7779 u31 31) u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4192,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1018,Z5551,Z1018,Z1018⟩,⟨Z2060,(R Z7007 u31 31),Z2060,Z2060⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z389 1),Z4506,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,(R Z6066 u31 31),Z1316,Z1316⟩,⟨Z2295,(R (R Z7287 u47 47) u110 110),Z2295,Z2295⟩,Z3380⟩,⟨⟨(R u68 Z592 68),Z4970,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),Z6354,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z7576,Z2658,Z2658⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3962 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z5256,Z859,Z859⟩,⟨Z1945,Z6725,Z1945,Z1945⟩,⟨(R u120 Z2908 120),(R (R Z7816 u47 47) u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z250 u14 14),Z4284,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u30 Z1090 30),Z5700,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2128 121),(R Z7052 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4604,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1398,Z6126,Z1398,Z1398⟩,⟨Z2356,(R Z7391 u64 64),Z2356,Z2356⟩,Z3428⟩,⟨⟨Z637,(R Z5067 u86 86),Z637,Z637⟩,⟨(R u106 Z1752 106),Z6430,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2699 120),(R (R Z7627 u47 47) u110 110),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4102,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,Z5371,Z935,Z935⟩,⟨Z1977,(R Z6892 u31 31),Z1977,Z1977⟩,⟨(R u121 Z2932 121),(R (R Z7845 u64 64) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z317,(R Z4340 u91 91),Z317,Z317⟩,⟨Z1166,Z5826,Z1166,Z1166⟩,⟨(R Z2210 u47 47),(R Z7179 u31 31),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨Z509,(R Z4684 u124 124),Z509,Z509⟩,⟨(R Z1495 u94 94),Z6206,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2452 u112 112),(R Z7454 u31 31),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3538⟩,⟨⟨Z705,(R (R Z5091 u86 86) u91 91),Z705,Z705⟩,⟨Z1805,(R Z6492 u64 64),Z1805,Z1805⟩,⟨(R u117 Z2747 117),(R Z7674 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4144 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z982 4),(R Z5479 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2018,(R Z6945 u64 64),Z2018,Z2018⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z346 4),Z4392,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5994 u31 31),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2235,(R Z7245 u47 47),Z2235,Z2235⟩,Z3323⟩,⟨⟨(R u4 Z555 4),(R Z4909 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1594,(R Z6292 u64 64),Z1594,Z1594⟩,⟨Z2576,(R (R Z7487 u47 47) u64 64),Z2576,Z2576⟩,Z3615⟩,⟨⟨Z741,(R Z5114 u86 86),Z741,Z741⟩,⟨(R u4 Z1838 4),(R (R Z6598 u31 31) u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),(R (R Z7704 u31 31) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z5178 u86 86),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u117 Z1911 117),(R Z6674 u110 110),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2895 120),(R (R Z7784 u31 31) u47 47),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4236,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),Z5564,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2078 u112 112),(R Z7026 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z415 65),Z4520,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1335 u94 94),Z6082,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2320,Z7296,Z2320,Z2320⟩,Z3386⟩,⟨⟨Z619,Z4994,Z619,Z619⟩,⟨Z1712,Z6374,Z1712,Z1712⟩,⟨Z2662,(R Z7584 u110 110),Z2662,Z2662⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4058,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z888,Z5301,Z888,Z888⟩,⟨Z1954,(R Z6803 u47 47),Z1954,Z1954⟩,⟨(R u57 Z2914 57),(R Z7826 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4303 u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1141,(R Z5722 u124 124),Z1141,Z1141⟩,⟨(R u106 Z2177 106),(R Z7081 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u106 Z470 106),Z4620,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u32 Z1412 32),(R Z6154 u110 110),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2440,Z7412,Z2440,Z2440⟩,Z3445⟩,⟨⟨Z644,(R Z5074 u86 86),Z644,Z644⟩,⟨Z1770,(R Z6448 u64 64),Z1770,Z1770⟩,⟨(R u53 Z2725 53),Z7637,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4114,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z944,Z5403,Z944,Z944⟩,⟨(R Z1998 u47 47),Z6910,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2937 121),(R (R Z7852 u47 47) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z327,(R Z4352 u91 91),Z327,Z327⟩,⟨Z1175,Z5855,Z1175,Z1175⟩,⟨Z2216,(R Z7193 u31 31),Z2216,Z2216⟩,Z3247⟩,⟨⟨Z517,(R Z4700 u124 124),Z517,Z517⟩,⟨Z1499,(R Z6222 u47 47),Z1499,Z1499⟩,⟨(R u48 Z2472 48),(R (R Z7458 u31 31) u47 47),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3546⟩,⟨⟨Z716,(R (R Z5097 u86 86) u91 91),Z716,Z716⟩,⟨Z1815,(R Z6518 u110 110),Z1815,Z1815⟩,⟨(R u117 Z2752 117),(R Z7679 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4158 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z989 4),(R Z5497 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2024,Z6964,Z2024,Z2024⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z353 4),Z4413,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),Z6010,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R (R Z7261 u31 31) u110 110),Z2239,Z2239⟩,Z3339⟩,⟨⟨(R u4 Z563 4),(R (R Z4918 u86 86) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6306,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2601,(R Z7509 u47 47),Z2601,Z2601⟩,Z3632⟩,⟨⟨Z746,(R (R Z5135 u86 86) u124 124),Z746,Z746⟩,⟨(R u68 Z1854 68),Z6610,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),(R Z7717 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5185 u86 86),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1919,(R (R Z6690 u47 47) u110 110),Z1919,Z1919⟩,⟨(R u120 Z2900 120),(R (R Z7790 u31 31) u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4256 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1064 117),(R Z5584 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7033 u64 64) u110 110),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3072⟩,⟨⟨(R u65 Z424 65),Z4536,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),(R Z6098 u64 64),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2339,(R Z7306 u64 64),Z2339,Z2339⟩,Z3415⟩,⟨⟨(R u78 Z627 78),Z5034,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1736 u42 42),Z6394,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,(R Z7599 u31 31),Z2668,Z2668⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4068,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,(R Z5313 u91 91),Z914,Z914⟩,⟨Z1966,Z6834,Z1966,Z1966⟩,⟨(R u57 Z2921 57),(R Z7832 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z296,Z4312,Z296,Z296⟩,⟨Z1156,Z5745,Z1156,Z1156⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z7127 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u78 Z478 78),Z4632,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6168 u64 64),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2444,Z7428,Z2444,Z2444⟩,Z3488⟩,⟨⟨(R u78 Z683 78),(R Z5080 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1782,Z6470,Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R Z7653 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4124 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z967 u91 91),(R Z5423 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2005,(R Z6923 u31 31),Z2005,Z2005⟩,(R u121 Z2941 121)⟩,⟨⟨Z332,(R Z4364 u91 91),Z332,Z332⟩,⟨Z1179,Z5958,Z1179,Z1179⟩,⟨Z2222,(R Z7201 u64 64),Z2222,Z2222⟩,Z3260⟩,⟨⟨Z541,(R Z4722 u124 124),Z541,Z541⟩,⟨(R u30 Z1505 30),Z6238,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z7473 u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,Z3577⟩,⟨⟨Z733,(R Z5103 u86 86),Z733,Z733⟩,⟨(R u4 Z1822 4),(R Z6530 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),(R (R Z7686 u47 47) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4169 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1004 68),Z5523,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2028,(R Z6981 u64 64),Z2028,Z2028⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z367 68),Z4420,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z6026 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2248 48),(R Z7271 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3353⟩,⟨⟨(R u68 Z577 68),Z4938,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6326,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2611,(R Z7521 u64 64),Z2611,Z2611⟩,Z3641⟩,⟨⟨Z750,(R Z5143 u86 86),Z750,Z750⟩,⟨(R u68 Z1862 68),(R Z6626 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7723 u110 110),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z755,(R Z5160 u86 86),Z755,Z755⟩,⟨(R u53 Z1879 53),Z6646,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2845 117),(R (R Z7731 u47 47) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4184 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1013 68),Z5536,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u48 Z2039 48),(R Z7003 u31 31),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z378 68),Z4496,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1300 30),Z6050,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u106 Z2270 106),(R Z7282 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3373⟩,⟨⟨(R u68 Z587 68),(R (R Z4963 u91 91) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),(R Z6346 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R (R Z7565 u47 47) u64 64),Z2635,Z2635⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3898,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z5206,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1939,(R Z6710 u64 64),Z1939,Z1939⟩,⟨(R u120 Z2905 120),(R (R Z7796 u31 31) u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z225,Z4272,Z225,Z225⟩,⟨(R u30 Z1081 30),(R Z5684 u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2123 121),Z7042,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3078 u64 64)⟩,⟨⟨Z436,Z4590,Z436,Z436⟩,⟨(R Z1367 u31 31),Z6114,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2347,(R Z7365 u31 31),Z2347,Z2347⟩,Z3424⟩,⟨⟨(R u78 Z633 78),(R Z5057 u86 86),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1744,(R Z6414 u31 31),Z1744,Z1744⟩,⟨(R Z2692 u56 56),(R Z7617 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3724⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4090,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z926,Z5355,Z926,Z926⟩,⟨(R Z1974 u110 110),(R Z6875 u47 47),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z7841 u47 47) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z306,(R Z4334 u91 91),Z306,Z306⟩,⟨Z1163,Z5809,Z1163,Z1163⟩,⟨Z2189,(R (R Z7169 u64 64) u110 110),Z2189,Z2189⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z499,Z4676,Z499,Z499⟩,⟨Z1484,Z6186,Z1484,Z1484⟩,⟨(R Z2449 u112 112),(R Z7441 u47 47),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3501⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z5087 u86 86),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1799,(R Z6489 u64 64),Z1799,Z1799⟩,⟨(R u117 Z2742 117),(R Z7666 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4135 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z976 4),(R (R Z5461 u91 91) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2013,Z6940,Z2013,Z2013⟩,Z2946⟩,⟨⟨(R u4 Z340 4),Z4386,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1187 32),Z5978,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2232,(R Z7237 u64 64),Z2232,Z2232⟩,Z3317⟩,⟨⟨(R u4 Z548 4),(R Z4905 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z6282 u47 47),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7482 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩,⟨⟨Z738,(R Z5110 u86 86),Z738,Z738⟩,⟨(R u4 Z1834 4),(R (R Z6586 u31 31) u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7700 u31 31),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 Z765 48),(R Z5167 u86 86),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u117 Z1905 117),(R Z6658 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2891 120),(R (R Z7781 u31 31) u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4196 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1023,(R Z5556 u124 124),Z1023,Z1023⟩,⟨(R u120 Z2066 120),(R (R Z7008 u31 31) u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z392 1),Z4508,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,Z6070,Z1317,Z1317⟩,⟨(R Z2316 u47 47),(R (R Z7289 u64 64) u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3382⟩,⟨⟨Z599,Z4971,Z599,Z599⟩,⟨(R u65 Z1700 65),Z6358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z7577 u64 64),Z2659,Z2659⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3966,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z5266,Z864,Z864⟩,⟨Z1948,(R Z6730 u64 64),Z1948,Z1948⟩,⟨(R u120 Z2909 120),(R Z7820 u47 47),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z253 u14 14),Z4291,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u30 Z1093 30),(R Z5705 u124 124),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u106 Z2164 106),Z7069,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z464 u42 42),(R Z4612 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1401 32),Z6138,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u48 Z2362 48),(R (R Z7394 u64 64) u110 110),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3430⟩,⟨⟨Z638,(R Z5071 u86 86),Z638,Z638⟩,⟨(R u106 Z1755 106),(R Z6434 u110 110),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2716 u124 124),(R (R Z7629 u64 64) u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4104,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,Z5388,Z938,Z938⟩,⟨Z1981,(R Z6900 u64 64),Z1981,Z1981⟩,⟨(R u121 Z2933 121),(R (R Z7847 u47 47) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z321,(R Z4346 u91 91),Z321,Z321⟩,⟨Z1167,Z5830,Z1167,Z1167⟩,⟨(R Z2212 u47 47),(R Z7185 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3242⟩,⟨⟨Z512,Z4686,Z512,Z512⟩,⟨(R Z1496 u94 94),Z6210,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2465 48),(R Z7455 u31 31),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3539⟩,⟨⟨Z706,(R (R Z5093 u86 86) u91 91),Z706,Z706⟩,⟨Z1808,(R Z6498 u31 31),Z1808,Z1808⟩,⟨(R u117 Z2748 117),(R Z7675 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4146 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z984 4),(R (R Z5485 u91 91) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2021,(R Z6956 u47 47),Z2021,Z2021⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z347 4),Z4400,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,Z5998,Z1235,Z1235⟩,⟨Z2236,Z7246,Z2236,Z2236⟩,Z3325⟩,⟨⟨(R u4 Z557 4),(R Z4912 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1595,Z6294,Z1595,Z1595⟩,⟨Z2582,Z7499,Z2582,Z2582⟩,Z3616⟩,⟨⟨Z743,(R Z5129 u86 86),Z743,Z743⟩,⟨(R u68 Z1848 68),(R (R Z6600 u31 31) u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),(R Z7711 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R (R Z5180 u86 86) u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u117 Z1913 117),(R Z6678 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2897 120),(R (R Z7786 u31 31) u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z206 65),Z4246,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1036 53),Z5572,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2083,(R Z7028 u47 47),Z2083,Z2083⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z418 65),Z4522,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u94 94),(R Z6086 u110 110),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2321 u47 47),(R Z7298 u31 31),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3388⟩,⟨⟨(R Z620 u14 14),Z5000,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1718,Z6378,Z1718,Z1718⟩,⟨Z2663,(R Z7585 u47 47),Z2663,Z2663⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4062 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z899,Z5305,Z899,Z899⟩,⟨Z1957,(R Z6805 u64 64),Z1957,Z1957⟩,⟨(R u57 Z2916 57),(R (R Z7827 u47 47) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4306,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1151 u31 31),Z5730,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 Z2178 106),(R Z7104 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z472 78),Z4626,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6158 u47 47),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2441,(R Z7414 u31 31),Z2441,Z2441⟩,Z3446⟩,⟨⟨Z651,(R Z5076 u86 86),Z651,Z651⟩,⟨Z1771,Z6450,Z1771,Z1771⟩,⟨(R u53 Z2728 53),(R Z7640 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4116,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z956,(R Z5415 u124 124),Z956,Z956⟩,⟨(R Z1999 u47 47),(R Z6914 u47 47),(R Z1999 u47 47),(R Z1999 u47 47)⟩,(R u121 Z2938 121)⟩,⟨⟨Z328,(R (R Z4359 u91 91) u124 124),Z328,Z328⟩,⟨Z1176,(R Z5860 u124 124),Z1176,Z1176⟩,⟨Z2219,Z7196,Z2219,Z2219⟩,Z3256⟩,⟨⟨Z526,Z4701,Z526,Z526⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6226,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z7459 u31 31),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3572⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R (R (R Z5099 u86 86) u91 91) u124 124),(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨Z1816,(R Z6522 u47 47),Z1816,Z1816⟩,⟨(R u53 Z2758 53),(R Z7681 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4160 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z990 4),(R (R Z5500 u91 91) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2025,(R Z6970 u64 64),Z2025,Z2025⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u68 Z361 68),Z4414,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z6014 u110 110),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,(R (R Z7262 u31 31) u47 47),Z2240,Z2240⟩,Z3341⟩,⟨⟨(R u4 Z564 4),(R Z4919 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6314 u31 31),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2602,(R Z7511 u64 64),Z2602,Z2602⟩,Z3633⟩,⟨⟨Z747,(R Z5136 u86 86),Z747,Z747⟩,⟨(R u68 Z1857 68),(R Z6614 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),(R Z7719 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z5186 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z6694 u110 110),Z1924,Z1924⟩,⟨(R u120 Z2901 120),(R (R (R Z7791 u31 31) u47 47) u110 110),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4260,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1065 117),(R Z5585 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7034 u47 47),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4542 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u94 94),(R Z6100 u64 64),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2342 u110 110),(R Z7342 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3417⟩,⟨⟨(R u78 Z628 78),Z5042,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1738 u42 42),(R Z6398 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2670,(R Z7600 u31 31),Z2670,Z2670⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4076,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z915 u86 86),(R Z5319 u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1969,(R Z6838 u64 64),Z1969,Z1969⟩,⟨(R u57 Z2922 57),(R Z7834 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z301,(R Z4316 u91 91),Z301,Z301⟩,⟨Z1157,(R Z5750 u124 124),Z1157,Z1157⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z7142 u31 31) u47 47),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4638 u124 124),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6170,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2445,(R Z7431 u47 47),Z2445,Z2445⟩,Z3493⟩,⟨⟨(R u78 Z689 78),(R Z5082 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1787,Z6474,Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R Z7655 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4126 u86 86),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z968 u91 91),(R Z5429 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2007,(R Z6931 u64 64),Z2007,Z2007⟩,(R u121 Z2942 121)⟩,⟨⟨Z333,(R Z4368 u91 91),Z333,Z333⟩,⟨Z1180,Z5962,Z1180,Z1180⟩,⟨Z2224,(R Z7212 u47 47),Z2224,Z2224⟩,Z3261⟩,⟨⟨(R Z543 u91 91),(R Z4724 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u30 Z1507 30),Z6262,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7475 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3578⟩,⟨⟨Z734,(R Z5104 u86 86),Z734,Z734⟩,⟨(R u4 Z1825 4),(R Z6570 u31 31),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),(R Z7687 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4178 u86 86) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1006 68),(R Z5529 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2029,(R Z6983 u31 31),Z2029,Z2029⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u68 Z371 68),Z4472,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),Z6030,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2249 48),Z7272,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3355⟩,⟨⟨(R u68 Z580 68),(R Z4949 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6330,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2613,(R (R Z7538 u31 31) u64 64),Z2613,Z2613⟩,Z3642⟩,⟨⟨Z751,(R (R Z5145 u86 86) u124 124),Z751,Z751⟩,⟨(R u68 Z1863 68),Z6630,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7724 u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26721 ok26721)
