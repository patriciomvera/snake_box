import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s36523 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 8560262142076933308496) (lf 90117)) (node (lf 18144022470681) (lf 14362001436) (lf 18144022470681) (lf 18144022470681)) (node (lf 5973286981) (lf 1022399588180606988) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 5903651739295679725588) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1384601) (lf 3383707) (lf 1384601) (lf 1384601)) (node (lf 15637749925) (lf 9372080983420424912926) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945487) (lf 15234973722) (lf 122609573945487) (lf 122609573945487)) (node (lf 7449927759) (lf 120956345892886) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 1089590) (lf 10805715087) (lf 10805715087)) (node (lf 12685090995) (lf 9298122879135705120814) (lf 12685090995) (lf 12685090995)) (node (lf 12618104419007622332438) (lf 15235334214) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496542763149099064) (lf 999906880153747488) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805780629) (lf 16912523388) (lf 10805780629) (lf 10805780629)) (node (lf 34638307647519) (lf 9298167921729048674362) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202833862815) (lf 9395748876) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277077) (lf 14899609648) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 17046683676) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1022398488803180558) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 999900282278576148) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 117656670355484) (lf 11476885643) (lf 11476885643)) (node (lf 11745452171) (lf 927843783054671916) (lf 11745452171) (lf 11745452171)) (node (lf 101553310987325458780586000) (lf 1044959918857977888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 990879889286758426) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 963882479369502796) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 12482723894) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 1859806) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915598835772) (lf 101166076067876) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 86871821664394) (lf 10603446300) (lf 86871821664394) (lf 86871821664394)) (node (lf 4765294659) (lf 125358016593996) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 6051207674188580175886) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522847) (lf 120958896029756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1220741) (lf 3506535) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 9150368773764572102686) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082885) (lf 1022413882368851988) (lf 114912724082885) (lf 114912724082885)) (node (lf 811083) (lf 14899380244) (lf 811083) (lf 811083))) (node (node (lf 25840603766799) (lf 10604306462) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 15033172012) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229187940496) (lf 1022418282294476848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1728691) (lf 120956614328346) (lf 1728691) (lf 1728691))) (node (node (lf 47830836387863) (lf 1135020364721520718) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 1035945568885194806) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 81373255860236) (lf 14564384969) (lf 14564384969)) (node (lf 140204511772894) (lf 101166210285606) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10478020867438799962124) (lf 11677319196) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8412634141899923931268) (lf 139651802185806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 7674566188674247294990) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 120959432949822) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598021) (lf 3375481) (lf 598021) (lf 598021)) (node (lf 2751782949) (lf 9371783745845017919518) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 1022413882503069718) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 6789149499130388987926) (lf 2056363) (lf 2056363))) (node (node (lf 7600770206283894702214) (lf 1008901980485435397) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071953480082833550) (lf 1116988373153005614) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832836805) (lf 1022425979681292348) (lf 14832836805) (lf 14832836805)) (node (lf 17114800375) (lf 747685503234785312) (lf 17114800375) (lf 17114800375))) (node (node (lf 963857191810515078) (lf 15033171975) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126002723126591642) (lf 1144050653250650166) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5570650139) (lf 87970325725196) (lf 5570650139) (lf 5570650139)) (node (lf 3293449) (lf 8560118009296671146032) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615255) (lf 12482723868) (lf 88521357615255) (lf 88521357615255)) (node (lf 127008023060679) (lf 126458870415456) (lf 127008023060679) (lf 127008023060679)) (node (lf 1062977070778040484) (lf 999902480899211278) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195205) (lf 8560181070686570725444) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3424599) (lf 14899871824) (lf 548871)) (node (lf 10625473221738958618640) (lf 1035951066443415580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7047159881) (lf 1022408384273760268) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 84672327663636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 8560118009301034123428) (lf 11677319212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439662223) (lf 1130494776672829472) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449731119) (lf 8560181045397803286550) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 139646903238710) (lf 11879456909) (lf 11879456909)) (node (lf 12685041813) (lf 9371954891426951331886) (lf 12685041813) (lf 12685041813)) (node (lf 122610110881991) (lf 1044959922079203408) (lf 122610110881991) (lf 122610110881991)) (node (lf 136904835801273) (lf 114359947362336) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563942553) (lf 17046741118) (lf 14563942553) (lf 14563942553)) (node (lf 11732412989545260630046) (lf 136351925076026) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699514015) (lf 114358605185036) (lf 140202699514015) (lf 140202699514015)) (node (lf 3227927) (lf 103366441533496) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 783713199668428830) (lf 12013838499) (lf 12013838499)) (node (lf 614467) (lf 1130491476929937422) (lf 614467) (lf 614467)) (node (lf 1117020816129425608) (lf 999902481301864468) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 24740957888523) (lf 125353386082332) (lf 24740957888523) (lf 24740957888523)) (node (lf 33538393350181) (lf 1135009369000722476) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858317001) (lf 1022418281489170468) (lf 114912858317001) (lf 114912858317001)) (node (lf 811059) (lf 747682204699901978) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1117004865827602437) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 963882476215304246) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 5534662810227242549260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105000063164) (lf 11006361636) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 18143888236565) (lf 102258474057756) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 139651667968076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 7305586271203111387150) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 107764756545596) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 963857187447685150) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849485) (lf 1022431474555158548) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 693636810148102166) (lf 1958125) (lf 1958125))) (node (node (lf 81605370651179753903570950) (lf 95666571690028) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943849737030778894) (lf 15435874348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 679955) (lf 15235153968) (lf 679955) (lf 679955)) (node (lf 8389566565) (lf 999907979262738458) (lf 8389566565) (lf 8389566565))) (node (node (lf 47832447049751) (lf 14362001413) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455804051498) (lf 1035951066443415606) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136904298930391) (lf 82472767504396) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195139) (lf 103365233573926) (lf 3195139) (lf 3195139))) (node (node (lf 18144022454295) (lf 117653515976732) (lf 18144022454295) (lf 18144022454295)) (node (lf 56630687899719) (lf 123159664394326) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859747) (lf 7305658328797149446158) (lf 1859747) (lf 1859747)) (node (lf 3277113) (lf 122059078811710) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014184452) (lf 3473785) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288670245) (lf 113260301500446) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 124809469149206) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 999890386807996438) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 11677319173) (lf 1187857) (lf 1187857)) (node (lf 1369121227842846736) (lf 8264979110216524578862) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 120960776290500) (lf 16845865020) (lf 120960776290500) (lf 120960776290500)) (node (lf 17114783959) (lf 96767761055776) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 15301640197) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860061) (lf 8412634134196832010298) (lf 68723570860061) (lf 68723570860061)) (node (lf 190221015138330) (lf 990883186882166796) (lf 190221015138330) (lf 190221015138330)) (node (lf 3244301) (lf 103365904662576) (lf 3244301) (lf 3244301))) (node (node (lf 122606352326807) (lf 1008918473160097820) (lf 122606352326807) (lf 122606352326807)) (node (lf 127008023109831) (lf 139653010145376) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 9529966606) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 8560262135479863541828) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3211609) (lf 14899937368) (lf 286739)) (node (lf 10625756950164750401552) (lf 1144037459110920220) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012103) (lf 1022425976460066828) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 7969714097152671875092) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812062219) (lf 86870478536732) (lf 1812062219) (lf 1812062219)) (node (lf 3959791659) (lf 102258474139692) (lf 3959791659) (lf 3959791659)) (node (lf 8781587041621250719886) (lf 1130504672277626912) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718415) (lf 122060555862038) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 1035930177802911802) (lf 14027202705) (lf 14027202705)) (node (lf 12416491669) (lf 126455514972206) (lf 12416491669) (lf 12416491669)) (node (lf 119311441649815) (lf 1044959922616074328) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531562716496056) (lf 1044956070567280672) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 32437673631771) (lf 1135043454465704056) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416589985) (lf 9372062984415078187066) (lf 12416589985) (lf 12416589985)) (node (lf 1144037465621381278) (lf 122060555780108) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162395) (lf 107764488110136) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 10603560990) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 124809334865934) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 9932619796) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 80999653353768227677749252) (lf 136348368306204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651620) (lf 963883575726948396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085573265) (lf 1022413883576811558) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023651) (lf 96767358402586) (lf 2023651) (lf 2023651))) (node (node (lf 10182728842672787832836) (lf 1026933973664432206) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 963883575726948406) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769431) (lf 78074720927756) (lf 66526963769431) (lf 66526963769431)) (node (lf 210015244697710) (lf 990888686185218086) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 33537051025429) (lf 123151745122332) (lf 33537051025429) (lf 33537051025429)) (node (lf 11953940559313576148996) (lf 9150548944137946316878) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709622460577) (lf 6493947546356924235790) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 114361826410556) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3539307) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 1134993975837900830) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960662733) (lf 1044959918052671508) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941675) (lf 6493974572352735019030) (lf 1941675) (lf 1941675))) (node (node (lf 96216999387275) (lf 125353251864620) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 1135043453861691436) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 1022425979412856888) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 8560262112390119358490) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 1117010364258517078) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11584834533905444192282) (lf 15301640246) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272265) (lf 990876589812301836) (lf 15101272265) (lf 15101272265)) (node (lf 3416479) (lf 11140579366) (lf 3416479) (lf 3416479))) (node (node (lf 34636831121431) (lf 136347495350300) (lf 34636831121431) (lf 34636831121431)) (node (lf 98530627489893313900199942) (lf 126458199326806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 7305703364793423233038) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 13959299134) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646727) (lf 3375485) (lf 1646727) (lf 1646727)) (node (lf 7046832169) (lf 9371909846634584522782) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758518798) (lf 1022405086678351898) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389500973) (lf 7674674279463350894614) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 1116988374025961518) (lf 5435957263) (lf 5435957263)) (node (lf 97318457376912) (lf 9297996778346138517550) (lf 97318457376912) (lf 97318457376912)) (node (lf 120960776175764) (lf 2056254) (lf 120960776175764) (lf 120960776175764)) (node (lf 66528306077785) (lf 7674692299359418548256) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5972893717) (lf 1117018060839911524) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 113262180548666) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218701) (lf 96766418878476) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211535) (lf 7969876242132420296752) (lf 3211535) (lf 3211535))) (node (node (lf 122606218043535) (lf 1026933971449659420) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486466157489772093574) (lf 139653278580836) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805726957799) (lf 118756785979406) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342663) (lf 114362497499206) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 15571075176) (lf 1204357)) (node (lf 15100813471) (lf 15435874332) (lf 15100813471) (lf 15100813471)) (node (lf 14564335817) (lf 138003608600588) (lf 14564335817) (lf 14564335817)) (node (lf 13282196222757367775272) (lf 91269397528596) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624254603) (lf 9060139036) (lf 13624254603) (lf 13624254603)) (node (lf 3959775267) (lf 136347495350316) (lf 3959775267) (lf 3959775267)) (node (lf 1712209) (lf 1022435873407041568) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 6493974574551758274586) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 1116994971095728186) (lf 1812127763) (lf 1812127763)) (node (lf 101167016476820) (lf 9298276001523035996206) (lf 101167016476820) (lf 101167016476820)) (node (lf 118211661586583) (lf 1802339) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 8560036937906308562980) (lf 2056379) (lf 2056379))) (node (node (lf 85231410240267290920763402) (lf 86865042718748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12617908384) (lf 9371873843126332932172) (lf 12617908384) (lf 12617908384)) (node (lf 193520556769360) (lf 127552744914956) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490077) (lf 14765457464) (lf 3490077) (lf 3490077)))) (node (node (node (lf 172037) (lf 3359079) (lf 172037) (lf 172037)) (node (lf 15369281699) (lf 6862972508620426952734) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 1022399588717477908) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 999917874464882708) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 138547525812252) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349415) (lf 1008923970718318636) (lf 26941189349415) (lf 26941189349415)) (node (lf 8265082710607389065360) (lf 1022431475763118118) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056403) (lf 7674692296060883664922) (lf 2056403) (lf 2056403))) (node (node (lf 1220755) (lf 13825064967) (lf 1220755) (lf 1220755)) (node (lf 1515689) (lf 1135020364117164086) (lf 1515689) (lf 1515689)) (node (lf 12691792317210438467608) (lf 6936642381429482881036) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884563640382) (lf 7305739406784581795878) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 33537319477261) (lf 139646432804892) (lf 33537319477261) (lf 33537319477261)) (node (lf 13758963909) (lf 9371954909019137376334) (lf 13758963909) (lf 13758963909)) (node (lf 1013431976714698912) (lf 84671925010446) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457327) (lf 1044956072446328892) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598023) (lf 3391859) (lf 598023) (lf 598023)) (node (lf 1035920284480454790) (lf 8264979101420431556638) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 1022405086409916438) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958059) (lf 999887088273063958) (lf 1958059) (lf 1958059))) (node (node (lf 113810124955787) (lf 136347495268357) (lf 113810124955787) (lf 113810124955787)) (node (lf 792729753094504590) (lf 963865983540707374) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564352149) (lf 15235219512) (lf 14564352149) (lf 14564352149)) (node (lf 8523800631) (lf 14765211674) (lf 8523800631) (lf 8523800631))) (node (node (lf 711652314142883974) (lf 1026943869403299936) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126003273486450858) (lf 1144040757645852726) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16711884953) (lf 6936696424625011425292) (lf 16711884953) (lf 16711884953)) (node (lf 3178761) (lf 122060555993126) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870927) (lf 927843783054671900) (lf 34636696870927) (lf 34636696870927)) (node (lf 118210990497987) (lf 139652339056726) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307766132901) (lf 96766553096206) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309887) (lf 1802302) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1646725) (lf 3473789) (lf 1646725) (lf 1646725)) (node (lf 12416524455) (lf 136350046027806) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945543) (lf 1022431474957811738) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484301) (lf 990895282181341206) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288604689) (lf 117656670355510) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 113261375242286) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788998) (lf 1022431477910601798) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466164280) (lf 122056528609312) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893333) (lf 1117019159478976517) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 117660227125306) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 999902480764993548) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326223) (lf 114361021104176) (lf 3326223) (lf 3326223))) (node (node (lf 999887088878043278) (lf 1135020364117164060) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5436416071) (lf 138555109113976) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 127552879132686) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408207) (lf 122060556255302) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 118761215164496) (lf 548869)) (node (lf 18144022470673) (lf 1117010363385823260) (lf 18144022470673) (lf 18144022470673)) (node (lf 7047028805) (lf 1022401787203895308) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 6936669407425293664276) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1646745) (lf 3408255) (lf 1646745) (lf 1646745)) (node (lf 12416589993) (lf 95661135872044) (lf 12416589993) (lf 12416589993)) (node (lf 122609439695047) (lf 16845586458) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927727) (lf 122055857520662) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 442375) (lf 11879456911) (lf 11879456911)) (node (lf 12416606373) (lf 9371909855430677545006) (lf 12416606373) (lf 12416606373)) (node (lf 122610110882003) (lf 16845946950) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905775456473) (lf 107762877497376) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393365) (lf 16912449543) (lf 12416393365) (lf 12416393365)) (node (lf 69823216672815) (lf 9371954898024021098554) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699579599) (lf 999906878811570188) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326229) (lf 127555160834096) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 1135043453861691420) (lf 2617548835) (lf 2617548835)) (node (lf 5302231115) (lf 1022399588314824718) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 101165002326036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624369291) (lf 117656804573212) (lf 13624369291) (lf 13624369291)) (node (lf 12550758563) (lf 963872580610506796) (lf 12550758563) (lf 12550758563)) (node (lf 12396576851988690042896) (lf 15235022880) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 999887088541499418) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 1026932871938015237) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 1116994970222805046) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571270) (lf 2056414) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208915598770236) (lf 990895283120865316) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 102265185853586) (lf 1116979577059786780) (lf 102265185853586) (lf 102265185853586)) (node (lf 13356277955) (lf 126457528238156) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 6124994650483552600078) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178785) (lf 122058407657532) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1351813) (lf 3228009) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 9297942726354516951070) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301387) (lf 1022418280415428628) (lf 121510062301387) (lf 121510062301387)) (node (lf 811051) (lf 127553281785876) (lf 811051) (lf 811051))) (node (node (lf 25840603750411) (lf 1116979577059786757) (lf 25840603750411) (lf 25840603750411)) (node (lf 91277957943850287122169894) (lf 1135030259721961516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 124806381420592) (lf 1728595) (lf 1728595)) (node (lf 1126035161941164210) (lf 122056125956122) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 47832447000599) (lf 1008923973335646294) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 14362001462) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 5682272791614206427148) (lf 16711885015) (lf 16711885015)) (node (lf 140204511707358) (lf 846767993571999782) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10478020865789331144716) (lf 1144009971319816220) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 9298276019115222040654) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 999887087736193038) (lf 1876195) (lf 1876195)) (node (lf 3522871) (lf 122058944577598) (lf 3522871) (lf 3522871)))) (node (node (node (lf 335889) (lf 3408249) (lf 335889) (lf 335889)) (node (lf 3288670247) (lf 7896125284738862252062) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 1022418280549646358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 747680005676646422) (lf 1663147) (lf 1663147))) (node (node (lf 7600842263877932630150) (lf 1008901980485435399) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071952929991475342) (lf 1135002771930923054) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832836757) (lf 1022431477239513148) (lf 14832836757) (lf 14832836757)) (node (lf 16712130791) (lf 91270202834976) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 15033491552) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1144052852273938486) (lf 1548349) (lf 1548349)) (node (lf 23220338762) (lf 7231862344203410636812) (lf 23220338762) (lf 23220338762)) (node (lf 3326217) (lf 101166881374256) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615247) (lf 1116994970222805020) (lf 88521357615247) (lf 88521357615247)) (node (lf 118211393151171) (lf 9371981940512506298464) (lf 118211393151171) (lf 118211393151171)) (node (lf 1044961022799544484) (lf 103363622961166) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227973) (lf 108864805060676) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3473751) (lf 127557308317776) (lf 155659)) (node (lf 87046200935750735069642768) (lf 15033171996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13490512069) (lf 1022413881831981068) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 6789122476433113088020) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 1116988373152940076) (lf 1400875) (lf 1400875)) (node (lf 131406606491791) (lf 1022413883174158368) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718439) (lf 108861718052886) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 918836587491065914) (lf 14026940557) (lf 14026940557)) (node (lf 12013838485) (lf 125356003328046) (lf 12013838485) (lf 12013838485)) (node (lf 135804653084887) (lf 15235416144) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905708339416) (lf 999917875270189088) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14564139161) (lf 17046683655) (lf 14564139161) (lf 14564139161)) (node (lf 12685090993) (lf 138550948364346) (lf 12685090993) (lf 12685090993)) (node (lf 1144037465621446862) (lf 999917873928011788) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3277079) (lf 936849882932035640) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 86865042833438) (lf 11476983971) (lf 11476983971)) (node (lf 614411) (lf 1022420479036063758) (lf 614411) (lf 614411)) (node (lf 1117020816129425576) (lf 103364025614356) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 24740957921293) (lf 126452897726492) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 1144016568389681196) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 1044959919126413348) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 8560036932408750424090) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 963883578881130574) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 13690830902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 5903597691702104670220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104999932092) (lf 14765293604) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 18143888236557) (lf 112155286667292) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 9298276018015710412876) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 999881590177972238) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195173) (lf 990900782289698876) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1008893184392478750) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 1022435872601735188) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 999883789738131478) (lf 1941731) (lf 1941731))) (node (node (lf 81605370723237347941498886) (lf 8925921324) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510375) (lf 16643981356) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761491) (lf 16845766704) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 108861986488346) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 14362386518) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11584834534455804051482) (lf 15033172022) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709622509721) (lf 5903651734897633214476) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227907) (lf 936839987327385638) (lf 3227907) (lf 3227907))) (node (node (lf 18144022454287) (lf 123151745204252) (lf 18144022454287) (lf 18144022454287)) (node (lf 56630151012419) (lf 9298167937122211463254) (lf 56630151012419) (lf 56630151012419)) (node (lf 1876069) (lf 990883187016384526) (lf 1876069) (lf 1876069)) (node (lf 3309881) (lf 13288128574) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187975) (lf 3506553) (lf 1187975) (lf 1187975)) (node (lf 3825541157) (lf 9371873817837565493278) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 1044959918186889238) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 91269531746326) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 11678031918) (lf 1140973581) (lf 1140973581)) (node (lf 1369121227708629008) (lf 8412553062806469427246) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 120960776290452) (lf 124807857881150) (lf 120960776290452) (lf 120960776290452)) (node (lf 16577781975) (lf 7969822190140798730272) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893719) (lf 15301910628) (lf 5972893719) (lf 5972893719)) (node (lf 68723570745373) (lf 112162668904506) (lf 68723570745373) (lf 68723570745373)) (node (lf 190221015138330) (lf 8560036924712169029644) (lf 190221015138330) (lf 190221015138330)) (node (lf 3260685) (lf 120958090723376) (lf 3260685) (lf 3260685))) (node (node (lf 122606352326799) (lf 13690830876) (lf 122606352326799) (lf 122606352326799)) (node (lf 7896134315035445444742) (lf 9372081019704308629600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 107761669537806) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 14765555780) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 127557845188696) (lf 548883)) (node (lf 10805829785) (lf 15301640220) (lf 10805829785) (lf 10805829785)) (node (lf 14027399365) (lf 1022431474018287628) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 990879888884105236) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722763) (lf 8925839388) (lf 9597722763) (lf 9597722763)) (node (lf 3154468899) (lf 117653515976748) (lf 3154468899) (lf 3154468899)) (node (lf 8781650092566125297806) (lf 1022420480244023328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718383) (lf 14765178902) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 12483338298) (lf 1204243) (lf 1204243)) (node (lf 12684927125) (lf 136351119769646) (lf 12684927125) (lf 12684927125)) (node (lf 135804250415255) (lf 15235481688) (lf 135804250415255) (lf 135804250415255)) (node (lf 136904768684216) (lf 14765260832) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 2080612379) (lf 1144050653250650117) (lf 2080612379) (lf 2080612379)) (node (lf 103366442483872) (lf 9372080998813587701818) (lf 103366442483872) (lf 103366442483872)) (node (lf 1144036915261587614) (lf 1044956069225103372) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3277083) (lf 108863999754296) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 1116979577059901470) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198019) (lf 1044959917650018318) (lf 13893198019) (lf 13893198019)) (node (lf 1117020815994978472) (lf 999906879348441108) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 81000833945388945089052676) (lf 136347495137287) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651596) (lf 13825065004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085556937) (lf 1130506871703568422) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 999900282681229338) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 1035941172919189582) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405154423445192728) (lf 1008919572671742006) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 66526426882073) (lf 5682263784414951669772) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884563640382) (lf 999895885439959078) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 33537051025421) (lf 360476) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953940561512800755716) (lf 9298122896727891165262) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1013431976714764496) (lf 693632412101591054) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309863) (lf 990910677894496316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 1144001175226859550) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301325) (lf 9932922900) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958115) (lf 6789122477532624715798) (lf 1958115) (lf 1958115))) (node (node (lf 113810124972175) (lf 126452763508780) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221903) (lf 1144052852273938476) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1022431476971077688) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 118757591285786) (lf 8121147447) (lf 8121147447))) (node (node (lf 118207768879251) (lf 1117010364392734806) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916399648939) (lf 1144039658134208566) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711950553) (lf 999883789067042828) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 108862791794726) (lf 3514795) (lf 3514795))) (node (node (lf 34636831121423) (lf 138546787041308) (lf 34636831121423) (lf 34636831121423)) (node (lf 98531217785703672605851654) (lf 9371981935014948159574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 7674638246268285353998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 120960775290942) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187973) (lf 3391869) (lf 1187973) (lf 1187973)) (node (lf 7046897705) (lf 123155906297886) (lf 7046897705) (lf 7046897705)) (node (lf 12322920480632667160590) (lf 1022418280818081818) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315497005) (lf 990893083158052886) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 1144009971790233646) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 9371783754641110941742) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 13154148420) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 990895282852429856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3825475609) (lf 1117018059967332359) (lf 3825475609) (lf 3825475609)) (node (lf 2072765) (lf 9150512904345811009594) (lf 2072765) (lf 2072765)) (node (lf 16980353229) (lf 999900281741705228) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 990899681972748336) (lf 3244303) (lf 3244303))) (node (node (lf 720663361889681550) (lf 1035941170838618140) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8486466157489704943750) (lf 136354877866086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 122060555796494) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375437) (lf 990910678565584966) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 15100813465) (lf 1117019159478976540) (lf 15100813465) (lf 15100813465)) (node (lf 15638077641) (lf 1044959917515800588) (lf 15638077641) (lf 15638077641)) (node (lf 13282196222757233557544) (lf 999895884231999508) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10403045515) (lf 102263641554972) (lf 10403045515) (lf 10403045515)) (node (lf 3959775243) (lf 138546787041324) (lf 3959775243) (lf 3959775243)) (node (lf 53331750412365) (lf 124809335013408) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 6936696432321592819738) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 10134659219) (lf 10134659219)) (node (lf 103366039732372) (lf 9372062977818008420398) (lf 103366039732372) (lf 103366039732372)) (node (lf 135804653068487) (lf 1859804) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 91270471270436) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776339) (lf 837756396002066460) (lf 102815008776339) (lf 102815008776339)) (node (lf 12349472928) (lf 117661435084876) (lf 12349472928) (lf 12349472928)) (node (lf 193520556769312) (lf 81373390077966) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522845) (lf 1044957171689521208) (lf 3522845) (lf 3522845)))) (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (node (lf 15369314469) (lf 7527055295275178770462) (lf 15369314469) (lf 15369314469)) (node (lf 12249124497688531386436) (lf 1022401787740766228) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 892971) (lf 118757188632596) (lf 892971) (lf 892971))) (node (node (lf 112159649513604) (lf 139647037456412) (lf 112159649513604) (lf 112159649513604)) (node (lf 34637904994343) (lf 14362001452) (lf 34637904994343) (lf 34637904994343)) (node (lf 941365585509941392) (lf 1044959919260631078) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056371) (lf 990895282449776666) (lf 2056371) (lf 2056371))) (node (node (lf 1253525) (lf 13825531982) (lf 1253525) (lf 1253525)) (node (lf 1515673) (lf 1144027563506122806) (lf 1515673) (lf 1515673)) (node (lf 12691900403601495359512) (lf 7231790286609372577804) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140204310388959) (lf 7674674288259443916838) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 33537050976269) (lf 95661135872028) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840344261) (lf 126457662455886) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976446263456) (lf 6125039686479826386958) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522863) (lf 14765490236) (lf 3522863) (lf 3522863)))) (node (node (node (lf 139269) (lf 3424627) (lf 139269) (lf 139269)) (node (lf 1035923583082487942) (lf 102265185058846) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960629901) (lf 1130491477466808342) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 87970996813846) (lf 1859787) (lf 1859787))) (node (node (lf 113811198697611) (lf 136348368306220) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071953480082866342) (lf 1008901980485500974) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832787653) (lf 16845832248) (lf 14832787653) (lf 14832787653)) (node (lf 7986798679) (lf 14899429402) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 1035951068658057312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126003273486450842) (lf 16643981366) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136904298930377) (lf 7674566187574735667212) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211529) (lf 14765309990) (lf 3211529) (lf 3211529))) (node (node (lf 34636696838159) (lf 963872580610506780) (lf 34636696838159) (lf 34636696838159)) (node (lf 127007083520195) (lf 9298276023513268551766) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108474179749) (lf 7305739393590442262542) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 1818686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253521) (lf 3506557) (lf 1253521) (lf 1253521)) (node (lf 15637749927) (lf 138549069316126) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967751) (lf 1022435873004388378) (lf 131405666967751) (lf 131405666967751)) (node (lf 138554371768524) (lf 999902481436082198) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 5436088337) (lf 123154362794038) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 9150512897748741242926) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788950) (lf 1022435875957178438) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466033208) (lf 10737926176) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780631) (lf 1117019160351539302) (lf 10805780631) (lf 10805780631)) (node (lf 34638576082975) (lf 9298122885732774887482) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025162911) (lf 103363488743436) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178773) (lf 118759067680816) (lf 3178773) (lf 3178773))) (node (node (lf 999887088878010510) (lf 1144027563506122780) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5973286983) (lf 139654620758136) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 5903633724897170210836) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440975) (lf 14765572166) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 122060556337232) (lf 90119)) (node (lf 53328528793629) (lf 1144031961552699420) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973352521) (lf 1022405085738827788) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 7674539170375017906196) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1646761) (lf 3441023) (lf 1646761) (lf 1646761)) (node (lf 15637815465) (lf 837765192095219756) (lf 15637815465) (lf 15637815465)) (node (lf 122609439694991) (lf 1022407286104293408) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735119) (lf 10066837526) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 1105974) (lf 14026940559) (lf 14026940559)) (node (lf 12416606357) (lf 123156980039726) (lf 12416606357) (lf 12416606357)) (node (lf 119311441748167) (lf 1022435876628267088) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 108862389141536) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877013) (lf 16912539772) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672799) (lf 125356808634426) (lf 69823216672799) (lf 69823216672799)) (node (lf 122609976598687) (lf 107761535320076) (lf 122609976598687) (lf 122609976598687)) (node (lf 3162391) (lf 846777889176649784) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 1144050653250650140) (lf 11208532131) (lf 11208532131)) (node (lf 630859) (lf 1022401787338113038) (lf 630859) (lf 630859)) (node (lf 136904835899593) (lf 7674692292762348781588) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 123151744991239) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 12482723884) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632502259728) (lf 16845635616) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974899) (lf 87971265249306) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 13690830853) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1135009369000722486) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 15571116136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585663037500) (lf 999902482375606308) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 102265185853578) (lf 1144001175226662940) (lf 102265185853578) (lf 102265185853578)) (node (lf 13624729795) (lf 136353133035596) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 6493929531958414721038) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211553) (lf 1044938474622795836) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1613957) (lf 3260777) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 9371729702649489375262) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912724082829) (lf 124804502372372) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 6125012669280108625942) (lf 614443) (lf 614443))) (node (node (lf 43433863667727) (lf 1134993976442454046) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 1144037459110920236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 712787) (lf 1022425978875985968) (lf 712787) (lf 712787)) (node (lf 8389599349) (lf 10335272986) (lf 8389599349) (lf 8389599349))) (node (node (lf 30238650327059) (lf 1026938371845161046) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638710399019) (lf 1117010363385823286) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564384921) (lf 6124994649384040972300) (lf 14564384921) (lf 14564384921)) (node (lf 1148555360443678942) (lf 990895283255083046) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478020867438799912972) (lf 102258474139676) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 47834058006599) (lf 9372062995410194464846) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892579) (lf 87970459942926) (lf 1892579) (lf 1892579)) (node (lf 3178809) (lf 13153894462) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335897) (lf 3424633) (lf 335897) (lf 335897)) (node (lf 3825541159) (lf 112160789856286) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 1022431474689376278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023323630321834) (lf 7674593214670058078230) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842271574581174406) (lf 1008901983103090734) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1450033) (lf 1144009971319881774) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 1130522266342981692) (lf 14564237461) (lf 14564237461)) (node (lf 16712130775) (lf 7674638256163890004000) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910037) (lf 1135030260460388448) (lf 1677910037) (lf 1677910037)) (node (lf 33539064438813) (lf 7600977394952135344186) (lf 33539064438813) (lf 33539064438813)) (node (lf 23220338714) (lf 90169349013516) (lf 23220338714) (lf 23220338714)) (node (lf 3178765) (lf 990895283926171696) (lf 3178765) (lf 3178765))) (node (node (lf 122606352326811) (lf 1135009369000722460) (lf 122606352326811) (lf 122606352326811)) (node (lf 127007486173379) (lf 136354475212896) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062975421309026468) (lf 120955809021966) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260741) (lf 7969930296323065118788) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 122060556402776) (lf 286731)) (node (lf 10625756950164884652056) (lf 1117015860944044060) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14027399367) (lf 1022418279878557708) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 6936696429023057936404) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812045835) (lf 1105925) (lf 1812045835) (lf 1812045835)) (node (lf 3154485291) (lf 1135002771930857516) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297862) (lf 1130500274231050272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 114359276273686) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 963872583764852794) (lf 11879587985) (lf 11879587985)) (node (lf 12685090981) (lf 9150611976940543574062) (lf 12685090981) (lf 12685090981)) (node (lf 122610110881943) (lf 16846028880) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905708339384) (lf 118757993938976) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7969822190145161576596) (lf 17046757502) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685090977) (lf 139650460008506) (lf 12685090977) (lf 12685090977)) (node (lf 1008928926440472734) (lf 8560262104693537964044) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293463) (lf 122058139222072) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 837756396002181150) (lf 12013854883) (lf 12013854883)) (node (lf 13893214411) (lf 1022431474152505358) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 120956211675156) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143965709) (lf 1089564) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538393350157) (lf 13690830892) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858316945) (lf 15235055652) (lf 114912858316945) (lf 114912858316945)) (node (lf 13651122103079349665842) (lf 91269800181786) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7748434236364146507923) (lf 963883579015348302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1135019264605519926) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 6493893502061884063756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548160517701820) (lf 127554355527716) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537319477275) (lf 113254932512796) (lf 33537319477275) (lf 33537319477275)) (node (lf 55530505150531) (lf 9372081008709192351820) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890961569) (lf 82472901722126) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 999907981544439868) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 10603642910) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323589) (lf 124809469132820) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056429) (lf 84672461881366) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590043142) (lf 102263507337260) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 16912449580) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728707) (lf 1130506872911527992) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 114359544709146) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517438318590189256710) (lf 14362402902) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834534455803985946) (lf 1135030259721961526) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136903762043081) (lf 6936669403027247153164) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260675) (lf 120957419634726) (lf 3260675) (lf 3260675))) (node (node (lf 34636831121435) (lf 126450682740764) (lf 34636831121435) (lf 34636831121435)) (node (lf 56630687883331) (lf 9371954913417183887446) (lf 56630687883331) (lf 56630687883331)) (node (lf 64328477483077) (lf 999890386271125518) (lf 64328477483077) (lf 64328477483077)) (node (lf 3359035) (lf 120960238354494) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253511) (lf 3187075) (lf 1253511) (lf 1253511)) (node (lf 7046766629) (lf 117658348077086) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 15234940950) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315693613) (lf 792716001950433302) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 11677319175) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 102266258800686) (lf 11879702697) (lf 11879702697)) (node (lf 118761350267028) (lf 124809065988158) (lf 118761350267028) (lf 118761350267028)) (node (lf 1144050661371723990) (lf 999900283083882528) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 2214797333) (lf 15301927012) (lf 2214797333) (lf 2214797333)) (node (lf 1548475) (lf 9298077849736501100602) (lf 1548475) (lf 1548475)) (node (lf 15101305037) (lf 990888684440387596) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 122057602351152) (lf 3326221) (lf 3326221))) (node (node (lf 122606218076311) (lf 1144026463994478620) (lf 122606218076311) (lf 122606218076311)) (node (lf 8486430125394151096454) (lf 136354743648356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 108861181181966) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 14899773508) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 1818844) (lf 77978150488493595035746308)) (node (lf 10805829777) (lf 1117018059967332380) (lf 10805829777) (lf 10805829777)) (node (lf 14564270277) (lf 1022435872064864268) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 999887088138846228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 95666437472284) (lf 10403029131) (lf 10403029131)) (node (lf 3959808043) (lf 123151745204268) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125265038) (lf 1022425977802244128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 14899396630) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (node (lf 103366442500260) (lf 138550143057966) (lf 103366442500260) (lf 103366442500260)) (node (lf 122609976631495) (lf 16846094424) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072827) (lf 14899478560) (lf 2072827) (lf 2072827))) (node (node (lf 3959660571) (lf 86864371630108) (lf 3959660571) (lf 3959660571)) (node (lf 12617973936) (lf 7896134317226884448332) (lf 12617973936) (lf 12617973936)) (node (lf 1843297) (lf 14765096972) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 114361557975096) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 1144001175226777630) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893197963) (lf 15234875406) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 107762072190996) (lf 909421) (lf 909421))) (node (node (lf 112709673787531) (lf 136348502523932) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238057828838834188) (lf 1135020364117164076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085556881) (lf 124805710331942) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 101165404979226) (lf 2023603) (lf 2023603))) (node (node (lf 1243006692703223812) (lf 13825064965) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308765289750265880) (lf 13825065014) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769417) (lf 5903624713299868942348) (lf 66526963769417) (lf 66526963769417)) (node (lf 210015244697662) (lf 8560081975002093977638) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 18143888187405) (lf 136347495268380) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931139) (lf 9371909873022863589454) (lf 13758931139) (lf 13758931139)) (node (lf 8302034753247350751392) (lf 999883789201260558) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375405) (lf 8560262131081817030716) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 7527109338470707314718) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306155323533) (lf 16845537300) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056431) (lf 720658407912374294) (lf 2056431) (lf 2056431))) (node (node (lf 113811198713999) (lf 1089580) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 837765192095285294) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836819) (lf 1022435875017654328) (lf 14832836819) (lf 14832836819)) (node (lf 8523800679) (lf 122060555894810) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171548823) (lf 1135024762768031830) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399648923) (lf 15435874358) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272217) (lf 84671790792716) (lf 15101272217) (lf 15101272217)) (node (lf 3547567) (lf 114360350015526) (lf 3547567) (lf 3547567))) (node (node (lf 17044242358287) (lf 139646432886812) (lf 17044242358287) (lf 17044242358287)) (node (lf 98531217821732469624815622) (lf 136353804124246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 990888684574605326) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 14496235582) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253509) (lf 3416479) (lf 1253509) (lf 1253509)) (node (lf 11342766245) (lf 125354929586206) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300615) (lf 1022420479841370138) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484325) (lf 101165136543766) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 102263507337270) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 8265060175009817395246) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 15235317828) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 999902482107170848) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 15435874309) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148527) (lf 9298086856935755857978) (lf 34638576148527) (lf 34638576148527)) (node (lf 138553499295948) (lf 101164465455116) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260687) (lf 107763951239216) (lf 3260687) (lf 3260687))) (node (node (lf 8191075032088930599054) (lf 13825064988) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 138553901154406) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 14765113358) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 8560262136579375169606) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 16643981340) (lf 15100813457) (lf 15100813457)) (node (lf 15638143177) (lf 15234859020) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 96766955749396) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476787339) (lf 112159112134684) (lf 11476787339) (lf 11476787339)) (node (lf 11745452195) (lf 139646432886828) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412361) (lf 124809469231136) (lf 53331750412361) (lf 53331750412361)) (node (lf 958547) (lf 720660606935629850) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 1135009369739460666) (lf 10403094675) (lf 10403094675)) (node (lf 103366442385556) (lf 9372080992216517935150) (lf 103366442385556) (lf 103366442385556)) (node (lf 122609976533143) (lf 2056412) (lf 122609976533143) (lf 122609976533143)) (node (lf 208915598835820) (lf 990888686051000356) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 102815008776331) (lf 963857187447488540) (lf 102815008776331) (lf 102815008776331)) (node (lf 103366442483872) (lf 9371909871923351961676) (lf 103366442483872) (lf 103366442483872)) (node (lf 193520556703776) (lf 5682272792713718054926) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359007) (lf 14899675192) (lf 3359007) (lf 3359007)))) (node (node (node (lf 565253) (lf 3424615) (lf 565253) (lf 565253)) (node (lf 1026913085091496068) (lf 7895990176750040891422) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249124497688531386380) (lf 1022405086275698708) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909387) (lf 122060555845652) (lf 909387) (lf 909387))) (node (node (lf 112159850864772) (lf 1035914784640122910) (lf 112159850864772) (lf 112159850864772)) (node (lf 26941189316623) (lf 1144031961552699436) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229322190992) (lf 15235072038) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859795) (lf 999902481704517658) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1117005965339246597) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 1008923970718318646) (lf 2039993) (lf 2039993)) (node (lf 12691900407449987383320) (lf 990873291277369356) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1148555360443678942) (lf 990893084231794726) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10477894764999764770828) (lf 927837185984806940) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369576645) (lf 136353267253326) (lf 15369576645) (lf 15369576645)) (node (lf 1013430876934635680) (lf 6493974567954688507918) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178801) (lf 14899707964) (lf 3178801) (lf 3178801)))) (node (node (node (lf 204805) (lf 3506547) (lf 204805) (lf 204805)) (node (lf 1035923583015338118) (lf 9150422816960100646942) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 1022407285433204758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 90170020102166) (lf 1859755) (lf 1859755))) (node (node (lf 113811198828687) (lf 95666571755566) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 1026916379263418414) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832787605) (lf 1022424880169648188) (lf 14832787605) (lf 14832787605)) (node (lf 7986798647) (lf 127553684439066) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 15033171973) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126003273486385306) (lf 16912449590) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 136904298930329) (lf 990879888347234316) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227913) (lf 14899527718) (lf 3227913) (lf 3227913))) (node (node (lf 10551816850933027127318) (lf 1008908577555300380) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 118211393167559) (lf 9372081014206750490710) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307497435301) (lf 101164599672846) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 15570108478) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 3539325) (lf 1384593) (lf 1384593)) (node (lf 11879653541) (lf 139648580960286) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 124809469181978) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 103364159832086) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 126452763508790) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 9371873826633658515502) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 124809469542470) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 113643491687329514818043960) (lf 7674728328156437577760) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416393367) (lf 1117019159478976519) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 8412724206189379584058) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862863) (lf 120955674804236) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 1044956071641022512) (lf 3195157) (lf 3195157))) (node (node (lf 999886538786652302) (lf 1008923970718318620) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7047028807) (lf 139654889193596) (lf 7047028807) (lf 7047028807)) (node (lf 135805726941351) (lf 6789077440436839301140) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457359) (lf 14899789894) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3408215) (lf 14765654096) (lf 155655)) (node (lf 53328528777233) (lf 1026943867054456860) (lf 53328528777233) (lf 53328528777233)) (node (lf 7047094345) (lf 1022407284762116108) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 999883789603913748) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7379454317793767374980) (lf 3473791) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637881001) (lf 1008901980485435436) (lf 15637881001) (lf 15637881001)) (node (lf 131406606491847) (lf 1022408385615937568) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735087) (lf 107762206408726) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 136348368306230) (lf 10805715085) (lf 10805715085)) (node (lf 12685041829) (lf 9298167915131978907694) (lf 12685041829) (lf 12685041829)) (node (lf 119311441748119) (lf 124809469624400) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 7969930276531855818784) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458905) (lf 17046683653) (lf 12416458905) (lf 12416458905)) (node (lf 69823216607263) (lf 126456320278586) (lf 69823216607263) (lf 69823216607263)) (node (lf 140202699579551) (lf 990900779068473356) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211543) (lf 990895284463042616) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 1144052852273938460) (lf 11476967587) (lf 11476967587)) (node (lf 647243) (lf 1022405085873045518) (lf 647243) (lf 647243)) (node (lf 136904835899561) (lf 990895282047123476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 123154362794012) (lf 1155085) (lf 1155085)) (node (lf 837765199679471754) (lf 1116994970222805036) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396644407632368042000) (lf 1022408385884373028) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811091) (lf 90170288537626) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 13691297868) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 1144016568389681206) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061571222) (lf 16846225512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105000063196) (lf 103365099356196) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 102264984453258) (lf 3624239132) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161600707) (lf 138552156323916) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 675618013592076302) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 12616974396) (lf 3244321) (lf 3244321)))) (node (node (node (lf 122887) (lf 3309929) (lf 122887) (lf 122887)) (node (lf 56628540203047) (lf 837756396002263070) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849541) (lf 1022425976996937748) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164704931299370) (lf 6493947550754970746902) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 81604190059559036492267526) (lf 95666437472300) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 15301640236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 680003) (lf 1022431476434206768) (lf 680003) (lf 680003)) (node (lf 8121131109) (lf 999906879751094298) (lf 8121131109) (lf 8121131109))) (node (node (lf 47830836371475) (lf 1035945571099918422) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638710399003) (lf 1135024762163740726) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 675616914080448524) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 999902482509824038) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 113254932594716) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 8486511197877514797142) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859779) (lf 90169483231246) (lf 1859779) (lf 1859779)) (node (lf 3211577) (lf 120959567183934) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598057) (lf 3449251) (lf 598057) (lf 598057)) (node (lf 7046766631) (lf 9371864810638310735902) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 1022435872735952918) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 990883187553255446) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 1035923580733145134) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11215841098488869093392) (lf 7600896323561772761134) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832672917) (lf 15235252284) (lf 14832672917) (lf 14832672917)) (node (lf 17114783975) (lf 999895885037305888) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 1144037459715145824) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860077) (lf 7896125300132025040954) (lf 68723570860077) (lf 68723570860077)) (node (lf 23220273178) (lf 747674508118507532) (lf 23220273178) (lf 23220273178)) (node (lf 3195149) (lf 999902483180912688) (lf 3195149) (lf 3195149))) (node (node (lf 88521357582479) (lf 1144016568389681180) (lf 88521357582479) (lf 88521357582479)) (node (lf 127008023044291) (lf 138553498501216) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 122055320649742) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 8560226106682844512324) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548875) (lf 3178841) (lf 14765719640) (lf 548875)) (node (lf 10625756950164884619280) (lf 1135030259721961500) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564270279) (lf 1022420478901846028) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498665) (lf 7674566191972782178324) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2885787659) (lf 136348368306183) (lf 2885787659) (lf 2885787659)) (node (lf 3020251171) (lf 1144009971319816236) (lf 3020251171) (lf 3020251171)) (node (lf 8191291231262545068174) (lf 1022418281220735008) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 118757322850326) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 1008908580172857402) (lf 14027071633) (lf 14027071633)) (node (lf 12685090965) (lf 9371972905825460846638) (lf 12685090965) (lf 12685090965)) (node (lf 135804250415303) (lf 124809469689944) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708208312) (lf 122060555943968) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1269787) (lf 1135043453861691397) (lf 1269787) (lf 1269787)) (node (lf 12685025441) (lf 9298276008120105762874) (lf 12685025441) (lf 12685025441)) (node (lf 1144037465621446814) (lf 118756651761676) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326231) (lf 12348538936) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 963857187447603230) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 1022435872199081998) (lf 13758980291) (lf 13758980291)) (node (lf 9150634525732254580904) (lf 122055723302932) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42334217805837) (lf 1105948) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124849165) (lf 1135019264605519916) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085573321) (lf 16845668388) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056439) (lf 999895884634652698) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 1008919575289135182) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 1144026463994478646) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 7674485122781442850828) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 6789194543922755797030) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 117653515894812) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953832472922519257092) (lf 117661569302606) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709890896033) (lf 6125012664882062114830) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 108864268189756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3506539) (lf 1171591) (lf 1171591)) (node (lf 96218610196643) (lf 1116979577059983390) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724033677) (lf 138003608666132) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 6125039690877872898070) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723245044522893318) (lf 112159112134700) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524477583) (lf 17046683692) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 124806918291512) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 999917874867535898) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546404981246148614) (lf 1117010363385823237) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11584825526706189451290) (lf 1144037459110920246) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136903762043033) (lf 693631312589963276) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293443) (lf 122056931262502) (lf 3293443) (lf 3293443))) (node (node (lf 18144022421519) (lf 442396) (lf 18144022421519) (lf 18144022421519)) (node (lf 56630687948871) (lf 9371972927815693402198) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 91268994875406) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 122059749982270) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384583) (lf 3219847) (lf 1384583) (lf 1384583)) (node (lf 3825606697) (lf 9150548917749667250206) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551566) (lf 16845553686) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389501005) (lf 96767089967126) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 1116988373152940037) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 9150422825756193669166) (lf 11879702673) (lf 11879702673)) (node (lf 120960373522580) (lf 1859646) (lf 120960373522580) (lf 120960373522580)) (node (lf 2039929) (lf 101165807632416) (lf 2039929) (lf 2039929))) (node (node (lf 3825410069) (lf 1117018059967332357) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 9371864826031473524794) (lf 16980091067) (lf 16980091067)) (node (lf 16980386013) (lf 999895883695128588) (lf 16980386013) (lf 16980386013)) (node (lf 3162383) (lf 11811668016) (lf 3162383) (lf 3162383))) (node (node (lf 122606218076303) (lf 963883575726948380) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466154191170060422) (lf 138553766936676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563297027211302) (lf 114358739402766) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260743) (lf 127556503011396) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 15571058792) (lf 1138821)) (node (lf 123705863954577) (lf 1144039658134208540) (lf 123705863954577) (lf 123705863954577)) (node (lf 15638012101) (lf 124809469067276) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 87970862596116) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476770955) (lf 95666571690012) (lf 11476770955) (lf 11476770955)) (node (lf 3154468875) (lf 442412) (lf 3154468875) (lf 3154468875)) (node (lf 8781650092016033906830) (lf 1022431475360464928) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712428351662) (lf 127553416003606) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1812111379) (lf 1116994970222804997) (lf 1812111379) (lf 1812111379)) (node (lf 103366442500244) (lf 139649654702126) (lf 103366442500244) (lf 103366442500244)) (node (lf 122609976631447) (lf 15235530972) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089211) (lf 127554087092256) (lf 2089211) (lf 2089211))) (node (node (lf 3959676955) (lf 783713199668314140) (lf 3959676955) (lf 3959676955)) (node (lf 12617973920) (lf 113263388508236) (lf 12617973920) (lf 12617973920)) (node (lf 53332287299617) (lf 14899314700) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391773) (lf 118759604551736) (lf 3391773) (lf 3391773)))) (node (node (node (lf 106501) (lf 3457381) (lf 106501) (lf 106501)) (node (lf 11342749859) (lf 783713200205316126) (lf 11342749859) (lf 11342749859)) (node (lf 1679437) (lf 16845488142) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 114359142055956) (lf 893027) (lf 893027))) (node (node (lf 79174300680324) (lf 138547391594524) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433647) (lf 1144027563506122796) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 1022425978204897318) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056419) (lf 846761396502233114) (lf 2056419) (lf 2056419))) (node (node (lf 1243008891927830532) (lf 13825515598) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1405189058262794264) (lf 1117005965339246646) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526963769369) (lf 6051198665889813790732) (lf 66526963769369) (lf 66526963769369)) (node (lf 210015244632126) (lf 96768163708966) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 33537319477269) (lf 138546786959388) (lf 33537319477269) (lf 33537319477269)) (node (lf 15369543875) (lf 123159127523406) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976714764448) (lf 8559982882616152113166) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457325) (lf 118759872987196) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204807) (lf 3359091) (lf 204807) (lf 204807)) (node (lf 8486285992611741450374) (lf 7896044219945569435678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960629957) (lf 1022401787874983958) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958091) (lf 7969714098252183502870) (lf 1958091) (lf 1958091))) (node (node (lf 96217938911371) (lf 1105964) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 927837185984872494) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352197) (lf 1044959920468590648) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 1044956070164627482) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171532435) (lf 1026943867054456837) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916399583387) (lf 1117019159478976566) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 6493974566855176880140) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 118758396592166) (lf 3383707) (lf 3383707))) (node (node (lf 34636696870935) (lf 918836583665713180) (lf 34636696870935) (lf 34636696870935)) (node (lf 98531217821735768226848774) (lf 138552827412566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132933) (lf 999895883829346318) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 14899970110) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384581) (lf 3441021) (lf 1384581) (lf 1384581)) (node (lf 11879653543) (lf 126454441230366) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945547) (lf 1022425977399590938) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906676941) (lf 846759197478977558) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 112155286749189) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 7896134300734210031662) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 16845930564) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 103364830920736) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5973155865) (lf 15436144742) (lf 5973155865) (lf 5973155865)) (node (lf 34638576148511) (lf 8265105217603160948794) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025162959) (lf 990895281510252556) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293455) (lf 108863462883376) (lf 3293455) (lf 3293455))) (node (node (lf 999887088878043286) (lf 1117005965339246620) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4899528773) (lf 139653412798566) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288199) (lf 14899331086) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359055) (lf 118760544075846) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 1008894837821472912) (lf 16912449564) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443769540) (lf 16845471756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608659657) (lf 7969822183543728963604) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13624270987) (lf 113258757996572) (lf 13624270987) (lf 13624270987)) (node (lf 12550791339) (lf 918836583665713196) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632502292552) (lf 138003608764448) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958515) (lf 7674566195271317061658) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 1144016568860000314) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 1008908577555300406) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653068439) (lf 127558584352872) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711436585663037500) (lf 96768029491236) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 837756402512576650) (lf 1008893184392282140) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1597507) (lf 123158993305676) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 5903633721598635327502) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490079) (lf 127555697705016) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155205) (lf 3457383) (lf 1155205) (lf 1155205)) (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 12249124496039062568972) (lf 1022408384810631188) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909355) (lf 14765162516) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 10603446277) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 1035951066443415596) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229322158224) (lf 16845684774) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859763) (lf 103364428267546) (lf 1859763) (lf 1859763))) (node (node (lf 30238650343447) (lf 1117005966212005966) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 1026938369496236086) (lf 16711622825) (lf 16711622825)) (node (lf 15101272279) (lf 999880490532110348) (lf 15101272279) (lf 15101272279)) (node (lf 140204511772910) (lf 8560118003799113007142) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10478020867438799962132) (lf 1008901980485435420) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15369609413) (lf 138552290541646) (lf 15369609413) (lf 15369609413)) (node (lf 827491) (lf 720654009865863182) (lf 827491) (lf 827491)) (node (lf 3309873) (lf 127555966140476) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335877) (lf 3252619) (lf 335877) (lf 335877)) (node (lf 1384489) (lf 9297996769550045495326) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 1022408384944848918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056395) (lf 6494001593950499291158) (lf 2056395) (lf 2056395))) (node (node (lf 6420178585566483398790) (lf 837765197128482862) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071953480082866318) (lf 11677384750) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14161584277) (lf 1130511271226540092) (lf 14161584277) (lf 14161584277)) (node (lf 7986667575) (lf 90170691190816) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191877664902) (lf 15033475168) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9224218816401005428890) (lf 17046683702) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9150593986187843141784) (lf 999887087601975308) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3260681) (lf 127554489745446) (lf 3260681) (lf 3260681))) (node (node (lf 10551816850933027127310) (lf 1026922976333217820) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 127007486189767) (lf 125359358771296) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062977070778040516) (lf 990895281644470286) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178821) (lf 7969885260326791331908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646737) (lf 3359103) (lf 1646737) (lf 1646737)) (node (lf 12416524453) (lf 9372062969021915398174) (lf 12416524453) (lf 12416524453)) (node (lf 131406606508239) (lf 1044959918455324698) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523735143) (lf 936831191234363414) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 442373) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 117659421818926) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713690646) (lf 1044959921408114758) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872496543862660726840) (lf 7969876233336327274528) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563877015) (lf 16912449541) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705567) (lf 123157785346106) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025097375) (lf 122055186432012) (lf 123710025097375) (lf 123710025097375)) (node (lf 3227925) (lf 14765391920) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 1035945568885194780) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 1022398488668962828) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 82473304375316) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490127) (lf 127556637229126) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p36523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x434a8bbc2f506ee0d228bac87f0f9a1ccc8b9c6a5069145c683a8870a2df065c2b3516d90ea20aa3fbc87111021fda86cc5c121b145ae36a867f0e6145a608180e0a2cf0f3c2f550f1905e43c28b2c2fd09d20ed4019516383de026c0d05161885a11728afc417010d4576213915b898a158a3c8c86d0f2145663d49157a17e01a28aac2810c61454e0628df69097212c43a87f88f97209c3e55151898a13ea3abc7570f69453e8a28730a29b1ad41ac514b8ade4052426c84d0c8d4526374873ca28f0f3c7fe47518ea221ca8a2c87f11061d5c3a88871103a435686a91438c721c8a8a0c4250cde43a289fc719053e0d7289ec29f0cc90d8638c829f0d261d1435a8360a27703742495139877e1172882c82f21e2206c39887570d32441289bc881103543c62b385650c7a43c289ac2051e2944ce03f8083043d44c63428736a25f03146f3512d8db21cd2417c87f11061d5c3a88871103a44b23a9c753105d430603490c1066d44b62b385650c721a7438e512b82460582894cf5d064a3a523a1c7190e85439633890e4a24f13342678032a24b1c643a251238e320d82731c1490702091c731452b85fe1b0a292c52b0d661492890c6870db20e0c399511f886a10cc019511d8e3a1eec88dc6d50cfe1cca88cc5c10bdd445e2e2868d07d21bac304511584f609d42f050e78cb609ec13a90e6a22717142e48256a22340d43985109a212191a424c81b1092158c3538646a21f1d5c4248646a21b15ec2dd47258e4a442e323887111022122884c84f0ac6441e3a98822a20b21c438e51038cde440687f871d20d721c43ab881b10fe41aa87fc4270d0a1a6434e873121fb12f42b150fb90ea207287cc431085e00ca87bc5670e6212f625e881ca1eb00bc0d050f3a1b62212878c6a30e6143be2e385c9006543b636b87308feb21543fa50eb8d921c72874c8830ea2207443f875710e21c7434e8562a1cf193c2f050e58e46438e438875710fe1cc2870cefb1c6206d46c050df81ba437614f82de8f77432443f47558eaa1eea86dc86710790b0e14a82c2a06740cc32350d9879e17ba405c83f10aa202a86bc64710422154426503fa07e1ce286ac5630d3a1c82869c2f50691434614a82f506a1433e2b78726a19b158c21e881b11021fca865c81b2193220443850c790aa1ee2862c2550d1e0962861c33500d243063e490bf90a61d7a2fac3a307d9083602985f505a2095a098c16d022e04c410690bd8efa42ee43787a4824303cc104411f8242047c36150b980c6017c04680b0a16f0bdc1ac50b5881a11ec25d50b38d6a1b0429150b18a06142c36150af8082060c04350ad8bf6104484d50ab844a08f2854c055074a10b41f550a78cee18b2241c483074a0faa80dc483203542960c5841d213d428e34690a1885a199284dc0532135427e0298279010d42761378332a137096401883eea133146c28a86c2a12f103423c84bea12b01542088086a127171438b86e70d8502de01f80b68f5721bc3d5508f80a6423a848c27500a6089412c508f84b2006c043508d80a609dc12d4001801e0014000806907a21d643f4c86d0fd1422e38b86e1210142262598086a10f420c2b3834b10361a7c842c75710e21c92841c7cd0faa1d5c3a98871104615942b3869d0c721c92840c6930e7d41fe1a7907d8d5615a2394c7150cea1ca283dc33f0682021a83cc6d9070a1ce242bc41b010d18de31b872510e21d5c3e688570692190c35646378c6e18ec356834910b6219c3e8506786fe416483350778d2a125a83ac8810f9941ce17a86d920bb0d4482cd0550e65413682f8598a08b220441444bd8ea2220a25bc4b700fe12f2820c49b084610f2812c3e30065408e24d859ca03b28645fb90450eae21c480e818f032a2e1c38c8ac9204a2fd41b787290ca20d7280ecbf720462e1c50c90450eae21c45649025203a2fd23e7c7cf0faa1d443a9888310461cc431e8566a07f41541a6502397ee2864822875710e240fc5fb9041103a1d4444190230e320dbc8268728a03b28640ca904110461d4c3ea905d203a0d2c1bc8b54a0831c542b3842520822e8a822c87f10364164398863d208a159c0ca8b86a0e30bdc18d506f8b86177a836c78910be1dca835c685084e1cc43518562a0d3064c81d506786fe0644832c36505220d32831c33d062d41860cb8350a0bf409c414472b8e2a1caa82ec3651591416e2e183bf0bc9416636c8b54a0af1cd439b86990c6a1c7a828d0510eae21c439086990d3e1cd41a590559106414e43a87cea0a31f3443f834b0d4a1cd2827c7150e5141363288358a097126c2cc5049882e18c2823c81b103a1d5c3a8887111061c7431a8730a08b1c6439890230c7a1a1c2b38b11031e0a7c1b0503fa07e2fd281ec197052a40f42b250438cf21c542b9872ca08319e42b98726a07f4094564503d8d560d42400c76f10da200281dc4250acd40e639a88830ea220742128673206e1a9c2b150378d0e0a3439990358c8e220c819c875109540c6362866f0e3d40be38b8742a05b0bd41a7502b85fa0962814c1970699409e440887ea04b19c4391836b1431408e5aa86d905fa25dc39a8731070a0e0c33e868514ee2c445dd829f01ba0b8c16f827704b140863a98888a03f02bc0e0501d85ea2d5280dc3a507e518ae21183cf08d918a631480850c55) (ReplayFast.packedGroup 6 0x1704526890311fe057c6ed922f246a2d7c1c39219110e215441f85ef07860ff4920825d0052037c248842d22822caa920cf551cd648fe07e92398282430a917cadf16862d5452683f1166a03940628f39879e37b26edcadf16aa293466d8f4119b2376c12e822b0cca48d42168b5f16560e1c8a092189ba32b7c5a18b55149a0fc459a80e5018a0f3c6e847478e8e0052730c0fd232d376e56f8b4316aa29341f88b3501ca03141e78dda8bbf46ac3058b4316aa2934480890311fe057c5ad83310c1a184c5a885c31cc2177c79c4e6196aa18345a885c31cc21bd488a8f569cc3170c88a8f408bbf170c2af85950bbe445473083b71eaa39ac0b483ef01fa48e47a94f39a22a1842730c5c30bbe44541db8f3b1cc20fbc07e814124723ce28d5cb55120623fc0af82670bd248bc377923d1f023d8c7bc8e6f1eee05a420383f1091246ac6ec523d8c161c4c2978b550bd22d0c36d8adf057648d45af9219110a219c404923b898a13e291bc205139d48d6370870ca45f2d5411f860b12022d6c198860d051208ec5a8475d8eba48d28eccdad18da31bc9194e5f81be00ac1f743318c62096c0af80870662397c8ec8f829cbf2fcc5ad8a791626397c5ea51d982be096c318922f0c211d7612392368c232d543068b510b863cdc2f491d91eed0cc60af825b06622fcc5ad8a791626398c5ea4331826209c4074815f04b618c419888ff120629345aa8b4315be18343088b510b8648ec7358f551e82050437a80691eae1d742af885f0b2a200c2ef84a5076e0f3c1f78f52a4772d542f482bd0ebe1bd41cd81011bda37c41f8855f0b4e0e923afcddd1f260fc42448f9c866304c4138815f04b618c43af923b048e0cc453b523b962248d430685e918da2c2c8ec8e8a8663012c13880e9048e0af44ba8bd1029239d47468dad06621bd420380ff00d23a3c6a4875d0abe2b2450c885f0b2a02bc40184a68ebf03a47358f551e82012420383310dea3d5c2af8595247622fc10e80690ebe3b8a91dc21d073a0db477181c903463ab28ecc3ef0746177a3afd1d90ebd04c612d863102622b7c7af82bb1fb948e61e7919787f2465a098c25b0c6204c291bca7702922f4291acaff029228fa919c0df2463027404fc09f0cc921ce37b886310ea21cc38e522f9e6e3d8c1928e6e82633d7c8058f9f064a3a5c895815f02fe05ec0bc81611dba01ec8098f171c86009c2cb80390352037c0988df903963b7272fc149048e397a916cf831ef61bd47b143a5892a124c1d283eea4570fbc2e383a70d8548a6361812d2441489e32e82a505461b0c912c4d109a600ca911cef71f62165c7db52218cba196c05290eea04311dc2d084b88fff19fc2f647398d0a11bc39c90210ffd11d623a83a507d9487e358870aa43b027c070520ba416486e02a8524a4331a0c36a8738a42f108c24d846ea42b37a415e8f50a4273ac40d58d70a423388c0d48eb4a41f1b94387520d8dca150c38751bf805610d48df520b8dca149429383a707d9482626584eca397472c2de5207886a03640525205881e10541d451cb8ab6472a901c17f02fa1c3a900ce3d036a36427e7cde71f9e11ac7e451ff803e00840d051fd8aae1c2a8fdc33d063947e633f90e4a3ef0df41ba8908a3e3232c4638375119946c62e086830dba47c2469c8d31196231c46685c10d061b741238295236147b61be91eca2db45b443951f584320e6a8f9c29123cd47c612385eca3db1a1c74d47cd808201148f647578eae1f32283c5070e1d47be36486690e3d1ede42a87b6a3db154c27850c9835e31c2424d0c9109147ae70b81af1ac147a670b8d61035e3a928bac4c50ac93a6e38f90c922e91ff642a87fc9ab335346ac81af1d3535360d481b51a99479e1a49085a10a1f32282c5050d85477e020804323bd4166869837920b1479614a8375069146c62f691b10691478e1308cbaa3c320f443387faa3bf0cf418c51dd8a86148a41bc855106d476e2a984eca3b3214c8ebc7a9041d475633f85eaa3a7217c3ae8068a32f12948cb8068906b20d44338876a3a305f404351cfa352469c38751cd901e1e164368784a397157404351c9a2f620828d3c187234d216643a88590d5924b627b892ca38f082c8dad1b50f114716408877d90de1df2409c81310be470e3d382108eef1efc4138776a38304540a650bb82fe05623b3d0bb0ecd46fe1f78496a37b0e0c57851a3964a468c5b147c190ce1f0242dc86710b61ab28ddc85f102546e63d1876f90da1dba8dbc813236b217c3d351b38daa19fc24883c30e7243cc2f551b1a2f61f4a8d7c37516c5202e36d84f9101617aa8d6c86f0ecd46ae07890c2a35306248d3c10d010d46961bc91a386fa2b8a8d0c10f010d467e33f86d5229d46762ac870ea33714f485fc069217e20528cbd1970eb94666409919790be200a8cac105010d464e0c58086a323150c29348238dae13142b2882310621f54444834d034b18fc39c41a3834a009c0d1518f8c721c722b5c34d0fae15aa8c6c2050b39462e1d383a309d1420638b9080a3130bd40cb90610aca1f5e3eb87dd1049461e38b86e70d161cfa822c3792259206e822881aa19f1c5486751858ca21934324914da29a1cfa8c1c8671011460641887fea2ff0444043507f832a41fa8bec7dd0fad45ee42a883ea2f3160481750d386f2)) (q (ReplayFast.packedGroup 6 0x4872730c5c72409397e02890ba9acb013c8b447438d261d0a65fc7172291083613b820c90ff014c862484b821202da424c5c3222917d602a85f4907f1a5486f480980a244aa3dcc68521d91d3e38c90b68e8b015480d474184ea42aa39fc27b21591cb604a80b684ab014c12a425780a6095a12cc05304b10976029825c87df01541f743f380aa0fca1f6c05507d90fae02a83ea87e301541f847278e2e1d02308c7170e7d182638b874484b7014c12d423d808608f2303c053205502ee01f80ba845f172411743a98b8e0ea2071c04f01c5039e02780e68c0b1714304415b80a2056a0aec05102b90586028816082bf01440af40e5809e039206fc04f01bd038602780e0817300fc05c40bd807e02f20acc05102b117862e185e08bc7170c2f146038b8a181a300c5c50c0917be2e286028bcb171430043c1808a0f021acc71906b10d6e38c835a86bb1c641ae435f8e320d7a299c5c30bc90b1e38a872c848b1c54393423b80a6444a098cb5d16aa2b7c11d8667048a04c4305923516b618345a8867716562a5c1468b5b0d8a2b7c5aa8683084a212438e4131848a14cc098922f1202021c5ad864f0c922b7c5a182c70abe2d2c8d58531202609ec7ab82bb1fa904c603e81310c623e0a299c64d0c9232fa164c3670591120e42586468593065c8419028858f15f41d28e5f091904c603e8130848b199c5aa8b4315be29340af8b5f070e120c43f888110e2091416382c916b61b1438e42c996aa17a4133860b149a2d0c56f8b5f0906221443388090db6240c47f86ef0e2614bc91e84ff1ec63de47c08f770282101c1f8848924710b1e4438855107e1ee4333864f0c921b6c34185c10bde0f0c1e78b35092202fc164864521d109165268b5515be2d7c241888710aa20fc43f888110c21b6c34185c1120623fc8b385eb0ffe090c1228b5b0d8a1bdc29984f70a621842122c64f16aa170456f8a4d16be0e1c32486db0d06120c4438855107e459c59a91b3017e1ffc12282430bd60f343dc890311fe1bbc1638f631cde0b140a08147052e00543a787cb06690b1e47f8903149a2d5436d8adf0d062d7c241888710aa20fc2e085eb07920e1c3ff82430dde439c327864922ce2cd48d9887f110221c433382c700fa03fc31685d9152e1c8c198c2ad05523592163c901010e189c8758b5084772d545a186db15be2d74526815f066208ec2ef8b5f0d2e0e1c88d888510ce2024730860b0e2614bc91d815f16aa2d0c11d85df0d2e398456f8a4d16be0e1c88d888710aa1ee43778683120623fc1fe85e921863d8c73782c704e6050491850c382be2d545a1823b0bbe1a5c73085e907fa2934377890311fe09c4861807d04b649047a050c382be2d545a1823b0bbe1a5c73082710bd20f0c56f8a4d16be0e1c88d888710aa1ee432986570d0624040439243017e03bc2478b550bd20ff43058713149a1bbc5a1890311fe49149238e6b1cea424488a90c31cba2d440b785cf1bfe139474352478282073c861821f1ddd49162d3839aa48729345af8adf070e0b2491fc28d152d398656f8a4d16be0e1c88d888710aa20fc37786db0d06170448188ff0bd61ffc1e482431cc23d8c7378f810282122c91ccdd9246303048614e6191fe240c52686ef15be2d7c1c385c12236221c42a883f0db61ffc12186830bd60f248738901057a47645a88627010e03a491f848b1bba48e46d6475f884e11ca11dc65316aa2d0c36d8adf0d061704526890311fe057c5ad86c50bbe2d7c34b8387223611a443f888711022154430883f047617ac37b86f90ffe05dc27b8531048618467468e611cdd08ee5aa8adf149a2d7c1c3911b110a219c40486110476096c7a8423b96b62d543068b510c16445411d461196b62d543058b430db608fc2f48611057a1d7c37a923a847708ec14445df95be2d0c5aa869107e22cd491783cf00fa3ddc12d8f5305763f2a198cb5516ba177c1988dd102be23fc4818a4d16861bbc56f8b5f070e170436d911b110e215441f87ff04861a0c2f583c921ce459c48091d916a2189c04392310b2a03a42c7923f9d2a48e47ce523181d22b7c5268b5f070e240c47f8e851fa205048cb51d98cd21b2488e50e7a0163e7c7c1923f1d2d374638b8cbf8dc21cfa41ecadf16862d5452683f1166a03141e78ded1a0248c40734483870e4862198c5df16aa2d0c36d8adf0d0617045ae8a4d1202057c5ad83310d8a01f412f922f1ba218a413d85c30906439c2f68cbf1cd620e441e92331102219c6e78861110a076c37b911b0a622d7c39e8b4a890748bc2348b550b822b7c5a18a4d120623fc0af8f79199639bc91981411bb20e940ed80c12356165439e919716be3ddc24191b2a3572d6c5a1855f169614c47bd50e796b62d545a186db15be1a0c2e0815f05760af48ec8ddb16be486443f888711022154430883f0dee13dc2f54ddba45e2d6c5a187170e7a48cc2af8b4b0a6237c26e8c6db0d0617046938d251f063a5c9198df9057a3d7c2f6825d107200c444083ef10c23ffc27b86f68e7b1c5c2be873d074a1ac491945df96ba24048d585df1bb63cdc6658cc904b6424412e822b00fa3c7c01886651ba2439c2168b510782173c7ba4ddb8dde2d0c526890311fe057c1388ddb00fa03a412d8f551e8239ac20392389bb709c4377860b16aa2d0c36d8adf0d06) (q (ReplayFast.packedGroup 6 0x2d5456f8683028e2d6c3628b4b02620f242c18b35149a031488985c30dd21c5c26586c321d241bc2fa91092043408429451138cce19dc38e8b2b10f21ff490b5109877e1384595849b200d43a65268adf166a0314318807d050203946f7849b1656416e33b905aa1cf37140e88daca1a307fc1cd50c38dd241ca855c2850c5941ce3248610a07b109c2b15021824a056243ac549241d21a61f6802f02b11d7e09181588793051c5ad8adf149a2d7c1c38b552432221c1e48667207a2d74362911c87932b7c5268b5f070e2d5490c888321f60f245ae873d848a15cc379c9cf20d22caa1e4c14716b62b7c5268b5f070e2d5436286f323b22d441e48b2b0bdb0efc83742eb8eb61efc17542b98bda0ae47c146f396b61b141c38b550c5218c41408533077e2cac1e4c66f2239090e292852309a605620a3d20d026105063388a9682632d5456f868302be04c40a38b5d079241cc5ad8297028219d45a886c70c1a1cf20a0c131079241cc14b8b5b211a2d0c0af8b5515be1a0c3af8f5f1f3e1cf4121869d0de6050440543c9828e40845ae41478262051c14b8b5b0d8a2d0c0af8b5515be1a0c2e083c90e7a18345a8875f0cce19dc855476186ce2c823afcb5516b618345a88297211a2b7c4828a4d0ebe1d8443483f1166a48bc06281031bd921a614b8b5b168615f45a5855f0a623fdc85b906e8ec32d6c5a183c30bd20f3c7a08b350dea15f42af90c28ebf42345aa8f5d0bd241bc85b8ffc8e7b2d6c5a18b5520323a5c39e83cf09ee2cd4809857d0abd1cf65aa8b430db63ffc2f583f122f615f44348b4b079b14c437b4141949a2d0c0af8e970282402c1e684f70b2a157c8094421852a0d421e6cb4b16862d5448288ff079e2cd443a869101d21cf21e4c6c5211a2d545a1815f15be1a0c5268b5f070e4864443888521a245ec3f383a50c1a17a45a883c9216e41bc333911c87932b7c5268b5f070e3f2a1d2c6db0bd61bdc27b8e96852f0a1431842938dc21a44304414782622d545a186db15be1a0c2e0890511fe240c4808a4d074a1b843af8b350d2248d43058285010e131407481030e1e14bc40583c307920f342488421085a456c5958821103e441c337917b23061d842f69151052e0a4c12181468ebf2d5434180c50ebe437e3059234a18b1fec8c184f88bbf040c07243a5874a431430585dea1a30e1c7a850c595be2934856cb5f070e3f6a1d2cadf149a2d7c1c38b552432221c8bd813116861b6c34185c1120a24042f5885d07862cd41d290ad010e0a142efc5df0e2542b6086858f0aa640fe2de91410ada2caa2efc5530b1d0e9656f8a4d16be0e1c5aa9219110e431c34189050bbe0e926edc28d104d20f60c989ce874b0e94247c657091d177e17280bf247e0b12098c90502622d0c5aa8adf0d0617048568905026240fc8398b5b0e2a2d0c5aa85df1bb6182c3068b5120de09142f0909109c242dc85d90c3107a15f42988b4aa1873d5c2f48ff6a1773e7437a9010a16f0e8c1f74ddb96aa2b7c3418a4d1bb62cd4062875e9bb72414098903f0bbe41cc5ad871516862b7c85b857d23562d2c2af85311a26404c318807d04f6376c15e8f56a16f40641d28d210c6201f443645df920a177a3afcb5516860f3c2e0885d108246043af50738dc21c3c386860b16aa41cc56f50ad8cce19e4855cb2b152e0a34262907f884a4422839c52f16861a0c262880b079e2cd43488610a07f2414098902196aa2b7c5268b5f070e48644439021207b2d5434185c10cce19e45958a97051a40ae2128826828f05040a387470e99408656f8a4d16be0e1c867858f1fb535361b789cf1642419c54b48d3a3e2234a440c2ff22c921d6026919690df0dec81e42c985220b22436c04f2465219e00f91be901717044054865884a41fa42fc3772311217636d916690ab1c5c8a6485386f241ca315c6810c55214622190208fff17043ff45078d66141a427c1b71a99213602491c0908f17048ea48458506469a421c37521a117462df85d08bd717042f54235807608d21d7c03d075d0ec601e83b0816300dc05840b3806e02ca0a7c049029d0536024814c82a301240a8414b8092052a09ac0390269031e02380c68197011c06540c9808e0322067c047019d033602380cc8497012c12542498096092209bc039026d0ece01e83b2849b012c1264133807204ca1e9c04d07a50f5602683d487a301341e843d7809a0f5a2f6c5c10bd91e5e43a87969073220441c479d91021e7200ac85300291f9642987e48f63214c3d8476b90a61daa418c85310891dd642987748fdf214c3f7474b90be1d2a3f6c85f10851f8e42f87e28f5f217c3d7478990be1e223bfc85f0efd1f7642f87ec8f871f743e147a18fba1e823cdc7dd0f352036418880c8f3f20c43cf479990621e62413c85510991f9e43388648fb71f6c3f348198fb62062402c7db10091fc63ed87f08fc3209c42347d9904e1f623dfc8270f7d1ece41387b28e9321bc3a447ad90de1f823a3c86d0e8d1d8e43687ac8d5b2174356464790a2191a3b0c84f0c8d01a63b180688eb71d8403447598eb601a23a6c75900d100563a680148e971d2c00a47498e920052814c37d0d0e065414a903e903b0dfc0cb834b0d560d3432286a50c7e1ccc4418875103a15a22e9c5bf0ba517562df85d488eb015423a501b809e) (ReplayFast.packedGroup 6 0x2d7c8b5813101021574389862d23122d748a08b2b0956086c81f43c7902e04c403d808116aa293459a91f116b618c41e38b4307e20f3c7c98fff0dea3fdc0c4817f1e0a3a2c0e781c91d950f1e5aa8b5b0d9e058c2a5857916be45ac4438883106e45ec87d873d16a2404c363860d108e0f2c1e3924b24622d72925c57916be13cc2ca91030cd214e42e888110f5a0eba91bc36306de492a90cd0cb0e3d47c640b81310aba1c3c370854f0b25205e0988a4d1696205c5a191f1228e48645ad85312022062491b8f14a43302045aa829316be45ac44190fb0ab21c4c90c862ca3e3205c8f8924f968613145a58b5b0a6246fc526524da15a2caa8f8c8170b1e04c4370919ca37f273c40dc2050326206a8a9c7490ee135360a787850e99205e5268b550262020403d854f16b618c43b08b5f22d6220c87d91be8ff72d7433a8d4c8ec329343b091d922922b7c072915316691d86374858321022cd45aa8a4d15be096c07280c51b9e37746fc85e90dea37b42848df08a9f1b942a7870e82632d5409887fb102e47545af876102be2d0c8d38e9522d613148f884f70aa640423b0c1310ff6205c90691d516be2d545268d231a4245ac8b4888321f646245ae873d166a1a54441905322822cac21686770cca0a7c3b0924b903a2c8239ed24b0e7a2d72925d103165648f62b683bf099614fc27451a7a28e45a48d38b2b227312ac21686770ada44e240bcb55149a48f45af8817248a2d0a924cb5b16aa2d4431486c70c1a0e92923c677227149168b59243910643ec920c83d22e919e633c8244902f2d5491e8b5f0ff629349068b5b0aee2cd4279916b110643ec44287e7110e45ec41b86d50b2a48c45ae86c522062cac85688470ffe1be437b83c704ca05dc29c8817247f1f2c199523d8ff604c45aa8905120229342be8579166a0fc40af8b43079e3a2c90e8fcb0736076c0eb821d1d9737b4765923b8136038291cc71f2467432c8ba5231899614fc867856f0e7a13a43338b51245f0eac363860d0ba147c636d888723e2221290ec2ef05da021a8f8d17b2306211c27c860b0a5e1c4a3fdc13116aa29343fd91f1225645a48ec8b5f22d6220c87d92198e7a483c5ae473d8cea1cf28f8ca4d0ff62d548f8829316be45ac44190fb241a2d0c9078b5d22121c94595520f907a20ba902c3c3108d47c69069146a3b31a4c65f5147966a2d545a183f1228d4756349902e8ff72d2c09887fb23aa2d0c8ec8b5b0abe14c4809815f0abe2d0c5a58b5b0a623a3c52684c523e22d748848b2b084a158c89b88290b3607447ea51f18a62344c68a8695149a459c595842d0cee199414f8b210346065c769501396b62d545a886290c1a404a8ecd1d523b204c280fc205203d206e2b2881b0b354766845858e8ec30a7c3b08a96a3ab1fec5268b550b062d7c8b5888321f648345ad91bfa37e2d74379d1090de5470641e8566a37f220c3a886c502821c726a6cd4d209d46ae8848b2b209e273c1b18205032607040578a968ff71fec2c8514d8cde1c72856c60b0c1a2d442f6c6770bd91fee59a8b4b02622d543158b4307e20f3c3fd8b5b0abe14c47fb47fba11604c2315c6e921010f2686587208573126c315413182622b7c5aa8a4d05721fec1e484ab165645348b491a7229242b28d3cb5b1686459c8cbcb5d231319d4867516996b62d545a886290c1a40628b3c6c522cb19bc39290cb0e39453634185c10afa2d7c1c39219110e45045ae8425219e199c91f88269e7345c41a643c98ff604c424c8adf16aa293459a80c507922d7c8108df70af22d0c1f88f38a043041407248758ffa20823fdc2b90262126456f8b55149a2d2c3fd8875225640848a4c691197d44ae5a58b5b1686157c298901090eb126456f848110e9442633c8573048943a6087821e90eb2d2c526902116962d6c526858302be2d0c2af8531098a37c4747859903aa20ac87d85648ff72d6c56f8b55097e2cd403e8105018a096c3188ddd1b9e37e46fb86f50bd237c46f687398a12157a15cc13109322b7c5aa85c1120a2404526873905722d7c1c386d507922cd425880871fb612ac59585a50e26189c2128b510cd640dc54b473982622d5452687390ff60a4c56f8a4d16be0e1c90c88890ea62d2c24c8874a1bf1d4c2cc47fb949a04c439c8b4b09322b7c5aa87fb20432d7c1c3921911121d4c43ad18d139d1fee098847f1ba11ce65a58adf097e2cd40878105018a48dc6e24725898a11c6212856287930e1c36a80c5084e1ce215cc13115be2d5452686e110ea0ae459a86910afa182215ccb430db6126434180c5079e11c43fd90db21be17aa0a3c29506d21c92098c13107921ba456f8b55149a051c5ad91150b0615e459a8b4b057203145ae902116a218a4306900b1bf2126c07280e701fe2cac21886790ae6118a810c13107921ba488a857905722d7433a85c31696160c59a81470e2e43a483785f50996442481086c2a1d315e45a5858321d1445656f8a4d0c121a4459a80c51bee03940738101004e026c78a815922273b6c0e48e948573051c5ad86c516aa1b3c1e4813115be1a0c2e08a4d22262d4431486690c1a40642c18b35018a109c6fc871d01ca21e4081917b0572209a889c3c90262444c5a586e915be293430490090c92195c3488b35018a126c6fb8b2b01ca03fc1df8460a227)))) (q (q (ReplayFast.packedGroup 6 0x150c121501f8326407a8d3d1070ac9465e7c984f71ce946063dd871ea2d31a3c2f2513587460faa86fd14d0936437c43d5115a26e158a1ddc1310776461c2c94679901a1ab22b8c5710cf1433e34586e7081e10742f2473d8d161b9c30285e504f618ca24fc55b0c421c2a1ddc49f166a04c42e28a4d0af21bac5af868507762d6c3668731110643ec39e8b510ff62d7438a84cb0a7e15bc27586c306121caa1ddc49f02621bac2a4870b0c42127c2a48b350af22d7c09886eb0b8a1c2c387861d16a20eec3fdc66922010eee5ae87150ff60f9c28a83bb213142ee26584e8a07f072474240d18542034416f47fb8e2a04c437585c50996090a24fc49f0b211bc6116854d84f6095224fd18702610f7643d871c877744241e0830509d9090e3618529024a496a098c1310ff60f7459a84af0b2a1bc45aa8a4d2012090c5a1925116b645a48cb85cb07ea459c595849f0776200c7f687e30765090e1ee8b350ff61bc40988b55222a090c2a38b5f22d245ac92f919687bb1fec5aa8a4d07ba2d6c2a68b43249a42ec5ae454d949a1bc41ee91690ff62d5488a8b5f22d612f439e43dd884e29343fd8b5524e62d0c262918116be43f48b5424381061b942a683dd04851fee5268b4b0de204c4041807f139e087c89a46f3875e1f6c03446f196aa29343788b430de61fec2be92448ff71bcc3788b43207e2d745aa8a4d166a1fec5ad90bb879e1a0436d85c1108242ec42e47fb96aa1bcc3788b4324ee29323b0c67504891bce92786f1a07e2d740988b5512021bc42bc854716be45ac443883723122d4426590cf0ade1fec33384e9245e2d6a378d03f16ba2d5452686f10b062d7c8b5888321f61bca378c131207e2d745aa8b3524e22d6c5a5808500fe240452685910dd2150488491a7165612dc3b0849b065a402c80186f1238140fe098808316aa293493a92051686057c81f8b5b24a62cd42be84af16be19fc8b59167110e2214595917b0fce10b492483bb0cee15b422e525396b62d54926c3cf0d021b6c2e0924d1082217281fd205168649d40988b55149a156c9298b5f22d649ec257903f0b46450459583b909d21acc19e91f0a4f72d545269205168649d493bd2530b25481693a813116aa240452685770af2151c59a8b5f0daa45ac881888711062cac8bd90fb09661cf45a887fb07722d6c314860d240a107a93ad277249f49d492752799072218293bcb55149a49dc2c18b5f241e45aa93bcb350b2249d45ad86c5169604c4042807f16aa240452686e9234e1d8419691c0a34f132c2a08085010601fc8d35275a4e649d4782858ea4eb1634939c13124e32404937c6e50a9a0214041807f099647f48d3d095082e469a936c677077641ba935d0fb0e491fee372855b010a020c03f84cb23fa425420b85290ff6476a934c693053e0b8a933d1070d59499633a906ea4c7026c06f51f18aae1c3a8d3c4ed0a521fee08d81588ff31d44431413196aa47c45ad86cf0ff61fe4098832d149a45a48d3911516be45ac44288830fce43ec8c48b5d0d8a1bec297925f0e7a2cd2930c423028d497e8a08b2b095615b42d9525d8246496e0be8158a4b312c42dd520b8dca482c0be81592257090c01783ec8ff71fe40988a4d169647c45ad87fb16be44545a1912b0a62062c8085115949a45243749114a4a30a4c922d24516bd47c619e8130a3b32cac5a58b35096e126c8045115a3b22cd456f9115018a01ec0728df68ff304c41968b55149a1fe49288b5b0d9e49645af916b110a220c3f3875123562d448c491f116b949665aa832d16b649645a192310afa2cd41f883cf1ffe18345a89197249b459c92652598d9e15dc2bc8b3516be45ac44288830fce43ec8d5873d16a149463fc813116aa29349288b4324a62d7c8b59257910643ec5a192411499495610e907aa4a715f48c08b34a4a32d542bb85790dca152459a8b5f22d6220c87d873d0e16492e143862c8ff304c452687f916be0cf43fdcb5522d6220c3a888850fce1b5433f832d16b646ac5a887fb23e31b148a691f0a3571b1c30686f88ff346ac3fc924ea4630a1c31851ab8ff2430e782858c8ff32d2c0988a4d0b0648c45ae910916562d5459a86810dd22d2c8408adf018a430c90b91ab0f2e1fe2918c583166a1ba41968b55067a2d6c36291c1884e420456f80c523821b3c3408821103e1ff43f3921723e3493437c51818dc21a042e086db079e210442e860b228f154c3854841884e131441d884121f64604406856908e6075428050bba19e183433a8b50a15b0b7c170829d04b1406627c9013a306207a3dfc7bf0eb53fde14f83589e0b1a446e843cb8136039a1d2cf171e1a1bd47774131874a04c40408a4d07962d6c3189019217606240bf8ecb9e2a3a540e88fda902f1d6c3df82e887972d540988817074a0f2c5a186db1d961574149871320222d7c305867f22d6221c8bd85eb09ee3a540bd817910123c547208edb0352273a1e5c08107953b2e1d28817026202048a383cb8a9e152c5ad8631078f42ec80c43a5902e04c40408b55078e15f42bb8b5f168619fc8b58887110a45ec3f383cb16b618c437683a516ba1c548c48b51249218340b08d25024f049409386c2874b15f45af916b110a1f9c443917b0cfe15dc5a186c522822cac2558555215a40fc0bd83a48797205c1e38b550afa) (ReplayFast.packedGroup 6 0x1b145ea8bbd25da2fca942c6df0da62f52158d289255e2dc45bc92ed170d08c68c382310d4e13145008baf17a215b40c984270d022e6c964866f1042209c14591d88463461c9788821103e4a143db90c723061ad41b6920f23b20d6c1cc828b054a0b940d0811d063608c497a82b115120e0497b42b18ce20dac15852f795120b1455952f5a51228044fa92ed14314bce3708b50a43319bc90c52f18ac61594213819313e94bb60a483cf0a014a2636e86df17a110ae944842b25d94bbe82390f0a5db04c453e8a7b13424bb49708a5aa5db1b64975c19506f24b4a970d2e107064ba69078a3ea5cf05e40ac52e1a25a451496fc36b146110ae94485910b1e4b845fe824182621b641c28be712fe260c2348575143e10dc0c9820525be2fe48968885110622243e090fb0f3e1d4c2b2856703be07742ce859b0d561324263842b01e204fc12052df886e04c41c2846909e61bbc89688890f3e1d4c0ef81dd0b3a166c078813f25bd4b86944859125c2163a972c67115594b8e87991b0a5c303042ba52df880a128c8cc853a88530bdc1ad40c1826203045f483850db210a2060c13125a24b5c06081a325b23b141c2879c818303041c08385241e2c5a060d20f01814b5e96b838517f51e761bb8b8c88532fa496a8a0a81831b1423480c103262884896814591061d44061c71d0ce226ca060c6c50da610dc96989871316288458b820525be21dc438887b0f821e7489b875303be07742b38565231a166c06080c3027e051421486ab04831014251880323a61d2c197824106554b7e38e8671159d4b7636c92dba5a64b660cb819313c14b5e5fd8a1d0db24b560c992d3905e1cd2968c33d241949be03c926e9bb71a246ed52cf8e3a19c451852cd854a0d72965d27f0e394b262b38565084a13145cd52c7884e10945cb529d87024a72962c37705ea065c1a8864522dd4b0e31c863b06ee0bd40cb83510fae45ba960c37705ea4afe1b4834a858b031434482c4a55f065c17a92aea54b0584404812506b54a260989289254a29e453d86c513424afc52d819506d2420c390902d10e2191489b8566a57f4afc53986c5230e29dc36e85c114da13142988a310ce21c7443b91830fce216c27d831f0df54afe3749284a57b4a5c4d052bb81f645668ac8208a52f06541b49296a57305242989150a56f091c7a852b5818a1a2490b46798cf213ea959c6c522994ac60a49150a55f217c2b2864324cd4a9e0a486df22a14a7e21380c50d1211ba949d29d03ba2dc40a4858316f14a262ba843702624a240d1929f06c64a94953819325262f9c5bf908306ee4ab2949d2a703260d8c762837717164a4c5c452ad85ea0d2a950d08306954a7e2ba9289034604c495292a703264a7c5f38b7f06ee0da475b529f83263afc0c98131254242043748ec506ee4a7c5c452ab82fe057a950d2a125530e041bb8aeca54f27841bb81971d894a963708611067a1a44906858ca5434a84951cbe706d22dfa950c193040a4a8458a8b8b052a4a7442f8bbf098a160c5eb52a1840a064c1b48aed17124a745b88583253f2de440dc4c50a62206a94ec427018a159c0ef929b8f42209294cc10708c14a5e8418842a52b28044e089e1098a0a5442f528986da4a22949c20503261b14390887110f644dc3cc87530aca159c0df81c1231a166c2648427080a03dc29b84a32523200c3bf8134a51f10b42c6528d84f2096a945c07d0102087a944d28725112156349829f10a94a268c391d905ee196415182a506b618440d086b3023a0c6c18b8339047a0efc2f684ed083a18c2943c6e1250b184432c91d8a50701fc1e05281899613aa93fd0cb0acd49f627b8ff8a4f701ec260527785ee0c5a93ac17b02b149ce3be8758a4e31a54332525785ee1b0a928c5c30d85493e8b6859aa493441c4448734a2971b3492450eb8cd243aa41ec2a3054a449a16ac097016d04c616a883d0262452c5ae413182620b541dd8b5f24a220f492b8b35249e2d0c92fc6eb07d2132c29f8522a4af20f409882d507762d7c8818b2b0ada4052929c3c30a454946098883d24871b8c91bc55316a30cf43874a4d8f32070241eca4d02620b541dd8b5f16a22d6c366883d16ba273c0c98edb0f9e068c91b922fa09e19448ec4b51949a04c416a8b5107762d7c9178b430dae490c39887350d0e0dfc56f8b21241f0a7c8ecc36d0e9d2d461dd8b5f166a4764342910916ba483c88087310cd21b345a88b5b248318742f6449f8c3a1c2a1ddc6e70d16182216ac3bb149a0b542be857716be2d0c24f924f16ba49042b788250e5645f491b524f96b6493626286d724931b14922d0470ac618e431e90e30e39127e52682d5077615f45af857716861b5c098868d120a2404371849f0aa61c3c92b873506fe0e1c5908adf053e0d0483d921d01aa0b7a8dfc33d0e190b565a5813107761a342e28905120229348c38b5f0b1e0fa437584cb0bca1814305922f16b620f45ae871522121b0c595842505aa14a429792450d3a46fa16ac27b045a095438a8125223e0564041807b0c66130433a849105aa1992922c6cd0dee218c430886b21f6409c3a985670e6a07342cd483d8d9a1b14823883d21e148be26581310dd60fa452691c10a86483438c8529164205f40cb81590246320a902d0270ac618f439851c18dc617141f484cb241a)) (q (ReplayFast.packedGroup 6 0x90c8e093010ace1a8c31e842516d627ac8338aac848720943cd8561220e22240e382428ac32e345f48ba914422b3c1b2901e84871c6c09841bd8ade071c2c78591037a0dbc38a81c70e5204c42b9904f0c92192c327866704864a1489791c1070a1c6c444879f0ea64a243538ba1031e064c2b0913f136640dc4e04ba1a5121a9c2b38425173e27ac5d082050b3a077c24c80bf09220fa494a860d23654a262b28563032610944f551c1975241a451050798d1a1bac1f485e4837b441c44481c706de1c540988573209e192c333871b038e163c26588250f3620843fa8be9159e2ea4510842503260814057843f037a0eac09782f7216213b2121c4cb0dca47042a1920d0e16090c208924a8e370e1489640c1838e0302352c37f0e6e1cd431f86a506a10b163348b8484634af40e38231230a0b1438d85832512065c2b99078a5132de426293008e371c6c96c92d6858b071c118881f104a460c8be929306ee0bd40cb884320c20a44544908b2102461c94486e90ade0b12949c81f2306071c11891852526160c2be869116f2052436f84c509f637449815293838e08c42b781c70462461441287a116fe1634374908115da0e0496c89e1040a4a4a8c2c36f230a413a96bd0790ace15cc2138bbea597043410f52c986e6413a963c197069d4af60e38130a54319bc972529d8cd24a6e3388ac6a52b28648348ba2a25f28748348ba4a16b1b848a35079a592159c2c192c68a570bdc913874e8483109c344847283bb0d5436140c181820774098823114f62e2c1bb90b483bb04c40608a7b046214ac5fe8a1f032607742b68ba7084a159c883888920f21a1c9078b1483bb03040988a7b143e064c8978bbf17ce090410281dd17ad44be213875d225312f42b341dd870a05248ba929b03b914ae53d91d50e4e40bc58a86b50cb21a441c09123079644bc5df41458e3a1eec39a40c1826203040a2852b14b60bd41bc89a11cd30da40ca92a08a5705144d080c125c204c20a2c131018205141c292dc828b04c4060852b070a1b6439792d70d8a4b4c39a8193028914ae06082310a5615b42a98131241e0db417b833d24d24bf418b8315212204ec0af8e6903264bea734ca01138239a450c452b81821cbc11885750a5604c41b682f7067a0c5c18a84e302764bf40af909122523e72734c1491cd145968a087348563152493440c1846204c40608a7d23aa28fc97f92bd14b5030609882b101822e341bb82f5032e4a841b48a2081830ac494a8bfb0d8a03042b68a211752064c40dc66f084a4b2a060c13105624a545f48bfb144215d40c9881b040a2f6490780c1162e4a745e0452b8e32030426586e5241a150c8b28527068217142958158a58719042b1529585ee0db419e8317062a0ac49078b1704624a5295cc60b23614a5619e8131241a138c09d8bd925fa057c0a48bf7212239a61238e68a16b4b6485a520b83463b6a8b2d20d0a8649bc90542b18462459415850b583463b0a703c6710e390b1655d8ac125722b2a158c13125fe475415890b50ada4b6494a81a3259220948be82c50292392c0af816100f6086c0bc80271d46381c05c81b51aa542d638b8cbf0dd2194c2b684cb0a7e1b0c291852705f6056403d821b216a16ea944c6dd0da62fca158d1d525fe0eec09892b125124b0c1589301104a45f41629303032e210c95786c516254c0e5bf853117110ac6158930125871a742628b79058a4b0c8be887d0e394c0696c8564a5ff0db496dd02f0cb21d3a958c6e90e4d4596118842b8dc21c9a158c81f104a460c8be92b1058908c60988231056210ac53d8bfd17ae13148b29107111241e431f868710be2c549078b8aa57f1b8c3025165a57e45d2215c231056210ac2d1813122ca4b6c53689a1098a452c53c92f514b64bde1bc83691047065441152db8db20e1497b92daa5fb1b8c5a852f7870a1b6496a92f6a5f74b24883888920f24be6343867f16214bde50084c525ea452c50e52c186da0e5a8b2ca7d17b2131451081930aca20948be92c125ea2fec362856d22ca2ea297ac36d25e30cf41cb42b1885615dc1188131056229ec5fe8bbf0eba109c44190fb0ace4afe0c98a1e856310ac2bb823102620ac495f92d925e22f044fa8b7106d2420c40e52f1a5b2109c2b38825220e45f4444875d14424b069608b8c856310ac2bb823105624afe53e8a69220615b453242b1885615dc118859f026249a415889f5257e064c41742b1885608c421382b10ace064c510856d220627aa158c1310856167c11885770b460ac434e910710f622243ae8a210ada2ea4337871f25db0dac56742b182624bc4883888924d20ac495fd28517820e1439a42b186da04c4978910711122084863875d241e1d3c1cc8b1705160b941585297899614a2942c6d90da62fea934c6e516a11d763429078846310ac2d1859f026215e42be823114f62f5c5df81490dbe13142138563103e460c28083cf230e2fd2118c23102610b165bc8aff032e210a158c381058908c61188a6d14d2268426284270ac6208440f8825220e1ff48bd918322fa21ec1588a5b032a0da494b902d147e18ec845871f0d8a29e2158ca6d0dbe461c53b8681079e14042399119017e08fc934875c84634bcc11892d90ada4b2440f8825230645f48c382b10d5613145008b7906ee4afa158d2850562) (q (ReplayFast.packedGroup 6 0xcca653cca723c632aa11ac0110469509e0ba816d189550968ab87810265508e07f809301bd508663a81ab181d507e8ab86f50f920cdaa0ec5730781506e0f582e2a8330414049941788a602e2653c26d04ce329aa0ad4150eb1283607980fb182528265048a0ca82b1df409b5413803e01ac05c54119a12165c688540f8126038a9f3c40f27cd503668385971a1d502e62585971891502664b81a918f1501e62384f7187150169ff8d24a8070af46195401829a47368e68538a7ff4fc450e53fd81d6455a9fdc76f018d4fe63b3820aa7ef1e8c3c2814a9413170c2e28a090c1a281a9fac02701714fce35886bd0b8a171c294852708f20fb2689cd251a261bd466c53f18b8617149f7ca190c1a284a9f6c6450ad14fae2409326a7d306548ba53e78b8a171c28483ee912b225444b8086a7cb344c685859719454f8e225841307814f7602093dc876701a43ed83b2a7bf096416d536982164da23dfc7bf05cd31a667e8d0f09ee31a29eec11d012a43ba9e9c083010218b299dc4270acd42fe20d909b822212fa02bc04900ae36b26f8d0bf0a7137b63ad87cb21391486324865105bd01660bf933a80af01346f693dd0096373c0268ded00ae14840be817f213637746f885fb0dea37e202bc00700ae148409d80591b362044447c77d02691486290804b1b9e01346f68c37186a4f7a02cc05700b205ec0bf8dc51be24f4c29e45218a4201346f6840f0816020c27684cb099e0572290c083009a37b461b8c35023614846ee8305111d14860268ded081e0214041807f0a414f863f28814a7bf057401781270bfe0fba290c04b1b9e01346f68c37186a148412c802d045a223e28c815c8a4337c40258dcf009a37b40288c37186a17ec2ff93d51bf2049c37a815d111e0f8404345198a32148436153dd8a3a37da9edc7a7041d426e041808121354f6613c8258a7af046c0bc815ca7ab17ec2ff870aa7a701346f685950b2e37bc6fb840d266e1474017815d00f6425a98ec4c526394f4617e82a306b11536302854d0bc94f3e299828120dd3d9e087811107313c966bc8f2505563d9a9e6c1090222118294cc10f25314f2e0838462a793040493153c780a2013c0fe53c5898a15a29e1c6eb0a554f062e286eb27794efe276845909d54ef626586c2a48b1b5c2629244a433486439253bba3021cc242ec5c110b94ee68658568a76f1c74865903ca24b1a442c4912490e71b442988872a76b1fe437b53b387d241e49d5852d0c0a397c13d93b1805a09529d7c17d02bd4eb64048e94907320e443853ab87d21bac29151c3a3a6470a851c5c521454ea637b92790bd5047e17d811f06354e9e399863f06914c3e9878732852715f41494217842e49629d2c61d0e214e8e3fe846ca74340f49cfd10710f61c8a9cec3cf10154e6e1b9872aa7330ed41d453978d6a0c529cac4cb0abd4e4e1b48722a7230efc277452b8e3214aa989c4b70982041424b4153805a009c0a99312a71f03b40e58208a5f70fbc1f590a925f54e36093815ca717024c07f80b6a713004c005846b01920f443f8c7f10ef14e1e14e8253270b1a3c16d5383820200b401481e3033e483c06f5381822a04d295fc6490cae1182233c62d257e18ca22fc4670c9e117a224c45b089219929bfc2fd05460d7a125c5e904954df601b80f70e994dee2eb844d07814de60798037009204543ac877d26e94dde0168029034d4dd60da8132a6af045c0d481329027019c0328063102614e2853c41d26ad428620885fb214e42841f653738fe21e3a24ac3a1075d123e2478494a023165c808476d875e1f6c3b653718c624dbe040855ea6db0444260536b80f6157a9b4c45309814d9e08584bea6cb052c0088248a6c710441f853618d6613aa9afc6490cae118a9aec7db0f054d6e0c4855ea6b3021403e84bea6af1c24318535587fa474a9a9c33907254d4622284550cc94d3e135803b009205a48ab534d850e10743848632a697157c37186c289af135c361534985c60bc29a3c129012a0d540d353458efe1dca9a1c1290d854d0608a8132a67f09d412a533d8bb618ca99dc51102b94ce608b81af02654cde23c851d07d54cd604a80b8a66702840d053318116032405991ad0ee14cbe099930102994cb63748610a657022c06553298142069a993c09301fe0382992c733264741541a45025a44a4c4c291815720494c8688f92faa63f073c0b3931b02321dcc3c4814ca2bf01148af531d8da214c427c4835a24e13b22e8c8350ba13b9607780ed1dc94c6e04880c8a63303ec0788dbc9ee310141ff8f70a62f101468453158eb61f8430d5313a44a149a988c6b50d82149a85bc40b216d4c3e3f38884828b1b640a2530d86d64c2e3388722a61302bc0e25307820e02f2982c17b02bd4c0e08080e4a6031df43c352fb8d1a1992972c09503414b8607f80bca5bb1a1c3994dbf83aa36fa96cc37105ee413c328835ea5af126c5cd52bd84da455a94ac29f21021ad489152938d8a1c82944c35b06ba1ad432c8610a3831dac3c051b3853e448a897c425087d2e868ab8ba0a0cf44dc3ca50378d9a1cd25d0c8150a752ab633787228f3f048c0ad46a58d4618f42b14561911221ec39b87350c6a1a6438e423196e2126c5b541bd8cb2448a060c231037a0302121c825220e45f444486a4837b15bc0de857325b2) (ReplayFast.packedGroup 6 0xac070555585fa54f48915553a79e18c483748499092095aaa8c681079e210488c5049909221662f090490a651ab636f85c1079e21643568329101a1402aa7c57f2a9b03740fc513b8d2a44eaaa5c4250c8e209c8be882110c943f687684c521f9552604a80baaa8f0a7c3a7554581a6123aaa1c11b02b5174e33486c90ba5422625a9088aa831c7c8b89176aa7f064c87851b18c1a46c22b5c1970e6e1cd431f863d0d4615aaa9ec029005a0682a9dc4252a5941f6343829506fa209c3e9882120fa0d428c0d1810e6554e6196839490b3170442c400782da001a850c27b21414d2e2e2934aa643171499050258b0a4092440c6c1110153ce14294f2a9431004a50543982da50e28e2c171238951ae1fb946aa90b05a4a42543d809a50f2913c719244d48ae02a922aa19b109486650598db241629f0c3fb27c1545e0bb9516aa0f1024a8354a983aa52a28e3c119238d511e0b39446a97303c4a5c53bb8d9a4eeaa31c09128c54e26078938882a701d40a9537982ce4de29c7c173271d4b9e08d92e6a14f0a1c8535371883a4dc2a98c2f52a61540e0219502aa031024a80553782de04da8d0c051234152f607894bca8cb03c4a32545382d6514aa9ac1e5289d50d60819434a6eb05b49ba533181d64cc224ac3fb0929547e0b593808497099c12542178afe085a8d5c6cf2355527e0bf951ea6f7106c9bd447b882211ea163c371058d51de0c49476906b04e441a533d85024cf2a34c41728d1510e13d949ea7f707bca21485d8d02217299bc40d266d4cae075932aa63309f411e4ee581e23b92426c0fd26311ffe36a87fe908f059442647bd8daa211a174c0ef05d24fec3de543b820650ea02bc04700ad503e07f940ea26b102c89a4475881a11d22fac40b0be91d060218740aa671a5406e82e2aa630a441bc8348aa5f170481a911aa9c70beca71544982e25122a96c1950acd1f5e3eb834eaa57159ca94c4bd0e65549e31a863b264954965ae8b8b06ea2c528c9c2832325548e20d9521850a18ca9f0c16b074213dc1d893e10a75547e289815caa3b042c05e551b881a11e41f8551989be1b0aa8bc6f506695456042808304aa00b40ae5513809205ac8e95511a0de08f216bc2a105ae027aa87c56d0b215436082848103de48eaa85c64f0925542634a8490aa0f09cca82c17723a5540e9368740aa0305dc37a853ca9ff00f43f191d329fb00241d754fb82121cb2a7cc10324c5200640084a0a9ef00a4106945aa9eb196433184968ecf1d9c09054f3a6da416c31954f18216114c99a54ef8e7a18a2a76c1cb1a6553ae08280e290af0a1442b54e98146028433254e782220a1417854e5821e130223dc5f308f60fb2a71c2f900655386284858ca9bf00c411e533f844a4cfaa6ec48129b7041425c51a182f64682a50d4a1075d495e38c9256a9b30b34436c10310d910ee211843aa9af1acc38745078a4a1b942838522a953518408c94a8a9ab1dbc3c280c926d7002c0a542e180fe4daa16cc2e10cb20b62163c74f0ca20b1aa69c36713b9175643c88370ba95346080923aa99f13dc7d754cd820e1cb29ddc6c52775214e14a8852a99702dc22f51e3822a478a9a0c1652681532628e815aa68704ac9a154c7811603ac05954c584460922a61c03d07fe455a9fcd3f9016553062cb820ea97f103c04354bd81225192a5dc1ab006e03eca37c16728dd52e60ec9464a96f01348e154b583d2087a9f5c1f127d552ce206847d07d552c624481eb264d471609991c50a7552be8ab87a90415505e0859416a95b120408280e0a9571074a534835804e008400c802d106952a6836814aa94f0624a2c54a58bce0962a51c5f904b152869f08538a93f17ec12c549d835e522aa4dc41107dd526622c80b8a7ef4fdc1045497820e02e2a4ac133292742f41045491820e02daa47c693230e4f6416d548d81ee10e4059548b811a02ca8e3c1670392471c0a65489850e021aa43c16904e652160a59483866a50fe3e5878ca3c70594a1f91e28f3f07843cf5481811603ac064547f824e056aa3ec12302b951ee1409094a8f31a448175477883216c42af5355809a4d52a3ac0190042021aa39c017003e021aa38c3030d8508460f68210a72b01ec03f9394a8df01240e4915890b3216441d9118a8db1b9437183eea8d701341d086f2a6af05b49ab545b812e026433242118a1a516a003c03904221e943d3877d23a6001c09954698bb60f02a33c2c1018d519623580c8a8c7075415e80c6a8c3075498d542580725092a2fc03902e21014a12545d8ade1caaa2dc17f0f3d516601f8107010d515e1d787ad0fd545262c19148859b0b341698664a8ab07b43cf545389ee0532a28c081010617ec3184cab84ca32aa99ec417267946de10591b70a71513e2d1821ea89b05fc286815aa47f48fc3ad544b807605ac02484092579512609991c50a711216242901aa88f09ac1918332a88b12241f55443891248eaa20c4cb0a8613b2a1fd301026550f63f7915700060f42a1dc09d059a038aa1cc20b217a04caa1bc40b091244d242bc11110ad50d616782570052038aa19c03d0802455a699c091018d213e4278d33035a34e2a10d421037206b4601543189ee31aaa17c09b21dd4c7e076931ea85b31ec2cb8c78985b03b4616542b82de04caa14c16523c704540a54cab8642))))) (q (q (q (ReplayFast.packedGroup 6 0x15328c0c6d9230121be89b907510dd4ece34693b2a56f0e0c95b56678b3616640b980fb247d59961b6835a84830f3c12056638f920ccaa94d52922e959862c08726acbf154c387565d8d221232b2dc48d2cb3103c1f752d38dca1c422b0d1410ac21cd488386a308e120be36292ee87bb20bc87892d30e6e441c34c863507b9595e0a48e92a473064c91c565588d63a32a44c41b2911594e21290fcaca31a448bc564f8ce602bc866564d884e1a1487e564b8d9a1cc2929d25308d959260c48087081e10642475647a6be138495f519189964642b22c48d092203742c7564384ee08ac1658254a6cb1e243d79364ac83022c063563f82be05643728126ac7b109433980af087a0ffc897563b82e2045c93956398f0204d2b1bc0bb2a920a941af4d6b8c1a091c6b550df8a62437a938c29f24e154ee883953aac6b42f409b5633822a50922b5c37f0ad5574e2e195d29cf706d473d555585465552a8bc2732a2d52e604894b8a8c703bca31538987f24e220a9c06d02a54e3e0d6938ea4bf15dc92f56318dae57e288cc6d5223158be84a8087009e123ab11c3392c4558b603e8632ac5718345f85201ab46040c0fd4f0fa4023c3a3e8c2f50fa24792b14c15d004e038a522c3771489589e20c84b8ac4b40bc324904e8bcb1b9c2f24643903e209442d917d0c860d3ab11c281063955063389540ac2f020cb0b562184560972b0fc69322f1587613e839cac3743ec8ad44fd809a012427e559386ea28fa33ac6752b25586606e9076ac2f01ec25d5611840a3beab04c6752591120e2118482907343ac41c91b0a1671c5c37486c30a5a42cc0bf9605824e0562acfc6e92b3d479617a91e4ab1715dcac5532f822a4cbaaf1c6eb2c0955be1d183c0a587414c87d92c2aa571dfc9a0540182d65002962c4e909d60ee4b085033a06658241b492c5136540ce81983790da60bd450f8195208a220c829952aa58b0d9cb0452ad8b0a4eaa819d2ad28ba410c1bc86d32c2e27ac822888321f6414c96289a1136643ec23886a70e4a2804212872f052219ccab79039206627d44e0867f0b0a0374af1561786f21b4cb0ac2f5032a1f3ca9555e3abc64072b09c41509dd55be34295f92b4e55bc44355a7ab4e57e2a95c3510c7e1914a95556f8d4e55bab08c13b010d583e1d584eeac1b109ca9645b38a7e15dc2d952ad86c658241b992ad208920762fa85288ad7207482a856aaa9f0864aa752ad9106414c956488ba2fa222c3ea9107098a1ccc31e8568a55b0d8ca9892ad136d149e29386eb0be9582e2fa84ecac131b4cb045273a4e604d2b04c6c52301581eb039530aad30654ab45607a2fa222c822560587d214b2320c1950c81580e1bc8822a55b0de495655f98d0a1cca8c0c2f506f2549c38f95f92301293652687d4ac031d5cab855ff8dd60f8429155fd83663582429c68710a557ee33082de848303141205181aa4e4602afcc8710c7e41d486952ad832a4ab2afbc12502c155061b39540abeb19249af8465082612faaf9c1ed254957c614190aeabdf01ec17855ed830e087aaf5c051009e07caaf4c1950ac9579e14890588fa3091c3e887c1065500b6016819e8d5b1a0435655e5824e0582af1c69520f20fa483b94f5091e10b416f95e188364db2aefc17d02b94fb620d84b8a5874fb41a8522f90ee21c442d913725850dc61b8922ea02705240c9915120261592ab7c291084655baaeec27b04b5576e3488589205d57668ba95d7897a43b2aead4e9034d574e2e286291a4957460d48e3aa64b0df434382952649573ea74819eab9b037434a913b2b97198c16f55c98c221c9c348858cab8f03740fd55c5a36a0542ae1c6710d0e4eeaae0c6850e611ffe30687feaafb1704abe51198cfe44628f6c367052219c48f655bf86fa4b7279ccf390e4137b61378deca86b09dca1a55bd82020382addc27705e156e67db8fbf0dea3e22adbc6e90d8555061489540ab6b0c1c36155b38086010418d55b197be18345f0554382f2550aad7c67f2a5d56b606e82d8ab57091c88c55a9893244eaad3c4bd2079569630691ab24f21ffaad1c1fb03ee026c07144d18a4e149426883eca27b1c5c349913cab433c4c71f81b51b29567e2c38726ab3b10b42305579a9d255e2acdc1bb1a9556661f3854cab2f2b1c3068ac88bcb1a2c2f255958dd21a4c2c38608ab2701140218532ab231ba4291558f8b821a042138826ab1b516c05d558b895616d2ab2c57f2ac9562633b8460ab0f07249fc467b8bb219eaab2c4ab2ac9561617b91b2ab071b8c2f252618cde1a24930558180a6015430247b184921ec43c5557f884a10f291dd23b05bd4fe604680f303564fe29fac07b27e955f6340910e869b15a4322834caaf702540d35579a686069aabbc083010218ca3ecc7d90f1955d613c82d88c8315a4320885a8bdf1a2c37385ee90830f3c420885caad710b4ab55573895610b42315571815e19cc159443f884610fa713ce271aee06d4779556f8ce6209a73dc1bb1de5378673d81cf1bc155b62138568aad712ac2494bef97f22fbc3068bf49d130f3c7445569884a15a2ab3d45b01715596216913aaac7042405e55618c92195c22e555f9bbe3bcc0e78e78a1eb00ac87a555da8b6212a1f3c05507ce00ca86bd0d70ad1556e085872caab3014402781fa9acb0b6c6b282e2aaaf) (ReplayFast.packedGroup 6 0x521ab67c5c30b8e104cb675715ae2a3482b8dcd0708d633f22e8c6c90ba11e7e0bd879ea507170c2e3809508b24a0ca4c562b80a2048cb1557198b4a079408797178312087ab8acca303ca068c1b6865d0d7e0d62b89c107043d473e08686b1050a50748e7806d043e0e44b2f4cdd8d7a170c2e3841719b95c460c081e521d15c3e67a84e71a355c360f0821eae17492cb2f57098d621af402880550a51237619488dcae0f0afc1745705830a5c0e20c855eadfb1ac435e85910b165b8e0f88528ad7f042cb56c45301795a46080821eac5717242e3803f2d2108ee13b82cf047533663d2877d2a6d092613283250491309e306832a9847309c0e481cb18453326329865d197b013c02982e296a75b8c66c8b5319de0c842e285c9197a5b8cb158d250ca619742e185c52dfa0b6cb56862896a75afc2e285c916a609746648ae496a75b8c35886530cba0b6cb7e870d16a55afeb7196ad16a717145ac85c316a65afc5b056ad8d62170c2e296ad0e195c062e285c904ee0962613cc5903aa309ab7fc197032a2692b15d6e30d62182c386962aadfb17142e496fb84f60962b7cc7a304115bde2e185c926320c52b7ac64b209d32f612e8cbcade75b744dc56e3adc6349419e962a999332f46648ceeade3154c90f56edadda3252b15c5c30b8a0cacb158bf6a62f4c5c20484071a094c5e98b8d10a7c7170c2e393e2addf34242f48cb8addb321c2f48ca0add35ba469245d58cd21b242ea90eaadd717142e493d8add332f42f48d00adcf349467a85cf195943be0cd819d21dd332615d8cc8adcb170c2e2924aadc70cf4b70c5c50b8618a2b6fd6dd15a626e41b48aaaadbb5b745c9836b13cd5b761b38365144d5b6e08496d9a8e602dab6bc41d2839432686496d5836a06ac61d541d850a5a928d5c65b0b86192c2e3941d08c60f023fcc7f90e3d33769df83c0981f303c66e843919c51fe63fc91aaada7315c61281cf18e15b4613d8256a193432461e56cf889e0f02b66c56d07815b2e6568cc905563072b64c27b04755a1e2e285c72d0d5b1e2e185c926315b160059374ad7f1834ae956ad8e1e1074855542f824650bab32c41d0c59500ea018cbaac63106425f452bab6614aaa85c5790e4d52fe079816d036a08228cac419232944668b590f322313b7e76f8d6105563ba2a3dc1e520294a16789900f0b2e401a802c6492a151c2e2a1870a9ff30ae48f0885c9be740146f9846b1ff149968048ffd08d637da81cd0fb0ea211c434e914c9e8f16644158bfba1f645725fccd891d9a06bc71b4bf38d0a592a5f6c68b0dce56025eac40f083212325ded13b2c6258625d2c57d23a92e26021947a96b709e412a4b1380a201542964acb927624dc0194a79815e2ea2526d2651709287618293c091170154a5f466d85ee59921b0c365015e2934832432b86560d848c28b89230e2fcc1b99625111629e42c48bbd0d0219b2445c32b06c246145c48a1d032a2f54412917d20720ddc5ad436197f20d84883887b143a5b2c445436186562e945c48a1d17aa063c0c9969514f22b2cb5f836b06c20eec5898b5b17e60974123836d1e8d2f56b56832a974b0cac50e81952c1a2ef48a4917517a90cae50e8bfb06562e245d2966f17f228741958b89032a0dccb634ba586562e245fd9107111241145ad466d943a1ca45f685bf15960d94148866d2a9644245d25039943a06548328aca86570cac5fc96c917f60db49078b1316b62b2c94290392d890caeb648a1d06565b2e1b58acaad932fec9078b1307062d6ab63c567084a5b168218ba4ad8744dc87851c9884e456c8e490d8ad8305f4a2a432b97f60cac3dd888aad7f161c2c48bd522ba2ef2b5ec37328b95aee0c9933aad730d9c148837d1d371a1c74d552f8cfe0a44339952ead6f0dbca2e56b585060bc2b59c67106d61c7a445c88b0e455ac6213915d10ea11cab57c0df24c64b32a9cc1cb1bcd222e3388aca865744b45ad41a5898a222c961835111060692161c37505ea0b0c8f2832b05ca0d8ca9c56ad8aca159c262842717aa45245de556d898a55b2b18c40d07dd436636d90d88fa31b743e85055a0aa58c2b55c43501b2125a885c5bf0cd2442c8f756a990e21c8a842d085069d5a9e8be887d0e455a962e285c30c5d55fe337957ea64759ec4384e9b9d365a9434f9322ad4b1ccc34c8e9aad470d9ca9853a78db24e9ab50c3670ce20a443ea887b032a5a7e38f869f069d5a7634f871ead374cfc12a827906295a66140823cad2f04e4096569585fa0a8c89156939cfa073c6f150d98d024362b48c095006549269248566ad1f07dc04d81faad1b010c0208318a7870bdcad993c2a58f065c963968b8d561592b44c4c5032e15a290bd17123dd120e2df866b0906485a9d4c6d1079e1a049d443cd8da20f32b43c41107d959d62df96748ba319a42e890eaad0b0db40d156838cc61172b40d45b016d53460f194d0acff40cc5a3567d86fa290a3ffc87910ee45ec3f387ff064246aa9d4c60d275159ee8139120a40b44dc90255c1897a5702b3ccb7520662ce2b3bcb8b20662d72596d033165959d63368dda95370d9454d5673a066274ab38ca5f241e290ab37c19521e12bbe570837915dd45ce39b87350c7e45ca33cc2f502921b7c33c48418db62102b36c111097559ae43c90eaacd305b4a4a454d87ca)) (q (ReplayFast.packedGroup 6 0x1da4a6385a5182d019667a84e50b8a11a42fa84132d9e01142e880648ecb5ba44a3406599fa305c0328d0e8ba3104c08785a58b5212fa125c5a92e2101960758037237606040878047017e194c32e83fb00ca544c6428c630622427c62e8c5f0446092c643828705ba318404382ab057a2322125cc5f0f5e31ac12582bd058230fa032c181021e170c2e4825f010e014c032823d194d0196032825f07f6170c2e2862f0dde31b429d41538b8a11a42fa80450d621af42e185c7192a11ac64b8c9d08264f8cb6783c1180a10dc01b80eb298e1da43bf91bb02a6139464c83fb0b4a316429484f72a2605ac4ff825f0a76184c37796a51941169605f8051023648840f692e682a71ac432986bd187a13ac9a085a518b21434b9140cb925a33d40658153192a17442e185c708160f042e290b70bea02fc329865b0926147462c876508b2326a3b2c4370cb6192c6028463298e139c3b4952b1879174664a85c50bea11e464e415399ea170c32585c50b8e174420993e3021e5b3c1e0843702a6304499881c7198255cc65a89f313e25bc46138cfe82a7170c2e38413078217142fa84ab216e10dcb67810f27c602fc6608153038e078499893f30a8618a49ff8c1a8ba302fc67a86530cb6170c2e28765082e17442fa90b7092615dc2c2928b0c5e5b9490645d1817e194c32d85c3092227c432d8653017e12442e18cf50eca105c35885c5137a18bcb72919d19ea105c44f860b28b246ac2e849bd817e194c32e828504f6331465b82dd057a26f23b2c0bf0ca6196cb9986530cb617142fa849327ce487ca0240cb925a33d4b9a89f90196342c2e185c708260f0421b8c41298e4cc43b487650efe1dbc9958c3913de322c61f8c452a6e333a645c6b10ca60e1c3088b5293df31042e185c708260f0421b94c70eca1dbc9959331038e043c9f186b10ca627bc1c38b530c1216a466049ef987227bc6678c3f8722330a4f7c4e51882170c2e38413078210dca639331038e1da407580370786011461f91a113dd30fe023825f190a33b261ccc410b86171c20983c1086e531c3b2876f26560adc3b4877f2662071c8d680eb006e011c05f85c50b920af461c940304ae09e412f8cd7190a54dc68884e518a130e608793e307861af41fe82710eb230e409784eb0b62330261cd6cf008a17142e48c8b18720144910811b04ba30fa61ccc3909ca27be20993f30b86171c1e096cf021e4f8c3258cc12ae616a44f74c8b82c6170c2e3841307825b3c08793e30c961d7c61c84e5198255cc2d49730987317142e48c3f1872095c13c81691885302e3cf810f0d621af427285230b525c32604c1652c65032e1e18417019603ac0778c8b2d9e321c60540cb8b86171c20b83c1086e0f0c06587690ee6531c64593e3021e5b3c6438cb51816302406681c71981302615b82bd2d923022645c5c30b8e105c1e080bf0ca6196c64540cb8b86171c20b83c1086e0f0c05f86530cb6032c0e393311882322e2488c1308b2409444f9459050a09ec6588cc7057a32e2620d6cf1839032e20b83c3017e310464580cb011632c49f1810f196a3302065c0bf0786322c62085c30b8e105c1e08437008e032c3b891ad016632c4b67877f0b86105c2e2862d2496097c1408c0d180e00eca9b8c8517fe139460a4cc1a04a087a65ac6b10b8617142d8862924961c3a658c5c30b8e105c1e086530cb619742488c1308b2227c81289bd2e2a5162645c417008a473a620c4171882321e2e185c52155310662082b72d9232c415f8cb498831dfc15e8c40990b0feca824c418b86105c35885c50c52492c8558cc12a6e3104272870e93f3170c2e285c7192e104c9f196cf0782301421b8037011603ac05993310ed21d940e3876f01960adc4fc96c9190e0af48558c8a93f31dfc3ee804719420ff44fc8c9909ca30f49a08c59190a323c0b7827323a53216b758ca107fa0f0cb7683d709e64eba4fcc3fd008e1af4297950709d6323c1888c8504da544c9738c588ba317444fc57378af2161c10f5735925a196c1e18653017e1264b99c49113e95cc635886bd0a461e7c4f7cc6913dd5cbe1b3871eae431af42e185c707821054275571584f60b72496ccf52e2a24b4b908c9b0b86171c22c83c100fe02f2b90cc052192139c64d492dae2a33d4b908d1b09ce24b2b96cd13065524b667a80bf1a3631f4496972d0cb64f8c32984910d625cbc2d19722ae5f31340d78c16ae5b196c9f1865318fa124427086b10d7a170c2e385230a5207a42d191330782543cb95c6b12e53194c3084c7da7c60114329865b0d7a1afc2e280550bea42dc910849309ce1474096492d99ea346c9f18c7909c231ec05f80450d62194c32d86bd0d7e1adc2e185c7092231dc23584e72e520f0463e8529245224b462b4c7d8ada196c67a93e30ca6124427080450d621af4028922118fa148c0ab86112a1d31f663e81e90b195ca667a80450d621af435f86b700e201fc041922918fa5c9e2d194b4a04b011435e85c30b8e020c040806d00f6062496283c082a7197432d80a5008a1ac435e86bf0d6e170c32585c50b92171c02a840b216e48841e08463095612b423c8153043e055c81284e52451054e0c48152ae4333d408397211a3531b627b8c6cae4b1ac432997238c22162ab90c45901795b8638796e0ae3f1714314571d8646) (q (ReplayFast.packedGroup 6 0x1940ba928325c202e40138089094a00e44b991d31be231dc612877309e613dca328c57038e056a252cc47187630842358c0b0ef220142524923847601940ba8cf527c625e462480391be1129e67a93e300ca24b49708a0c800733d468d93e300ca1c4468d8cf527c64c5c00380cb02a6000c11d806502ea0cb449189570fba01a440293e309ce129c624495799ea4f8c27384591892311c23592e11841248e68d8cf527c64c5c0038153047601940ba803900d220146f884a712f122ce0d5948a8fbb00e401d8037180e2ffa11dd6eb13e1000e032817519ea4f8c2e1823b116625e42508803237614f468087dd26aa000c1e9860d12ae15b4491497989e601940ba8cf527c633e402684f71a0e31940be945518f225cc2738c4892e706a44be48b399ea4f8c032871181d224b45068093293108ee0ba8539101e1fa438880fb01f224b467c8cc707ae08ecb7747118a722054616943d19f1054e67a8d1b27c601942e185c50b8e17d420590b708d20f0427984e7086e11642b68711141a054a388cd1b19ea170c2e3840b0782116427393e300ca50342cb940b1872304a0a9c1750a7230b440c8c13189200dc0da88a500d1032e032817519ea346c9f185c30b8a171c684941101f6032c2fa840b216e11a41e084f3086e30b2065c06502ea33d468d93e32822032c60d88b31a1203ec98b8cff009a00dc8e987a70416071c3ac877d000e139c6f88c5109e6226c9ba817d0226056a065ccff009a019467a8d1b27c6342407d941102ea4c5c2738c5100721c42003ccf51a364f8c98b80650b86171c4f780cb000e054c6888d091836504407d84e708b231441e08039081633fc02687119be21d6444d877d2c564d5c63f415399ea346c065800700ca27bc9f193170b86171c273815319aa334c6068c430b2e03ec22c80390782102c668804d1be21d6427b877d18c64d5cb158c7282a733d468d93e309ce25cc06580070d621c4403289ef262e054c68d8cf509ce4f8c03289791a0a312c60a80fb250628243ac942d0efa4d5a4bccd1b19ea139c9f1806503fe1bd44bc85972816304c22c928325c25024a16892d12fb045ca1249799a3633d427393e300ca28245f280fb125a15b49708c1292e71ac438885c30b8a00e462586f512f1054e67a8d1b0196001c35887110b86171402381530dea25cc613897c82a730540a98c2e9413346c0328cf50eb201a43be88192a02312c60a9357250631ea065c5c30b92097c065827304da08f465440cb84be17142e48cd704ca096465d4007986201940798cf51a364f8c98b80cb1166139c0038c509167019467a81b509ce3142065cd1b00ca33d406588b3036a139c62148b399ea346c9f180cb1862019407980370d621c444f79317141252dc66840cb98620194358871113de33d468d93e3262e22cc06584e71895032e03280f3006e33d42e185c70dea2f9406584e72336013462348b39862019407980370d621c444f78cf51a364f8c98b81b5141230f437a88b3238530f661e8cfa9413170c2e3840b078215b45044c3180ca27bc67a8d1b27c64c5c2e2940d28225c3ca058c3119aa09cc61e8cfb216e14749bc8c66987b09cc03281b501e600dc02694149863019467a8d1b27c65044b87940b036a50342ca80f3006e27bc98b80450b2e334c37a8273186230e467c804d0eb201a43be88190ca6196c9a0853b18ca13cc02881ed285e12442c64c3980ca33d42e290b70a3a4de46324c3180ca06d467a8d1b27c6503407980a70b8a50b46188cf90bea122463e4c31822e0134a12497992f2309c4b74c07980e0c446064c2d880a12848cc85389817072ca5e49ff839222524fcc4f71be127c6026804b196d27be0ba89bd82e63352496c0fb1859226e688943119fd225608c940082a71164970406580ca054c6514463850e42ba0a9ccf5112a118c35886530d7a30d40808d2103d6054c10f848902f614a4308858e912b346c35bc5a31a41118e27284e12e421adc23185b1186233040f58d168d6f196c325810f2795118e27084e52e420114329865b0c9617142e485c708c622542d3853f216e123461a804f01264c9c35b8032912b041c0c485c90b8e30d402780930066087c35bc6bd0d7e079c0f1812c82a707ac08086b10b8a17d407290812df9032e20596cc80cb33d449680cb02a6171467a84690bea1ac4329865b0d7a170c32585c700ca5c6c35b84e50302139c44a83c108c6041c44d94b50a525c8a44dc8950b8a11a42fa85c3137a1ac42e185c52e165bc244ac5c508d217d420b877f27fe1ac48fe46b78b8a11a42fa971b0d7a27bc27585a30d6e5cac2c846b78b8a11a42fa971b017e011435886bd0d7e1adc0f481e5113627c444a806d2451226e35886bd0d7e1adc03581072451225632e86bf0b8a11a42fa971b03ca448c4f786bd0d6207a429480bf008a1adc4f8922900e201bc455889b1992228c44a8899079e0dd467549f18b8a11a42fa86bd13de13ac35885c30b8e116466e83c10efe47f49ff49ef8b8a11a42fa971b0b86169cb928543137b18a49ff877f9a1211ac67f45a5913622d4819889880cb33d403286bd27c6169427545d182ca4cba2d2c413021e11a42d884be80cb33d4b6785c508d217d405f804503020194028811b18164882032ccf50b86171c20983c1086e5b3c087846900ca) (ReplayFast.packedGroup 6 0x178c305843b002e11bc30e88d2918b231429b83670cea2404b5391e4918f0d9c39148c58a6e010c02286670a66301a45ec2f5121122de3458dd09163198c23045378a6e2602456c019002e23cc305860d0bde239a29bc3730a6e56cc450d2c90d6a41ca44ecf691ae20abc78f47fb802e0a5414888c68a6f00644c4401d848e436200cc43b003224048198912803314dc21d80190cea1a1c46d890712320074af345378a6e26023e6c1af1d6119d600b88ea8cd70df433545378cea0cac36286cd002e23ac343853721c6453233ac01711d61a1c29b8041008a5104b29894a8cd70a5474d453791aa005c02188eb124e416c4b586c923da10ec489446f8082010c1b191fa88770104021836d20e10eb61b688cc80e7010c02286770a65006602080431861005e00c8901002e19d44b540179302235400c83ad1106011400b804300e625ac30e85e2875b306c82996a3075901d60248c08803311bc00c80170f9a15bc8758980803311bc480895f00ea00640228017008251040ae843b1106222487d875321d614dc00b9109008a0104a20866b113a1c94450466b808a005c02094411242063c01f81950cd613b4297859b0e9706ac0d48d408cd7130c36084712366242a29bc045002e0104a20895521f613148ae8565116e25040c781950326246c462829f107e0d7406e838f03e510ee21d8c1a89fb4814438446f9202306c4389027087741141d6d20f122501ce03a807300ee01e48478c1b0db21cc48b583ad0d0a24ca1d6cc1b208a1c6c8b588bd12220a3e14f9532803b0d944584017802e0a3c195801d183649344a5401d803a2602147c041008a132c29f84ec803b5af400bc01d002e249a047c0491a9900d65f987bb256500764af8425003a19ac19585bf18360adc01a84fd0ff614bc29885350a6e22b4342849b17e6221c44188890fea1ff441390fb0ea6410421d846d08de023c2388567204606ac07983ad009a53b426487730ee21d2c8e991ad051e42e2456c041008a482449547fb89fa306c19589372096417c5f944fd803a172c03b8079241e18cc3fd8c1b003a0cac36386cd0b7e00d44868471240a207c883882910c2460c42d888922d624c4456853122a24c741e686fb0b3213f419383f90c2e599a498cc1b0e5e4072486cc1b06561b3400e872f098613144568931121a45ac80e490d910a1f9c48649318656007460d872f12a11fee46a8c1b003a0cac21286cd0b961cd444190fb0e4a1fea486c6c70082011437b88f98a5e13b2456cc1b20f2243481988f88ff71cbc03b80790c66244c4a5952f127d00761958c1b003a005c4b58675124e26043668041008a1b14959887710e21f9c89b86f70a5e13b42618470803b010c022860b0bc625aa00bd1091302306c456804320b61fec60d8019002e006c00e89310cd244045654931983624c460391008ff71fec021905b0e5e49344b589518c1618344a5893fa0f240723fdc60b2212010c82d897113221b243fd8c2712f641e492289508ff744244c8804320b625c43fd893e915b0cac021807700f2416c31980411c8600fc6cc9109183626044b586c50cd21c744568871035e5b0a60dcc1b13113046608846498630dcc8fd4c2f898a4e8260dcc2f0082011484091d50d66306c2cf84ec985f422c03a8041008a01e484086b30dd2157c2764c2da2de19149634c2583aa3962610c6c109dd306e0208045182f1acc2774c15832e10948434c139d3a36fc72a49218aca159c26284251241304621684be981b34e470681ab1c05302e0b98e1e980f19a433888d090e71b144394c018ce247ca506c053009e198c32b82e29413040cadd49f1881655ba4f7c037008e4ff24bec407102d25e607894c292af07240b393f6925b46d4104492389b21b0a452d187170d201619294869007000c1d586bd09d91f760f5821e8f63060410f47118302513a253c6d905ea0692252c41b190d12861d083d087831ec40a5400399ea000c2708d1a847746b43be84a482a703cc9ab91c1116504de1fc915680cb0ff48ab400399ea000c20b85c30b8a492c00186b12dc1001e83694288007000c12f80070b86172411e96eb194d000e67a8d1b09ce000c6258065284e001c0a9823b19ea346c9f18d0501f64c5c4b98c7b026e4a0c60a41378006019467a8d1b27c64c5ca138c4b1a0a03ec0038153047600e43ac877d1a2233ec9aa87a7026e06d49bc93750416319c089815b838e496a0a9c13700ca33d468d93e30006341407d8007065a4c5c2e185c50b8e17d420584690782139c2b6843708b2509c62584a1182a1f740da8803114a474a09bccf51a364f8c03281ff27c9000e67a8d1b27c6019438880650006165c0038cf51a364f8c98b8153047605d42e185c702b600e43ac91ad0efa129c1e0807f12e650b409b9335182504de0da8136894f33d468d93e300ca165c21b8459182606d4252d6c50165056e032800319ea346c9f184e72815032e3ac91ad1165000e0038cf51a364f8c98b81530476032c0328175065a170c2e38003086e0f042738083094e056c3ee91d31be21e9c27984a517fe501c62694552daa082c3bcc1c7275d129611d8175065a1f748cd8df1010625cc2798c8127e206d460884f71802515460b415b9a3633d49f19317000e054c2e385c3000610dc27384a712460f04041807f0476)))) (q (q (ReplayFast.packedGroup 6 0x175402e8060884721745fd883a80c300f400189870e2e0a4c3708941216a182c4b4862500c215242bc84d1240658fa030c8bf052624d44ba88411291017e25788f280bb017449a83450baa25a42a9913900be018433a894880c344e402f8625129222342bb920d11e6315c92c405f9016249202ec5d512d225d433f86d5068a00dc01e8423079e1ee444387f522f617ac305805d0bda23dc337843e80bb25d41a28423079e19fc36a87b9110e45ec2f58885230644642ea859500b60174030805f0c361fb441887a7102a13fc0a48329117e083c10c8efa89ff0174030853d09fd108e1588948868b17544ba896f0846253c49b8993129e5af44c785c10cfe48f4494866f19361fcc3fa902710f2446c89b866f084a453488787230d3a0d142b489171167063c336442392ea17544b796bd131e108c49e91391252202e3378425098a322c64d44238db61a041e78423125215b42f6860b098a210421388b31016230c24c852f043216f2211c6812d7a263c2e0866f0846321c3f9910f11de2362643c66f190d326e01b803d225d1756b5e85d512fd0d061a0833f18ae31942de45d5807600f42ea48ef85220a3448b920f11dd325e1488864992b1aac1a74c8ba22a1fca3fbd2b30fee4ad2643c037007a10fa642c037007a19bc8974c7f83ae05a41918a09287e42720ccc11903ae066263ec11d03de067a63dc25b04ba021401883ec98f31b6c1e78681084e1314862846c802f005c8ca4c77802e43ba445c017111531ce00b964898db005c9624c6b802e58ba633c0172b310f9e00b83e698cb005c8444c63802e538a630c0172325215e00b8856907b005c41e4c5f802e4c8262ec0172449316600b921c98af005c92a4c51802e489a626c0172395312e00b91a8908b005c4224881802e2202624c017223d311e00b90f8988b005c8934c43802e427a620c017214930fe00b90948067005c0194087802e021a55ac719034527e60b589f895431a1c4c042eb806e0ab417549ad95422ad41b489ac964735ec1558f2695df2bbc1c1837d164530f635e960f00051ffe33486c721d61ffc88e4c3b8e2e56da61cc25b251a09ec3894c318792159260dc6bd0d661ae4af24c09802e10648bf4c07a1ce076c0e98e5a941305a40a54137809a04da480c671120123ae0c488ea847703cc11d49578232255a4c8c04d190914ae17b852a834b1b5c0d249898d8e4ea24c0c6d72a51248636f89208a5b1614296497b8e3249c24bcc04712f125c6338972e92d705eca5a495f82f65c9a420c68110811f461ba87d091fb045c47e47d9820a1f62250c3f70941255613d94a28087103c0214951859e28224a5c261298925063709660927f03b4a7649378dd2542a499c0eb2c8124c60248e949257078c9e449278cae57d2490c4c52025247e37593b29237106ca794019807a51aa007c017083a0a148d44005887253fc3b480b3000a003c00c4919823a458a09bc0fb026d244e21c88ac92230da479c490da6464532121c197048645ba485c06b003e02da484c6490c9e1242483c17502e61bea15cc72510ea0ae2480c29106ce5a7a47ec1b1285523e628692aa90db05f40ac815f0a3e049a245c5df091621b247ac093292d23ce00b907a91e3005ca4448eba266157a065c0370195239e0e4814c91bf05bc0da8cd90241236e6ba8d990dea363a1e8c7750fde032400783d091ab05bc19948d387420fdc1d848d1806e03dc3ad47d988fa03821c4c14b0fb20e22467c489264d233626586e523b9232e38c82f7278123161e7931c917b01fc03e8630916717ac8f0846c8a5b005c34a86eb07d21814b0c96ab04a6447c91281570a5922b607988b291270ffc2038fe08ff750fc0a847f9857e0af47a6470b9baa372c15d8de48ceb1b94385462f9c5606d46bd45cb805600bc0d3453788020eba237c09b034d10ee01d92bc803706ac00d43ad85f60c6a179c16b029901e63ea917d220e21f48a1856880ef005c0439193050a1c32039c0170222215c8c9870c80b3005c02891d0808b03c423580cc8087144402c802f07dd01061919428807f3f346be84391f81006e01b80f328dd006601e843907fe1bca00bc0190876010400b88bd123d005e02082f32d1a56cc1c58077002e006c12a846f00e6172c21d803f008601e48c3862f008a0bd446f8919075a2e1c30682471ad63c641558f34808b01cc237890700820bccb4695b3230e23f419683630a6e1b2433487f88083240402085370cea0d9c0224675808a01044498536808b0104039853723de21c483a804510ee1f9c33a832d00ee005c00d82550d92479436988ad0df10116237801711e247944834041808214dc8758072808310ec47a846f12321b4c00b88df0032247c33a832d00ee006c12a853700e61b242df8041008a21e443b917b0fce216c8d884c3170e17bc30588f90df919d621d89130086010418e83630a6e01cc3fd8675002e23ac1ba89008ceb485c1a4446f8cea14dc03986c90cd2006400b804100860cf48ef831d05e60d8c3fd846f118a23ca237c33d23be1ad403985cb00ee01e4237870c918b47dc8f346758876006448f86e1067a1c3421d8019123e01cc2e5807700f211be8c3862c80e710ec48986750a6e231446880731196233c23788db119a224e1b48892919b47948b8903088df232c17a8043008a) (q (ReplayFast.packedGroup 6 0x8d40a5504582ca0c8c0209041a87e0cca818d2cd00653a7629892a6909f30340dc884e9b4f1bac2944d59a252592a69ac1b1036634d2606cd591819367e7248e9d039e36ca609cc1303b207340eb8d9e9827304c0e581c91b4d002e15e800a984b40c461281c91b5540c67518c251b8540b615f832900153fae8038d9508723faa812cdd908d63dda591c26b04de3c7a002c3ff0009227644e833116451f363e68d70a04740cc5104f478a623d1a80cc285187d404e17b89e0a0230ed401948278ce20a3421386892022209c4108879207a1a7470350118d4e1a6c9db455d85ee15744f04fe18c5210442fa955293331a049ce455d8aba26644e7837513811fb63f680328abb273c1bc8a208ab7156c2ae4fc186ee27524ccc6b52101265e4cb837b06ee26ea4cbc99706ea26627d6c4c5203245727a6c54922193ce62be947886930d9c14886712d3a0d22792c6df1dab13149574cc7998e2fca121c4250485129e0cb84a69d37061c08788f09d3341d481382f506f24e9a72cc6712d71391e148836720b138f697191209c3f132c2a084ec9c2b04749724017809e005a44ac4051129383636084e89c0705c40ba81771c15379632a865f0921375632d865309210f4e23594b90fe20f4a050c09b01420b7a2edc5db29be51a26e5c10103d6511424495569b7f015420884629b63113ca8e4d9182ea46da6c3c5db0e8130960e58c249ad70204af74d699b623a640e78e469acb1a54b2241a5832a06922aec55d18b247d25f1cabb2a622f62542c69517c52a0e5418a849ac708b412c4d4d86ea2752114c373045134e60d48e409a2f065452d4a61adfe2982688ce9506463e72687c19315413426a6b84ec9a0f07cc0fb80dd0b1534062cb8ecc950b2a14555418d8426063267fc103010d33f607a80f901de356c0f58d2e99f7430c2c74cf9835e01d2517c0af145d296667a899f032a296267ac19703262772676ceef1f2e165c7ca4ceb9b223b540d78e3c99bb14a42c2968699b31f54883960c99af10b4346849099ab014c13d8086997b39040d48f1497c703748564bd3992a220c8b54bcf837606e470a4bb983c60e625cec4b1095e021a492d011201108a619e872b209e192c49286b5062e138c38986e30e524e5c140862d08365a64906803129361b84b5e822925e244cc7ed8b998b1607ac4844b6f9db63ef45b3c1b31b2d2d9617a829120c108a6827864b0e5608a419e939712492d261c189c08eaf1d5c8164b3f9af238a40da8ef4967b1ad41ac4b33855e173c5634b3184b20b8a594c07f010a0bc2549c6e5232127ee1608aec92533c941988f80846308c45bf4483945a064c4d44345834e4f1a114c7290e82413c3248dd10ca2193c395904323b20cf41ca839704fa043411e82f1004608a41718929062e02fc37286e309c606049c187132d7a021c305841b0822087cb22941b068a2d94599848313f60f3c80e49fb95262cec4fd8b99156e1f5e17a829106ca1f5a549c3791669275e1b289d68907120c59883791769120e24186850d022f4a241ca9306f22f3c5ce848315792a4e5948b3f1526120e148848296672d2459983cf167a0de45e64b3396660de45dc4b4996920de45f14b659f5a0d1c7644345970e0d145bf4b4f879e5ac21a2cb4f16de2d9c1a28b64969f2de47fc8b70953b19443248cbc950b2a141c18a9095072a0c54e4b27807a00ec01b8d6296132c9c5c18b4f06ea2c22593cb2715d20e0c58f4b2786fa0de456d4af399a22c9c1c38a4695ab2bcc51c838515a929161bc8a4499a70e045304cd186fa0dd41bd8a528e6b065439a4ccfa8e651d40d34cc9a8b2007ca484a558c72159a4ebc2910ce6552a2b1c563084a15944eb819314a92a7654e8375151d2a0e1be83791505325682990fb032a54b42b286451929331e444875320450f761bf819707b9331617c823c99874a7439140e7848e4722072c2b70bce091c9468dcf0796039c0728ead004e01ec08081591dc607247354c798a6231e2660c26f238532ee2ce916d0e4532e69d18820996f0bfc0cd835a996b1a0cad54cb1823a0682494c929072932a6479920c994f359404d82e29943020c93d4c9d85020a1c18c4c9b8cde4e7c3924c8bac2613aa643c4790b1530c607981ab12ad264e18a82f904a9263e01b80f522ad25f608093fa8edb05ac1fd84f70a711cdea4684390ed91cd68d389108d4b1a643518c308a570db429543c192221cd439b91070d490036138897c8017098c9b28773018e002c00683c092eb3184aba496f83d2550a4b4c1d1064605424a7c39504fa0c524a4c6e30c3a1c3248bc40d08fa536a1a8c2f5032a0d42488c9171112446c397901d0dc61cdc33e9581122124f60ca90649223446c397901d22621cd439b912d0dae1a1c48849258e521c5419e8b510e1a135427189250d8524d6371862123f924a6386870f001e0e5a492c31d05f25a6248bc889206e0caa1a5c6ab0695244656f8b3511ef2d0c296813091df065448848d9884a4ee48a648c381a608540fd48bfa0da5202446c5f921211f5e39281950fad20c610a8213010d202e08890bf24da12fa3f6c031188a0ea22eacd871ad217a46c944ff8aa61346370870e887f19cc897434590ba43cc3dc42178cfe4e72030c10905e10176b5e805d12fd017e10c857f042e017c2dd405d868a) (ReplayFast.packedGroup 6 0x2e4634a95cb2a112bbea3683a3182d22ee57788bb17220dd45b048bb95de2c6a2d2c5a511754a9e2e385c50cb6194cb2d528385aa448a93dc2e3051e4ca2938d33f04ba0be418a5259885a242422e4a399472291451b5255805202da755c2d506b936de6db82bd1d55444e8898f14a43f041493151b19e2636540d58ed89fdf04740d34f7da43e3fba78ec33d073935b67be8f1d1ad937be8d88deea49703c407e8dd89bdf39946f752298ada16e28fdc0f501ee3de20dec1bd0e4d18be3178ef6a19347a43a590c91c1106f681786b503793c6e13582651e3543168fd8f529a5b43146965227837206dc6a04f7382da059c6ff4c25984a3b6a7b2ced91c7e06bc6ca4f1d9eca3c745998f72a44b5a4c77b52219b323c5c0da8e42a43f2c8c7cf521d9cde07447b7521781da03cc69851fb864a3a2a8fbc1b51ae10bf617e8032a3eb53ec1cd51f39e1236240da8e36a287461c8a151ed845609528f0c1a9036e3afa8efc16502de39d28eec42d2a1121364268f82a3a35c14272845e9847308cb6950c581f243128e7c89d1329472e1df8677279947060d781b11af543260da8d549fdf3e7c7c1900b1ffe3fbc74b816901fa0062426cf370bd23dda402c84d1009195e32b8649021e041c8644def9ef23d547ca8e8d238237ba8e1ce191ea23d048228e6a801703bc00551c181de05a400551b986520c947c751b79d0a39ac1908e74a193432494c51b5a66236528d8cdef1d9a075474651ab9e263eec0d68ed8a35300acb2c503fa07e3a9472d81d71df5469e9eb81f2a07f40fc76281d11c9940fe0e6903ea34301c4036855e9ca3072c6f44dbd84de45626d2c419098135a66b48dbd039607246d24dbd9b7a07547285199820601da8cacf091c6e06a47664f6ba3263ba2750ce3f1e2606a476c47f98c46021a385c7f90e163a847b551939c3a06a4758519185aa1122894c353054a0a8c8944d3582d234d2458c651116145fe16f8521116145b621880a49abb0bdcb1b4d519aba35446bb81ab1d7535460d68d50a2ab42446b18318a23b192c32d8464998b331418b50c989c24d7a808cc4720221fb2818d3d1196e40c2798c2a500653316662831c9d430b047984e0198c60c5a5a0c6d10da61b3c5a04da9a7a200ca69ac325001530ce0248da8981b0be418c477f8efe30ca427c84f181a34d4acd8e00980702149b74bffa1923014b6a8bff0352300a491c309124535460dc8d509abb3bcc6ae81b31d411fe63fc870aa1834f9c6ea4f1182e6430275cc2771ac539ee2e184e50a660c2e18589229c4f3c446c981b91f713896a6580b89c2738940d48eb89a7b34f473d8e129a7b389c0dc81b71a7939ee73d8d5c9b3f44746cf511f8e2e55e279dc17f27191c0620783f08dff06a479d46998dfe1a6438050bda8fa07ea7c5c2d905be014c331829d05421fb27a5c029013a4f7a79dd0e3217a4d5a705c17f28f925ce0b689729b93013402580471b9100b6014802c9bf710748aa4d3b807200f401b8d3a9b5301346d44d9f9b3e37ec0b48e0a9cff0fbcb2e4e71809601247274d37807200ec01b8d368e73103c39c489387f2224a732ce651f1639fc1928f4a9ccb3cec73883211cc93cee19183291e753cf619183291e79304e609911ea2d31944b414da38092368a426c0f91099450e34990ac900b2014426511d82da4472877c1672b8a0822402c0fd21dd173e08c8804876700ec2e78403076544c64f883a325f5368e02580471b4539b60298277010d301e6ec8eb103b2075473641cf980e37a477d81cf1d0944be631812ca25b194414e9510a15f00e4a0a508784e642ba605ce0318153fc60eb80409ca7420439386110c92122a6e9c0fb1ba5367e0b7816d02ca394a6cec7810ed6527267fc04f19fd244e7588d7112263dd2124c053010d088e11182489827304c6cf81d303a236726e0c119210d356e6ad900b07fa3fc26adc40707f23ffa6abc27d05060c72697c5ed047934b66968dbd01d6355a695cd2f1ab603dc0788d2a9ab7356c0758dc09a5f03cc07d80ed1a5d08de11b8318a2533114277812d2021449e13a8318a23f3a946e281d51cb544760b981671bf93b9602780ff010d374e0768dee909b3b944268dd2a22b05b4b1a8208a21f09f414183189a5b03cc0768d2ca1f310742af50f3882e0e8c4f8861d07d9304660884c0813f0a8404f82dca1df03bc6e04ff587f23fd2873cd6321220c6a871c16d041136a60238da8a18b03bc07a8d2aa18704540a743a7a26a0fac1d384ee93f301244fc50b982fa51f23e4c0c90ede5be23e3c1e529e901960268064866f00f419b87c70f921eb4a7e9156a15f1024a0f42c986ee0b22855c10b0981429628e8160a13f046463f401180220922004c16d26ae25cc3c080090fca0eba84ac16d03524d5c0e49492a11f157c27985d08a23103c288908982fe157a379c03d0de5253e19c894ea10f0c8ca42507b92522a0a839c7170b1d1cde1ff83a10e6d3d86325865b08c13cfe23594bd0fe31fc425040b381ee1d348e9876f0ed2520424d80b29e6b0c2c3614f2f9e6a3cbc13882631e7d3cbe79a8f2f04ce3d8279ac26504e609bc79a506d9e82098c7b140c7841246e40635061a6ba234a82fc11d2ba94166ab180b70cee516a825c88b083a45a23d5c27704a908d61358323288e1f143e387850f56))) (q (ReplayFast.packedGroup 6 0x5ac0b881771bf91f663ec802b2965284650881cd2a71284676181d31b691c1638286c293973a946e281d91df522067478c311b1d0b1e1918a08819b405406682c711020334114876da80e2f92066c881019a19b43b6938b1aa228444ee858f0b1607c406e94451d011db67e98ef31f6605d475d8ddf039603b410787a30ede4c6c234858a819b2f2c0c788810b1e071c0f6876d27a2162c23489cb1f663bcc73c8ddf1f423f1c0ba80ed06520c8c1078f451f0e1e8c13c876f04aa0adc06649cb9396483c583836b15722b1454a8fcd150d272e50889fd1396483c7e689be8f4f283c508924d13f91db60f681c71fa63ecc7798e791bbe3e840ba80ed041e1e8c3d3876f23761db47d58b09056e033458784692a9253ecaad913522d2558416f4fd3a54650fa5e5c1ef0b1d2c1e5e58beb169a2c1c7e6c38315413f1e7d98ef302ea3bcc73c8ddf2abe03b4a13820e9d03071c24084891f9a3b047e98e811f8e13dc44a544586fa26faa1fca0f29a626c28f6c27d26321d0417882272a6534f60858d3c91034a141cc888102220e5c14193d700b2104c27851b58aba0c5a8b1c285187e47741784881a02a22042c781f30b1612049424d3daa3a0b549a84c87a01e3a4c27b8ffa92af03ec4ab4881910240540f6858e910340544409284917f54941b48b2115da0e0c5c64881917e22042c5858f038e04748b18c8708d20e5c7b383992be20fd4a16943e9103047404a95490b1e069c9e89445110240441da8359190e45a245fd0150b1e162c0e381ef08d222fc21b91ed1a7a46d28f6d55b250922fe94291ed0b1611a42c781ef038e321c8078e931ff613dc45f51eda3da4a12a22d3d1196e00caa1fcf13201e37d47498ffb02ea03b410484f707a21ea2a1ec6b309d150c64f08a1f06ce26caa17c38506fe2712a16cfbb26db3c4c0dc8d94a6573c4c0db8e3e8bfb17f434b479d99a21e72405c80b096d334e03f962c8f3b04c43ce8a7c99a304c41bc936c95e72bcc6688a4519a5479e8f393a888cf4cac233542b84fa021aa13d4d50f454db61c28a5a8f9303b43e44f599d220ca47ac508782ee421a8f6c10b2669418e594936c9aef5bcc5758b2d20252ffe5a886b520c50b7612982dc975709e48f64b2d86ce4cba587cd771266377a586cb6d165a2eaa575c9e517fe288a1c3caeb14be0e1c5784aeb86fe59f256ecb0f15ba2bac8198b0c8693414c3a88348a83f0474ae74b7796ee49145c14b7d96fa2e02a0acb7509362db2a08c339046d31de32e86bf18ee448a8d7cb1d235e2e4a717cec31c5e06bc6bf540da71602eca8e80990925408e811832aa25f4ee495f957885f344bc808423785f208daa05ce1b036a35ba811c9e12046273aa04cedb1b2e06bc7204e2d9c5a3b040d78d7c97ff59cc5134b7d97fe2faa58fcb8117062e1c58f87ff16f9501e5f48b7f280740cc5a553f39752126c5e051e7a3ce0dfc9f94db384e209a41318f189b5f36cc15d82bf1b5d36ce6d982bd1d514ffe6cd82bd1c313cc609696951e62448a9fec105097d3e6e33882912109308e138826f1f352ffe8198b4c9123008400f804f00a206845ff8c23112100061fb846b00014fee0278055091d479e52d837d147d43fe8a0916aa0d743fc8358720980330048f38669158d4fde2c284b6a7e70e1c57653f194ca126c53453e797160de45ae53a9971a29f41bd8b16a0374ea47114f958d1e55e271bd01b0599237e6c48f091c6e237c7ca53dfa7be3c528ccc04f23314f8e2ba91b0886310c407142d385a6177a8f4c3231c4534e669c91e8a7bf39040da8d96a6ab07347ed4ad5a6aa248a522ca4507062b5290ad21505760afc6e750459ec639bc70e90451edd0f4e1fc83d2a79738c46c081af1d891f363e68e1ca7934f249e581d703b236b29e5cdb903b639329e4cde91d0a075476253b98c9a197c2304d399a723b6a6d2c1051b494ede1d083f707a94ece1fc9158a75306d46ba51f7a3ee38729d3d38b0e5a07f29d1d24b22ad37ae42383d10f15000602b91d300021d343b987e9019212846f553a18f4a52fa6c2cd85036a38d29cfc119125a0532473c11911cd4c7e6418ca518de4c7c61b539da5ce5682938c12325c93bd67ec8e9303b637d2002c0f7000937866f08ef498174a34938416d82da302a253c379094d33f607e8cfc948b0dd45224b6586ee2d92051c0a3034d25a60b3896898fb026c63e48e782ce239a46ac26b11a908ee0da823aa7031b6caa852e382ca4e02860d0c125c5430e0b290c2a7070604b8945db8502176a039c41900e54de601c963a819703cc065400d81fa0032633c6eb18cd4dd66aa82ab1d4d4dbe1c3837f15a907760ee81a2a6cb07ecaac812300654d7e32a865f092d4d56326865f08c94cbe4da89a92066269a995c281045d4ca608c971ca647043c25f435386a61992990c3a918c51dde0f9850d03f10b9e07780cd0eee0b9a45fcd951c7e37d474988bf108d4c5e7b78e6f06463d8a97dc5fb18f54b8e32d865309254b362c2848ea58f142c28981fa83bb1c640ee52c58e320d5463b86c2a57b211c3c287a321c5399e19183211ccd31fe71f8f991efe3a4c7ec8ed9022e31fa6cec0f71b394ace7ce8f811db63f6c84f8e94a55f1aec35f892280173a547208f9d1bee3f6c7c08f5d02ca0c8c0055129a252448a8dad1b51be9) (q (ReplayFast.packedGroup 6 0x10ac23b404380860db41ca46238d86135c26a846486ab57644b342518e32106408784bf28ee06249e38c7704a207f49c6815d0d6a1b8c01791232cb253d2128d6950832043c25f94e503ce036423e938b2022311417f812d2246138c27286511821010e0398419021e12fca72842d007e51dc2158189038e010c0f1879f0b9609441aa888b2cb251b4311870c86ab2c249bb842d092e1a3412e8de71f1a3db47418f4f051303bc69a4251ab5a41dc5de82511115010e0398419021e12fca72842d28ee00fc2158189278e021c14481fd00860d52233c2bf05823cca1aac41927ae2c245058fd726d238ba144c07308320624087803f278e021c12f94e5086e12fca3b842b03ce037423e8b091f1a3db47418fc902d24e2c6bf80f500323f0c2708fd6808756b483b82510085085e7578d6f035e386a068c87f01a101ce10a803f03120a2403990f90e06107410b871908ce4a9c9fd8c6b271a003c31183952566078c1aa922b091d119e10b828900e610740c490f9042a3354381803f11f6078c0ce8887001e021c1ca82d90c4e188c1ab8355258a1a5c3808467188923ee3368217851201cc01f821727f6003cae688fa842f0a24039841d0312085466a803f042e078c443800f05b223ee5848fda842f0a24039841d031243e410a860b007e14bc9e380870c462fa45e48bb7203a131410b4289807e51e401f83bb0a5e4a8a039c215007e01cc9fd88fb0512300c63981e30cd90a26039803f11f61c640c4892f031e155c487838f06aa5734144934b17d22f245828b4b25f20e0c4c0490f83c64fec0cd93d11892243c249492f8cda23ea487c659167a1c3247dc03f00e64fec10a88fb17ca4d6c6018c7301ba243c1b18be914162dfc58286cd2051243e594839491f701cc01f88fb06c60e3cae68c7e91f700fc03993fb03120e5423bc2290aae31647e98b091f45093e32a865f092501ce23b824f00e632dc9e8819d11f64d6c8d0840f082a1fb4331874e91f701cc23b8215072a1c3435a8ff7114f253c178488780aa49944974851862e20fe35a870c849f11dc01f8189072a093c65b835d02ba50ec0fe424f8eda00fc9e38477031208a41ca855718b23f4c127447786da01ce01f807303c611dc3e0d35b081e49945db44778e1a1b8c3808be9176e2dfc5a583791f9d01ce336803f00e50a26359870c80e73b6c505819516fd00fe1449477083208a4087803f03ca062484b94e5097e162441f87c10e060e5423b80728f8300fc14494770832043c3e094e4907f32dc4b18b068f83106425f85ed072a1c348f693968c0f3dbc7428de91f1e34d47a845cf98921fb21a9c6c924890a2601f81e5072a0a242c4835326b61db489f8b2886a70a242c4803f072a08540f281eb03d206240e3835306ba0d6c32c86630d6a1c3480c849086a708a41ca8353001e11de4b2894311f6229c4b392f7121d0d4e0c4839506a608a437783950312155c7368b091fa63adc7c28e771f4a173c7a1435384521bbc1768fd3111647742ba8fb91f423aec7c393291cf10a2629793310b15093e5848fa6807f07940f581e903120e3c01f9477021e1064127935506a6162c23b84790c0e0a2426089630f8220fcb4a912905fe3d1480847c19b56139456a428988321ad436586e30e0613044b1808710a21394608865122462c245058313051208fc5c892f90e66221c4428883160a2d2c5bf90c70f82414c1614b9197223b02428c6b5225220fa303c03f03ca51dc9aa83530b1611fc0c4838f0832093c087860729ca113c22a8851255e4a0c5848cef161233c4b404851987a5a0435c84ee8c0f1abc3588d3c86a700fca3b810f0832214430384d509c613840c4838f049e07a411481e50b1611fc23c8575075211444b1883f0e323cc463b83528c0f043cb56424f821e07940f582d900a6379404386b526b2093c13a909729ca43045e5901102720c6201fc38f03d642dc10a82d9007e4d540f2818926fe2f949ad8c03284e1ad48258607280d509e8d99406a6ff08541c781eb05b206242718de50d6a1b8c8f8d091063142de9aa81e50cda0d8c63fcb0917d2282c5e4882316fd2e460ca8b8295df464405e483f96124f2c505403fa6aa31fc85b803f0b160e3c0f582d903122e4439c840f15de08546f2403fa6aa0e3c272845f0b1620fc5f48b9f16fe2d2c1bc803ea16f31fc85b84e508be3fac5cf51a99fb23a4c7cc8f7f213e3b6285bc1e518fe4d545f48a0b160a2d2c1c18e2c9bcb47c466a870c98ff4d540f581070b1631fc272937f1bca42dc371930724b246a4a65537faac24c1a860c69505aa0b7a6f2c1eb0b164304083818926b61ce420a8b991bca4964ab350b7820e0624983842d0922222c38686232cb242dc01594ca98ff07940f4838f18fd4d562c4852f2663461c951cbc9176e2f848b6c6db22d30f3c7d650e784f2439a88ec1cb26612d6e5ad839691033a3c7868ed31faa3e5c19188809f8f09941378f369f67485c0758dc49f571044a288cd49ec3000c1d58f609e8b0a940524aa3954e14c45514ef3810601ec25f4dab80060eac88e4d519aa22c3c0eb8daa9a0334047524ec39ac2165c6c44925924a3c52113c22726313a069aa8f149bfb02340488d309aa307645874c3181220764b834bcb854245b2587cde71d8607547414b07a6fe0d7415290109573) (ReplayFast.packedGroup 6 0xcac2a988230f7616ec06e86952a9e12bc0fd812310ce069a411c6d706d2491434f932525ee2b7a3ddc5530dc61a34b2f958100bd1db6195924d16f11aa625592288c873274b3246418d4e1a84354876c8c6f2b8c8198b1888db2fcc3dd929287931b3496e414195fa2bec8198ad681cf1e9c1e480e717162efc5eb8b77104a45f40a0961f162905060ca884316b9039e3d383c901ce2de44a0832b0282587c57f41418d8a0a545a1837511dd039e3d383c90b020504b0f83bb170e2dc457680e7164105063d383c912820da48bc96610cfa1a2c34986cb06561b140a082f50c860bd41b48af9098a0dd431b41418d8a2b7c5aa8b35084e17040a0814687930f245ec83c90c822de45d78bd12c1a441c444911b06f22d0a1e4c82317fa208c3208bc1171a0da423683c90655261e883887b252511b65c6836917822fdc1e786810db6261c4c586ef098a109c8ae96b11f5a208440f91070ffa45ec8c1887b08da217486c850123de101c078826702d64c52411c823177e1a145c595d716ed208e3208823170e19fc876888321f64574876914506d626b2411c36916724574411910706f25a8454b4b7386f22b7a59cc3692c062cd2320c7a70c822f6459c8b7b248659fc5ed4b3996f22ebc1b4906a8c8319043d347b9acf22f0a320d2430f7219045fe86df16722dd43428b9f0e6119065b98b8d06d20bd436f832b0d8a4a4c438913710ee13143204b738dbe4bac926964d16e52ede74c95272d512ce617a8a5586f206923dcca550f722d8a321c4c5032a190a3dcc7b91649190e3218b768f732ce43dc888321f62dda52ad24314aa2d7a1e4c6c5079245725cfcbfb11052956926832a8f4f282c01fc03f0f4e461401f95db16fe1e9c52a8bb717c244242e08681173e275c5604a55a30e00fa4b0d075226e0d360ca834b86960d3245bc19514aa2ef23d3c7a7116e2f945e48be7098a1b1456096b310e244dc336818f0ac925768ec883d24ad22de3d3803f0dc24494377896112ba2f245db84c5084e4574410881f0ffa45ec8c18b4b0dbe22dc5f08681079e436442e8fad2d6211b42808267081203c40a1919a977b1c7c4389137032a159c2b286450d564212583c6b50e1d1db63218568807f282c01f8371007e19b43b68b06897b12f488d4b918d0e594a400c0f110024c6a3b6c03f06e22f2436b8be7158219c41b584c5240a5aa201fc03f0ed92dde0ca956c967b1314ab4403f845200fa24fd1ef25361c7a01fc76d17d22dfc01f8b3d17ce40741b4867f229d00fe5bf803f17ce2d2c1b491810d922f7c371849e925f0da48a2482f8dc64e9201fc03f0a5e461caed92a28f4f2dfc0ca8bc917ce2dfc2628565220e5a84560474b83e612040fb40778d8a4ed4949403f80ee0dc401f407780ee1db2128c1850e7100fe03b8be50f4e0944336874b007e01dc8d082e104a206740cd83630e5a4f441cb839926da00cc6228c610aea10bc730474b925e094403b82e1234200fc3a58b9123611d2e128892f007e01dc5f291a105c2138c4178b910e9647aa497c077177a2f92128c077125e09442c582e1180600fc5bb8bc723623a84b828185111631fc06e91dd01792f1e03b8be5125e2ef60c7882e96ef01dc5f2892f04a2162c01f8575085a20bc0c78c7f1a0e05fc288855f08323592417cb7717ce1b344174b77979a2fac9199292925f01dc5f28b7d0d8a0da45bb4251a02a00fc03b84e305c24f7c396892e80ef094403b485b8dbe0bd442d4b91a7161c6494181f318ee1ad479d4b3f9c563bdc0d48ebe967b1b5c36a8bc692cf21fc16f4963a4263ba223bc6b5271901de4b3866d00ee162c4b3803f167a31fcaf585591a0e1a5423b80dd05be258c330865d27192cf61148fd292cf259c5054b07979a13140c78beb0aca441c43d930d1589259e114818f17922f9c8ba910712ce2b561b58ac092cf222443d8be717d22f2436b873112cb18d439149638e0e0e6a497ccbd1db5243ea058ee69187230c59f48fba3ee3ba2472d32b1f75230e5e78d5f036e34fa443cef723c238ac3e8c4e31f751f067a48627a67e3c9a1aac4e3202901de2ac8355007e01dc20e87032332180e85e81f886ab0d5403b803f0c06062c3838345233203745944603807e4b041aa8077007e180c0bf95c71ad5180e1aa8077007e556430181f703f205749eb810301ba0494594910f010d180e1aa8077007e5564705968f1186155c043870d0d6a3fbc8874355807e01dc1aa818b068a1c1c2ab919886ab01dc01f955906aa07dc0fc817f02ba040c013847701c50d5603b803f0452382cb4781fb02061cb4960835488ef15642ab8c5886ab069c50593770252047478783190aea17b498c434583f242e40fd4077867a0e6c01fc52f007e0cb403b935b071a0d148678a0b17c20d542c492a286ab4754b1292db160a2d2c5f38b7f06d21f421a2c07717ca0d140f2866d280d0d1603b8355068a19b21aac0770ed90d16a3b82e12342300c0f18c730f8109469aa842a80ef062410a803f067e222c1c887090e0e155c62188f30c06013c4ad82d9109a4854472407385ea39a2021cd811ede03d4303403f80e651dc20c803f0856043c0c494e5097e010c1c7834504a232dc9e8818f03c606741aa8055111601dc13e939686ab10b424b90110cfa0d544a1434588ee007c010834488ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34fe20689249a6b3b0c0d58d009a5306b47044d07877e13b265ec4e7023a028c2304c93a60e3d92648ce3f1db206c47dd450f82d2143a646cae51ef1322690a922c98ff567c0ff839506c607143cd887d18ef0cac9498c6b96ba2e2c8198bfc98b7165cae88ed29893315464181a919492b9e6248ca4828305045734bc7a42a3dbc79b82c11bb10e9658e8541199d00066768f1b00023bec1d288ba8a6b3f6474989691f3100066768da30002316c3c6878b0f96455c29a8335178e3992000ce8b1d0e36b40008e8c8a6b455c29a8bc72005316e4b4815123723d423abc3650ead2bc60da8d8a95cb3ddc6ec8f751e7e3ac2571d2150f992b169e591c3208a2ce415d832115ae2b8c8358ae48fff2b1c54a8ac515861ffc55f40a995e202a415597071b412bc66948c311a852586a07940885133d241448f6890672f34021479596122582303c79b106621f43ca90270b3a2bc4925860697b73a4c7ad8f991efe0a246fa4b839c9a06ac6a4496197ca2f6c438902712c240dc5c14bd197a23232624cc830356307a61ec3fb08023f8a614ced30356363a608cda9034d2fae2fd96d097c7132c2774be19e7a399c7394bdf87420fdca2b83d4963b15140c646378c6e2c725eec3230dea521a36ac6cd0db21b525a3cb471c412f6e5f2929316f92f365848bcd0b392d663678b5895e32bc494988ba979b20a45e688bb204e1b145784bd198b630a4648828919112f2e0238bca979f360c0da8e32979b20ac4148751204e1c84578d1a310a646bc8908af097970afc40b4b5788be55849c5956a8dab1b545ab4bc9adc6148a5d8c40507f23fca287c323011d1416287850482df05bc5d8900108063f925e3d4c3026e10147ef4baf9f5617ec45e4b6396c62eba5d9cbb31e0e100477e4bb3880a0ffc77f416f880a2eca0b6c16d1c0605ba071c25d04b600a403e80e2978b46ec9ed4bc39642210c5af4bb5a57e45fa218d59d086211820b7ceeb02de05cc7084bb387fe101c7f44bb1880210247f3461d8c3a41ba3fcc5c51f29188631087f8975f384c7784b9f820a425a5c9d3d905b12e46a108c9296ef11ac6f54b7384f221fa44ac59711292db69f98be896c72d8c0d681b71c092d8e74f81b11c1d2d56265960b2b212d1e77681b51ae52d169e893769687103425f4b3d9d7a38a40d78d7889d704248c8444789d6111c2764b399c463ad40d78d74966f1d449c94b1b8b163ef258cd2d7175d2c0e148957c90e708a4195485d879a21cc43186392c351bf6368885d24f21bf2580c60b078617945c34afb8d8a437a57bc4271ab1275e38089d69113182c4444abd898a48ba55bc687051a4442558c365192920063388bbc89fb200426284fc8c6f18dc5784aa18d0e43924b2d0eb158d20064b2914e85cf0af4173464195762bfc5eb8e5916f11806312926c87cb07a41f2448d88d620021f2c1e70925034e3d386a90c8215fc10c955906da32dc8ec82a5054600cc97886630cba196417b920f2d36034c376895c81a755641f286050c02125c24686b301a6539c1d4935307260cec8af4a998b821a0c8154a8f878e0caa545c03107dd2956057957e93af462c1f946418f4e1aa432086a18b024bfa320c6410d422ff2444c5ed17dd1a863208bd70c8259345df469b87060a34213869b0d461a9c81a95f88d37109c81e95a710421a846ed46418d52483c35487a70c8208641b6866d25e2063c4448bb516062af4213927f0d3522262628565220e21ec4eb8a55151e222458d4a558d362b3a4ebcab7178a222636296b28d37109c33896b314aa1a74410903c8c8308648ec836d0cda4bc4145818f0d36190444495c12675222657b8ab113ae570c5d8469b898a1b5c92691751042441c43d888915f6109c34295f915322a2c33896b30d36435a54cc38315422a6257dcafb1f9a2cda550c67114ab5acc34d8dda93af2ecc1b58ab092ab1a3c16f47b5852255c43da913720ea2192073c42513ae0d94073491da4020e6a354c7a72d7a0282320c6cd0db22d121a2c195084a41f4073c69b0c8102863d380e72ca20d1405080e70f4e1aa4ab28b6d16f615fc10c954f1552571c091891d26ee131462495a92c9d1aa61a280a10f4e039c5c98af10afe08644aa86a916d925565c88b7a8143039c3d39651014123be77b8d7b03563afa16ec29d05b9219e6ca8fbb037638fa050c7a701ce0d140504853a34a46ba1efc68d07be1884ac14823a7ae4e343ddc6b309d902863dd86952aca03742bf82192a9e571ca06955926ee172c09193651892028489d82ed173a05e49ef47bb8f7615fc10c86a88f771eec17a8823052a0dd40ca83510faa441c433885317b9219e0d28b3d1759208e17a8b1d14aa2c023ddcb4716c62b8c1be819515410d163d380e72ca20d1237bc6c50ded0d161a28b8d16be2f641b48195098a01e417a834f05222b3a3b6c8f30e1d1d5e14887572ae11cce0be938c868b039c3d3857f04320d14590873315da0374aa781fb1c1651f42bf821901ba07ec0be954f02461a543b6937724f61c4c4aa919c8e672de436f82190afe1a1c1c18b790e661aa4441926b16d50d1610c857f06d2208c5a1903306561eec57f80dd2aca0d145cd839b15762f8c17282912c011eee1b491e50fa645ec4a685530f76017c38992b917a1210e1be8b72904708642bf92450d8a) (ReplayFast.packedGroup 6 0x292c1b9857482830db41b98363179656840a083a5061a0e2c19c90c9230e15d482d85870b1207bc9bb914304b218a447d9221242a2fbc5448af90ce230bc57f43a586e656845e5814101420db41cd90c9230e161c01f8589038e07bc0f69377074a1a4c1768b30874b461c2e583f31866367c9bb85750f5635ac594909b0abe0a5c6958ced0bda4c6469b86f721c2237c74f82e3a47e081e19191b6828356845e580a106da0dcc1b190c90aea07bc0f69377040e0c341c583390676416c0a082df16e60b620a0cd2d11f643249bb805721c2063c45d8a8304aa3b7c90a81411ee62b7417192211b66185473242e38c52334c3198c3f0836335a103cbcb06e643240f695a10aea0db41cd8207163a132c17182ed05de0e9466783b909d90b8e5e58373219207b4ad082070aea0e6c6d0836d26ee36e487081c70f560b8c1838f1b23860c845e142e3899611748588446840f2f2cad08373219215d40f6839b1b3e368421b836d26ee172c6dc81ef00ae43840e380a1007e162c21682070d2a0b8c332845108ae19dc48491f31a5634ec6c2931921420ffc9108e05247e0ecc1918e5c840f367c6d08db900ae43846b58b290abe1eac103845d0d820c1c2768d071a6e3c6c8e18457089644c4a9083211ab648fa22ec319221e4c648e582f0844f395c954813081430db43308a49044e4e2c050830908ba137425486c30ff207ca22ec0a106120c3c11382d500f6196433086512b1a34f49c58a490cc61174a8c91f503e6046c28f815c8143089c16a86590cc21944ac6938b1492028422c82a703e6385c90484d780f6208a153c36d2af64d1c41a90b105c1028675086510cb219841138d3d0cc6563422e82d514920db41b991f50602135c94292810141089e524866106da0dcc76e82a70716089c864830909ba1b0c3a587f98a3e4f5a3a5c65103e650ec2ba874b1d05081e1038d728def09cc132826b1e31089e32c86610ca215d4a7495791ace4ddc0d384a90d960c640108227077e3a1c2f688b10a5e42c49b8860b093200fc37390e10b3220b43f3832b0dee4f9c5fe42a79d520a9a254c6590cc2194482f42a794920dcc1b68edd2192196433086510aea53a40f795791ace4ddc5c982a705b212a42c586eb0ff247c2254c39b06764f642ff8cd7095212b46214c2998523c325c9c6590cc21944a7481ef223e4ddc37382a717260e6a773c51f27793b7676e91b09dc342c4b824eddab421964330865106da417a746c037210d292632c86610ca22924aae8ea91492198432886592aba395452496850cb219843288d0105aa01f49c5955d06da304c8a18e570351385e16a807b00d601fc32c86510cc2516c331855f272a1ce499090b09a035a141b6879d03512ece8ca8d0118b6385c5d993791e193956436839a94975a147504a498cc61964330865106da39545e5830f25ce3a3476e94d92c86184460986e92362138c5248a4f1ae929265258a4911013b765e58ea9861e0e6a746c6590cc21944a0f4e578262564c52d4e558cc61964330865117960c3c72a94d9073539565e5836d25ce068c6098e2894a705cc5294e4f89024ff25e5c36d1d191fee3fd909c9127224c5e54e4985c24a12722cd811faa3bec7c78f291fba3f1407981751c0a0eca71dc11108fe249e49384b6846b08d47cc4db998aa307c0da8ca49acf1aec09495d4846b3cac7498f131fb2059c11a4d479f8e41b26a2cfb71c7606c476949cb9396074c0e68db895c31ad49574ad99c2a2392528d1f524ba073a527ca4f06460c846a28e450356393a527ca51064a359c77081ab1d512926527853114912a865708ad90a622b6a529c16902ee395a528ce551a8e06ac72446d394a21b4c36c8a7e94a3293c3668a52945728dc5298a51154228aa761c4812041379608682f08a1f043c84b408f8a1e37940474ebd865636267cc900f0dea405a680cd011da534a67a891b91d092cfe59f8d891a52385a0d4cefb1c6206a47624dbb9b5e4ffc15d82bf035236ea26bc3ab0006135c1704e4388a612da6ccc17b2c0906be19586f51b323b740d78e429d6f39c43e64bad961a2eb25edcef517b53abe28f960489af142c26b4e9f880e10147fa4e71a792485451c80429ac32ecc7848e711ac2396c0b488d094bb065452e4e67821a1ec26d5cd751102399c644cd991e2e06ac76e48ef9b5623ba40ed3c90656322451f458d8b1a1ba4265881d241128ce5168a35145640cc5194e99a65a1632746c1a321913a1e6228d069d07139cace4e7994b629ec51f8a6914ea0a54213910a9cef041caf64e738dd25ca461d4e69a14e341c3144e678dea0caa732c8e9102d38d61f48da69c6711fc69e4e29865604c453e903314b5314662891229c4340c40ce80329c371b3498786fa9c27510487988cc80cb099c03247f9a6ee0b643fc93d89c23410c9834e0fa68655ea0a0c8fb21c2485445d863702821b143908871226e4cea704c0ef20592d663698b588ff31bac3fc4e0584d609cc7964d859b0a3c0a6f3c039007a38d26f2cf8f1bb70ca47a04dab9b5657f47524dab835a06e46aa4d759dde3ad40d58d749b5303eca614d8f9b1e53ec6d04da384d23c826d0d01b1ddd363e9088eee9b1753c46c14d89a3c206c47524d838c5e35e69138d610376385a6b9cfb31ac135be2098e1e9abf3ec46c481b31d99)) (q (ReplayFast.packedGroup 6 0x116e8c381ff06c614bc195845b249e4a4a22dc32b16822f5c5df916917e90c0600081c5230e0e341c79133251623ac8a19685260a096c318881c8557089c9e541c5800207140f5858e838b162c1b1800106e60e3c2c784a906260e34180830909ae137436184e303d215d421b812f042a07fc09c84e720b60aac05396bf08b60b5457781c52146121c3cd862910fa3df46618bee8557416c000838f071a07a41b9845d0d9600fc1b681ff06c6144415584df176a14d43208bd88a6b14d422e44df83fe1264287847f09bd14461b18aa3158e17f441588830b3a1264ace8bb50cce14443648bbc8bfb0d8c64a40a981522c8c6d140a9a6ea02a4618909f1bb914d629888ba8a672c8c91f42ab9b023ca41558f6e8a232a8c54695bf15a5135e0f491a8895300042c78215042600fc0f481c706020e341c7836d06e607fc1b184a900ae162c2ba84d708ba144405396bf08b2430457793bf090e1b0461e8319267e37bc6a38607249607049bc81c48a2307a422e8ab90aea162c02b821504262ce49e587cd0a222fe40d78cfd080a14cc69b905b1bda18a41918cd70bf646da299c58b267a2e245cc959c8a2307fc24c850f089611fc41a84df9f162f3226bc58b085a015c01f81e903fe14bc9ad9477180643e439c84e10b360fd46b28b9919ae56746f3882b014e52443cb81c1038a00a408b91df026a095c3c08f2f274637ba254c00103d20e3424ac38f235111767698e8f1faa3e5c84f8f7a888f4f2459c93cb0f9a28cc5919375213e02a2199c1af16710c06000836d03ca068a153d34525c5094697390c8846b547c9ae849482df3b1477d81ab1b0102869f88a7281334c049714001813200040b780a10626347427384e3061e08d40e3825103e22b9cb5f8d15194a336c6578cf71a1a015c0bb8dd304d650cc2cb91d684a3347411a81f327162b9a11ac4e30e2e543c973846920e613cc35c86af0a52122498f422f97ca2df458f87ff0d8a2002050c16f000202641898309061e02841cd825109ba138c36182a72bd60c04acf873b007e1fe4224813909ce07cc4a8822f188e19942288ced1e36294c52782348603137436184e306024e2c22c81f302f2147c4114301abd6071c1cd8d750ff207cc5298951045e293c78d83330f8a1e14180858b09e605445c18e5a8603481c244813920210a9e04c830904a2137436184e302de000418780a125ce0a9c8c38c3b0e764a3c22486650cee18a46d542a781324b9c000836d207e38a2128c09900020c04128959f054e46c2128c30102de000404c830923624e2c0f982511dce00fc2c58e3325090c0604c830f25ce3f647cc8e93064604c2171c44308a2199423f85fc84a3139477090b104a249642c542a7a716469a0b7c00106e605bcab193e2846b0ccc44087cb1a6a35820b7cea90131050624084b6800302641898309061e02841b68c7d2d0a00040a08437023a069c00f8587007e4ddc2e581ed088e162438b839b230e0fcc619823509ba138c361813b09ce416c39d8b270c5257542288d2b19da107c0b78a5318b21eac37b923f040e391211ad18723a24a140888e3b26b209649a4414181320db4b4280010b0e4ddc2e581ed0142111c2c48c7d06260c3c1b98575007e461c25b83f31a564a1461984e5030a300c2af8b2721f209641fa830101572f847ec4001ad0a02641b68c7d06260c2418780a106c602ac8fa839b0002193468e84e309ce32f448d8b2700ae307c66d8d151a4e3ecc8434001873647d421b81ed038e04740a084dd09c6028c361813b09ce4ddc0d38b27003e015c11a8d2b197a4afc17184f32132369c1538e45083e316458487ab19da294c00042e39a56015c593803f0b1633b44848a530dda17fc2fb86f71c8a05bc1714235873610dc2288111212e246c3328e4508fe162c9ac8da710fe08d41d9d1b70646376a11ad01d16422f4c5af4141873647d408e8fd9034e007c0a0845f09ca4a1458482ed05de137c6364141823a3b8471d95d50cee548c02b8f13242e0502055d68503da071c04c836d18fa0c4c18783732a9215d47ec8d951f323a4c7898df51e5608d405581670646511c3e2878529aa14d423484f30b150e961918e9286033e64702923f02d205cc72d42a7850a22f4b7d9348828336547cc900f1d1a405a04cc0a106da0dcc0a0938b074a0c0438b8587088e07cc1d982a70716212c01480991d4211243498d6b08ee11721d9c575017a54741d944478b0e1c5caa4872d2ab6383c39d844907650c061d2814127160c04b5f82a7071653ecab1884b03e6116c22c8447007e015c6c78c49232a379c2548c5b1e1a37140788bb3210e099478b94f71dc512a6601851100c247742c542a782820c041d2938b06e60a9c624857508b2111c1cd938b03e605f40ae8027016e0b8426b42a782825afc9c58805074a0db41b980950aea07b439691f5034e116c22c830d106a0a9c6f38caf0a660b842848c6f19e232946658d0d186e09a49a681671125111e3bb920886030e940e3814127163a8468e81ed0e5a556c8fa80e906020ecc27990992162401c7fd8df51c7e3a4c5d88b768767392401f43a582820db468087171496068c1d2956309d61a4c11381a8874b0db452581a30282340438b938b01420dcc1b183a50892116c22c867d0d261a441cd830d10da14cc6098e78874b) (q (ReplayFast.packedGroup 6 0x14435886bd0b86171458991a118d2254c4a289470c1a347a0d7c3090006007c0d7941705c50c2600183010b86171445c88b5115222ac17286c521d61b3c306852f27690b8e159800300da01ac03780710602197435f800105c60d6466742e5ae120c04054805500a2170c2e288a3116a22a4455860d113508ce02780551baa0c0405485c30b8a22d445488ab0612227a0d7c2b30602000c054858d000206bc2718233073106be18080a900aa01442e185c52e124f944a181af11350ace2b78301000602a402a805300a21ac435e85c505662c4c17285ab18d21d92184c60d0efd0b963298003009e196c02a82b3092e1af43588b130b2a18242dd84e30ada30d4a09971b1122034c44f42b38006167c06dd709060202a402a80510b8617144a6896d12ee309c44d40039a42036c15984c107225c0426b80030602194c32e86bf062e399c271835928365cac28842b381b6135c35f96f709520c4415984d700065afc26f42b38006163426b864b209e12a426b850b0b8d0016088800484671afc2e185c909d5001620c8c608007036c26083012dae1294a0e800322665cac223400381b60c043258003209e507420884a52dae1174260865d0d7e4f94401850b06be3f4c6718ce118ea00141718460800b558c9c58437185633d4246400386e6036c2608301071e5b5c00084a50b864f94401838b0612281c1b1860b05ca000c2858a0f0cd247bc43c88370f6e174c4d882330b3a0acc0028d0a8b3b170c503866906022f9431f828d05224eec4df89dd252a2d4a06dc5fd0b3a135c25480db072a0c442ff40db8b3a135c254865d0d7e142c1af84e306020cac689831101b6163432986b10cba4e2c30882df19ce22fc677450b89824f7428545ffad7e036a2fec4d72de912a626b83010b86171431485fd0d7e12a22fec6bf0635135e2ce84c1060200042c644c18982135a254c4a9062d14d60f392e68a23344c45d8cee89af1adc2fe85351006135cb6385fe89af0c042e185c50a2218a426b45ff8b3a137a2fec53510064f74180859d280a171e6518ce7035a32022cec5c306025c7a2c6c301280914d6401830f0a230c042e185c50c525cb2223c5c50b8e07a40f58447293637542c5450b9ec215d2275d3190635137e00185c319ce349460e8b331959135e18880db80060eac2e180da8983167c690446180060eac32d864b08c227a47e98c0e8953000c1d5864b0b9209fca884309861226f464c445d80060ffc2008d0488b703044d043018602116c18086b10d7e170c2e2845d0c861c3222ec6530d620c0430885430b8a171cb2c85c90e124f64b74901c88b7138c68d444985020c52223c6b10d7a33721dcc4f71e7d0cce8d1885323790c260bb8175191d0c063588b5085c750845c88c05036631c2155c5950af61aa214ec3650f6908be038806b0981089e1b58a28840f042427580bc838b068c999874e835f2f944ac860d12b5036eb7396cb158d02a6038806f2d4900061b980010d62194c1b186110b8617145a995d3065640745f795970d9a47e2000c0010086195432f8717071e0e340548c8319e2332c66d909f18de07a44b590730b220404087851d092102a60f28ab4808700041b6838f071a071402181eb271602a42c1862b260502a611381eb02021ec4b8b896b251644cc054820701b606bc318422783d6068a103c33308b906be88b9385013a56f206dd263055502a60f581010f625c5c4b5928b009e0b6c8aa82530b2238d406d8c5c808700040e280430b0e1ba46cc80a906124ef2054d1870c56161c1b681a30dd218442c183730b1a5c5c32b8107044e15d4716404380020e340e284f3071e0db41b981ff06c6081c0e381e503d21614109821523520a7422e81af025e0c2418984e7027231fc84c93c1277a029c11782d9008620cc54180a915c908be36591a90aea416c1718bb51f16126433e822f0b3a20ac4148751204e1cc4195929317f90b8e2ba86970f2a1124b1082e2835f11742658575038e48249df8d0707722ce43e681af04de18a466a844715890a761b1852f0656501c2cd882b0ea231da103c001038a081c000928b038a0e3c180829d088e42b434a8590888f0b6402986eb12aa094c1508c5d1b4e1b0c17d83e6860300049458373071a07141c7836d06c60a7418093830612111c0d193c91ce21b4c98b8a2a888f4f0412d4301a5160b6c5ed81a31d6e4c1c22c920885b74cfc6068254853b00041c681c5071e0db4b8b90b10a16248c08383070346111a103c17b1d5d0716000838d071e0db41b981c5230e081c0f5810122664a2c47587b10c620a7498195bd0d263d2a14ed18722aa4e2c02786910346572415586b501b60b6c18c8ebd053a15d4743823c840f00040e29187071a0e3c1b6837303fe0d8c18081c703ca07a401f858908b6081c184831309521a4c8a1808507e246a427381391f1512a6254918708ba46a426e857509ce1b0c82d873b0c5211241958531245a485457f44498c5210dc02b962118f611247be8b2717de4a7465d924b210e3ad46ee8f91232e3cfc7c944a9893211742ce882b06561d442989293192a2dea103c1c7230e081c254845d09ae0974a08825a89af2ae402b8d471bde41149258405242a3992254d08122860b6435a9126840f461c9ac914322aa46a4b5f845d16724f2c57182071541) (ReplayFast.packedGroup 6 0x6b42368b708537080c24c926906561b145c68ba906d219bc38f88790fea55fc0578ace84070bdc1b6920f07323d9c4534073a4d2132c2d084992756116c03986d505361b14101819525dd0a6e934832a831b055409d833b0319080e5b586c5229a21e43fa8a55154901ce19586c5171a2ea41b4866f0e3e21c489b9075192e2b3a02ec05d0536028c2d0807309b638a2039c5d32415017614d80a30b421bbc02e831b0406490c0394203834612642e9820314e2299c262964f14690c6e549867525ce384a101c31b0bfe12a47678ea31aa6441c2739543037221ec7638e4b184a47bc9f087d91d91017614d80a3095e12c44798ca92cbe1b8c02e80738f3a01cc098405d94fa0a6c05185d30dde12bc25888f32cbe1b8c02e8ca9034616842548ecf1d463acc27395430276080c7638931173a100412f8f108537028c14d84df0b3a136c532910314d1167653e8499241e2ea421281930ace20843fe8bc1253e2c5a26fc33d09bd0a6e051829b0996116e00184b1095e495c22d833906762e7222dc36d0a320e749cb813b28550a6e05185a109320a6c320845b14c629bc33784250d8a1c7443c87f5145e10f222dc4c508b6299c53f866f084a1b1438e88d910f2063c3fa843d014e0db4477429b896212bc2ce829b0c0a0caa2cec64117b21674597916716c116760a4836d275a1672320c4b1095e181647984df8e26137c1b68f1d0276215a2e4c37913a5170e17b8c508b771a14338869a8b1b068c75243d587420f5227fc3691779136e14d832a88b70cac9268a6c814715b405140c18cfe2fd2051c0c1014616ec2c0845a8183028c06085bb035215ec22d41a9875206a2060c0c101461722252c45d088e18e487e8a00888f44044fa40c1818216ea1d4c32b143e493450041a9940a289c4f691671449030622d80a38182163406080a30af216ea051c5bb0b86028c06084ff0afa44d426d81a90dce1a2c84986050bca420437841a9a5e6068c2738447219212940d492e11ed60e6c068928d1b760ea451d4633a29a2992073c19501cd176e1db823c887f02bc21f40c18b76030405184ff0bb6185471445db89ce176a27fc4ff014518562ca857b01a513fe27384fe888f068c27384468bfb000c2bb86e5241a19d443690f30a51111e0e384468bb70cf43898b51067a1ad42ed83188a330db493b44ff86da35746c144df86da2ffa263c24727010a661b58298875329048b38a3c869719c433789aa85bb4f44710429b8d9a1b14823953e85330da4516428b80064b84ab18e551825083e5c7836515a102b640481ce814717f42c684ff065617f40518a1f144249348868a00814713fc19585fd0b2a034c41a9209025e028c5d38bfd16ba10948198b8b1196483c8ec8bf5162a0a2c56683830ce656ba051c57b06560b740518ba9165640cc5b540a38d8a453443d879910e241d489b88770fce21e43fa866f038e1654642834b01460e4c1b481952ad221940e181bf0992131c14c829b015a1a8c483820f0f461d1c4c5910112710e4e5c6910116e10d2e8a6887120ea44dc1c98369032a0d2c4328843052a2c5a1c9cb8d09be2bb216ec00306561b142658719119619b490791d906da182417b82dd031e0a2c328866307520f8c1ec85192542554c900871d072621e443b887b065a1f9c3cc86f92b2e0dac0e180af1746563c5cb40a3aa9e028c89d46098cda0db40ce8c108c0f0dac1b48aa68bfb17f42e185ba8bfb13fc19585fd13d6181c2dd857922ce2802303c32b14424934881914b228228044fa84c322d615dc9d58a188bfb13fc19586c50c0e030453285fd0b7615e490c8a6c8bfb0da42fe8a5a818303042dd460789fe0cac362860714ca29f4337914d249a440c43c8a6d14d2132c2bb93ab14ee170433f902b05164764714460789fe0cac3628607175254fc36690468c0f064c19586c5103517fe0c991752676159c2128b948ac757a42b145fd906a0db40e2866c8ba7064c53045c5832645d227fc4ff0b8a17264a085bb1e9a273c510857f14021b644fa84c52b4e0e0c1bc89c10b8f483c4f045c589fe0ac428844ff89fe476c35992368b87030453d44ff89fe116c2dd44ffa4d216ec26e84ff0b86030453d813125ea334497e807380e6296c5bc8b87032619fc4c045c3818229f227fc717216a13fc00183050e09169600192568b3b3574477458d8b0216ea288c5951282034a285c003020638da275ca632ad2295a26fcb21121a2daa26bc72f26dd034605e956300fa0342260c6512a2112a618d8d38894b558c8644497a4620a5c1c940d1a5c202ec05e82d900520342246c48d14223a8c0ec8dc2891b284477c4447a1924b8422344619f82279a22ec68513e90c6e970831b1849111e609831b82be4fd40b0430989562d5a180c18f1aa106be04281ae85cb06ac88e42e3814e3eca054c08301510b763668b5885671a3c16e40b3808e02ca063c0ed018d08ce48288f6835f01bc4ba40db87f627e2054c0852095000e68d83010d621af432e86bf0b861724001807100de01ac03680a901b616b4271935b162654d411e973722461694000831a8153000c036806b003e01c418082b3015206bc17284e30abe15cc05b889105c61614b13823285cb000c15980a900d6007c05b82e305c906be00182b3035e02a206dc0db000502a618080a900aa)))) (q (q (ReplayFast.packedGroup 6 0x1f647b78dc11efe138c916480d806e07647378169065a01244064803880600dc0ec8e6f02d20cb412f80491efe200c758880d83c6376498b80eb247d200e0e381d91cde04641968e6f1ede4c5c5ee91e31ef6138c70e48018102167c87447ff8102167c8748081010a043c66a8f3703b239bc0e387ff02323ac4008c1e31bb200447b747ff838e07647378081010a043c66a8f37064a05a412f904102951f663e687d5ad7e3dfa0ecc59f03b225ac7c041d98faa3dbc2d08eb10202041c10a8dd90f9a07644d047d5a5ce07a47c047d3883633522cfcf7f0fb2167c73780510a5e1f5402e45a18246078493a459f9efe167c7bc85a11f01167e2cf8f7b080a1ffc6ec87d31dd2056c7bf859500ba01547bb84f7271250022cfc59f1efd1ffe3e98f7f009e167c02e47d99ef6167e2cf8f80805700ac71247d58b463e023e9cf810b463dfa1f3d38707cd1f1623c91348f871e943be93408f7303b410447b7a65e26e23dac4031f05056e0ad921c8f2f4e2c6b841cd880a0fe41ff8f7b1eee3dd424485092269056e868815b02463ac40e68f6e8f2b4e2c6ec477f822a4d3cb1c4777850e30fa39ac2651741191613282671f3d18f60ca873512221a8c35591072a5a191431e905c8ecb0de436c96148ec7087410d80868bfb15ec2fe475795fa2cec1c08a6a8eab2f1429c474ba122089443f95828e8f0d1c0cc473b82320ca40a547338116011c0798037016652ba0e9c1d3057e031a2fac6950d1e17d2003c1db0652001ca334725883a588c04347059b9e0c946d646f986d20d9c4ca46f797ce14c419546f1a586201a31ccb292cd9108617a829510be1a740cb886f084221c43ea871d220e18e48b746d5824e397a369c05d0b6d12ce13b84b28cb7480c32d46cf8132211a361c051243507760ee86e10dca163a1b0c12702c10ad62658e7284032bd447188e1230a2ba41618191150e2b6c3398365015e0a443ab837722ee1f4c3fa87b7056a09a41b0820101f258f440b46bfab3e1e9a341c4270ce22c0c43889708cf31ca456346478a3218ce08e81c48b6b01742da460786d2420c14896a1069e441cb4545998b1e4052283c6e509b50b0e8c38a19139e26cc36e85c10a0e0a442cc89c10d06091c88489eb0ce60b0c212864685871d543e1917d058516662cc910913d5166628386730c560a442e085990c6640ac30387d3098a2d944fe961f133918ce34089f51e72282a303c5c120fd16663158a01098a0ae442f89f52bb62682283d18513c113ae8838753101a45d42cd859912ae4542008c32302d232ac16087c50f0a1d8c0088a08897b1b0426e8316896b15d476c420f8c0e083a259d33f13250916122856f0a7e1654b5b86a9034606a476c42458ade091432491890aa614fc29784b314020cac50984c50b7e1b1cb5b917913c2268433c89ce8967154cb5b9022895f2c2c6138b10889b14fcac54441889a110422d43d181e211ac1e844a58b3e01721f6ce811db50df61be89c31a9a279a1becb49138a0df44dd429b84da3c9a149c55300b90a2e1b38a3484071c548ea8373072e0a2c3208d4b1a9e07446a1405d8ade01720d4c1931a2d028e0c98a5c80e7362c59f405d81460174039961f0b42567c79c8203020a53acad1802703520572101c5a10c0606a62b6961681cf026ca7540738352039c02e80a30b420fb403985a123aa0fb41019021077626842b684ea84070eec2579149275e057c0408631151d01ce2d083bb0e2e1b84149829b040612d425988f300e6141a1f6d1131341080eb0b84a480e70fb4039802f24b506a610181a281cf06a407380a300ba16848ea9021077612f40d18a7b184a4b9c2758453219113aeb0b8c2525ce2d540af44bd8b424bfa252d2e702be05646b7912a8537306c9d7815f2bee1c4c92893d28353039c051805d035215b42d091d52042585c49b92ff0346057c6128a6906561b143198871226e45742758a57147a298c35392608353028c2d0842b00b9039e05185a128f2017202fcbcf1e01017602e8a1f0ada0174101805f24d2408a02fc0e70406017451081a90536017c252429bacbe1b8c4f589e11402273c50c872506f212f2073c20300ba028c2d080e7069627ac4f089a119a250c460a40e7834626944f381971db503061b6839880bb15b4101805d0146168424c859505361afc06982b109962c3407387b9084a03040ca8b8a81831a1499d80c110421bac3fe925281831b5406090f681cf165406982b124be59dc0608b8f01ce2b4235fc20300ba028c2d081a31db6081e0c9819514bd000e00182068d7b000c6b340438006010a23bc00308ed141600185048d6f000c39946238006188a358c00312b91a6e0018f348ccb000c897465d8006248a0eec00303b9196e001947e8caf000c7294653800655e2185c0030615193600195b48c97000c82c409f8006027a321c0032acd1906001886c8917000c2454605800625ea2ffc0032165174e00194e88b3b000c89e42d780060b5a166c0030599153e001934289bf000ca3844db80064ef2093c003024d047e001811e8963000c9a844a980064262236c0032161116e00186648637000c36142038406028a14dcbfd00bb15b402e40738a9e21a202ec0a30b42165402e80d300e6080c14d926906560c6c1b4903320d62cd218dd26906561b143668f1525de) (q (ReplayFast.packedGroup 6 0x3dd4925803d1a661dcca8395131ec609b45b98f1f225a0b7a065cf8103d600240f28eb11bb23dbc20c8415081e3de47ba8f77074252941e940818122106420a8f791eea52f41d09152803300647bd818900a63e047b781eb1bb20794758800904b6179c10a88311116106420a8f771ef23dd41d083d280333e040f28eb103d6376404881d91cde04647b78009038e02043c58793058e3d8c12a8029042a0e347b480b700321d1a040c01509e6076473784f71eee02047c18f8103d60024111840d1ef2492c065422380a620c2040c41117d617ec54540159f02079475881eb1bb202440ec8e6f02323dbc0e380811ef60bcc3c58775002a3de492594bd28ce34cc0648f771e6e0adc23492fb1f02079475881c703b239bc08c80811ef60bcc3c5877503d6376400a8f7924963dbc04894671e6e34cc15b8f830197512c99f8f1e802b071c0ec8e6f1f020794758811901023dec179878b0fde07ac6ec80910092002406583f50836104c2068f751eee00f41d083d5002a179c426822104b1032e7c0810f038e076473781e51d6204640408f7b02d63dbc0f58dd90012084c41882491e6e0b641608329112e06541c4408183b239bc7c081e51ede07ac6ec8009038e06240658223021e0202111c1c71f0207940f580cb0012088c02a883084473e040f58f792496076473781e51bb2071c7bb8c8d10460fe46f584e51c39032e20c8415081e3232040c249010e3cdc16c82c111b900660d98d7080230894a21400990060cb41cd8009105a3ac2004c0091dd2076473781190b3e02043d380110196063c00c408180123ba40ec8e6f02320b940088f8080334e2c0fe4011838e0764737880302d213cc0a6878d0f660064196825f010201f404281eb0a1237647b78011245a0a0466a8f1f1e6e0b0411142e580123ba40ec8e6f0232167c401832d04be071c66582e51ef63e041ca931700221bbc298804313910b960048ee903b239bc08c859f1006097c04281c726b61bbc008ce6f02d20cb47b7931729060b1a004c0cb002200242298f7e801312746ec80ed00ae200c0b980cb0022063c00c825f0b3e3de400487a709e61ccc7bf919308b20b94271876680133de421b825f0b2e3dfc7bd84591eea0ffc27180091c391d9e40a8f7b1ee214e2399c4f301da471c42f449da716032a172c45308b23de46d48f748197004421b818f1006071c6b880cb1dd2258c0b987671159032e40e8d7100220064401825f038e37640658ee903b239bc0b4811905ca27bc3c5883685cb0764737816901d6020403e808505ca3de420383ff080a3e0c7ba8f7b19aa3cdc19294a908d244d42848f8085cb0b947ba844b1efd0b963ff87b48197376402b8d71002210dc00c880304be01f40e3859f02e60b949fc80cb08d212745a18f7880230064401807d010a071c2cf880d1bb2004439984b908f23e02399cee902e6063c12f807d1ef2214c05e8ee91ae2258c399485f9cde14747c04011901a376402b81d91cde046400893071ae10046401885f00223de242fc0eb006e200c0ec8e6f02d2097c0e388530e9a1e1441b485387fe214a406c0191006097c0e3859f25c2245c6b88f79006e47ec4068ee903b239bc7b7804902d20464163878b2986455c429cf75080a3dfc2708f7a901b00642cf89171ef24b846b8825f1f0207c473781cd297500660e38f770032203475888531dd2200c0ec8e6f023221943c5877510be35c47bf88f52d7e3764a5e8f7890bf3dfc4068eb1006e200c7bb88531dd20764737811910ca1e2c0b4801900fa02142cf885f23f603ac25c8dd909023e0242fc04d04be455c1fd885e90cb076473781c7106d214e4068f77009a200c12f81c702e6214c6b89213006e03cc43293b31ef121960e3808500fa097c4018f770032203475888531ae2484c7bf88651bb2167ca6e8f8090cb03cc01b817310d221947bc486987f21cca432c04d0b3e12e4234931b0ee6474c4c8885f87ee3dec2708f7490a7006403e80bc901b3dfc40680191eee01f499a8853105a3ba2429ce6f10060cb40e3931710a613dc7bd84e31c3a47dc8f14853900639bc0b4832d04be3dbc98b904112d1206e2718f7a901b0764401832d21a23ba200ccf7f1eee0134401825f038e206c6b8803700323ba40ec8e6f02d220347bc91fb07f2455c416878b1d62046441bc2c71edd203640180191dd207647378169103635c421b8f7708963dd440680eb103a3762416c1e51f01006640d8d71086e3ddc401825f02e603cc4168f79089600647ba482d9eee01340e383f901964df4758876f105a5204419c4031bb120b62019024903710dc7bb880308a611647bc8f75105a206c774482d9eee200c0ec8e6f02d2203440e924a9047409440ec1eb1f01206e0b980fb101b097c00c480386723d8a400cd711dd247dc0dc87d9861e3da23eac1f11f011f36758840383de3e02008c0110faa35c2008c0810b3e43a420181d91cde05a40408085021e071c3e68f830502335478f8f37064a0044758811902961e343e588d51c3a139c7bf4011838e07640088e6e8f9b071c01b832d04be07643e68eb103c63764075904503b239bc02484e5210e3dea3e6c1c7014e07647378f6f0232063c5ee82c71ef61e1c272877d1c3a1f349a04403865a097c0ec8e6f1eea1ffc7c184031002071c401880d1d62) (ReplayFast.packedGroup 6 0x39bc00c8dd903b63dba00cc0151dd2076473780191ef605ac02480090b3e032c70e818127061ec48748d7101d23de401b840500c63da41c68f63262e0c4c29940638b3e002400a8ee9019638749c18d7106c6018c0d986331d61018e2cf8009002a3ba40658e1d270635c43d881011bb2022c00c8f7b030243a47bc8405006e0764737816b133e473c0598f7f06223d8c6a38273044a3e0c0318771235a523411140cb802a3ba42cf800900323dec0ec8e6f01963da40908d710376267c09785d117fe14c44d141218196002400a8ee90b3e39dc1ca40cb802a3ba40ec8e6f022a0e347b18f6f01320b1a031c08b28ca24cc7bb82b717d5006600a8ee903b239bc004859f03123dfc0318f6321d2087c7bc8101020e37646b884e31c3a04547b782c70f161dd4a4080191f01018e2cf8009002a3ba47bf84e31c3a06240ec8e6f226639dc1c68d711ed206ec19e908e808f1f0c87140198012167c23494e120490056004815b1342011c75880191ef63dfc27191f7002a3e02023c06301e603b402340639efe00647bd84e302b61bfc70e40478f2a35c200cc01902b600244d040199f0214bc0ff80090b3e00646b88963100206e47b4800129ae077200ccf7f1f02167c00a8eb1232606b47b480012d7e3de426e8018808317cc2439362803300249738e6f1f02056c2cf8597112a2964279858f0dc2169200ac0090b3e4b9470a812b1c3a06dc7b481dd000100260238dd90f9a011c6ec80411ef2005477480cb1ae203cc00c91ad00123dec0318e6f02ce071c2cf8119035622b421b89171eee024e49694528083032c00c91ad00123dec0318e6f008e376400a8ee9038e01047588913112a13cc27b8f81286e3dda020c047106500660238dd90032024c3d280091ef6005477480631cde059c0e38f7f282e3de407d94c080331e9400a8ee9008e37646b880f30032100c4b14019802a3ba40318e6f02ce071c1044009802a3ba40318e6f02ce011c6ec81c71f0207bc0a887a5001235c44b181208013011c6ec80151dd201047bc8f8100c639bc0f78eb10232071c0b381510f0e052c98b818b1ede1cec79b87a5039a03ec024800901fe3b9462084151f063dd401e875904da3c7c00c820882a33dfc271877d008e376400a8ee91f0207bc75893571c39032e02387948083005477480631cde011c6ec8009038e005c0c2818b1c3a3d8c7b780410f0a1e8ca5f879680c7011c3ea8dd8808f018c75880cb002a3ba47bf84e31c3a011c07681c702a213cc7c08211257a39ba0a8c0cb00c63ac40a88e0b1cdd054606580151dd23dfc2718e1d022a011c07681c72cd1032e00a8399019613cc0318eb11f0207b473780151dd23dec0ba804701da071c10490ef0f464c5c3c2830f108e3872065c0631d6200547748f7f01963de4a788d7101163dec0ba8047038e1f247c08f6f008e02fc004859f08d2162c8a189c1230e0b0412d8f36819700547748f7b008e03b40e3859f0b2e10146c884f30f4d011e0318eb1008e39bc0f68f80808f00547748f7f0b3e011c7b180cb1ef6138c70e81b71ed23e0419e80008197018c75880151dd23dfc0238f63100253c47bc816701da071c2cf8597080a00fc2798754808f005477481671efe018c75880ed008e167c06581f509c63dec0a88f7929e235c40dc8f6906262c8cb3194330447139c7ba415182ce071c2cb8405007e13cc8e6815083eb032c0e38e1d013250a2065c32d027a4c5a040c4f3273d018e0408063056e063c05f80150012332c7b781f305823cdc065811b2bbe287412d40cb802a0e6a040c18f002a3ba407681c71c3a3dac040877d0f4a438a040ce1d002a4d5c7744063831e005477480ed038e24fc3b787a301020054774893f0ee61e240658e6f11ce13cc08c818f017e07d4031876f0f46167c1118f63271e3da41268f7f007e00042718248849b0054774893f0ede1e8c0658e6f038e059c3dc4223838e0054774893f019639bc0b3876f0f4603b411182088493005477481c71ef6514c7bb85971ef24f54a8d4223802a3ba40d687d88197032c00a8ee9127e1dbc3d1818f01da02fc0e3859f03f21fe41118f6302e64e3c1048f691efe0004271870e84471fe408d8ccb060a577c28b831a81970054774893f0ede1e8c0c780ed0195018e05f82d91e6e0054774893f0ee6063c076804700c63c7c01d8261044627047bf8963035a3da41878f632d7e05cc7bc91d3080a206a111c76f0f46063c00a8ee90197071c040ce1d1ed6438a031c0151dd224fc3b787a301da071c00c806321c63872031c0151dd224fc3b787a306220c4c7b1938f1ed100660c780151dd2464c0d683131ed100560e381d91cde3e040f281eb1d6237647b7811900323cdc1608329002a1dcc3c487af058e50a44a58f631c3a0c4478f4015838e07647378f8103d607947588f6f002a006479b80631ef6376416080910b3e34cc06780e9249611a4b188f7880c70ca46ec82c109e605ac27b873b1eee1e343c587b30eea34cc031924b049a3de42f3951a8033005427981d91cde3e040f28eb1023207ac6ec80490012071c0298019019600c411082b3044a2a1478f83f300763ddc27b8f7b010220c2065c053001220c400c82b7002a07647378f8103ca3ac40f58dd9009200240e383f501963dec27b8f77081a10442058f791f06))) (q (ReplayFast.packedGroup 6 0x10c298857d1f6a36340d98ed08afb138c475884e896b0cac21b87610586461c0688b870c5212d42b1c60d170912d60d18d931dae02bc24142078b124752051c32b0146167c10391670b0e2e02103c59f098a0cac36880a3086e587c1038b2516ea297c0a489e50ac6207c8c18501079e2292103c59f22ce0caa051c437040e576c0d189e301462e9425a4207abb6167c2be81a30b6a081a2bed1670b3d081e2798b2513ca297c5c08149040e24842be8e4b0a5e4c142ad45b58b3e16d4aed81a3086e16542ba853109e6403c76c88eb25563c4c74981c922ce297a2dac59f22ce161a2cfc62b16f1161e21b94151e8e2dd218fc31f22a102862c381a3014115362bd855a85271a342a6428f852616e42db8419003e0a3a2cec5810ab5005e1f480168b2f44fc4e041298d8a217200ac0150251080600a820083b300540ec4571802a1c92252c0150949156e00a86d28a6700543b1452b802a14aa296c0150b69017600a805c8527005414942dd802a0b72002c0150009149e00a86088a2700542e144db802a1db226bc0151d35127600a8e86890f00543104463802a20c222cc0150d610e2600a85ce86830054af842f9802a0be2066c01501990b9600a8e00855f00543f642ab802a4042147c0150ab509ee00a834084c30054604424d802a14b2125c015294d003e00a800e848b00544784243802a118a11ec015278508be00a8c7283e7005463241a1802a52aa05cc01510ad021e00a883c80e300548af406f802a317a036c01518b901ae00a8c5880ab005462b4053802a3132028c0151895013e00a8844806700546234025802a3112011c0150065008600a8086803f23cc00ac04f00aa01b400a848f00410056035801f004601bc00a910906e6582496480b9047a2a74178889d11ad005603881f3034208bc2c48025071a0052012c22f00e216245f6802500aa014c0288905049a43147c9422f915e06844c689050eca24520f9c1a103e601c20d0c06b00de068417880c1045e01c20d0c0710342009402982e5051e162a117c1e50cd9068645781a10447121c1b882aa834347fc4578071090e4b64155407184462302012c223004a230200ac04f115e00540368055130a245449d83691f6211ac7d7402580da013c02a92cd0043013c00a806d00aa008413082af04f60ca448240218042007c0118025159501b6036806b00de01c41178245097e068410f8243278e116466741a184960914117806b00e212fc010801f071216140d080a08713088caac88c0848b08bc1258389093a09142d586c2893b08bc125806b00e215dc2b884ba871308bc2d485b10d8508be11188c1049622bc1c49109045d07ce036806b009e01440378071199e07ca1c4c59506e21aa2125c24b044622bc4608389090f160430a438984462304125805500a255642d885af0a4a0e244a6424b844622bc036806b00de01c425f824b090e263448a898511820da4667849d032a1a9431a914e893b01ac03884bf0932088c45793c72bd616140ff8cbb0805121e11195db1181092e1b6806b00e212fc22c88af049601ca22cc06d00d60154027821f23b21f1c336424b80d60154027806f23b2483c33682f129ea092c1cc407380e62392163c1950c0d088e11182c6849b2534126893a886b076c72544338b4e16b480a440b9e162bc471c4403807e29ca1f9ce6b1ea613dc7ab43d5a09a1cc2122c2450b6d0f4e7a483251f110e2602a8051190d0bf6194936b28cd0b965068a9d0b390b1e027805127910abe027801500aa0144b2a8e8a84f73f442358fca84c3013c00a805500a63d4c2358f54849b0f3c4bb42498d0a2bda121c06d00d615dc2c2821e8447071c8ff42038ce219ac4e0419f8dba32d2094c12905fa067a00bd25f20f2107488b827b0dd61a34ac084cb2bc605fc0438017091e551406a891e802f132caf1817f20f21bac3469581083a445c13d8087095a005c989935f086610d4100cc63063507d680984da83df19dcaa941dd8eea34ca0ecc5a30949073629284cb0a4e42ea0dcc17301f233020c2c69521b9056e050815b0af25adc0d4818482b70284b5b80a10ae202842bc90230ade091485d84cb0e2a17f2050d2d9273615cc050815b05862784510824313d506de26b93a882b7056c05092d9032606163ce8ec482b7228415a40a184524e6c2b992d90e2a2684021815b0b0612dc0508ecd1f62357c0d693071e11056e1148e2882a33bec7288ec48197445c83c8cd319a902ee05d92c90c9258248c28a5903460dcc38a928b025605440658cc482a34a2c53983912bda461c08090ad04b62c146d78c06817746140d1837311de58248c28a5903460dcc539910917ca029c9c580bb017a558c1018029004e334c1ce925b04022d6c2f78d692b6236da095d275260a1ba409341218daa144c95540cb9cce0e52059c1db1c11018e17d8316803341840994015921634c400c82e31b8a00546ee80511b5a018c1878d9b039e04540da966880c701446d680191b8a34c40298dcf1bc606e444c83291bd1006669880151bba014c00c8d9b06220c3c6e38de3055e0e4400482d9242a232200cc0151bba014c1c683911bc6002416c81bb242a225a00ac05300a21c144824009802a3ba40ec8e6f0032002475881d71edd002600a8ee90012068c031920f1255018e00a8ee903b2) (q (ReplayFast.packedGroup 6 0x62063c01903d233a432040b1803207a49738e2b1d7e32448e0808b820e257a02cc7371f51006677b80b10032022c08d8fb724460e5cb608ebf1f4e1de408b877902ea378c04881d31ed20a0c0888059018e0adc16095151e91046e08d81f111f1046e1088ebf1dee378c0e582111d7e3bdc0b98fbb0dfe138c715411783e22682045c08b022e071c47c41178116084475f811b1c56045c77b8173016250e208dc01927ad022e058811a80773e24135814080333bdc0b980b109e6143428e8fb71f5e05d402683fb007638ac01c8019024605f46bd808b102637c20a0c4ad1e4d022e7db83fb009a3bdc0ba8ce90b2a488c7dd808b028206e46f184370896531c7d487690fc605b2045cef71f6e488c7c48e2b02ea0024045826f131e54343c093391d7d06e67c48e2b00723edcaf08fbf2b7209cc5d0417d80323e2401d8e2b007214347db851d1f5e0fec0268ef702ea13cc0b980b102fa165491193eb1f76378c22994f11d7e045c0e58dbd1ed25784adc91c482fb38ac7db83fb1dee13cc0be4123803200ec71580391dee05cc0aa812282fb51246c88113022e071c9728ebe803333a432080190a1a3edc28e8faf07f63bdc27981730162071c2c2857b1b223eec7219222803305f401d8e2b0a1a3edc28e8faf07f6013477b817509e605cc05881b9038e07b40f88ebf1f4e378c6fe8d91022e074c9118f690b6e02e47d48fbf003225cc30b91c4837314340588ef70372488c92e8ebf1342072c92d8de3004e52b20dcc0b10a1a046e7dd805d141500ee28b851f19d23bdc0b9803b02360c1418d4179a4465afc7dd403b99d200ec34d8f2682e703ec07980ed1f6235ec9f58de2823705e408d815902473e242868fb70a3a3ebc1fd804d1dee05d427980b1038e36446de92231ed202e48ac82731f7d02c677b8ce901624b9c0f681f1110e23bc02b8de31f6e03b40ba8fbb09ce176426e8fa9007a048c2ed851f102a1a6c18d91571e4e0c141358f8882474f5c058cb3f1b0607b493840a7880a0ebc99b8fb08117378c77b8f890116071c0e592251f7a3afc091944d1f6e3bdc004803704de03e43af90a51f5e26440dc87690b2a488ca6384371941022e04580a7001205cc07c8209018e1e9415b82bd235a3d24058933f113901a60b584f71f523efc1fe8037009217f47b4860711a64f843ef87db0fd24edc25085e70bd2184c2348f490c0a01a2303c0491f7e3ea427b816b0bfa3da429783fd006e181c3f4880f0a7656e430b874d01e60e4477b46078bfa3da41fe8037276e12842f385e90c1a183c2348f4917421816a1a80eb1bc517f61fe803701ea09c43ac874d17421eb43f488d30c1a4eda0b1c16302d2008419c8f888bdf03ec0768fbb1f6250646f145db9f7613cc7db85d90a725afc91145d9880a5afc7d8458980665622256cf8904ca09cc7a48d871f7d124e0268057286e3eba248d4811bc50fde2ec9698875f0fec2008faf07463ea216ecd9d2671066e0cd82dc873b0ce4b0e831482db0e841fb83ae81ff062c00f855e810717b42f783bf01061ae4276841d0e2e195438c8677279e44e482d842d0c62429ca20855903420084ace80e9020e042407f84910926526c2c7802f0b96071c848815d17a2312488a8c54810705b4041807b0bda19dc1df93cf0c62007c2f785591a110c0e5e389c082db0efc33b85ed279e0684ace938b0bde176c2b9905b085a10dc11c816d061a0c0c256807f083a104431282d50e5a458c2479509092216241af869100120e744af921515da270431b83691a8a38ac7d48faf046a39f21cec009167e0e72256c3bf0cee17b49e781a12b3a17bc01080b5093a1c240f741a1883612b4010416da0b608e42f785db0cee0efc9e791390bda10b4ace938b02da332494c81a10822189416a91631a0e123ca848589097a0024000839da42a27020b6c3bf0cee56749c5905b047217bc2ed93cf227217b4216839d00fe0fd420e84110c4a0b548b1816d1a0e123ca848589100a12f46e48001138200246a390af27fd0e761df86772b3a416c11c85ef279e17b401096db016a127401281ef0e0619341ce45ef8cee0efc9e785ed0bde106c256813b004117be1df905b0cee567409d85ed06260c442f78109020e0c44189839c8bdf4e2c8b183948bb719dc1df93cf0bda10b423291610216106cb6c86310ab204ec27841b9809a0fec0dc45cf98a633cc2738d188b8700c42ed444f889e4c1a23ad45326e613dc9db420b8a72082c279840284570e8c23d937b288617ec115847508b516de141841302220162038c28500e116d62d697168a1709dc028414182823b0c24084510a1516be37384588b3f14bc5a8458990924ec403745878432156a2bed59f134111fe001847f1c8513ae4f391ef10ee1b242df84c510b6275218fc6c50b0e0f34305857d0da214c437d871d10ee21ec55e9183063e13aa2c3c6c510c643ec3a8918f22b515f6337866913da17b450b456f83b23f622b1ccb705b912d62d7805c86c30d8495592e726c1081e26782ff063507d6216860481a307d44ed40a3a116010e21b859f0656010cb0f8207230e2e1c5bf823118f22dc2021c0a3096a15bc25a832b0b3e10dc2b1871723aa0b0c021918703461ca431480d08ac70b0c8ea832b0e2e010c39485631149034627986930e2e40bc068856f0176) (ReplayFast.packedGroup 6 0x4c00280b31d7d001600c8e7d000a006e0eb8fa6800b006473e81190026006c7d8810f0126013c02d94770832058c00f814b000a0e5202dc01300363ec400c8e7d1f6e514c7de8faf0b52143a002c01b1f62004c00c8e7d0832001428583d2809f1e343e5804f1f6e004c00d8fb1021e060420c802104be006473e8163012651dc377801f1f120cd41918fa6809f004c00d8fb1021e013c6f1808d1f75013e00c8e7d0232004c00d8fb10122019402d80eb01de35ec7b4804f089e3ea2027c01b1f62004c0c080b91f7e1e343e58787003239f406d8f4901da3ebc206804f1f120c94a8b40ed8bd211d206dc01300363ec40878181003239f40248ce91cda09dc2068faf074211d43a485e70442095c16882cb09625472032c091003239f40b5878b0eea1e1c08c801300363ec40878181009234cc15b80db1ed202e47df944b1e4e09f40108413081a3ea47d7803d074211d403287490bce3d24110825681b7006473e816b0eea004c00d8fb1021e060402494631e921f4c7df840904e250cc4f78fa91b6235ea00dc09301b63afc00d80e90026043400481011bc6041c6bd80370fa23edc20280ed08d201fc2358faf07d600c400c8e7d03aa01f407c8d3328c60adc084c2551e9103e6009801b020e35ec04980db1d7e03a408680090202378c01b87d11f6e1014076846908d63ebc89a8fa9087201fc1f5839f0ee61f8c29b40ed803239f40ea811928c21dcc3c4951328a609c41318faf01933efc39f8f4880371f440098fbb0036046a046c1091f79006e7db8405003239f4024801b02d603e46bd937d0f0a1dbc46887e101ee036c75f808d1f760464049801303aa0324a5e82f3029611a47d78fbd09ea44d409180ed02823ea207cc01b00263eec7db8405003239f40b580db1d7e0464049804909ce3ea401e938b1bc6075404880f101f225e43a6875b1f5e1e2c3b787e105e6052c0648fbd09ea048c07681419f7e14c47d3861b0c320c9c2e686ac8247004c0c080191cfa104461f8dbf19aa0a141448f8880373eec7db80db1d7e004c0c080191cfa097c2738fa900363efc61f8faf01f2046e7de8de3021307ac388401b84e6006c7c440f983aa0ee2079c29b1f7d03b60ec87a70e21036e00980b3816618ca049c0930c66004c04980b383ca3ef2049cfbd002602cc75f80ed1f5e146c28a80191cfa04640498fa90fa23edc200816b09e6004c0c08ce901b61a6c17984a91e4e1e2c3c7830510323e2429d934f2b7203a461f8285072903b675f80931f520e8400c8e7d02321f447db840102d613cc00980db05e6500423a87870f161e3c3d687ef103214dc1d884a10a7610dc306846909363efc7d8810f27d9036e00980191cfa071c0ea87b10202378a059c5a31f75004e00987d11f6d004e0098fa90127139c7dd40818f4e29ca009c52f1dee3ef40588013003239f40b3840101023da4084809301663e240c180db0eee09147d7922309ee0e844ff94a11d7e10dc99a40db9f7e006e136801a816303ec0768fb11bc6120405840b380260424674827304d609947df8f271e920894106864b0e81020677b80f9012609bc0408f88812714bc009811b1f7a05e400c8e7d1dee059c0249433102a1ea4200803d01b6082c7d781c7119e4892040c26900370c4479340139f7a006473e8ef702ce35ec0798fbb09c6139c7db8fa90802004c91180b31d7e23bc08c81c90102048c00d80931f5d006e004951b003609c41318fbf0bf63d2200dc019003639f2091c0811f76138c00992231f6e139c7d484011dee35ec079811b1f7a006473e81670092044409184f71f5e11e420690bf07d60d0425c8fbf073e3e2421b82730de5048e04080b311de2802040cd7b01663afc77b80191cfa072447780f302ce0202059cfbb09c6004c91184e71f523edc6bd811b1f7a006477b89191bc648940918141003239f40b380b28247006473e8479299e048a059c0191cfa2c6c7d38b45230e546c7d78069217e5bec00480b31e91050677b801300323ef47dd8919244a378c08e84e32446139c7d48fb709ba35ec0798037023639f40248ce909e6048c0a08faf09520c147c482f7096e421c2e581a708a23efc23d85d282833edc00c8e7d078601a494b8da708361b9431481ef096d048e234847929021fc47d740139f76139c7d48d7b02363ef400c8013086e10e47d881231232282c9128a7327ee100a091c11b11de282a009cfbb1af6006473e8ef702ce004cac38ebe8027138c7db84e71f52100408d8fbd003239f477b81671232282c912840309e6004ca50411b9f7a12947dd41178f8a3ea2009c0132801031e07d80c71f61044e07985ef1af503d62f48f48818f03cc07680b11af6378c25592e0816333a407c80f301da3da46bd8de325c2503c22284550599006600c8fbc814f470475f408bad7e4702026c5ad1f75006600c81e911f200640f4804d011635ec07580f701ea378c7d88f6909020b4c2d48e990b2101360268d7b011700640458fba809b031c7c48fb702ee045c0588ebf003205ec0f4804d1f5e147405394c912de00bc0898e2b266e3ec416e84391f52124c01d9424809b031c7c48fb702ee0fec01b804d0236455c3c081171d7e00640f4933925ce38aa08dc1171d7e023405880c71f1200640bd826f04e600ec7b48fbf00b202e47d841178b42))))) (q (q (q (ReplayFast.packedGroup 6 0x489403985d08077005400c801b1f6e39f401d8faf09ee11a46f180131c56011c6f59225021e04540b280490116007c7d484a1111e1faa023c01b1f6e0fec7d7803b88f23ef200ac0151f79007e2098066802b00442ca801b1f6e00541fa84051c9e3ec200ac0110036007c7d780471f62488c0f5803b013624ac0d190f5002a3fda01dc10100363edc00c8e7d09ee004c71581650072012475f805908d24e2c6bd805b00d2021420b80651f7e037c014803b0e9a1fa412a80f507ad00ee026803a80d3016c0098e2b003239f40338cf880b3040400d8fb7003239f427b80131c5656f49819327011235ec8e0805900ca01d4033c25f0076061c0104065856e006473e80131c5604540b280390092105c7df800d1ed20e44167803b011e3e9a023c01b1f6e006473e84f70b2a54342408ebf008e07ac9938e4f1af6104c20d8068808f004c71580191cfa3bdc0398066803f004400d80131c56006473e801f008e019477b92232a1a3afc033c1c90ba10196008801f0912165408094b103d625f4ade84851af64c0c75f809d173e006473e80131c5604540b2804919d23ec47dd805b0bea116c22b89f10bae1774079942480b7006473e80131c5605947d4843905b9011e00f84890b2a006c7db80191cfa004c715811502ca13cca1b8fa902661e043b587e5008e3ec491194b103d656f46bd80892919011e082840d296612e41cf84370a6d007e00d805b00ca488a008c01b1f6e004c00c8e7d0022007c7de84f71f5e011c0468065802638aca58897d014d016ea86805a808f00646f18e7d008a004c00f801109e63ef4023840303b23244027d4cd10cd011e0098019244a23942528402803f004400f801b1f6e006473e80131c56059429c88110efa547a00fc01b1f6e006473e80131c5604540b28405080210241fd8fb11f523efc7d7807309ae3e2400f8099029d007e00c8e7d19d20c941158f488023004400d8fb7003239f40098e2b022a0594674944902661014200840907f61dec7d88fa91f7e3ebc3c290c304563d241948fa68023006c7db80191cfa004c715811502ca01242798fbd09ee3ebc09987810022517ca1981171f61004600c8e7d002638ac08a816502661e0c40c801b1f6e13dc7d78fbd09e6019c29e86ef003e3bdc00891e3008e3e24adc8265175e3d22023c0471f7e013613883911ed1011e00c8e7d0822372c6f1804583b63e9a008c32f1f120e44008401f803239f40098e2b022a007ca1c401b803239f40098e2b022a001c2ca801b1dee031c0229439000e006c00988e503b23ef2008c00904c609c41348f491f7e0044793404580363bdc00fc019016239f200dc04d000f3ef400f8fb1003239f40098e2b022a05940248045000e006c0c4892b03ca378c0788fbb2a6a54f4945810d001213847d483ff04aa3d24131808a8037001c022801f1f62006473e80131c5604540b280391dee006c0e3922529f20f2c0498009091204cc7d78781026e098c13487c08037007c7d88ef701f6001c0228013003618bc472938b09c2378c7d480191cfa004c715816500923e9c5a292e30ef61e043b7878529860bf412f81088037007c7d88ef701f6011a003c01f1f62006473e80131c563afc0038ef701f64252003cebf008a007c7d880191cfa004c71581650092062400d804f1922470408384e1043e01947d481eb07fe378c7d385710122001c9718fbf1e921e0421d8626809f3afc00c8e7d002638ac08a81650266478c3bd876f0f2226840f58de31f4e024405983750331006e00c801b1cf9011600c8e7d008a062402781c701b63afc0ea96911bc5036e027804503123eec00c8e7d2a6a3e9c08081db1bc5013e022804f01b607944d040db803239f40098e2b022a059402781330ef61dbc0228189056e007c7d88ebf0166378c08087dc816703c4699404f808a0adc00f8fb1002638ac00c8e7d009e3afc64891c1020e16d403281eb1bc60a9c699404f808a062400f8fb103ca087c08080db009e378a022c2b7003e3ec400c8e7d002638ac08a816519d23bdc07d90951d7e02cc6f19225292a18bc04a954725c6069c2e5877b0a9e0b943b7818b0e0e011439c8fae81b7068c42a858e8167006473e80131c563bdc07d811502ca024ca4a80b183a23e9a049c013011b4e2c317408b807249ca032c0f701e235ec9c58de2809f006473e80131c5604540b284f30a1205347d7878b07f20f4200fc419009e016c75f80191cfa004c71580651dee0624087821f038e423c00f8fa680cb013c75f8fbb2d7e35ec02d80191cfa004c715811502ca072409981530ef610dc3b78064803f1bbc20c810f0312008400f825f003239f40098e2b02ca3e247f883232905016e75f80131c56022c648404f8832004c02780730312043c0108d5706720e52027c05b021e013c27980131c56006473e9717038e174202dc04f09e6006473e80131c5604540b2805b029a1e143d18ef7011a52fc6bd408da9e23eea032c419215612dc6d28d7b08d2124202dc019244a54347de404f80260194027808d00b63ef2046c41904524d6a032c41900e606249ad810f0042007c6ab839480b7543400c8e7d002638ac08a81651dee48940589494809f3ef4a8680192e323bdc912804f1f75011e00c8e7d0026011c715404f802638aca7885751af610dc11d93a08027) (ReplayFast.packedGroup 6 0x2a6a02cca9106d62c92026cb671db5011e57683690c6d000e1c78013008e060402c80b3014e0434026808d043e0e44001808b008a590c053810d008e06041c783910e2a1ca439592c91c221d0427384dd0c9e4e5c08f809c8133132c2a083e11b4d022e03181e900cb3e741908f5c8007004c0868181043e33c476281b31fb2360400182d100c901666f2838f011a043402680470302087c1c884b30166029c4a7809900b2228496491091c221924327906300c6357c1f28b6d046240cc195405987220234086804d008e060410f838f129e026414284b30166004c031820f27ae567c02c903315da0e0c04584e31fb102ce086838f0163483c17b88a6814f011c086804d0302087c0f281e1072202966888fda811b011c0c0804d071e04341c8808d043e004c05280a703c2018cb218e6d23b202c418a9091126a408a053c0a5071e004c026808d021a011c0c0821f072219b4b7980b1129e0c54231902301660de47ec84e30e261c3c053888d00c502ce00990232de626a44f28671220227641ef80a72122018a058c0991aed029e9eb920d20450296046822906e2408a04ec2771cda1d044a88315272e02941168d6304020f6c15740939fb20e947cc408da30e011c0c0804d071e04341c8821f2b3e4f5c0318eb921220c52031c3b31a51011e046838f0722004c03180470766168404981b11d5a0c8475a40938722018c1c791b4811f4b6c0f29288808f0e441c7804700c602348da810d042639b413b838f00260e440dd84b3062e0c7493b808f22aa0b4435d86b50e8202a4394861f0c96236c1074063808e018c0f28fda80c7024c046838f00260e447c78047038e01340318ec511fa1dec3b780511d0a174427980a71fb6071c0f58de901220272053c2770722461c8aa409d8b1611a406782b70965024e1c8804700cb34a4028c1e91fb5011e1c8851901260144026838f021a0e4410f91332e2e05ec053809d008e1bbcabb8297230e1a3c0098cf11f1e3f547e9864b00ca14c402d85f900ce034204ec38f0e5208a4a904047811e029c0269133052e461c023820f0139029e086804d2e2e024c1768051071e0e44389808b198a1ca418b80470d6a083c840809d80ce278a049c04d25163792047c38f072221440078bfe80a30e3c0868391011e01440498011013a168493a8027024a037c1ad8f411d6a37741a389fa813b0e441c7808f00a2024c6ed8e7481271eac84693d1230e29149d44051871e004417682b7011e0e3c1c88051062e49dc66286b52c1242040498e7506523d041678ddd03b659c414c855c81332c1c35a800f0e19023e1c88519008e02341c8838f062e0144191808f299a35240dd855c81270ddc1bc828b1501023e1c8838f008e023c1768cc500a20c8c04983471c99024e049960914be0a644cd4093872246dc16793c8811f0c8c1c78391096601448db408d811a38c41c883211c45023670c808d009a0e3c1c8810d02f639b413b896b09660c5c8aa86bb0d6a1b0423b83e10152148a046ce311bfe0e448f4406580ca3a12045cf8f1faa1bd47ee4075a99a3aaa038c1a31921018e76281b11c61016e6c081bb1c610146973806324e901360268219071e0e44a2e805b00e204e49738051134201d40ec85a70b5242ec70684e9287a071418a894f0d7214cc04586572791022e4d085932792508c245848908be19ec20f4075843201441c8838f00b601c409c804d038a08643368fdb00e727044d0899707022712028c391071e016c038813928ba013410c810d00a207640e2866d00263f6c03487270d6a229a034d3a9036e0e1c5228369148d01461c7805100b638344a780690a6501461c7945d0aa201444a782f7008a004a038c3170d8230842d684ec80cb0c947a8405b821a086c038838f28ba08641c8805b09ce13940348533129e0bdc9738065071e14cc4a7810d043639b41c887130aba3e3c7ea8e851ea23f748dc86f513a101a60268b2880cf2bac59696f280cb1c4c0098d89041d016e1c783911aae33141de8532809b01341c7954700b650c4009405b808e0e3caa3804d00890166b6e8aab06d22b4a026c38f28b9011e1c78010808b01141b4836515990116552836b171501062b683bf248e19dc9e781f2807705640af84d3024a39ca015c3a3005500169c58004807314fc0e64005800a3b6200fc195090500167b291b11b2a06cc002830f0a6a125200ac41d19a90046008801302263bda009c01119d2004c6f180f101d603bc7d88d7b1ed23ef42d4847f1f75004e9c580111af603dc7d88fbd03d612042d4913327f9004600c8e7d002638ac08a8165026a006c7db80191cfa005427b8faf09e6007c7d88fbd080a004c715816500720124674878122ae00447c4877f04ca09bc1398f271e923da47df82250bf62fac02083f70e8a0b2c22d4011803239f402480131c5600e40b2801b1f6e007c7d884050f02455c00a84f71f5e13cc00892230722002413882630191005600d8fb7002a378c00c8e7d002638ac08a804500761dea022c0191cfa004c9718e2a80771e1402282f2803f3ef400a80191cfa004c715811502ca007c77b922500e6525200fc0110b2a007c2878fae803f00ec00a80110b2a006c7db80191cfa004c715811502ca01241fd84f70116011c087801f1f5212dc21b8234808f004c71580191cfa)) (q (ReplayFast.packedGroup 6 0x164b6f820f206602249ec887f0dd60f84054809f0211022611f8253044a2e1c44e90492b4a2b1a036c01100da02445e3407580a20064336852b0ac61d3c0f286b307b2198c730852480db2bb41b28a88808f013419c8183017a0144008959f0006085403a9491260e00a4884806d05b22f1c023406d80da0952026c183017a014400880030012567c2798019042608540e3817902d2310c154804d03ca0634a489307011206e47948e5d1b8e3a9c3a382bf01de07743c941b98e820c44a81861f21cd063615683311a920c442e88d40809b00241568179274e34c41988d81057e08944e0804d27b1060e05e80510022000c004959f003208545dc81eb0cda4e9c5b78169055a36046aa834713c6060c4f341699372060c4da40bd80a202de19e808c80a30e349068050813301cc2ba40918132096a028c0510b0a0244acf8363016e27d4510906b143d02de048836f2b3e408a028c003071a006400484f3038e3a547ed80511f39024600c821925a2000474a8003001208649688001071a071c7ce84f31fb6014619181690ff5006605b81e70006006416c805103c207a410a818d138219b45768091011a0cf4acf81b920862a0c05e836512520c4459e41b9808e004205bc1e70006006416c805103c207a41098215031a27040ae802727ae02dca044019803202460f081e9071a01440f38003038e00246fb8edb1f3a0afc048826f05d1068632a95fa803307a400c81a1003201440f081e9000608540dc825504f202320dcd33f24aa5a5483d41a18776302a00cc019011901364aa8661009901b692a82d512cd0136290868f05661bac1f0809f015201b4291401983ce000c0f481e1042a00640d0895500220b5402641a1a7b249545b7411b826606849234019811a079c0f081e90006475489f852125920cf43db80190236060cb6f41b39d8235f40d98fa0836f154c2ad41b186ca00420d7c08500fa327401082430891069e19d83390041066608e83ad04fe0c5a0c6c4671b9a0aec6eb41878cc60a9415182ae83071bbc0bec0030e5e408c336920f23b224ac4e08bab178d05ee001838d043a08644d0817d030605ea0bec38d04320874001817d03074f44aa382f713825abcb4d8bc682fb0e340088003001208644d0833d0f6e0ab46c09491299a4e2c013925b279105eea17846082f30b641814151939605420bac27104c63d7a0b9d06920ce407a0b6c5851199059e305812882c70dac4d04159800226820a9c0030011027e150809f05ae0b7a0a7cbc700c628da0a6d3ef0655052e93183cb243e01fc73f414583f212345394137826e4e6c60b8be3028a1654b3080d2828b13bc2678be3182e3084278814503125c0c08791bf193a004a0a2c0030312051422f94cd19220e340ae91a8828b4c1ca3d8f64826f13c40a2928b2266092c433836d026d051627881418b4e405209bc1a31ec904d602e85bc826717b41df8677248e119420d936682570db4008411b93c60d9c5114117939e27d45008a130e7a53bc0a48a19184e3a22061c8b322e901ce08b8a2100e60d0c809811b056a04ac90785af138219b40c781331042441c8bd887b21d6030c50189d11436285400e808313ed030e36280c2826745d4500412ba50e01ce2b98a1f13c201cc09589b3026615f2095c117144101ce4f08073140213140958871226e40f44fa412b936619c44634073822e01cc095813513c61b1470388772306045c4f395db1342278c2b68a0b138a3a748a48a00826b045c039812b02662684aed902282670a441b38197210630b41a791070d3e21ec4b8412b937226d44d495db0d8a26844d38f25229226ba091d08310e244dc6164073822e048c4dc95db134226a484589c100e610844d341238246271408b811502561b24091836712e221c489b9075185a2684aed89d482573c1450b4123822a045c0918a1713be576c16489a08247045c08a85730d9204ac4e081231e0a279a095d08b2dbe4b442758a0482470a341b382f506ea300208bc11713c226cc4e786d90246046c3389101025649042f681150c1611744f9910521ca38f40c783630b2d04ae08d89cf0ce2284c36c872f0d9243ac922814510e22d241c29027134245ac398901d08ba09345004123939e26cc08d81231382448444187511c0e1b141954123822e278419586d902361b14977818f2b09046e2b98a1e822f15cc08b89b70236048c1e0888320a654c44e941238ae6045c2e4411b8ae6045c1a1872f15d60cf41b1808c822f0d0c3978573022e046c1bc811f06ce26b403383c111061d4408a8964823f0de417a86d9176d046e08b83430ae60f744d089c7134e0164101930b023221c45009027049a45ac4e641198dae13f208bc573022e0d0c02c906a822f1a1472389b2822b490404141138a92161a084c06d0a51007e1b8801e81771afc05d40fb9e3619147a0408b866646ba02cc059011502862bc80a081f30114a1840f5838e06da018c031052503ce13a874a81db1c5c09540eb8a8a0632072c4d90b49036e0ec857481a301f40d740cf885e4e62064c719040d02a603f80a8802f005c9d540c78b5612d2046c08d072902ce01282f8814f071c072409d86d222da046c003072d004e2ab85590041000e04680b3071e004c0018b2106ca2a5a046c003139d022e4e289d306ce269a02cc05906d2) (q (ReplayFast.packedGroup 6 0xd6c000819b0389092e0cc80ff03021b843748809038a0004319804e838b595c4d0404f8022013c0d6419981fe1ad437386e10d664bfc12581c521ea00040cc424b8dc21ad41ad8001003d0506373928b071a1d0c0a0419986b20a941ad93d10046072c658824b03320eb47348d2e81ff4bfc1b680fe83371acc9eb93611916422207fc6b503021b9c37086e90d663fdc1ac835b2be602340cd808f0732194433180ff0506036c00f92852a36321a06dd4fb002250b46bc82f101b6139c9e640ff85c2398407f41ef8d4254f40f78259194d07be03e82ed247506c60d8815083af000450541818dd22aec0c081d706d604aa0ebc6e9140106063748206829b0becb4b41298ade3f6a086c4c5207a207c8c18129263a231458040e5a716094204dce9124fa403203fd38b013632c4ad0403fad2a44fc1ae835b0cb20a9417f8c66805700ac03f8181007e08742af403f89c600ac083810f09ca117c086803f01ca3fac68e865d0616004444e89ab153e0da40eb403f8056154c2718215007d050612d8062807f1b842cc402b828216b42d8803f09ca00ac026c45f1fd627aa015c03f028208644d0954309ca16b42d885a71c2a00ac0a69327009900ae207802b07de0fac184938b049e40143468642829b4e2c2474141828200fc0c087b103de576c05b855f219e43e4272852f011a0cb4188820f14020cac4fa8a190bc61b140a686fc83df07bc01f8a0b028202340beca0102fa082c18f8a2483df02dc0a0c03f071a1ec41aa84e303d607940018179037600246fa8fd9202e3b647cc8273186100fe0a0808d028207bc001803f067a138c8e894cd1d5609520f7c14103dd0956022801a807f4c1c0a0803f2e2e07be0468551034d074e055870b15bd00fe271803f03c600120d9ca9703a61d940f7403f89c613940a0803f0b2a023418880430bc635b480a81e50cda06cc0228ddf1d763c8c7dc826d186100fe01f80d30d52169c96d414189c60504a3d825480a337cc0284255861e050400c8003235105062da81412e2d094e6498ea0849b15b42ca80d30432070a0d7c1af187d014e042807f00a6106c8a3424b8c8e068a124c41d03160082122c1ed05ea080a0eec22103ba081c10082b903d100360068c6a84870034b6f4067801a019a022c00d008901a60068068847f003437b423b801a59da11ac00d075108ce0068510846300345d640d3801a034a116c00d1111022e006808a81f3003407c40db801a036a115c00d2a4908a6006897e844b00345214221801a2f9a109c00d136d083e0068a1e841b00345a6420b801a289a104c00d14f5081e0068bd6840700345ae4201801a2efa0f9c00d162907c60068bfc83df003456941ed801a2e2a0f4c00d17e9079e006898283bb00345d341d7801a2aba0eac00d1585074e0068aa883a3003456641cb801a15d20e4c41b092d0716006807301b5070e00685750a7e01720ddc189002906e6a688004836306c49ce95a11232073a0d8d32714a106b61b18ad926d902be4e78b2b152e4c3443d879910f21fd41b5853f015e10fcabf83ab093214b40ff9309025e48220c6c003178d060e023928a801b5af400641738b164f7a0b4c17f03f505968ea81eb2285027e349809e80eb01d48d5415b94f22b3a084c6ed040100c6371803081df0e8437940bd8796001205dd2c1018214ac19c8cff258d02a62b684ab0b65028610c859c81330e2ca47408980c604c203cc7210e461a7434f863b00f20d3a036c0a315d9016657c8b11084e0f3c65c93c480a31c2c0558ad6809b0c0458784351b69010e0c5870921f1007e04c800d86e2007c1b98873208601448198059165621cc00f9033120623fc02186cd0e5e2a5c1b280af0ce60a442128195009a54ec14e8ab117a60d14a9682490f9e0d3c4358807203a209459a86ab0d3e08cc3cd90cd079a14c48a881c302ca003202cc873003e500c028cb7f06e6410c021801f10e60224036805100b22a92028cb6b084a1b343978d59249219fc6688051049a407202cc37320862dac3398425003e132c43986cd0e5e063c0d48059008e005c80e85c1156e5534576406d96d61b3425b806d16e214bc663824903fe06b4911408990e60dcc821801f16f214c436684c5240a1fcc4308b6b164211c440f91072306244427d8323154a1bec34c843f0d8e182c1d58a4c80db08c41ea868516e1010e1b8801f0e5e08a4811401f8086007c51040598b0a056a021c01f159e0dc400f8b8d06ca0dcc008401f80da10dc1b882292d7a0b0c05d9609259219243338059003e576c8c380430112126c1188b190fae2cd2044c0af084a593c21e84c50fe62de489b907506ca325a021c87315762acc56495971ff1007e1b892c90c92016433382292d7a0b0c05d806d10e6010c00f8a31084a159c40f918302623a7455d4043884a02240b9819306ca159c0218aed10420a3454c88a4811304c452d87d714d901b61b8806d01120dccb0491090cf22da40d882c280db0dc4036910916d5024652d80c516e101b61b8808922120b0c43986c70b7e4b24324805917362cac17a8195098a01b2044d109175101d6427845316c501b636f926722e901660508cbe80a32bb41c18bc2809b210c31e404780a202340c1832d017a0144008959f0032000c10a804d0672069c023807500da068416c85212592) (ReplayFast.packedGroup 6 0x6410a84330006001c21586e103d646fc0e581bb03a5003e007843319f623aa024c1cb19d5003e007803b800e00ac28c400f834610cc0c4821f020e00aca044007800e16b410e8219071a00740bd8339034e09242a38415005601c48ec93d1098241c2003c189000e043c20c8021067e001c20c935b021e06240c18020800f016c003833d11d5001e19e808f071a062402d92cb001e0cb4003803b015601248c39149251a4c0c5e3404995e60122055c23d08524a34055404983124b2c004852f19e23f447ee812101fa101c138832b0262012453e82090d0e1b1470d40499d0a01249658009027e5c4c1758d808077002401d80d119e23f447ee812101fa101c1388a3f026223a44768e85027e205a068c0d10e3210a43a782f708da141449594f524ca29a456b83850ead034607a8a388077062438b918725624524374861100764a342818509260619240ba84df0bc212bc8058fdd1d2e3ffc7968f5f1bf211ac15481db05cd023e1c680678022483c07c405b808e019c02d87a702fa023c1c6806726b610540c48c0305c2222c02d800f01a232dc080c1870e9d03469ad80110f4e14bc0ff80d124da04040f68365036504061b4859b10561d448758b8481a32dac1b48230811f016c033935b0f4e1054015843702fa01a60e5813680cf085408b405b871a023c07c801a801f0a1c1248101083a062466487090086003c8538463071a00448c388cb00b6019c4f0405b919600448c386eb099601a426f8a1d113a016c54b80d1146501a667881a100d104f61b38f9a82530cf41b6808c822f0cfc00940d585de03540c2410599b20d4207fc01d041229948818a7c81430a4405040f1832a59bc076d0cb00f1038e00080de81c3034c06fc09b140103461c28242817f026c50080bf144226844f080f90ad502fe2a192f2817b008c09c82e48137083c4f089b306ce026cb0389ce8137026c51040a186f24154869409b841e026c4d089e10142270484580bd0dbe0cac3628ed4817b026c09840a1813627844d0837b084204c204dd5db01361b848c389f51432027e2cf916c8137083c04f95db003a461c505832b13ea286429889890136284a04fd5db065627d400e8a0b15f627aa04dc1670bd9014e2a9965f00a609ea04cc6e3090e1c32049c53f0a9901fe8b9917120ad01f635386a3222100b60018d6b0142057ca7c903e805343ec3a890d4803b00748ea80290b4e15442aa805900d600b40689142805b00748ea80290b4e0764b0f8f39264e00b403f91b0805b00748ea80290b4e15442aa806b07320164840961f0e2e076449b8361009e01f43288099005a40fc4d0407d803a475401485a70aa215540358399230e01640ec89371e72275cb0f871706c21a4c6e8809f01c201f418689a110b2045a014c029003a587c3498dd10656420402791871e72026c1048a6914b629dc51886c50d0500a600e90810d6647540ec84e92c3e1a4c79c87170052104ca56810509760a8422040299e7200748ea81d92c3e04c449b871706c204d4ade800300520a84a47809280b301ac1cd401d8b2a24dc00e85810e4e013c35491871e7208642ad80590b561c044e080bd1432091c4fa926501c63d7205ec5950d52273a02cc55b0b7201640b4860280b3039ca7581f7004e527a00ed187126e3ce400e804f0e4e076402c80ed017e02f44fa40bf818a02fc06f8a1881db270405ec193017a3bd476c879f036102fe06280bf1402037e05e8df4817f131c0984059803a013c39381d9230e24dc79c8a3f14ee29a453689a1017a3f646fa82c1239100768c389371e72016451f8a7714d229b45fd883b003a04c202ccf3900b22be45b8837b0251016679c8937230e03b421380df15da2c444748aff11da065c34088410db6131402c83cf27025a2420382671042207c41291070ffa460c8be887b08e613e42808901017e03c40b5813d0f7e054c0e740df9e7224dc8c38689018a037c1bd81971bd20f2c76240ed8412080410381f303d207b4213824110ea5a2206fcaed170e02445b88b4f16f1026e49b81c70136013c0d140ad840e04c410481f30402131c0f440a1815a0542027c0811e721ba4336804f065a02341ab80df01da160405082191c162472076c66d009e0cb4046835701be1b9c37488092aaa097404440df81023ce4373869303dd013e33680811e721b9c0278693053e07ba027c0810d421ad40408f390dd220241e580df039e000c0278359071a3e3c6ee81db1ce9013e0408f3907961b9c32c962106ae40bc0bc81d92666047402740df81023ce41e586b50dce1ba407680031342037cb108357178e0044113822481bf0d6406f955504b903b68ec80810cb20d5c817801103b206b44d040df80064c141c6814e8137054498293c881031ba404d80810dc2026c07f8a0b01be000456a801081bf071c06f809b01da4b6c0a08b4a81db071c06f86b50136282c07f81810dce444c1b68ff706b258840768de106d62a5455f8e63150d03b635a83590cc63fdc37386e921ea052a06fc09b0dc21ba435a92a501da00ec0b0880903ae01ec01391b301be051207fc2210137026c07f813081570e644958bc6813703fc0c086e70dc21ba40cc819b037a202487a955501364f647ac8fd6813702ac12c808518060fbc04d41bd837a066e0cc80ff0d6a060437086e90496)))) (q (q (ReplayFast.packedGroup 6 0x1a440564037803a08840f68005006e0caa01dc20f007607cc10384a7241e07b201dc3851a1e081a01bc13105ea08241038377098a3a740cb86f08063013c840402b813a2682011d43d0b490066046802303160a0c130802b0ac600640338061009a13942e19070804700ac2b1801900ce023400180311416008c09a4031899a000c2ca9285202a03340888585212e033c25b402b8032019c1be8fd88033019c00c808c80470444b5a401980065ad403d810300e6007c0e184a50c05005607c8010800b0074968800525e5001e00386e12102461c61c802b002a4b4430886910e2e006401883cf166a091c011870e806318443488f530062091c59a40318c2219f47e58f5305825ac2016d5dd251a1c32003c01d25a20016002833d011a001c1cd402b8dc218443489187177607a400a88271591008e35b8c3907e5006696886e10c221a448c383f126c647f200ac6e10c221a4484091871622027c57c400b85aa1d3a004c84f01bd001e1b680070032000400a800b0012279c512820b13aa26e436295408033002c0e380bf0016000c0048015003206440e3858d040a2fa200cc1c713ce068c81f80e502a1005600a836d0006278400581c716fe3344b08401580160dfc0018efb002a006401182050425008e00c801503a90066001836300160dfc77d80152c0e0834102820e802b0054005837f06c641440c889b2802b002c1bf83630692220c03f400b802a001c00c80010016083c003832b00461614366800106c626cc22e90e48047001c0008234803300541b6801906c6008c4f0811f139d008e00c836325a2008c0788b208047047c08c8b7880330d8c101836d03a2581c0f64015801207c41b68a21171a0b1c567400f822a162a005c00906c60824005901d233e29f2005c00b065608241c58949001e19a453a400f801e0db452d400f8716002c19589490412003c3648a74801f0d8c007820906861c7c438902720ea45cc668800f801229f2005c0070dde0562004c0070012003c37780011342008c3748611001200648a485df000e003c37780010006002c00a8a0a80470064004802c8033001c00786ef000218ac00c9080801f003c845832a801f003c19540198102037a00ac007001e0004004871700061924348848b02a253ec00f92850222249a007c009230e001c1c584d111f24234044400b839e08440a84009ab3e0e2c004908b165248d414291870c5a134403095db2136374432486e10e2e000c73d964703964a1cad080de80130db4acf80e3000f0e2c001800925624754a3c800b2402001c6b581032c51002e8c3908d1fb601940984009801600240079543000620240b08027202a212c69c801e801f002c1c580a50261002e001800b03ee53ec0fd9015003e0db49ef811d08dd002e00480030016405400f94fb27ae4f7a005c00b000607e400a817f124a003c7794015801205749eb8027024a000c0fc800900322ca48d9884b002900668878cfe802b432406f400b80121e9c005400f81ba35aa005c00314e60fb44048eca8013002c1c58003001e00247ed80150a8201641b691e6802b1514004c00f0006405449296bf002a00246508ef308a207d40d1801f02764322004c01500062494007806b00124b9c6b740158716000c4928d6b01721c4c547400fa02a0e2c001836d25a2070c007801f03f24e2c0b78d752192138c1898c29124a365c48d8edb0886114464481ab0dea329416688ba801f53ec001800f09c64f7c00f400f8716483400181c30996002ca7d89251fb6365c225803706da03ac41a84ed26ee11bc05c831300ae0b8c00782ed00d60fd4aff825901f63e7478a83c71e21003e1e388ba80170e2c9068be506da501a004cd3f0a49001eacf8d6b0c050016002803b01bd00160248433000a4d6c20780070056003c20a813709aa033c1fa818921f25c0c6018437042a0064001800b00120054216802300020e52011c22f1a462f5406c868d021100562c58e4123be40247f68ffd1262308c07e80ee80170234000902f274e591a002c0070056003c28c82150866000c0c48015000a002c0f582d90132162c91a860b00462f1c0f982c71511008e5c38b7108462de2005c00b000a003c00c802b042a0124003818903fa258406b80990e024e9c67584d50026033c11b80b2801700ac00782150032005400381c700150016015800f042a006400a8007038e0014005c1e503c6000c0054005801e00ac0288005001e00ac21987a70092000c02880d903d6085400c80152b5a576c00385190a5e07fc00984d509c208dc0a68389274e008c1e1847d086200c4333805b042e38bc03182bb170e44645c640639c5e0dd45e1405b95da166c717882b166e022a028c2150032005400195ad000e06340318ade80930144007802b042a01c4024800300320054ad6800700b600140e9405b842a00ac0018019002a56b400381e303a5014621981ca809300ac219804926b610540344049801e085401580150026003c015800708660214024805b042a589c00c800303960e9c0dc858b00a101260078215005610cc0018071002a0b640f592e103c6012200ac0070312005404780f304ea222a047c83f063101c6219935b082a00ac034405b801e10cc001805b2116300c0b2405b801e0064219802b0006001c02d8c0305b6072c0dc81d280b7) (q (ReplayFast.packedGroup 6 0xac001402f8a86132c0018027203a4ab4417802906d200ae16280148053000c83580f116e1009e001916b110624bc8a0875121d6007a012c4cb0dca16942a18003171a00940b692ad078640745af86dd05ea28841b4819500f221e4438833d22f641d4969834f0c1618fc2f5402580062f045108021884e0da40ca80ed2a59007e5c2801b80022daa00ac3930005004e00180150052220c009872110e244dc00d8a7d078245ac8788a77031e1e7400286eb0a25006e00d803714b5006e001872110e244dc0154015800a004c00d8871002a29f400180370df2296a00dd2cf000500561b18003226e409c87883c122d6063c1a38a77007e296a009c00500061b14364832b14ea150c19e800125e620bc5328a7d21fe4072002c00514da00544d08a5b000606a41b48012802b000c0028a6d134200dc53e92df0231001e00180072539004e07693e8800b004c3d3801b01be576c002832b003e000c3628015130e027200fc003003e2de200ac0050656576c0018369002a007e0868b70803700dc009c01314422f64001801b001e4bb464d401b800619a436490eb09fe21c45c691370185004e001801314020054078812b16f10056001836b1575004e0018119249a0d8c05b832a801f2ea40008bf0801b08cc04d400980061c7c24f8007a542000682d800d01f2009c006802101f215b400f80070bda182c0018001022a0022000c00d004203e42b6801f000e17b43058003000200260048b7f058e2b02004c00306561b14949887710e21f9c89b83cd013a2de2000c0070bda49049b18001000e00842b68717001e348a000c00d002a0004004905b047217b414083bf003613b406784df0c9a004c05a80bc80371804010801520b608e401284d5016a136a004d05b04720efc33b86650b124ee417d84cf024e04b2000c0210ada007c00a800d000e17b482d86770886106c229802f2646000400d80330ca6002469c83070b16188c97940338e2e003c6278c19036a327a00dc0010bda106c010856d005e12fc07493231016001c229800d01f2007c00a905b0caa00cc26a864d003500ce377905b077e10dc01992f30b1500ce461805f08160c342008e03168e0cdc137890e800317b420d80210ada00bc9918ef3000e114c00f800d20b608e414086770c625c0c683849d0d72000434581728003174c0008008805f008422985ed083612642b6801f002a003400383bf20b619dc08a80830d1a00bc276935b008600cc6dc864c80670c5c35e8074805f020c34681150042114c2f684990ada007c00a800d0cee1ae43298001097a135c03a400180025022010d05b047217b414083bf0cee00bc9c884f10d72133c012841d0066491c232810b012e004c0108dfb0aaa428c779402fa0b608e42f68281027204ec01980410235005600683bf0bda03e400a905b004f0c4c00840158d96182c00187bb0a5e1c0c03b832a801b416c11c80070bda0efc33b8719001a490408a9363002a1b8438188350066061c22d920f0d2d00561b6800d2482001c2f6811526c603241df8100801b1c6400385ed0cee003430f80150bee42a42f985a5010e116a00ac0070bda0efc1b68015005e009c0648139106a0b9460b856d0085005633b905b077e17b40038239001a0db417b87190066061c155806f08b60d7c34585f1012a06742d284650b12164c26e80c7003e12f426b88c2801b0bdc82d82390bda0a041df86311bf6106c20888350b12061c15580952245001e82d85ed05020efc33b80070e320bdc11c88cb0a0e020c3188dfb1fc2387c20d8835030e0aac1898589012a0d7a003c4cb077e416c003800d0dca1a6ca20400d801a416c2f68281077e18c470f831300290036003905b09961bac3268014800f48f41df86770cbe001c099801f01f2003430e80110002348a006d23d0cbe001c099801f0d5e132c2f6905b0cee424400680111fc237ec0008522801b13cc82d85ed05020efc37785432882180409d8311062600846668cdf19ca32cc074803d02ee10040258734800f13cc1df843701060fa42f38d0317be33da001c20f001a07c410180072292080401d820900061ba41bb852b03d9000e00196bb104a45f43d08221040a064c0ef80c503e60744907906503d900ee003914904021ba4aca82030a5607cc0f6822b052a0412006c20f000e00340f6820306da483c11e8c0b03e64adc0f4400d8eca080a005c2190a99000e00382b10406001c195801d03e2003401d8577009208241c2804d0ab6087410d81d1041e064c00183c71db61684292931106da06ba001c21d00060e347b6800b1f460ab46bf404d8a7e001a024c007007615dc024403b865600740068007009a15ec10c855b0a8e152c01d404d840200740f8820304121d7444190fb2d76083a024c01d03e2001c089832b008e156c2a3854b047600ee0038031808e02ea003c203006207c40038037809e1162018c007040e00c40f983831222441c0614031a41e001e00381f1040e07b41bc8245034a083a003c1ed0062081c00e8221000e1a2c6e8832b047e0824aed82010dbe08a40f3915d1f5a3d1c40f8825226e0f0c1e291830fce45f441485e522a2166c30581430d320c8c19792bb127a0742003c1e900620824aed8201040e0074003823f03ba131411689988063071c01d81f1006e013c01891870c22) (ReplayFast.packedGroup 5 0x4410c857f0016035414780930469002e0028011002614fc005401380420044002859501c10046006800514d23ce4001800d14d20014008913914ea1b240548a6d248a29f2008c00314ca004452d8a7d0262004c19586c5121a4ba2009c0110252296a008ca7d001a29a40028003002244e40548a7506a629b2008c34314fa000c53281310f3a1b648b2400d801a00140088219003a165404980d3136500460068a30801f000c8f78aad001d003600880030ce20014006801514da03fc00c856d0d0a006c9dd832b0dca49bc009965e8037058c0014015800619c400a868500362bfc2bd811306564eec1b589c080371a1400e85950036034c500401b800619c42bd811306564eec1b583670b8d005610c801d08d2000c5ec8b170a7e15ec02e81cd02262d7c0aa815706561b1400a920f17190056265800305ea04f4341818f17ee07e437595ff1792035c03583e6801b00142ca84f3001a006400e80148033006c002400d802200140068a3f0032483c52d401980060d9c0508130801b1a1439784c509e6000c33884270b2a034c006832b27762fcc1b1888321f615a40c784290135003610c92f509e6003200ac0d3144100460088003000a0054195801914da00849268a7c8043007400240198b2a00740698a2106560a3434480030ce2109c5f986cd1cb201f455b9103110616fc87d801f116615a200ac011000a006400e8233144200544e74019800a006400dc01d14f9006609880158b76000a008c427000a000c00880ff000229d4b3a966a802701540294011800a14fc265857b08d2011c089852d00ba00e40ab801100060cac362801d0a7e1a24338842708d24a0485d9023025e0eac2e781470029004615b80230cda0bdc1b68527168a039cb4d83b50c721c2a002c0130022567c00240118022001400980250032006c8114011800a004c0128019003615142a084cb09e6009c80e86eb004200040e58d1d06360bec00882531c7e55ec36795a103c23a4a008cae1008a0042010c003019600ac1b4802100522f02013c00306561b140138032803715142a0803080330014009801b005e011c1b68019018100be17b8003008e19b41b691d9241e03041ce80110ca2198c058811106d6036c4928ac0803700940028013005e000c19586c5003600ce5c68b5f06d2065417a8f9b159d006e26580030d8a1b340139047203a59bc9568b71005600d400d402fa046009600284cb00261b942d28025067a00bc01984cb004a19d4305854302da4ab41e1901d0f7a436c442916a8067000c0198a13000200ec8808015166a2e5c1bc8560807700041a580028067000c33484468057))) (q (ReplayFast.packedGroup 4 0xc03680a3193611c400e8b7909862dfc95a8b710b06005c0054013800e1c8c001400d800a065c003800d000500460038005000627840cb800d824601e2004c0030cd219bc00f4007800e0d0c07c4007800e002401b89e0801700140e3813115da1c5c5c38247001613cc0a4800d06561b8432d802d1cd5003600191671072007a005c005038e04c4001801d16f22dfc265800b065620e400f90390fee20ec5b8819f0b060f0c2ff400b8dd200140e385430e1e452404880a68013001c0008a20800f03e4001836b000200dc5674001800e00140e3813100061c6c44191410ea227ac87580011425001e00281c702621b641c292d5000500160028007139d001600380210022003400285950006088c0698b350a7e086402e958b015d001e0088009004200142ca80d30a7e002c38c82f70a0e09349408139099613a4001832b0d8a4f040098223043219b4907836d0a5a149caad800703920edc38e8e2710e259ec25740138016004400482f7004200142ca80d304461c640068bc10a7e497c2838bf7049a4a0409c82190cda483c1b6852d0a4e1134aa48c0b03920f8c0ad85d480130084510800d13ea004c00280110432002c2bf8003169227040db832b0d8a0f2400a88830ada0c241da87510ac60d8c0044015800624344f54013800a) (q (ReplayFast.packedGroup 2 0x44dc0028a212d76064c43d87990ea62fa4102918d207615940df81c10b36101407b84a3099205c49484003806e001c00280030022005400680090016004c00f88710d9244dc91c96bb16f245245b84015800a071c00880070002003c5c68871226e41d43ce834c801700240098871226e21e43fe8007000a) (ReplayFast.packedGroup 1 0x18001000e003c4389137000a28842e28bd92d762f040048193207602a45d44009800e0004001800f10e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36523 : (runProg 6 (evenMask 217) (s36523,get4 s36523 0) p36523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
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
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h56 h64 h78 h86 h90 h91 h95 h96 h106 h109 h120 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s36523 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z7835,(R u1 Z4 1)⟩,⟨Z759,(R (R (R Z4872 u56 56) u78 78) u120 120),Z759,Z759⟩,⟨(R u4 Z1833 4),Z5962,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,Z7053,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z171 68),Z3881,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),Z5056,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2012,(R (R Z6290 u64 64) u128 128),Z2012,Z2012⟩,⟨(R u53 Z2818 53),(R (R Z7261 u46 46) u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4354 u56 56) u91 91) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u90 Z1315 90),Z5283,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2215 u47 47),(R (R Z6650 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3078 u64 64),(R Z7465 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4714 u56 56) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1570,Z5570,Z1570,Z1570⟩,⟨Z2437,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2437,Z2437⟩,⟨Z3417,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R (R (R Z4900 u56 56) u78 78) u120 120),Z811,Z811⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨Z2700,(R Z7125 u47 47),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z218 65),(R Z4014 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),(R Z5104 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2052,Z6342,Z2052,Z2052⟩,⟨(R u57 Z2920 57),(R Z7303 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4478,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,(R (R (R Z5427 u56 56) u91 91) u120 120),Z1346,Z1346⟩,⟨Z2235,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2235,Z2235⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7521 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4747 u56 56) u78 78) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R (R Z5694 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z6903,Z2482,Z2482⟩,⟨Z3467,(R (R Z7737 u46 46) u95 95),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3791,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z919,Z4934,Z919,Z919⟩,⟨Z1951,Z6122,Z1951,Z1951⟩,⟨(R u53 Z2731 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z289,(R (R Z4108 u56 56) u120 120),Z289,Z289⟩,⟨Z1146,(R (R (R Z5174 u56 56) u86 86) u120 120),Z1146,Z1146⟩,⟨(R Z2082 u120 120),Z6450,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2944 121),(R (R Z7366 u46 46) u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z500,Z4546,Z500,Z500⟩,⟨(R u96 Z1439 96),(R Z5476 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2270 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4780 u56 56) u78 78) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1761,(R (R Z5749 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6940,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,(R (R Z7772 u46 46) u95 95),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3858,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u4 Z973 4),Z4978,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1973,Z6186,Z1973,Z1973⟩,⟨(R u117 Z2750 117),Z7216,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z329,Z4225,Z329,Z329⟩,⟨(R Z1180 u95 95),(R Z5219 u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2173 106),Z6542,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3026 121),(R Z7414 u95 95),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4659 u56 56) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1499 u95 95),(R Z5507 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u45 Z2313 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3357,Z7641,Z3357,Z3357⟩⟩,⟨⟨Z732,(R (R (R Z4822 u56 56) u78 78) u120 120),Z732,Z732⟩,⟨Z1799,(R (R Z5843 u56 56) u120 120),Z1799,Z1799⟩,⟨(R Z2608 u122 122),(R Z6998 u47 47),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3633,Z7801,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z779 u32 32),(R Z4884 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1838 4),Z5978,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R (R Z7067 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z175,Z3885,Z175,Z175⟩,⟨Z1018,(R (R (R Z5069 u56 56) u86 86) u120 120),Z1018,Z1018⟩,⟨Z2021,Z6300,Z2021,Z2021⟩,⟨(R u53 Z2822 53),Z7276,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4366 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1320 90),Z5297,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2220,Z6666,Z2220,Z2220⟩,⟨Z3098,(R (R Z7478 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4718 u56 56) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1574 u32 32),(R (R Z5581 u56 56) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2447,(R (R Z6873 u64 64) u128 128),Z2447,Z2447⟩,⟨Z3425,(R (R Z7696 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4904 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6044,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R Z2713 u120 120),(R Z7134 u47 47),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z236,(R Z4028 u78 78),Z236,Z236⟩,⟨Z1087,(R Z5113 u86 86),Z1087,Z1087⟩,⟨Z2057,Z6358,Z2057,Z2057⟩,⟨(R u57 Z2927 57),(R Z7323 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4501,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5445 u91 91),Z1358,Z1358⟩,⟨Z2239,Z6714,Z2239,Z2239⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R (R Z7538 u64 64) u95 95) u128 128),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z653,(R (R Z4754 u78 78) u86 86),Z653,Z653⟩,⟨Z1706,(R (R Z5704 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2489,Z6910,Z2489,Z2489⟩,⟨Z3472,(R (R Z7747 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3801,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,(R Z4957 u91 91),Z938,Z938⟩,⟨Z1959,Z6146,Z1959,Z1959⟩,⟨(R u117 Z2737 117),(R Z7179 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z303,(R Z4124 u86 86),Z303,Z303⟩,⟨Z1155,(R (R (R Z5183 u56 56) u86 86) u120 120),Z1155,Z1155⟩,⟨(R u57 (R u45 Z2102 45) 57),(R (R Z6490 u64 64) u128 128),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u57 Z2951 57),(R Z7380 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,(R (R Z4605 u56 56) u120 120),Z512,Z512⟩,⟨(R Z1469 u61 61),(R Z5489 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2274,(R (R Z6763 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3319,(R (R Z7596 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z706,(R (R Z4804 u78 78) u91 91),Z706,Z706⟩,⟨Z1773,(R (R Z5798 u56 56) u120 120),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6964,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3585,(R (R Z7779 u47 47) u95 95),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3862,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z982 4),(R (R Z5008 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1977,(R Z6222 u47 47),Z1977,Z1977⟩,⟨(R u53 Z2758 53),(R Z7224 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,(R (R Z4237 u56 56) u120 120),Z334,Z334⟩,⟨(R (R Z1207 u32 32) u56 56),Z5228,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z6568 u64 64) u128 128),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z3037 121),(R (R Z7433 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4677 u56 56) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1510,Z5526,Z1510,Z1510⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z6814 u46 46),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3375,(R (R Z7651 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z738,(R Z4842 u78 78),Z738,Z738⟩,⟨Z1808,(R (R Z5849 u56 56) u120 120),Z1808,Z1808⟩,⟨Z2623,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2623,Z2623⟩,⟨Z3642,Z7810,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z784 u32 32),(R Z4888 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1854 68),Z6002,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,Z7077,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z186 1),(R Z3976 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1032 53),(R (R Z5088 u86 86) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2026,Z6308,Z2026,Z2026⟩,⟨(R u117 Z2846 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4402,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1328 90),(R (R Z5303 u56 56) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2224,Z6682,Z2224,Z2224⟩,⟨(R Z3102 u122 122),(R Z7484 u46 46),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z602,Z4722,Z602,Z602⟩,⟨(R u96 Z1649 96),Z5585,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2451 u109 109),(R (R Z6878 u46 46) u47 47),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3441,(R (R Z7711 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R (R (R Z4917 u56 56) u86 86) u120 120),Z864,Z864⟩,⟨(R u117 Z1907 117),(R Z6086 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2717 u120 120),(R (R (R Z7144 u64 64) u95 95) u128 128),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z249,(R Z4038 u78 78),Z249,Z249⟩,⟨Z1098,(R Z5139 u86 86),Z1098,Z1098⟩,⟨Z2065,Z6402,Z2065,Z2065⟩,⟨(R u121 Z2936 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4530,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1404,(R Z5455 u91 91),Z1404,Z1404⟩,⟨Z2248,(R (R Z6730 u64 64) u128 128),Z2248,Z2248⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7574 u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z658,(R (R Z4761 u78 78) u86 86),Z658,Z658⟩,⟨(R Z1736 u42 42),Z5722,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2498,Z6920,Z2498,Z2498⟩,⟨Z3503,(R (R Z7758 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3809,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z950,(R Z4964 u91 91),Z950,Z950⟩,⟨Z1964,Z6162,Z1964,Z1964⟩,⟨(R u117 Z2741 117),Z7190,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z310,(R Z4166 u86 86),Z310,Z310⟩,⟨Z1162,(R Z5190 u86 86),Z1162,Z1162⟩,⟨(R u121 Z2123 121),Z6506,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),Z7390,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z518,Z4610,Z518,Z518⟩,⟨(R Z1473 u61 61),(R (R (R Z5495 u56 56) u91 91) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u106 Z2279 106),(R Z6775 u46 46),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3331,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z711,(R (R Z4810 u78 78) u91 91),Z711,Z711⟩,⟨Z1787,(R (R Z5807 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2581,Z6975,Z2581,Z2581⟩,⟨Z3593,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z989 4),Z5028,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2002 u47 47),Z6234,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2762 53),Z7242,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4242,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5233,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R (R Z6600 u64 64) u95 95) u128 128),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3066,Z7447,Z3066,Z3066⟩⟩,⟨⟨(R u4 Z561 4),Z4682,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1533 90),(R (R Z5538 u56 56) u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2388,(R (R Z6828 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3384,Z7662,Z3384,Z3384⟩⟩,⟨⟨Z749,(R Z4853 u78 78),Z749,Z749⟩,⟨Z1816,(R (R Z5859 u56 56) u120 120),Z1816,Z1816⟩,⟨Z2644,(R (R Z7030 u64 64) u128 128),Z2644,Z2644⟩,⟨Z3651,(R (R Z7822 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u96 Z794 96),(R (R (R Z4894 u56 56) u78 78) u120 120),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u68 Z1862 68),(R Z6020 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2691 u56 56),(R (R Z7106 u64 64) u128 128),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3992 u78 78) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1041 53),(R (R Z5099 u86 86) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2030,Z6330,Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z7295,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4410,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5310,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2230,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7499,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z620,(R (R Z4736 u78 78) u91 91),Z620,Z620⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5662,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6883 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3456,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u90 Z899 90),Z4923,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1937,Z6102,Z1937,Z1937⟩,⟨(R u53 Z2724 53),(R Z7164 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4044 u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1130,(R Z5158 u86 86),Z1130,Z1130⟩,⟨Z2078,Z6426,Z2078,Z2078⟩,⟨(R u121 Z2940 121),Z7356,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R Z4539 u56 56) u120 120),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5462 u91 91),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R Z2264 u42 42),Z6738,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7581,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z666,(R (R Z4767 u78 78) u86 86),Z666,Z666⟩,⟨(R u106 Z1749 106),Z5737,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2504 u128 128),(R (R Z6931 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3540,(R Z7764 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3835,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z967 u91 91),Z4972,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1968,Z6174,Z1968,Z1968⟩,⟨(R u117 Z2745 117),(R Z7199 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z322,(R Z4177 u86 86),Z322,Z322⟩,⟨(R Z1176 u95 95),(R Z5213 u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2166 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3012 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4652,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1495 u95 95),(R Z5502 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2284 106),Z6783,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3351,(R (R Z7627 u46 46) u47 47),Z3351,Z3351⟩⟩,⟨⟨Z719,(R Z4815 u78 78),Z719,Z719⟩,⟨Z1793,(R (R Z5813 u56 56) u120 120),Z1793,Z1793⟩,⟨Z2599,(R (R Z6981 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3611,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1004 68),(R (R Z5051 u56 56) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2008,Z6270,Z2008,Z2008⟩,⟨(R u117 Z2787 117),(R Z7253 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4334 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5264 u56 56) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2210 u47 47),Z6630,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3074 u64 64),(R (R Z7458 u47 47) u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4697,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1566,(R (R Z5555 u56 56) u120 120),Z1566,Z1566⟩,⟨Z2433,(R Z6845 u47 47),Z2433,Z2433⟩,⟨Z3390,(R (R Z7677 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z755 u95 95),(R Z4857 u78 78),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u4 Z1825 4),(R (R Z5869 u56 56) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,(R (R Z7036 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3682,(R (R Z7827 u46 46) u47 47),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R (R Z7836 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z760,(R Z4873 u78 78),Z760,Z760⟩,⟨(R u4 Z1834 4),Z5966,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,Z7058,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z172 68),Z3882,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1013 68),(R (R Z5058 u86 86) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2014,(R (R Z6292 u64 64) u128 128),Z2014,Z2014⟩,⟨(R u53 Z2819 53),(R (R Z7262 u47 47) u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4355 u56 56) u91 91) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1316 90),Z5284,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2216,(R (R Z6652 u64 64) u128 128),Z2216,Z2216⟩,⟨Z3086,(R (R Z7467 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4715 u56 56) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1571,Z5571,Z1571,Z1571⟩,⟨Z2444,(R Z6860 u47 47),Z2444,Z2444⟩,⟨Z3420,(R (R Z7687 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4901 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),Z6034,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2701,(R (R Z7127 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z219 65),(R Z4016 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R Z5106 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2053 u56 56),(R (R Z6346 u64 64) u128 128),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2921 57),(R Z7304 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4489,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R Z5428 u91 91),Z1347,Z1347⟩,⟨Z2236,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2236,Z2236⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7527 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4748 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5698 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z6904,Z2484,Z2484⟩,⟨Z3469,(R (R Z7738 u47 47) u95 95),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3795,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z924,Z4935,Z924,Z924⟩,⟨Z1952,Z6126,Z1952,Z1952⟩,⟨(R u53 Z2732 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z295,Z4109,Z295,Z295⟩,⟨Z1151,(R Z5176 u86 86),Z1151,Z1151⟩,⟨Z2083,(R Z6458 u95 95),Z2083,Z2083⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7367 u47 47) u95 95),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z503,Z4596,Z503,Z503⟩,⟨Z1447,(R (R (R Z5477 u56 56) u91 91) u120 120),Z1447,Z1447⟩,⟨(R u106 Z2271 106),Z6748,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7588 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4783 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6943 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3579,(R (R Z7773 u47 47) u95 95),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3859,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z976 4),Z4993,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,Z6190,Z1974,Z1974⟩,⟨(R u117 Z2751 117),(R Z7218 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z330,Z4227,Z330,Z330⟩,⟨(R Z1181 u95 95),(R Z5220 u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2175 106),Z6546,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3027 121),(R (R Z7422 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z546,(R (R Z4660 u56 56) u120 120),Z546,Z546⟩,⟨Z1500,(R Z5508 u91 91),Z1500,Z1500⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6798,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3359,(R (R Z7642 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z733,(R Z4823 u78 78),Z733,Z733⟩,⟨Z1802,Z5846,Z1802,Z1802⟩,⟨(R Z2610 u122 122),(R (R Z7000 u64 64) u128 128),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3635,(R (R Z7802 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3721,(R (R Z7842 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z780,(R (R (R Z4885 u56 56) u78 78) u120 120),Z780,Z780⟩,⟨(R u68 Z1848 68),Z5982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z7071,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),Z3886,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1023,(R Z5070 u86 86),Z1023,Z1023⟩,⟨Z2023,Z6302,Z2023,Z2023⟩,⟨(R u117 Z2843 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4374,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1322 90),(R (R Z5299 u56 56) u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2221,(R (R Z6670 u64 64) u128 128),Z2221,Z2221⟩,⟨(R (R Z3099 u122 122) u128 128),(R Z7480 u47 47),(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4719 u56 56) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1643 96),(R (R Z5582 u56 56) u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2448 u109 109),(R Z6875 u47 47),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3427,(R Z7699 u95 95),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z4906 u86 86) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z6062,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R Z2714 u120 120),(R (R Z7136 u64 64) u128 128),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z242,(R Z4032 u78 78),Z242,Z242⟩,⟨Z1088,(R Z5114 u86 86),Z1088,Z1088⟩,⟨Z2058,Z6394,Z2058,Z2058⟩,⟨(R u57 Z2928 57),Z7330,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4518,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R (R (R Z5450 u56 56) u91 91) u120 120),Z1363,Z1363⟩,⟨Z2240,Z6716,Z2240,Z2240⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z654,(R (R Z4756 u78 78) u86 86),Z654,Z654⟩,⟨Z1712,Z5705,Z1712,Z1712⟩,⟨Z2491,(R Z6914 u47 47),Z2491,Z2491⟩,⟨Z3489,(R Z7750 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3803,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R Z4959 u91 91),Z940,Z940⟩,⟨Z1961,Z6150,Z1961,Z1961⟩,⟨(R u117 Z2738 117),(R Z7185 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z304,(R (R Z4130 u86 86) u91 91),Z304,Z304⟩,⟨Z1156,(R (R (R Z5187 u56 56) u86 86) u120 120),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2999,(R (R Z7382 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z514,(R (R Z4606 u56 56) u120 120),Z514,Z514⟩,⟨(R Z1470 u61 61),(R (R (R Z5490 u56 56) u91 91) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2275,Z6764,Z2275,Z2275⟩,⟨Z3321,(R Z7599 u95 95),Z3321,Z3321⟩⟩,⟨⟨Z707,(R (R Z4806 u78 78) u91 91),Z707,Z707⟩,⟨Z1777,Z5800,Z1777,Z1777⟩,⟨Z2560,(R Z6967 u46 46),Z2560,Z2560⟩,⟨Z3586,(R (R (R Z7781 u64 64) u95 95) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3863,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z984 4),Z5011,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,Z6226,Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4238 u56 56) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5229,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6574 u95 95),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 Z3039 121),Z7439,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4678 u56 56) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1520,(R (R Z5528 u56 56) u120 120),Z1520,Z1520⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z6816,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3376,(R (R Z7656 u46 46) u95 95),Z3376,Z3376⟩⟩,⟨⟨Z740,(R (R (R Z4845 u56 56) u78 78) u120 120),Z740,Z740⟩,⟨Z1813,Z5852,Z1813,Z1813⟩,⟨Z2634,(R (R Z7015 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3644,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R (R Z7848 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u96 Z790 96),(R (R (R Z4890 u56 56) u78 78) u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1857 68),Z6006,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,(R Z7078 u46 46),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3978 u78 78) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1036 53),(R (R Z5093 u86 86) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2027,Z6310,Z2027,Z2027⟩,⟨(R u117 Z2847 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,(R (R Z4406 u56 56) u120 120),Z387,Z387⟩,⟨(R u90 Z1331 90),(R (R Z5307 u56 56) u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2225,(R (R Z6686 u64 64) u128 128),Z2225,Z2225⟩,⟨(R (R Z3104 u122 122) u128 128),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u45 Z603 45),Z4725,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5586,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R Z2453 u109 109),(R Z6879 u46 46),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3446,(R (R Z7717 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z877,(R Z4918 u86 86),Z877,Z877⟩,⟨(R u117 Z1909 117),Z6094,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2718 u120 120),(R Z7149 u47 47),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z250,(R Z4039 u78 78),Z250,Z250⟩,⟨Z1100,(R (R (R Z5144 u56 56) u86 86) u120 120),Z1100,Z1100⟩,⟨Z2067,Z6412,Z2067,Z2067⟩,⟨(R u121 Z2937 121),(R Z7350 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4534,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5457 u91 91),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2252,Z6732,Z2252,Z2252⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7575 u47 47),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z660,(R (R (R (R Z4764 u56 56) u78 78) u86 86) u120 120),Z660,Z660⟩,⟨(R Z1738 u42 42),Z5723,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2501 u128 128),(R Z6923 u95 95),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3505,(R Z7759 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,(R Z4965 u91 91),Z956,Z956⟩,⟨Z1965,(R (R Z6165 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u117 Z2742 117),Z7191,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z316,(R Z4170 u86 86),Z316,Z316⟩,⟨Z1165,(R Z5192 u86 86),Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z6510,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),(R (R Z7391 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z523,Z4612,Z523,Z523⟩,⟨Z1478,(R Z5498 u91 91),Z1478,Z1478⟩,⟨(R u106 Z2280 106),(R Z6776 u47 47),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3337,(R (R Z7617 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z713,(R (R Z4811 u78 78) u91 91),Z713,Z713⟩,⟨Z1788,Z5810,Z1788,Z1788⟩,⟨Z2582,Z6976,Z2582,Z2582⟩,⟨Z3594,(R (R Z7787 u46 46) u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z990 4),(R (R Z5038 u56 56) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2003 u47 47),Z6250,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2763 53),(R Z7244 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4250,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,Z5234,Z1235,Z1235⟩,⟨Z2189,(R (R Z6625 u64 64) u128 128),Z2189,Z2189⟩,⟨Z3068,(R Z7449 u46 46),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z563 4),Z4683,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5539,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u106 Z2391 106),(R Z6836 u47 47),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3385,(R Z7663 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R Z752 u95 95),(R Z4854 u78 78),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1817,(R (R Z5863 u56 56) u120 120),Z1817,Z1817⟩,⟨Z2645,(R (R Z7031 u46 46) u47 47),Z2645,Z2645⟩,⟨Z3671,(R Z7823 u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z803 96),(R Z4895 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1863 68),Z6022,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2692 u56 56),(R Z7115 u47 47),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3996 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1043 53),(R (R Z5100 u86 86) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2032,(R Z6334 u46 46),Z2032,Z2032⟩,⟨(R u57 Z2916 57),Z7297,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5311,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2232,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2232,Z2232⟩,⟨Z3158,(R (R Z7500 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z637,(R Z4737 u78 78),Z637,Z637⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z5676 u56 56) u120 120),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6900 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3458,(R Z7730 u47 47),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u90 Z905 90),Z4925,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1945 u46 46),Z6106,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2725 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4048 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1134,(R (R (R Z5161 u56 56) u86 86) u120 120),Z1134,Z1134⟩,⟨(R Z2079 u120 120),Z6442,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2941 121),(R Z7358 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4540 u56 56) u120 120),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5463 u91 91),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R Z2266 u42 42),Z6740,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3254,Z7582,Z3254,Z3254⟩⟩,⟨⟨Z669,(R (R Z4769 u78 78) u91 91),Z669,Z669⟩,⟨Z1750,(R (R Z5743 u56 56) u120 120),Z1750,Z1750⟩,⟨(R Z2505 u128 128),Z6933,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3543,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3837,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z968 u91 91),(R (R Z4975 u56 56) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1970,Z6176,Z1970,Z1970⟩,⟨(R u117 Z2747 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z323,(R Z4178 u86 86),Z323,Z323⟩,⟨(R Z1177 u95 95),(R Z5215 u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2167 106),(R (R Z6532 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3013 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z541,Z4656,Z541,Z541⟩,⟨(R Z1496 u95 95),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2285,Z6787,Z2285,Z2285⟩,⟨Z3352,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z722,(R Z4817 u78 78),Z722,Z722⟩,⟨Z1794,Z5814,Z1794,Z1794⟩,⟨Z2602,Z6985,Z2602,Z2602⟩,⟨Z3613,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1006 68),(R (R Z5052 u56 56) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2009,Z6274,Z2009,Z2009⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7254 u47 47),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4344 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5265,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2212 u47 47),Z6634,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3075 u64 64),(R (R (R Z7460 u64 64) u95 95) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4698,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1567,Z5557,Z1567,Z1567⟩,⟨Z2434,(R (R Z6847 u64 64) u128 128),Z2434,Z2434⟩,⟨Z3412,(R (R Z7681 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z756 u95 95),(R Z4858 u78 78),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u4 Z1827 4),(R (R Z5870 u56 56) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z7038,Z2649,Z2649⟩,⟨Z3683,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R (R Z7837 u46 46) u47 47),(R u1 Z8 1)⟩,⟨Z762,(R Z4875 u78 78),Z762,Z762⟩,⟨(R u4 Z1836 4),Z5970,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,Z7062,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z173 68),Z3883,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1015 68),(R Z5059 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2018,Z6294,Z2018,Z2018⟩,⟨(R u53 Z2820 53),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4356 u56 56) u91 91) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1317 90),(R (R Z5294 u56 56) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2217,Z6654,Z2217,Z2217⟩,⟨Z3087,(R (R Z7473 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4716 u56 56) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1572,(R (R Z5573 u56 56) u120 120),Z1572,Z1572⟩,⟨Z2445,(R (R Z6862 u64 64) u128 128),Z2445,Z2445⟩,⟨Z3422,(R Z7688 u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4902 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6038,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2706,Z7131,Z2706,Z2706⟩⟩,⟨⟨Z225,(R Z4023 u78 78),Z225,Z225⟩,⟨(R u117 Z1069 117),(R (R (R Z5111 u56 56) u86 86) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2055 u56 56),(R (R Z6348 u64 64) u128 128),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2922 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4497 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z5429 u91 91),Z1349,Z1349⟩,⟨Z2237,(R (R Z6710 u64 64) u128 128),Z2237,Z2237⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7528 u47 47),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4750 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1698 65),(R (R Z5702 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z6905,Z2485,Z2485⟩,⟨Z3470,(R Z7739 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3797,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z930,Z4936,Z930,Z930⟩,⟨Z1954,(R Z6134 u95 95),Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z7175,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z301,Z4114,Z301,Z301⟩,⟨Z1153,(R Z5177 u86 86),Z1153,Z1153⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6466,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2947 57),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z505,Z4600,Z505,Z505⟩,⟨Z1449,(R Z5478 u91 91),Z1449,Z1449⟩,⟨(R u106 Z2272 106),Z6751,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3263 u95 95),(R Z7593 u46 46),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4799 u78 78) u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1770,Z5751,Z1770,Z1770⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3581,(R (R (R Z7775 u64 64) u95 95) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3860,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z978 4),(R (R Z4998 u56 56) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,Z6210,Z1975,Z1975⟩,⟨(R u117 Z2752 117),Z7221,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z332,Z4228,Z332,Z332⟩,⟨Z1182,(R Z5221 u91 91),Z1182,Z1182⟩,⟨(R u106 Z2177 106),Z6552,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3028 121),Z7428,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4668,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1508,Z5521,Z1508,Z1508⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z6805 u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3372,(R Z7648 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z735,(R Z4824 u78 78),Z735,Z735⟩,⟨Z1803,(R (R Z5847 u56 56) u120 120),Z1803,Z1803⟩,⟨(R Z2611 u122 122),(R (R Z7005 u46 46) u95 95),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3637,Z7803,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R (R Z7843 u46 46) u47 47),(R u1 Z13 1)⟩,⟨(R Z781 u32 32),(R Z4886 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u68 Z1851 68),Z5986,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,Z7072,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z3958 u56 56) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1027 53),(R Z5071 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2024,Z6304,Z2024,Z2024⟩,⟨(R u117 Z2844 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4386,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1325 90),Z5300,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2222,(R (R Z6672 u64 64) u128 128),Z2222,Z2222⟩,⟨(R (R Z3100 u122 122) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨Z595,(R (R Z4720 u56 56) u120 120),Z595,Z595⟩,⟨(R u96 Z1644 96),(R (R Z5583 u56 56) u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2449 u109 109),Z6876,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3428,(R (R Z7702 u47 47) u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4907 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1900 117),Z6078,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2715 u120 120),(R (R Z7141 u46 46) u95 95),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z243,(R (R (R Z4034 u56 56) u78 78) u120 120),Z243,Z243⟩,⟨Z1090,(R (R (R Z5134 u56 56) u86 86) u120 120),Z1090,Z1090⟩,⟨Z2060,(R (R Z6398 u64 64) u128 128),Z2060,Z2060⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7331 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z436,Z4520,Z436,Z436⟩,⟨Z1394,(R Z5452 u91 91),Z1394,Z1394⟩,⟨Z2241,Z6719,Z2241,Z2241⟩,⟨(R Z3208 u128 128),(R (R Z7566 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z655,(R (R Z4757 u78 78) u86 86),Z655,Z655⟩,⟨Z1718,Z5707,Z1718,Z1718⟩,⟨Z2493,(R (R Z6916 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3498,(R Z7751 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z942,(R (R (R Z4962 u56 56) u91 91) u120 120),Z942,Z942⟩,⟨Z1962,(R Z6158 u47 47),Z1962,Z1962⟩,⟨(R u117 Z2739 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z306,(R Z4134 u86 86),Z306,Z306⟩,⟨Z1158,(R (R (R Z5188 u56 56) u86 86) u120 120),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6496,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3000 57),(R (R Z7387 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z515,(R (R Z4608 u56 56) u120 120),Z515,Z515⟩,⟨(R Z1471 u61 61),(R Z5492 u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2276,Z6769,Z2276,Z2276⟩,⟨Z3323,(R (R Z7601 u46 46) u95 95),Z3323,Z3323⟩⟩,⟨⟨Z708,(R (R Z4808 u78 78) u91 91),Z708,Z708⟩,⟨Z1779,Z5801,Z1779,Z1779⟩,⟨Z2574,(R Z6968 u47 47),Z2574,Z2574⟩,⟨Z3589,(R (R Z7783 u46 46) u95 95),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z986 4),(R (R Z5025 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),(R (R Z6230 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2760 53),(R Z7229 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4239 u56 56) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),(R (R Z5231 u56 56) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6582 u95 95),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3050 u91 91),(R Z7441 u47 47),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4680 u56 56) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5530,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u106 Z2385 106),(R Z6825 u46 46),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3380,(R (R Z7657 u47 47) u95 95),Z3380,Z3380⟩⟩,⟨⟨Z744,(R Z4848 u78 78),Z744,Z744⟩,⟨Z1814,(R (R Z5857 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2635,(R (R Z7021 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3645,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u96 Z792 96),(R Z4891 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1859 68),Z6010,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,(R Z7079 u47 47),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z206 65),(R Z3982 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1038 53),(R (R Z5095 u86 86) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2028,Z6322,Z2028,Z2028⟩,⟨(R u117 Z2848 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4408 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5308 u56 56) u120 120),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2226,(R (R Z6688 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z4733 u78 78) u86 86),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5654,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2454,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2454,Z2454⟩,⟨Z3451,(R (R Z7722 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨(R Z885 u26 26),(R Z4920 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1913 117),(R (R Z6098 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2721 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z258,(R Z4040 u78 78),Z258,Z258⟩,⟨Z1101,(R Z5146 u86 86),Z1101,Z1101⟩,⟨Z2071,(R Z6414 u95 95),Z2071,Z2071⟩,⟨(R u121 Z2938 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4537 u56 56) u120 120),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1419 u32 32),(R (R (R Z5460 u56 56) u91 91) u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2259,Z6733,Z2259,Z2259⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7576,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4765 u78 78) u86 86),Z663,Z663⟩,⟨(R u106 Z1743 106),Z5724,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2502,(R Z6929 u47 47),Z2502,Z2502⟩,⟨Z3527,Z7761,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z964 u91 91),Z4967,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1966,(R (R Z6168 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u117 Z2743 117),(R Z7193 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z317,(R (R (R Z4174 u56 56) u86 86) u120 120),Z317,Z317⟩,⟨Z1167,(R Z5208 u91 91),Z1167,Z1167⟩,⟨(R u106 Z2163 106),Z6514,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3010 57),(R (R Z7392 u46 46) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z526,Z4614,Z526,Z526⟩,⟨Z1479,(R (R (R Z5499 u56 56) u91 91) u120 120),Z1479,Z1479⟩,⟨(R u106 Z2281 106),(R (R Z6778 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3339,(R (R Z7622 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z716,(R (R Z4812 u78 78) u91 91),Z716,Z716⟩,⟨Z1789,(R (R Z5811 u56 56) u120 120),Z1789,Z1789⟩,⟨Z2585,(R Z6978 u46 46),Z2585,Z2585⟩,⟨Z3595,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z999 68),(R (R Z5043 u56 56) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2004,Z6254,Z2004,Z2004⟩,⟨(R u117 Z2784 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4314 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5251,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2193,(R (R Z6626 u64 64) u128 128),Z2193,Z2193⟩,⟨Z3072,(R Z7450 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4693 u56 56) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1564,Z5540,Z1564,Z1564⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6838 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3386,(R (R Z7666 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z753,(R (R (R Z4855 u56 56) u78 78) u120 120),Z753,Z753⟩,⟨Z1818,(R (R Z5864 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2646,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3675,Z7825,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z804 96),(R (R (R Z4898 u56 56) u78 78) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1864 68),(R (R Z6026 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2694,(R (R Z7117 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z213 65),(R Z4002 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),(R (R Z5101 u86 86) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2035,(R Z6338 u47 47),Z2035,Z2035⟩,⟨(R u57 Z2917 57),(R Z7298 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4416,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5312,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2233,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2233,Z2233⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7508 u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z639,(R Z4742 u78 78),Z639,Z639⟩,⟨(R (R u96 Z1658 96) u128 128),Z5679,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6901,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3460,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z913 u86 86),Z4928,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1948 u46 46),Z6110,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2728 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4102,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1135,(R Z5164 u86 86),Z1135,Z1135⟩,⟨(R Z2080 u120 120),(R (R Z6446 u64 64) u128 128),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2942 121),(R Z7359 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,Z4541,Z493,Z493⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5474 u91 91),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2268 u42 42),(R Z6744 u46 46),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3258 u128 128),(R Z7584 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4773 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u106 Z1752 106),(R (R Z5747 u56 56) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2506 u128 128),Z6934,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3545,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3840,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z969 u91 91),Z4976,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1971,Z6178,Z1971,Z1971⟩,⟨(R u117 Z2748 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z327,(R Z4196 u91 91),Z327,Z327⟩,⟨Z1178,(R Z5216 u91 91),Z1178,Z1178⟩,⟨(R u106 Z2169 106),Z6538,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3014 57),(R (R Z7397 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4657 u56 56) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1497 u95 95),(R (R (R Z5504 u56 56) u91 91) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2287,(R Z6789 u46 46),Z2287,Z2287⟩,⟨Z3353,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z728 u47 47),(R Z4819 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1796,Z5816,Z1796,Z1796⟩,⟨Z2605,(R (R Z6991 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3620,(R (R (R Z7796 u64 64) u95 95) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3879,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1008 68),(R (R Z5053 u56 56) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,(R Z6282 u47 47),Z2010,Z2010⟩,⟨Z2806,(R (R Z7256 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R Z4350 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),Z5267,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,(R Z6642 u47 47),Z2213,Z2213⟩,⟨Z3076,Z7462,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z580 68),Z4699,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,Z5566,Z1568,Z1568⟩,⟨Z2435,(R (R Z6852 u46 46) u95 95),Z2435,Z2435⟩,⟨Z3413,(R Z7683 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R Z757 u95 95),(R Z4869 u78 78),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u4 Z1828 4),(R (R Z5871 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2657,Z7042,Z2657,Z2657⟩,⟨Z3684,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z773,(R Z4883 u78 78),Z773,Z773⟩,⟨(R u4 Z1837 4),Z5974,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,(R Z7065 u47 47),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z174 68),Z3884,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1016 68),(R Z5066 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2020,Z6298,Z2020,Z2020⟩,⟨(R u53 Z2821 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4358 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1319 90),Z5296,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2219,(R Z6662 u47 47),Z2219,Z2219⟩,⟨Z3088,Z7474,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4717 u56 56) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1573,(R (R Z5577 u56 56) u120 120),Z1573,Z1573⟩,⟨Z2446,(R Z6865 u46 46),Z2446,Z2446⟩,⟨Z3424,(R Z7693 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4903 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6042,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2707,(R Z7133 u46 46),Z2707,Z2707⟩⟩,⟨⟨Z228,(R Z4024 u78 78),Z228,Z228⟩,⟨(R Z1070 u86 86),(R Z5112 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2056 u56 56),Z6350,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2926 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4498 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,(R Z5430 u91 91),Z1353,Z1353⟩,⟨Z2238,(R (R Z6712 u64 64) u128 128),Z2238,Z2238⟩,⟨(R (R Z3205 u122 122) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1700 65),(R (R Z5703 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,(R Z6908 u95 95),Z2487,Z2487⟩,⟨Z3471,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,(R Z4952 u91 91),Z935,Z935⟩,⟨Z1955,Z6142,Z1955,Z1955⟩,⟨(R (R u53 Z2736 53) u61 61),Z7176,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z302,(R Z4122 u86 86),Z302,Z302⟩,⟨Z1154,(R (R (R Z5179 u56 56) u86 86) u120 120),Z1154,Z1154⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6470,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2948 57),(R Z7374 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z506,Z4604,Z506,Z506⟩,⟨Z1450,(R Z5479 u91 91),Z1450,Z1450⟩,⟨Z2273,(R Z6755 u95 95),Z2273,Z2273⟩,⟨Z3317,(R Z7594 u47 47),Z3317,Z3317⟩⟩,⟨⟨Z705,(R (R Z4802 u78 78) u91 91),Z705,Z705⟩,⟨Z1771,Z5797,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3582,(R (R Z7778 u46 46) u95 95),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z980 4),Z5001,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,Z6214,Z1976,Z1976⟩,⟨Z2753,(R Z7223 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z333,Z4234,Z333,Z333⟩,⟨(R Z1203 u32 32),Z5224,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2180 106),(R (R Z6566 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3036 121),(R Z7431 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4672,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1509,Z5523,Z1509,Z1509⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z6809 u95 95),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3373,(R Z7649 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z736,(R Z4825 u78 78),Z736,Z736⟩,⟨Z1805,(R (R Z5848 u56 56) u120 120),Z1805,Z1805⟩,⟨Z2613,(R (R Z7006 u47 47) u95 95),Z2613,Z2613⟩,⟨Z3641,Z7806,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z783 u32 32),(R Z4887 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u68 Z1853 68),Z5990,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2670,Z7076,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z181 1),Z3963,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u53 Z1030 53),(R Z5072 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2025,Z6306,Z2025,Z2025⟩,⟨(R u117 Z2845 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4396,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 Z1326 90),Z5302,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2223,(R Z6678 u47 47),Z2223,Z2223⟩,⟨(R (R Z3101 u122 122) u128 128),(R (R Z7483 u46 46) u47 47),(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨Z599,Z4721,Z599,Z599⟩,⟨(R u96 Z1646 96),Z5584,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2450 u109 109),(R (R Z6877 u64 64) u128 128),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3430,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R Z4912 u86 86),Z859,Z859⟩,⟨(R u117 Z1903 117),Z6082,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2716,(R (R Z7142 u47 47) u95 95),Z2716,Z2716⟩⟩,⟨⟨Z248,(R (R (R Z4036 u56 56) u78 78) u120 120),Z248,Z248⟩,⟨Z1093,(R Z5136 u86 86),Z1093,Z1093⟩,⟨Z2061,(R (R Z6400 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u121 Z2935 121),(R Z7340 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z440,Z4528,Z440,Z440⟩,⟨Z1403,(R Z5453 u91 91),Z1403,Z1403⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,⟨Z3211,Z7567,Z3211,Z3211⟩⟩,⟨⟨Z657,(R (R Z4759 u78 78) u86 86),Z657,Z657⟩,⟨(R Z1734 u42 42),(R (R Z5721 u56 56) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2495,Z6919,Z2495,Z2495⟩,⟨Z3501,(R (R Z7753 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3808,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z944,(R Z4963 u91 91),Z944,Z944⟩,⟨Z1963,(R Z6160 u47 47),Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z7189,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z307,(R Z4142 u86 86),Z307,Z307⟩,⟨Z1161,(R (R (R Z5189 u56 56) u86 86) u120 120),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6498 u95 95),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3001 57),(R Z7389 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z517,Z4609,Z517,Z517⟩,⟨(R Z1472 u61 61),(R Z5493 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2278,(R Z6770 u95 95),Z2278,Z2278⟩,⟨Z3325,(R (R Z7602 u47 47) u95 95),Z3325,Z3325⟩⟩,⟨⟨Z710,(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),Z710,Z710⟩,⟨Z1782,Z5806,Z1782,Z1782⟩,⟨Z2576,(R (R Z6970 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3591,(R (R Z7784 u47 47) u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z987 4),Z5026,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2001 u47 47),(R (R Z6232 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2761 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4241,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),Z5232,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R (R Z6598 u64 64) u95 95) u128 128),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3052,(R (R Z7443 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z560 4),Z4681,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1530 96),Z5531,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2386 106),(R Z6826 u47 47),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3382,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z746,(R Z4850 u78 78),Z746,Z746⟩,⟨Z1815,(R (R Z5858 u56 56) u120 120),Z1815,Z1815⟩,⟨Z2639,(R (R Z7026 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3647,(R (R Z7817 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z793,(R Z4893 u78 78),Z793,Z793⟩,⟨(R u68 Z1860 68),(R Z6018 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2681,(R (R Z7081 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z207 65),(R Z3984 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1039 53),(R (R (R (R Z5098 u56 56) u86 86) u91 91) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2029,Z6326,Z2029,Z2029⟩,⟨(R Z2857 u120 120),(R (R Z7292 u64 64) u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4409,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5309 u56 56) u120 120),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2228,(R (R Z6690 u46 46) u47 47),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7488 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u45 Z615 45),(R Z4734 u78 78),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5659 u56 56) u120 120),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2472,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2472,Z2472⟩,⟨Z3452,(R (R Z7726 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u90 Z892 90),(R Z4922 u91 91),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1924,(R (R Z6100 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u53 Z2722 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4042 u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1129,(R Z5147 u86 86),Z1129,Z1129⟩,⟨(R Z2077 u120 120),Z6422,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2939 121),(R Z7353 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R (R Z4538 u56 56) u120 120),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5461 u91 91),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2261,Z6734,Z2261,Z2261⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7577 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z664,(R (R Z4766 u78 78) u86 86),Z664,Z664⟩,⟨(R u106 Z1746 106),(R (R Z5734 u56 56) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2503 u128 128),Z6930,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3531,(R (R Z7762 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z966,Z4970,Z966,Z966⟩,⟨Z1967,Z6170,Z1967,Z1967⟩,⟨(R u117 Z2744 117),Z7197,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z321,(R (R (R Z4176 u56 56) u86 86) u120 120),Z321,Z321⟩,⟨Z1174,(R Z5211 u91 91),Z1174,Z1174⟩,⟨(R u106 Z2164 106),Z6526,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),(R Z7393 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z532,Z4649,Z532,Z532⟩,⟨Z1481,(R Z5500 u91 91),Z1481,Z1481⟩,⟨(R u106 Z2282 106),Z6781,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3341,(R (R Z7626 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z717,(R Z4814 u78 78),Z717,Z717⟩,⟨Z1790,(R (R Z5812 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2598,(R Z6979 u47 47),Z2598,Z2598⟩,⟨Z3596,(R (R (R Z7791 u46 46) u47 47) u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1002 68),(R (R Z5047 u56 56) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2005,Z6266,Z2005,Z2005⟩,⟨(R u117 Z2785 117),(R Z7248 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4321 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5259,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2198,(R (R Z6628 u64 64) u128 128),Z2198,Z2198⟩,⟨(R Z3073 u64 64),(R (R Z7452 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4696 u56 56) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1565,Z5552,Z1565,Z1565⟩,⟨Z2432,(R Z6844 u46 46),Z2432,Z2432⟩,⟨Z3388,(R (R Z7672 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R Z754 u95 95),(R Z4856 u78 78),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u4 Z1822 4),(R (R Z5865 u56 56) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2647,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2647,Z2647⟩,⟨Z3680,(R (R Z7826 u64 64) u128 128),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z806 u78 78),(R (R (R Z4899 u56 56) u78 78) u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1865,(R (R Z6028 u64 64) u128 128),Z1865,Z1865⟩,⟨Z2695,Z7123,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z214 65),(R Z4008 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),(R Z5103 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2051 u56 56),(R Z6340 u47 47),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2918 57),Z7301,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4418,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1344,(R Z5424 u91 91),Z1344,Z1344⟩,⟨Z2234,(R Z6702 u47 47),Z2234,Z2234⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7511 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4744 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1659,(R (R Z5689 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2481,Z6902,Z2481,Z2481⟩,⟨Z3465,(R (R Z7732 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R (R Z4933 u56 56) u120 120),Z917,Z917⟩,⟨(R Z1949 u46 46),Z6118,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2729 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,(R (R Z4105 u56 56) u120 120),Z281,Z281⟩,⟨Z1137,(R Z5173 u86 86),Z1137,Z1137⟩,⟨(R Z2081 u120 120),(R (R Z6448 u64 64) u128 128),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2943 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z499,Z4542,Z499,Z499⟩,⟨(R u96 Z1438 96),(R Z5475 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2269 106),(R Z6745 u47 47),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7586,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4777 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u106 Z1755 106),(R (R Z5748 u56 56) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6937 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3550,(R (R Z7768 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3854,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z970,Z4977,Z970,Z970⟩,⟨Z1972,Z6182,Z1972,Z1972⟩,⟨(R u117 Z2749 117),Z7215,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z328,Z4198,Z328,Z328⟩,⟨(R Z1179 u95 95),(R (R (R Z5218 u56 56) u91 91) u120 120),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2171 106),Z6540,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3015 57),(R (R Z7410 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4658 u56 56) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1498,(R (R (R Z5505 u56 56) u91 91) u120 120),Z1498,Z1498⟩,⟨Z2293,(R Z6790 u47 47),Z2293,Z2293⟩,⟨Z3355,(R (R Z7632 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z729 u47 47),(R Z4820 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1797,(R (R Z5839 u56 56) u120 120),Z1797,Z1797⟩,⟨(R Z2607 u122 122),(R Z6997 u46 46),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3632,Z7798,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3880,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1010 68),Z5055,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2011,Z6286,Z2011,Z2011⟩,⟨(R u53 Z2817 53),(R Z7259 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4353 u56 56) u91 91) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R (R Z5281 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2214 u47 47),Z6646,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3077 u64 64),Z7463,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4713 u56 56) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1569,(R (R Z5568 u56 56) u120 120),Z1569,Z1569⟩,⟨Z2436,(R (R Z6853 u47 47) u95 95),Z2436,Z2436⟩,⟨Z3415,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z758,(R Z4871 u78 78),Z758,Z758⟩,⟨(R u4 Z1831 4),Z5958,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,(R (R Z7052 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3686,(R (R Z7832 u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36523 ok36523)
