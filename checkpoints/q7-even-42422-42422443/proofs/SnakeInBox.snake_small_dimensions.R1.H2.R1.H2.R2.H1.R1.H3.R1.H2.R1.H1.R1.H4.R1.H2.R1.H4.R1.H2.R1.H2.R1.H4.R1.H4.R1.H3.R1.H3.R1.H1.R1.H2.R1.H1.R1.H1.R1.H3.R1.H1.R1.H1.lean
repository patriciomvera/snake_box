import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s13665 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 124809335472216) (lf 155659) (lf 155659)) (lf 12819341497) (lf 1941707) (lf 1835104)) (node (lf 14027071633) (lf 1679437) (lf 2007251) (lf 123159127523406)) (node (lf 10847144907794660253730) (lf 186924762071108) (lf 1711436585663037500) (lf 9372081009808703979598)) (node (lf 16174686383) (lf 1013431976714764448) (lf 3490125) (lf 1022435873004388378))) (node (node (node (lf 1253521) (lf 118756651761676) (lf 1253521) (lf 1253521)) (lf 13624729795) (lf 16175177957) (lf 139650460008506)) (node (lf 10201768082) (lf 8707854109071898083468) (lf 8389566517) (lf 136354743648356)) (node (lf 11342766245) (lf 8120901719) (lf 3514795) (lf 1022401787203895308)) (node (lf 33538930286629) (lf 107598678076771388835266596) (lf 3375457) (lf 1022418281489170468))) (node (node (node (lf 11476787339) (lf 118758262374436) (lf 11476787339) (lf 11476787339)) (lf 963883583378350274) (lf 7449927759) (lf 131956831289446)) (node (lf 10268893333) (lf 8781650092566125297806) (lf 7986798679) (lf 8855364992568851546158)) (node (lf 12550758563) (lf 2834506) (lf 3211543) (lf 1044959917650018318)) (node (lf 8120639541) (lf 66528037642343) (lf 3441009) (lf 1022424879364341808))) (node (node (node (lf 3288473615) (lf 118761215164496) (lf 3288473615) (lf 3288473615)) (lf 15638012103) (lf 62129454063665) (lf 131953475846196)) (node (lf 1297089471455625232) (lf 132505178595533) (lf 136905641238745) (lf 9298086856935755857978)) (node (lf 91277957943850287122169870) (lf 123160269340878) (lf 3424567) (lf 15234924564)) (node (lf 1548475) (lf 9150666052579047833768) (lf 3391869) (lf 124809335259198)))) (node (node (node (node (lf 1204363) (lf 15235481688) (lf 1204363) (lf 1204363)) (lf 12819308705) (lf 1958091) (lf 2031736)) (node (lf 1812111379) (lf 121509793849485) (lf 2023603) (lf 136353267253326)) (node (lf 126455515512999) (lf 48934106488855) (lf 9335178535360133824700) (lf 9372026971011221946454)) (node (lf 1974449) (lf 1859683) (lf 3342673) (lf 1022418281220735008))) (node (node (node (lf 1646745) (lf 14765113358) (lf 1646745) (lf 1646745)) (lf 6778626117) (lf 16980484325) (lf 138552290541646)) (node (lf 1252047977019793426) (lf 100949364581849158054887438) (lf 16980582645) (lf 136354877866086)) (node (lf 11879653541) (lf 103972048137830297584074776) (lf 3260681) (lf 1022420478901846028)) (node (lf 101716973625493) (lf 9003074083391570215076) (lf 3514795) (lf 1044959919126413348))) (node (node (node (lf 147339658526733) (lf 990906279042613296) (lf 147339658526733) (lf 147339658526733)) (lf 1035945575865442498) (lf 7449731119) (lf 136355548954736)) (node (lf 12416393365) (lf 53331750412365) (lf 16712130791) (lf 9371981913024715604014)) (node (lf 12685025445) (lf 139103322218701) (lf 3178785) (lf 1022405086275698708)) (node (lf 16711622825) (lf 132506789404901) (lf 3391859) (lf 15235153968))) (node (node (node (lf 5435957261) (lf 14899937368) (lf 5435957261) (lf 5435957261)) (lf 14564335817) (lf 13577312605488510795824) (lf 117660227125306)) (node (lf 2617548835) (lf 132505178579089) (lf 1121531563521802424) (lf 9371909862027747311674)) (node (lf 97318524477583) (lf 1843297) (lf 3473723) (lf 1022408384944848918)) (node (lf 1548469) (lf 893003) (lf 3506557) (lf 1022431477910601798)))) (node (node (node (node (lf 1597587) (lf 2056412) (lf 1597587) (lf 1597587)) (lf 12685025441) (lf 1663147) (lf 139649654702126)) (node (lf 10403094675) (lf 130306155323533) (lf 1859763) (lf 131955757547606)) (node (lf 3825541159) (lf 135804653084887) (lf 140203773386943) (lf 9298240002412830916708)) (node (lf 3959857203) (lf 1876195) (lf 3408215) (lf 124809335013408))) (node (node (node (lf 1006739467) (lf 14765162516) (lf 1006739467) (lf 1006739467)) (lf 125357748953282) (lf 2072813) (lf 131955757547606)) (node (lf 1677910037) (lf 114912858267791) (lf 16980549813) (lf 139654083887216)) (node (lf 15637815465) (lf 136904298930377) (lf 3244301) (lf 1022435872064864268)) (node (lf 9002857884217955877012) (lf 108203214782563297027211302) (lf 3506533) (lf 1022431475763118118))) (node (node (node (lf 1216014781417381898) (lf 14765457464) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 5973286981) (lf 16175194287) (lf 117659421818926)) (node (lf 14564139161) (lf 62128917192781) (lf 16577781975) (lf 8412679166894570913844)) (node (lf 15906250893) (lf 138553499295948) (lf 3195173) (lf 1022425976996937748)) (node (lf 105016045559963) (lf 136904835899593) (lf 3252619) (lf 124809469427768))) (node (node (lf 9731956877) (lf 5302231115) (lf 8892402629997261095088) (lf 138550948364346)) (node (lf 12013838499) (lf 8265082710607389065360) (lf 2072827) (lf 9298239979323086733370)) (node (lf 8781442908838841073806) (lf 123710025212121) (lf 3547567) (lf 1022435872735952918)) (node (lf 4228341807) (lf 909355) (lf 3441023) (lf 15235334214)))) (node (node (node (node (lf 335889) (lf 15571116136) (lf 335889) (lf 335889)) (lf 103366442483872) (lf 8389533805) (lf 138550545711156)) (node (lf 12013723795) (lf 8117504253868195217548) (lf 8121131109) (lf 138553498501216)) (node (lf 7046766629) (lf 9076770979996205891734) (lf 1148555359906676926) (lf 9372081028500401651824)) (node (lf 12148170915) (lf 1876069) (lf 3391835) (lf 15235022880))) (node (node (node (lf 10403029131) (lf 101165807632416) (lf 10403029131) (lf 10403029131)) (lf 56630687948871) (lf 8523751535) (lf 131956697071716)) (node (lf 3825410069) (lf 122609439662223) (lf 8121147479) (lf 7896044228741662457902)) (node (lf 1400971) (lf 1117015867454570648) (lf 3227925) (lf 1022405085873045518)) (node (lf 4228325399) (lf 9076870067985174806694) (lf 3359083) (lf 1044959919260631078))) (node (node (node (lf 113261375783055) (lf 14899724350) (lf 113261375783055) (lf 113261375783055)) (lf 7047159881) (lf 17114718415) (lf 136351119769646)) (node (lf 12483518610) (lf 101553310987325458780586000) (lf 13872496543863466164312) (lf 8486529193584326639668)) (node (lf 1062952877562298508) (lf 140202833862871) (lf 3440943) (lf 124809334915092)) (node (lf 1548349) (lf 9150666052579048063176) (lf 3449251) (lf 1022431477239513148))) (node (node (lf 10805715085) (lf 13893214411) (lf 1666396741098553394) (lf 125358016593996)) (node (lf 10773348927599102173218) (lf 8855446076609772716176) (lf 208915598835820) (lf 9371981929517390020684)) (node (lf 1369121227842846736) (lf 123709890961617) (lf 3342663) (lf 10067140630)) (node (lf 12819325103) (lf 13355938164704931299370) (lf 1523770) (lf 1044959922079203408))))) (node (node (node (node (node (lf 548875) (lf 124809469689944) (lf 548875) (lf 548875)) (lf 12819341489) (lf 1941675) (lf 1867876)) (node (lf 14027202705) (lf 12249124497688531386436) (lf 2007219) (lf 125358150811726)) (node (lf 95668787273890) (lf 186924762071060) (lf 1139548161054703836) (lf 8486529212276024311894)) (node (lf 16174686383) (lf 1013431976714698912) (lf 3359055) (lf 16845586458))) (node (node (node (lf 1384593) (lf 14765096972) (lf 1384593) (lf 1384593)) (lf 14161600707) (lf 16980517101) (lf 125358016593996)) (node (lf 98966248267922) (lf 1695823) (lf 958565) (lf 138553766936676)) (node (lf 11879653543) (lf 66526963769431) (lf 3383707) (lf 1022407284762116108)) (node (lf 33538661720085) (lf 9003074085041039229124) (lf 3408225) (lf 1022431475628900388))) (node (node (node (lf 13624270987) (lf 14765309990) (lf 13624270987) (lf 13624270987)) (lf 1035941177416278210) (lf 7449927727) (lf 136354877866086)) (node (lf 12416393367) (lf 8781650092566125265038) (lf 974951) (lf 9371873826633658515502)) (node (lf 11879669925) (lf 2834458) (lf 3227927) (lf 15234875406)) (node (lf 8120639529) (lf 66528037642341) (lf 3457393) (lf 1022431476434206768))) (node (node (node (lf 5435957263) (lf 14765654096) (lf 5435957263) (lf 5435957263)) (lf 14027399365) (lf 13577312605488510992464) (lf 138550545711156)) (node (lf 1297089471455625232) (lf 132506252353743) (lf 136904835801273) (lf 9371873833230728282170)) (node (lf 97318524510375) (lf 139653010940118) (lf 3359035) (lf 1022401787874983958)) (node (lf 16980091067) (lf 9150666052578913616040) (lf 3416479) (lf 15235268670)))) (node (node (node (node (lf 1335435) (lf 15235530972) (lf 1335435) (lf 1335435)) (lf 12819243169) (lf 1958059) (lf 2064508)) (node (lf 1812127763) (lf 121510062301381) (lf 2056419) (lf 138552290541646)) (node (lf 1384489) (lf 1540295949653041222) (lf 210015244697710) (lf 9372081014206750490710)) (node (lf 16174686377) (lf 827491) (lf 3375445) (lf 1022425977802244128))) (node (node (node (lf 1646761) (lf 14899331086) (lf 1646761) (lf 1646761)) (lf 11953940561512800755778) (lf 15906676941) (lf 139651802185806)) (node (lf 10201784466) (lf 114912858300559) (lf 16712114405) (lf 138553901154406)) (node (lf 12416524453) (lf 136904298930391) (lf 3293449) (lf 1022421578413490188)) (node (lf 6936804533563976614036) (lf 57731273252903) (lf 3375461) (lf 15235055652))) (node (node (node (lf 13758505101) (lf 14765391920) (lf 13758505101) (lf 13758505101)) (lf 4899528773) (lf 16175194343) (lf 139654889193596)) (node (lf 14563877013) (lf 62127843434573) (lf 16712130775) (lf 9372026949020989390894)) (node (lf 11879620749) (lf 138553499295948) (lf 3211553) (lf 1022407285298987028)) (node (lf 16711622809) (lf 136904835916005) (lf 3424627) (lf 1022421581366280248))) (node (node (node (lf 3288604689) (lf 1818844) (lf 3288604689) (lf 3288604689)) (lf 15638077641) (lf 132506789224625) (lf 125356808634426)) (node (lf 2885984291) (lf 132506252353737) (lf 9187586568371679461560) (lf 8855464078357723643962)) (node (lf 105015240155279) (lf 53332287299617) (lf 3522875) (lf 1022418280549646358)) (node (lf 16980091061) (lf 892971) (lf 3359103) (lf 1022435875957178438)))) (node (node (node (node (lf 1597603) (lf 127558584352872) (lf 1597603) (lf 1597603)) (lf 12416589985) (lf 9224444023323630321834) (lf 112162266251316)) (node (lf 12013707411) (lf 121509793800333) (lf 9224480056518695862450) (lf 136353804124246)) (node (lf 7046766631) (lf 122610110881943) (lf 1148555360443678942) (lf 9298240003512342544486)) (node (lf 483379) (lf 1892579) (lf 3424599) (lf 124809469231136))) (node (node (node (lf 1812045835) (lf 14765178902) (lf 1812045835) (lf 1812045835)) (lf 125358017388738) (lf 1941709) (lf 138552827412566)) (node (lf 2214797335) (lf 131406606508239) (lf 16443547829) (lf 138555109113976)) (node (lf 3959808043) (lf 136904298930329) (lf 3211535) (lf 124809469067276)) (node (lf 9002857885867424645268) (lf 131407143297191) (lf 3359079) (lf 1022435873809694758))) (node (node (node (lf 95667176464522) (lf 14899675192) (lf 95667176464522) (lf 95667176464522)) (lf 7047028805) (lf 17114718439) (lf 123156980039726)) (node (lf 1269787) (lf 62127843418129) (lf 2039929) (lf 8486466143189543338036)) (node (lf 1062952877965000868) (lf 16913244364) (lf 3260709) (lf 1022431474555158548)) (node (lf 9224227824150620029098) (lf 136904835899561) (lf 3375481) (lf 1044959920468590648))) (node (node (lf 10805715087) (lf 630859) (lf 1085498367919390896) (lf 113263388508236)) (node (lf 11476983971) (lf 8855378520966094717072) (lf 2089211) (lf 9372026955618059157562)) (node (lf 8781505959783715651726) (lf 123710025212113) (lf 3227973) (lf 120956346195990)) (node (lf 8523341883) (lf 811083) (lf 3539327) (lf 1022435876628267088)))) (node (node (node (node (lf 598033) (lf 5903597691702104670220) (lf 598033) (lf 598033)) (lf 4765294659) (lf 8389501029) (lf 139650057355316)) (node (lf 14161207443) (lf 8707800064226900869260) (lf 991349) (lf 139653010145376)) (node (lf 3825606697) (lf 9076798001593970114710) (lf 9408965512754617893054) (lf 1022395190134030348)) (node (lf 12550824099) (lf 57731139018789) (lf 3440987) (lf 16845635616))) (node (node (node (lf 11476770955) (lf 103364830920736) (lf 11476770955) (lf 11476770955)) (lf 12027664488512367419458) (lf 7584211023) (lf 136354743648356)) (node (lf 5972893717) (lf 8781650092566125297862) (lf 991351) (lf 9297996778346138517550)) (node (lf 11745452195) (lf 1117012018962432152) (lf 3277077) (lf 1022413881966198798)) (node (lf 3825524759) (lf 1908841) (lf 3457387) (lf 11140882470))) (node (node (node (lf 1187857) (lf 14765555780) (lf 1187857) (lf 1187857)) (lf 13490512069) (lf 17114718383) (lf 138550143057966)) (node (lf 12483518602) (lf 101553901283135817486237712) (lf 13872496543863466164280) (lf 8855464075059188760628)) (node (lf 1062952877964951692) (lf 140202833862863) (lf 3211569) (lf 124809469132820)) (node (lf 68723570860085) (lf 9150666052579048063144) (lf 3187075) (lf 124809469460540))) (node (node (lf 11879456909) (lf 13893198019) (lf 2023669) (lf 136353133035596)) (node (lf 15369412773) (lf 14430134467) (lf 1711436585663037500) (lf 9372081008709192351820)) (node (lf 11216124826914795094032) (lf 123709890961569) (lf 3375437) (lf 15234940950)) (node (lf 17114325179) (lf 1958125) (lf 1671244) (lf 13959454800))))) (node (node (node (node (node (lf 548883) (lf 1044959922616074328) (lf 548883) (lf 548883)) (lf 12819341473) (lf 1958115) (lf 1884262)) (node (lf 1204243) (lf 12249124496039062568972) (lf 2056439) (lf 126457662455886)) (node (lf 1035923583082487970) (lf 186924761907220) (lf 1139548161054703804) (lf 9150611998930776129622)) (node (lf 1450153) (lf 1013431976446263456) (lf 3440975) (lf 1022408385615937568))) (node (node (node (lf 1646737) (lf 14899314700) (lf 1646737) (lf 1646737)) (lf 1613893) (lf 16175177933) (lf 138552156323916)) (node (lf 12080816274) (lf 44535523106831) (lf 7852564533) (lf 139653278580836)) (node (lf 12416524455) (lf 8120967257) (lf 3211529) (lf 1022408384273760268)) (node (lf 103916265447589) (lf 9003074085041039229092) (lf 3440993) (lf 1022435873675477028))) (node (node (node (lf 147335631970314) (lf 14899527718) (lf 147335631970314) (lf 147335631970314)) (lf 1035945575462789314) (lf 8523735119) (lf 138553901154406)) (node (lf 14563877015) (lf 8781650092016033906830) (lf 974935) (lf 8855401021365870575662)) (node (lf 11879669901) (lf 23220273178) (lf 3277079) (lf 16845488142)) (node (lf 8120639513) (lf 66527500738633) (lf 3482023) (lf 1022435874480783408))) (node (node (node (lf 2214731789) (lf 14899871824) (lf 2214731789) (lf 2214731789)) (lf 14564270277) (lf 13577312605488510992432) (lf 112162668904506)) (node (lf 123156108083344) (lf 132506252353741) (lf 1121531563521933528) (lf 8855401027962940342330)) (node (lf 105015240155307) (lf 139653010940110) (lf 3391803) (lf 1022405086409916438)) (node (lf 12685107381) (lf 909421) (lf 3441021) (lf 13154148420)))) (node (node (node (node (lf 1597579) (lf 1802339) (lf 1597579) (lf 1597579)) (lf 12685090993) (lf 1859787) (lf 2080894)) (node (lf 3422773267) (lf 114912724033677) (lf 2056403) (lf 139651802185806)) (node (lf 2751782949) (lf 1540295949653041174) (lf 1720444884563640382) (lf 9372026976508780085344)) (node (lf 16174686353) (lf 843875) (lf 3424597) (lf 1022431475360464928))) (node (node (node (lf 109962438312080) (lf 82473304375316) (lf 109962438312080) (lf 109962438312080)) (lf 112163609419970) (lf 1941733) (lf 125358687682646)) (node (lf 14362542231) (lf 122609573945543) (lf 16712114357) (lf 136355548954736)) (node (lf 15637749925) (lf 136903762043081) (lf 3326217) (lf 1022425976460066828)) (node (lf 9002857885867424759972) (lf 108203214782563847118798918) (lf 3424613) (lf 1022413883576811558))) (node (node (node (lf 112159850864778) (lf 114361557975096) (lf 112159850864778) (lf 112159850864778)) (lf 7047028807) (lf 17114734831) (lf 98967723868206)) (node (lf 12416458905) (lf 62128917192783) (lf 17114783975) (lf 9372080992216517935150)) (node (lf 15906250917) (lf 15034196172) (lf 3244321) (lf 1022408384810631188)) (node (lf 34638710399003) (lf 136905372803303) (lf 3473779) (lf 1022431476971077688))) (node (node (node (lf 5436088337) (lf 15571058792) (lf 5436088337) (lf 5436088337)) (lf 15638143177) (lf 1085498367919587536) (lf 126456320278586)) (node (lf 3422855203) (lf 132506252353681) (lf 1121531562716496056) (lf 9298185936127558189114)) (node (lf 131403519221903) (lf 193520556769360) (lf 3244349) (lf 1022425977131155478)) (node (lf 2072765) (lf 909411) (lf 3383707) (lf 124809469542470)))) (node (node (node (node (lf 106663500726410) (lf 1859806) (lf 106663500726410) (lf 106663500726410)) (lf 104466222612640) (lf 1941613) (lf 125356405981236)) (node (lf 14161191059) (lf 130306960629901) (lf 2007157) (lf 138552827412566)) (node (lf 3288670245) (lf 9076798002144061571270) (lf 1148555360443678910) (lf 9372026979807314968678)) (node (lf 417827) (lf 1859779) (lf 3277145) (lf 1044959918857977888))) (node (node (node (lf 1812062219) (lf 14899396630) (lf 1812062219) (lf 1812062219)) (lf 125358017413317) (lf 1957999) (lf 138553498501216)) (node (lf 5972893719) (lf 122609573945487) (lf 8523817079) (lf 139654620758136)) (node (lf 1433771) (lf 1117015867454570696) (lf 3244303) (lf 1044959917515800588)) (node (lf 3825623079) (lf 9076870068535266394310) (lf 3408231) (lf 124809335062566))) (node (node (node (lf 113259362508938) (lf 114361826410556) (lf 113259362508938) (lf 113259362508938)) (lf 5973352521) (lf 16040911055) (lf 126455514972206)) (node (lf 3959644171) (lf 62128917192777) (lf 66528440295513) (lf 8855401024664405458996)) (node (lf 1062946280492531852) (lf 138553499295948) (lf 3309861) (lf 1022435872601735188)) (node (lf 9224218816401005428890) (lf 136905372803273) (lf 3408249) (lf 12348842040))) (node (node (lf 11879456911) (lf 647243) (lf 1085498367650955440) (lf 117661435084876)) (node (lf 1315079681179164706) (lf 8855446076609906966672) (lf 2056379) (lf 8486466156383682871372)) (node (lf 1450033) (lf 123710025212065) (lf 3342661) (lf 124809334931478)) (node (lf 69823216705583) (lf 811051) (lf 1425454) (lf 124809335406672)))) (node (node (node (node (lf 335897) (lf 6493893502061884063756) (lf 335897) (lf 335897)) (lf 13356277955) (lf 7315693645) (lf 125356808634426)) (node (lf 7748434236364146507923) (lf 8707854109071898132620) (lf 8389566565) (lf 126459138850916)) (node (lf 7046832169) (lf 1777753) (lf 3195139) (lf 1022398488668962828)) (node (lf 837768498751226002) (lf 107598678076773038304280644) (lf 3490139) (lf 1022408385884373028))) (node (node (node (lf 13624254603) (lf 14765260832) (lf 13624254603) (lf 13624254603)) (lf 12027736550504451858498) (lf 7584210991) (lf 138553766936676)) (node (lf 3825475609) (lf 8191291231262545068174) (lf 8523800679) (lf 7896134300734210031662)) (node (lf 12550791339) (lf 9150593986187843141784) (lf 3326229) (lf 1022431474152505358)) (node (lf 4228177943) (lf 62129454243941) (lf 3285391) (lf 15235072038))) (node (node (node (lf 1140973581) (lf 14765572166) (lf 1140973581) (lf 1140973581)) (lf 14027399367) (lf 16040714415) (lf 102266661453876)) (node (lf 1318945) (lf 101553901350691461164236816) (lf 13872496543863466033208) (lf 8855473082258443518004)) (node (lf 1433647) (lf 140202699579599) (lf 3244337) (lf 1044959918052671508)) (node (lf 173726931304500) (lf 8855486620552901755048) (lf 3219847) (lf 15235252284))) (node (node (lf 14026940557) (lf 13893197963) (lf 2056437) (lf 138552156323916)) (node (lf 1026919682362613922) (lf 14430134419) (lf 208915598835772) (lf 9371981930616901648462)) (node (lf 1369155862660448272) (lf 123709890896033) (lf 3440973) (lf 16845553686)) (node (lf 17114325167) (lf 1941731) (lf 1687630) (lf 15235416144))))) (node (node (node (node (node (lf 1161964990027153418) (lf 14496325720) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 12819308721) (lf 2056431) (lf 1966192)) (node (lf 1543675923) (lf 114912724082829) (lf 2023651) (lf 131955220676686)) (node (lf 126455112851618) (lf 1761367) (lf 1139548160517701820) (lf 9150621006130030886998)) (node (lf 1450129) (lf 1013430876934635680) (lf 3260753) (lf 1022413883174158368))) (node (node (node (lf 1384601) (lf 6493974567954688507918) (lf 1384601) (lf 1384601)) (lf 6778593349) (lf 1974509) (lf 139651667968076)) (node (lf 12080840853) (lf 12322920481182758551622) (lf 958517) (lf 131956831289446)) (node (lf 15637749927) (lf 8120901657) (lf 3227913) (lf 1022418279878557708)) (node (lf 103916265447573) (lf 8707908163813707907236) (lf 3490145) (lf 124809469263908))) (node (node (node (lf 1207006482650996746) (lf 127554489745446) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 1035945575865450695) (lf 8523735087) (lf 139653412798566)) (node (lf 10805780629) (lf 1712209) (lf 17114800375) (lf 9371909855430677545006)) (node (lf 12684976269) (lf 23220273178) (lf 3326231) (lf 1022399588717477908)) (node (lf 16711622837) (lf 66527500738601) (lf 3359091) (lf 1044959919931719728))) (node (node (node (lf 3288473613) (lf 14765719640) (lf 3288473613) (lf 3288473613)) (lf 15638012101) (lf 111225344864161882050265136) (lf 113262180548666)) (node (lf 1335331) (lf 123709085556881) (lf 1121531563521933496) (lf 9298122885732774887482)) (node (lf 97318524510351) (lf 139652943757518) (lf 3440955) (lf 1022407285433204758)) (node (lf 16980091067) (lf 893027) (lf 3473789) (lf 15235317828)))) (node (node (node (node (lf 1335443) (lf 1859804) (lf 1335443) (lf 1335443)) (lf 12685090977) (lf 1859755) (lf 138550143057966)) (node (lf 10134659219) (lf 121510062301325) (lf 1859795) (lf 125358687682646)) (node (lf 3288670247) (lf 122610110881991) (lf 210015244697662) (lf 9298194966416557129828)) (node (lf 434227) (lf 811043) (lf 3490133) (lf 1022435873407041568))) (node (node (node (lf 1138699) (lf 101165002326036) (lf 1138699) (lf 1138699)) (lf 1026932878649893058) (lf 16980484301) (lf 126458199326806)) (node (lf 1253401) (lf 131405666967751) (lf 16980549861) (lf 138554572243056)) (node (lf 12416589993) (lf 136903762043033) (lf 3195149) (lf 1022431474018287628)) (node (lf 9002857885867424759956) (lf 108203214782563847118798886) (lf 3457381) (lf 1022418281623388198))) (node (node (node (lf 43433863553039) (lf 118759604551736) (lf 43433863553039) (lf 43433863553039)) (lf 5436416069) (lf 16175194319) (lf 113261375242286)) (node (lf 14563942553) (lf 62127843434513) (lf 17114783959) (lf 8486421107193269551156)) (node (lf 12685025421) (lf 16913268957) (lf 3277089) (lf 1022413882368851988)) (node (lf 11584834534455804051498) (lf 136905372803301) (lf 3506547) (lf 1022435875017654328))) (node (node (node (lf 5436219409) (lf 15571075176) (lf 5436219409) (lf 5436219409)) (lf 1663051) (lf 1085498367919587504) (lf 136351925076026)) (node (lf 11208532131) (lf 8855446076609906966728) (lf 1121530463204868280) (lf 9298194943326812946490)) (node (lf 8781505959783715651750) (lf 193520556769312) (lf 3350935) (lf 1022431474689376278)) (node (lf 1564735) (lf 909387) (lf 3408255) (lf 1044959921408114758)))) (node (node (node (node (lf 204817) (lf 2056414) (lf 204817) (lf 204817)) (lf 104465954111648) (lf 7584194661) (lf 131953475846196)) (node (lf 10403111059) (lf 8707854109071898132676) (lf 8389599349) (lf 136354475212896)) (node (lf 3825541157) (lf 9076798002144061571222) (lf 1148555360443547838) (lf 9372081023002843512934)) (node (lf 12550840499) (lf 1859747) (lf 3359067) (lf 10738229280))) (node (node (node (lf 9597722763) (lf 14765211674) (lf 9597722763) (lf 9597722763)) (lf 1630279) (lf 7584211047) (lf 126459138850916)) (node (lf 2214797333) (lf 122609439695047) (lf 8121147495) (lf 139654889193596)) (node (lf 1532075) (lf 1008925627905540248) (lf 3195157) (lf 15234859020)) (node (lf 3825623063) (lf 9076870068535266394278) (lf 3457383) (lf 124809469280294))) (node (node (node (lf 927837190414786698) (lf 118759872987196) (lf 927837190414786698) (lf 927837190414786698)) (lf 7047094345) (lf 16040911023) (lf 131953073193006)) (node (lf 10403070090) (lf 62128917192721) (lf 66527500640313) (lf 9298122882434240004148)) (node (lf 1062952877965000844) (lf 123710025162959) (lf 3211559) (lf 120956211978260)) (node (lf 9224227823600260169882) (lf 136905372803241) (lf 3424633) (lf 15235219512))) (node (node (lf 14026940559) (lf 614467) (lf 1085497268139327664) (lf 123158993305676)) (node (lf 1315106069458231330) (lf 8855446076609906933904) (lf 2072701) (lf 9298194953222417596492)) (node (lf 62125695688745) (lf 123710025179345) (lf 3260743) (lf 1044959918186889238)) (node (lf 8523341871) (lf 614443) (lf 1474612) (lf 124809469624400)))) (node (node (node (node (lf 1188989886728962064) (lf 6493974566855176880140) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 14161584323) (lf 8389501005) (lf 131953878499386)) (node (lf 1243022086067363858) (lf 8707854107422429315212) (lf 1024117) (lf 131956697071716)) (node (lf 7046897705) (lf 6510288983) (lf 3416479) (lf 1022399588180606988)) (node (lf 1482805) (lf 107598678076773038304280612) (lf 3318163) (lf 1022413883442593828))) (node (node (node (lf 10403045515) (lf 14899478560) (lf 10403045515) (lf 10403045515)) (lf 127008023109831) (lf 8523735143) (lf 139653278580836)) (node (lf 5972959257) (lf 8781587041621250719886) (lf 1040503) (lf 8486430111093989425198)) (node (lf 11745452171) (lf 1117015867454455960) (lf 3162391) (lf 124809334865934)) (node (lf 11437512784544570687526) (lf 66527500755045) (lf 3408241) (lf 1022418282294476848))) (node (node (node (lf 2214731791) (lf 14899789894) (lf 2214731791) (lf 2214731791)) (lf 14564270279) (lf 1974385) (lf 125356405981236)) (node (lf 158331889188880) (lf 123709085573325) (lf 13872496542763149099064) (lf 9298077849736501100602)) (node (lf 26941189316623) (lf 1144037465621446862) (lf 3309873) (lf 9932922900)) (node (lf 12685107381) (lf 9150634525732254580904) (lf 3375485) (lf 1022431477373730878))) (node (node (lf 11879587985) (lf 927853687049044106) (lf 2007267) (lf 139651667968076)) (node (lf 6912598055) (lf 5973254165) (lf 208915598770236) (lf 9372026966613175435342)) (node (lf 11879702673) (lf 123709622460577) (lf 3457357) (lf 1022431474957811738)) (node (lf 140200551866543) (lf 2056429) (lf 1753174) (lf 120960775381080))))))
set_option maxRecDepth 524288 in
private def p13665 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x106c468490d893e237a485c429095e140a484c5bd09b2241e2d485d287a3167c1dd84d887470f441d148f7885223da47ec22911f9241628f85d4920712641df84da92030c7c461c8f9118523fe21888e48abf0c841a0830b0b26166a0bdc5250abe05ea2ebc41d0bad23f62f6817e91f7228c27d48f98b32147c46648f7895e21fa47ac135082523ce217850291e300fc02a48ef85be09e415d48ed88b623ae263851291d307f4473c45b0a3123960f6887291bf107c27c48d5883e05fc468c8a309f122f603b8058916f11642ed48b5864a0db2454c08101c9226622c835b0a2521e609883dc8b8f061c2e345ed860216342cd45dd89360c9426c45d984e60d122ebc2290739174626385cf88b2144a2c2c5850b260c2a2e6c07500b10af620482bc8b8f061401645c5843a09122e1c32109b105fe139834082e305fc0b843a387220e8a2dec4c1117916ce27988b683af13d40eb443f871a10fa0adc42702b50e761c5839c875b0e341d643af871a0eba295c5ed0a5516a62f685b28aa716f42a945878b7a161a2bbc5bd0aed15ce2e885728a8717442a145398ba214e22c7c5a90b1d16062d4858087f317141fc45ad8b8a170a2cfc5d90bad16362ec858c8aeb17642d6456f8ade15d22c4c56f0b1115e62b785788abf167c2af45558b3e1552003c5dd000d11e62e784788a5b173423c452b8b8e11e200fc52d003d1496295801e8a3b149400f40078a3a001a1cfc38b073d0e861c583a090af13cc46a45b9872623422b8c2e10b7113c6212857085db13c41764173826a05ca2f0c4f31169176e27985e08abb13c4454452789ea2262282c4f30a09145e27985168a2b13cc28a451989e61462289c4f30a25146e279851a87730e4c1dc43a587220e921dbc393076d0ed61c983b483a713d40e941d589ea07521d3c391074d0ea61c883a88a0f13c4283450389e2140a0bec4210bb5010e00f85270ba215740be404180a60104021841290ab007c04f85370a49088e12283950446124a41dc83b10aa0dac42b42ab80ee0aac43c4171826a01dc03e8171111a055243cc04300a9139625583cf09c90e8e2558879074513be006827d11bd13b6276847b09dd121619884848187031406184e88b73113c13c82c08ae3113c17084728ad715ac2b885b888870e3422184c301fe0eba0adc18902b521d609988748ac70f34225846e8a0314042b1419d833a124a2f9c13303e2073a2dcc5f30b71159e2b3847891bb04343dc41d782ce05ac0eb4049803e237402448e3889e0b8c23648d5889a1452469c44d11a5234622583b68b2f165c2f685a106d9178e228818308dd176e1c884ab079e0e8a2d7c5c50b5d10fe21f83ac880f1744293801e85db101c176818908e5063600f818d01e917262d685d90bc914fe2ed853e890b0ccc016435f8bc6172423c42ed91aa2344176848508fa0d7c0e484e88a6f177429b48dd91ae1492467c54d01c50d7e1af82ed85da0ba4467435f87ae237446782e106bd238604380a886bf13cc016832f06bd226e06280aa8a5f226c29748df848a0b1246ec33311b70bb401645618bb2158246cc4a50b9717642e584788ad316dc2b448d78bba14ba03fc0cf00fe00b246ac40711a7062423748d1890a101c23e83d508da09a427248cf869620421afc35f102d06362a8852481b7034401640d981b6002406c418b831a062c0164173830211440b948cd8682127c1f484f883ff13cc22d81fe919713cc26684530a2923260f985a6916f22dc28a45938bb2164a463c0d1025e020c01645b78b8a16da462c31f10d1229e0f988a69187168c1b748c190ee177a441c4f51105160e2f68582917f12f421f850a917b08e41d648839106074a45dc2c7077611b22a7c54f0a5314a400f48b9884a11b245bc48903a516ee228847287f316ec1fc48b5889a144a2f0c4cf0a25147e28f85e0916717b42cb45bf804a00a407245a7897e143a290c5210b4d0ce621c85be866b0cd401483389163111c25f81f70a1916e625e843f0a190ec61c683b083ff07fc28a410587260e5c08245238a4616e41fc48af884e225c0a9818102091676290859c915b13e42ef85230b2e21ea2ccc5e30b3122ae1ca8397002915fe2e2857e91530d2421785068b7f12fc285446588ca17842f185be914310cc44945eb914217aa453c193039d22962cb85ed0af5228e2cb88a18bda177a294c5bd0a51227e10e82428367048407780fc835706ac24181b2913b14dc44dc5dd0a95025603280de8127025404984929133065c0e943b387260ecc2094897824604840a942b7856e22561108240912713d409b84128ab709e420941798ab605e2448c2610059223e026843302a5156e2ad85518bba1542446c12101de041a445c1230211222627984c70a09140629185df0a01141622d81fd0a29072e2788429095e14120e4c1c9039600b2443c26b00590fd644385010bbe148c2b185c7039e0fd423c488787ce0fac23c81cf0acf172c2ec8566910b008419b48778bda158a17ac87706d90bbe177802505e9220e2418504869b10bc1a64881863e0db243fc391074521f62a185d10a6921ee13a834090f30994272487787b616822b2c5ef0bc6159243ac191039d21ce27885048a1313c4218850890e3165c2cc85230a3e177c2f784f907ca142a1edc5ed0bd50f661ec802b07b5) (ReplayFast.packedGroup 6 0xbb61ff82ec913f096c44f490f899a243a2d9c9b107690a2e1e48973051621fa2a1c13703c207ec2d943eb87ca0fac2a1412f84da0cfa06dc12f01b52736134833a81ef044c1cd80e901ed272e25583a491e301dc15a88f09393235c4e049c780fa0a3c2e249bd87f6102c0a948878262221a090c07d137903be07781208507113c13c8425082509ce20f82730505059e21282790ae2059c4e2c0750081270e138828291e712a4479424384ba090a22dc4f308b6144c243841292cb00944b24161887a05822d4c45908b6114c35f459589820c842d443298a52165419449c18062017402349bf80da02cc2a749bd851a01324cec07d133926ee067833e93730b0c11e400181c600042a5423184ce08c24dbc261048926164c280fc936b0a4c02649b381a2138c136833a913b027c44e80de9363087412d822c935f00cc02348e3899e0d7447140518062017402849ad879e10842374071806e01c4026461d88b214622dac26906fe0cf2050c0930141000646b8000876309a404082f0807b0d7c2da83b0807700ec01e84128c2b187430a81db0c79238e22c851a916f0d7445b416d8842238a0b3c16702da104a4d5c37501c926a601280230462004c07e4885804a221207cc10d01d203e2443c083110d269e25884af01f92396218847f11c923761848776807f00fc455403580be00d23c0c78106d61dfa3d4c05f0e791d263a480bb0f1d1e763ce88dd0f51255e0d189568eab02fc05b8754934b01c44d1c03700a5267e207849107220e5c23f815702a602444cf453587220e5c29a49a180de018439e499f835e03f2060c0c1011e02824cec28f00991e7608c81130f39266e074818c8a6f0194036872e800314dc0004999852608ca401c153035306a440447c78ff20dac40247ad912e041a087c7ad0f8e043c3dc47ad823a044c3d647518fee0dac40147478ea20c243a3498d903218ee1c883930c75190606380a68c7718ec32083c1078618da404c391072e2632054c0b301510ab6243848f07260e5418c8317055a090a3ebc8191012135c3eb464187220e4c32083bf0c71265e1c98397020d26563f382ff1011264e15a856482f70e441ca823082bf057c0bd499191ae0112131c8090ffa0dac3cc422f8516098c117464983761d9231dc391072618ec3248643877a190a064c0c9014d21d6131807d051a0be22b5c1f50ad621d24c7c07d05e1263609580fc8123024401c88aa93170e441c98029004e0f721a2c27506892626135846b130f020c17b4985885a21fa4c1c25f0675260610e823092ff02640554125824a041a487c3b9121e0ed24bec4c712f1242603d80830535233e25f850c91870c944614477889a25e223ac47707f611d244dc42505ca11b22dec38d0b79165e2cb887a863713e448284d8824f08fc4a9831506360ee444d8127001e040a2d4c43b071a0f0448444d18b52177a18ac23f09a20c52203c407119d25ee1e184d892f307ec28a497783d206b21d6c4d9120e0eb2283c1ed0862141a4bac59f0b8125ce1e4844b08d9176e22685da8a5b0fe4296497186b624824b7c35b0ba116c61ce82830b0316042d8496d82a605640c3804c92d703ec216815291eb10641eb44a18942076c27d43d7893e13e204dc3d70059026604d80990925117601b8071009a1594029827908ba23d24a0c3fb08120a6a150c3dd12820f8a14cc2a108020a620cdc2950512104a002c005045505060cd814103a904061d581008ab708c4116842b0ab5151e201841105390b0e2bc8546857b0af4161496987c2009c19e496781060be24b2c0210679258e03e82f692c30fec204829c91eb10cc47a446588321192126c24d080d0a4614382910825257e2db852c81e303c407e41218242040a000c09f000201122e2c03900990f2e10e85c5079608c2299c8d70a6507e604f81f90151159601b807100a9150e2868565039d14d609480fc88cb119427c4035816600d404585350a8602a2191c4b906460c2a2b3c56710e9257629585d292b717241ce4035806a014212ac2550ff1256648284fc8b8b096c2e2495781d203d2441c0cb014d120e0678337004a03920f1c1e311fe04dc24181d483f314dc2a0413d83f204f4218888292ab125c27e43a1883a0e82142c2730509254e22a84d1047e0ed24a8c1db10e924a60f08928929f127c27e493383f6078c498893310e5253625b85ca929712c40f58872874308a41d04949885612cc43f494787e60d024a2c4c70a2d250e01b8014925b116c496452783f6077c28c840b0a4d250626483b8927707e449d493d898e24f249fc321061924f625681c709d121c625f8870927704f449149398a56177a2a7c54f01bd24de13c8360926b008c01380e492670fec20185b2926311ec24185150816074a497c02105f107460e880d8925b07f428d43a981f610b41d4492b80420cfa492c1fb1249235624f88d4925304dc0e943ef896a0fba493c41b093a13e2492c1371247077c293421f843e08b2490c4cd08a6144a1f7c49707dd21c624f83ef91f221c41a085ef07de142a48fc237061524761dd82370769246e1dd831d09b124662f584fa922f087412043d1892e12e42af8321068208dc2cd83d10769245624c832111f923ce1a488f29227114c266825f04da0ed2488c5cb0b360d02468c49d11a1243e093810291a3)) (q (ReplayFast.packedGroup 6 0x18cc190880706e22484322400b827222ec406838d0716021c269800b0642201c1b888e9124218dc049802701a2031408487d50ef206ec3dd4093917a0cec13688f6801704e445d880d06920da40f58389071a0e2c27980870c5a12bc21481cb0c5e114c2668921119625c4282809306ea0dcc100867500161d7c3cb87fb0faa26c40e187e505fa18c405b82d30753093c20341eb8272021c26981eb0733180419a8325100d07ae09c838d1176021c40681eb0642201c1b8892111b61aaa0f5c8db0c6504e645d8087093612ec269819306be14ac2ea858b0732180419a83250bba137418081c103d60ea430c849b06be17542ee83bb064a16442e585a50272188c267844d084625ec23644cf8b76133a1d4c225077612ec0c985db11ee1b441d483bf07361b4c36c884083d7021c1cc8601064a134c19a81eb08f30d3c43343998326126c25d835f0baa1b6c48c81c10a46198c0c984bb1176126c1af85911236175448c81c1073204e432f439987760c8424d839908f20efc31184cf0dae1b3a291c193093612ec36d835f123622ec2c888db0a461b7436a86a28dbb064c25d88bb09360d7c2c886db12360c841dd88db0c462572291c3bb0642126c1cc8479077e188c37b86d70a451b6e04385fe8db306cc4e846d7889a226a36ac42113a5176e25d81930dae070426e85d5100e0d7a291c49b0e22148c2ed870e8c47133448f899e8b770f041df86da899f1b642ed86dc87531b542ed86d082b712cc192849b06be188a09cc4af085216ea090c4cf124d03ee0c481e9075203ec4b589bd02b604e4090849c859308a416444cf877e2412264c02512550b2616489c2838b0f0c45c897513b5021e45d849b010e07e43008325116e17f443d859b1166167c2d081c4810f12ec24d84cf0c020c9445d830709a6064c264834f125a15bc4e6838d0ffe1814489833f015e032c0628757010e1dca496c193097622ec26786010c161326192849b116e181c2fe85db10f6180c264859a899f22ec267849b0976064c1ac892d124217d430389590c09276e21d82cd08c5240e16388b491770bec306427f90f61bfa009c3250bca17a42cf85210bba22ec1b6400b89e6240c1dc8013001603cc13f4905920a1772286c92709a21432483c4bb078225a448385dc899310a42578325093616342cf84c8939b24e42e5852b0bca162c27c83010832089434f83a90cc1257635583c10d5d25661e084428adf12ec0e081db12b2137229ec56f0a7a027a2f9c1930be5188e29585d50b16132626485dc8bb70e2c4ae88b883f30d642ed4087810e07e20e2c4bb09b2071426e436f883e106c31141c589ae0dbc1b6806d04ae07124bdc2c706d925b6225849c8a9f102414f41c5838a070c2a742fb8976126c17d48b9893225ea1f8c53f01510fae22788b8869b109c2f141f3832607cc1f584fb069a0fc20a6c14d01a20e020a6c381139a0e0a0a1c143029a104a221c38d12be110a4a5c451093911e61c5822908f1229e32789530ca90e3e33389530cd906561c781950a551286259849b12d90fc61f584a0869b177c1f88877114d07ae0f584b112960d342844501883614022f5c5eb124d276622781668a0314040e743c988960f224ebc2c7093927561c5852c93a712cc2dd4981883222b249cc38b1272249a066c0cd01c916ee190849b0b750bee0c982fa885709d42154523871a148a45cc2e11171148e1e0891a879310841e443ed8266148a17dc8c905f617c41f685ca928f17942ef85cb1166251a4b4c0ff027524760c484f085f7142c2f882fb0bdd246e24d89808ba70e4c1ec88188b7714ac2c585d312d1060e0c185ba87930f242374523889209c4291419d84ea06722d9c5150a2e11641b0431592a6246c18a448d884e055a185c4b90642164c2cf830b123a170a215c23908550f4613a83d085fb112c1e485b310fd0bee2e58599128d0906228824082cf059c2784015862e123424782fd05f6005420949d1899a16e24e7c2e104f20a6a4a8c951053d267e22983b4930312e44ae85c2846b099411a494d871a25324b6c32112d3170c264c4c9060113562c6849f0716175c11485cb09aa0c0209fc193093e04fa2c7c229138513261dd822510fd10b6069834487eb13241da43a781720c0a0cec44907f104fe26283f4827710dc1e084b7075d029621683a68127024c05240118022004c0ce4015827e04ec00a44798602163c23c427f84fe104a2e1c49b0b85246624d89188b8712e42e1495788a613341db471388b21c4a116c26504592546200841102b11c4e13c8712927f12e449f41e584f20a720cbc137032e07940ea471385be0b02388c711077e1c4a01cc96d0072056248cc4b9064213722cac49b0b29236e25888fe893b062421384728283106c24e839e801f003c0a048c1898e1452286c3bf0885090609a84270825035e1308240801f002c00780d68943246428642eb85d6236a1eac4a1118225421dec3bd088500f61c6803c81370f5404d455f87fa267a215c4b90abd0a2e215828a921f09b44b448fd894623f2481c453121d233e21c88ce879704344ab410182260402133c2670795238625b8902917b099419d45bd856a22f22dac0cf0b690ec61bf83b0897b11042de40b18162238221fc4bd087d096e12d898092e709940bd43a989660ea248bc25b122d) (q (ReplayFast.packedGroup 6 0x8fc00289270bce16bc1c4867e832f12c435b40d38836256c49340bb81a6247405d40d3896208fc00284950d6e106c45640bb847e1a32046c4b1047e1ada027c495000a049c11f804f01a6023446a83d0811b0f1c1df83c5033e1be4114841b121a133c2f385e50b5e15fc2c684d504e60a141828301011a01a405d885481cf104414b40d3800a013c20d8127077e0f0c1dd823f071611ec07381970d4e1c3449385e70bca177c2c988b310f6034c37f82fd12a608dc1918708832f039c0938005009e106c1df83bb047e125423f82d700160f5c2f285df0b1a22cc180887b044a065c37e86e308960aa20cbc42508fe11f422782e105060e640a2847081cf0eec073830b024e00141e1823f0d61034e22a84570dfe1b2c1a2819d01a6065c37942a9832e0d1c45040e7809e001409383bf047e2344073887b0df9039e0028127077e08fc1e1891d0e2902be00586e8809f049c11f84b1009e0b5c300800507861c641df871708960eec057870110f623f445983d10b421094481846c815f254c1f5870b122a1bea027c4b1024e00141e1823f0e320efc38b896d047e12c4093800507861c6417286fb05c61c0420e82c708f60eec1df87170b72112c213834d08de048c175858f015e12c411f86cd089209c423d8127000a0f0c38c83bb077e1c5c2dc835f046e0f1c1e2819f0afa15ec2ba858307420aa402785250aaa03d4073810286bf0efc1e187190e2e112c1af43d187a2049c005866487cb249c2f2859f097617721e8c4b107a211ec11f86fb08a625e437d43d1832e034c00288d106850d76240847b06ba13da1d6c3bf07590e3e1e3811702810b5e1928600847f0e3c11f85ef0b320b5c1a1423f847e0f4409384b50962142c223842c871f08fc1e884b10ce108fe002823f0bd622fa185c44b113508fe002823f0bca249a11fc0050bd6167c09384b507a208fc300847b0a1610d42228447071e0c2c09383e5045619a449d865087cb199c49d864e871f19b449d865484570d5c115423f87a2049c25a84b1092a08fc45f850b0a1e22c41f28445085a0c941eb85e50b26167c2ee84dd077606e449f84af12760e3c33444af914e1942216c6711276196a11fc127096a0014258847b0be217bc2cf85990a3e0c942ee88b907760efc49386af0d56112c18583b50d2a08fc43d868a87a30bec09342c98b020b221dec0d90b8a04dc0ab434781a609bc1a34127824e0c54269419d82660672093c3bd095a134c09388d5123a19ea1dec4ad0d110d0647d887a860b08a4182412789a621c409342d781a6065a093c3d109a612bc256847b0d5a1a2427c88990d2e12b432c8459000a106c1c58495090211ec1eb85e70bca16dc16b81fb0cde064c1de85cb0d521314349835d024d0b5e002841b095a0f5c2f485210bbe22cc2f2858d033e1254471869306860c7c480888106060b5c1a043d1895a134c257847b07a2141432c43d1895a001420d83d1124e04cc2ef866f116610b40cb44f984ee12ba269c4ad09621aca268c08305e512be25686b489430e242e484fa87a30e2c0ce85e7124d0d0604480b711390c56002841b092a22b2002c4ad0966001435041f3897e07ca13bc47b0a0908ae24a84810629001626884af09a62484002860109a60d6c1ac84af08a61284259847b0d060f443474005864a12840cf8495118600142ef88b304550016250832511f2168c1b688c3033e1254466859b0b1a0c0c05b800b000908ae47c88cd068605fc1a085a30bca09dc1b6858d06020c0c1278089016e14f411544f788aa049a269c4b30d49133e2ec88a3121912be25083ef09661a94259847b095e14540fd84d2895f102c2578511124613da257c4b3095a11341ec8527095e133c1e0886e83bb07ec491840b0a35001646a894f119a07742cd856d0b1a14e42b983030602027c127800483bf07ec0ef893089ef12cc269c00b0cd513461f784a0899f002c336431b896e10641e0831a895f002c375413b883204ec26884f8894312c425986a2891b10ec21e86c288531bb447e86de884712ac22684c702c5105615d83f384be09121d1c1890919058e21083cf135a13941d1846d118e139a086c4b50a1503ce25488fe815b048c0798163020502ae086899a813302b405584cb01310fa62548502810f109404343e78722174a1d0c4a307410e6621289ce8713128c2eb435f87760efc1da871685fb0eec1df83b50e290bc6212846e85a704fc32841eb883a0b220e5c5f30ad225a20e1c26905e104e64a384fb07ce0fa44884093899a267a043c2e508e5002e45d8087093612ec26981930016024c09c8601066a0c942b788070936172c1af85e50baa13e42ee841508320eec46986168273024c00588bb093612ec0c981c30bca04e42e541c391be13f427c81db0832184c30b82e502b7113424e4093893612ec0c9800b127213dc45d808709a6024c3008335064a056c1c683e70ffe13e41aa85e50b1a164c2cf83010bba08941dd89490c5a188c31b415b893624e42e5835f0bca175427c85dd082a10641dd815b11a618e2049c00b1176021c25d8193012604e61f383f30936002c27c85df11660d02049c49b1272172c1af852b0bca17542c584f9082a1064049891b0776128420c836f0dae18e2049c62d01f618c2005c08709a604e41cc8139071a22ec043880d0016) (ReplayFast.packedGroup 6 0x1fcc01989bf01821dc2019c00304b61fac01982830fce203c11587f300da20143aa824d022100ce3f3880f04560a0c06e826280071f9c407822b0506042c14181190fce203c115822f020e02fc1c883950a3a007c46b857904661f9c407822b04b60a0c1b587e90ea20da405f8487091e0a04149872f0066011c4e080030e7a00fc18f831904fe0d8208cc7e7101e08ac141810b101e1f9c115822f050602fc11341118a9a038c141410b80b60bf429b80371369041e14187e7101e08ac3fc806d0f8e02fc1178391072a041c39a851d003e235c2c4817b04660094140804713820b64017874105460152083c7e7058a203a024c7e7101e041c0248283060208ac1178391072a08cc14987310e5e0dac0368226820f103c1fe8393072e041c08e811f0232044c3df87a10f5e05243d6410782160e4c1cb87d30222041c3dc404980920a0c18087e7101e08ac117828300ca089e203828280930a0c18087e7101e08ac11787c7044e1f3c08f828300ca1f9c1c8839504660a04024422785061f9c407822b0f8e0194243847f09d60c04247839306d61f3426b811f0066096c3f4824d0a620c7c167817b0e7a00ac01f89970632089c383425b84b61f9a019c2830fce203c11580650f0200cc12d87e8806700cc1c88395049a14c41728046860702fc0598770860302fc05e87ce85fb01b43d442eb900a23743f742738f5e09cc3e540fd87220e5c49a80fc85cb0a0411942e386ea20520bbc17710310b6e236898c859f0e441ca82330fea0a0414989c10e5d0b261c8839308d621e2162c391072a2662154c7d70d5a0a9640c81770ff9096e1c8825a836f10141c883fd07260f640db847285070a0c40a4285819e0392141c7e70f3205ec01280291356203a022c533008905a61478354811f023c455408d87260e540464105824605a4082427f854608ea13bc49108fe05240d7853484e706f43b54259825a054a04bc48707220e4c23f809709cd095e1c983970246041a11fc23f0f1109563b4877707561db211fc6490f0908de0e3880902a505be202840f041a08040b74227844e1fa2110c2210f1508be117825904ae1fca117c255100908ae1c88395045d089e3fc83ab0f6108863c283ab0f29077e0ef8818824b0e4c1cb812483ff1e9417f874a83bf1ef41d587f0834f069c06441dd90321f9c1cd87aa833b128c0ce418d831a1f120e2c40f07fa054a0dbc131009d06d620783fd0312054a0cec41b094106564ca8760822f045c08d879e831b1d3c17f87c082f30e441c9802500460f720bbc4610f91025e274826d10f100fe04b803e828309b41ee413b8992049e13482f68243100c205846e821b0b5c26e4109892e0c6a076c86510be0a9441540d788b209e416240d3888a043205dc25f04d20aea057c3cd07e9023612e8244809f0e4c1c883de80270ee41db822101ad001624a8005024e004c25c8321009e249c49c85e50b26167c26e81b70619013e09384b1001603b43384013800a049c05d86010026249c2ef88b30bca067c24a887b0339004e093800b024e013c258847b0026023405781b4811b013c258847b08ee1aba009c127097602ec16b86010026013c0028417120e0714492808d0026057402784b10dc20d7437740bb811a004c0ae804f024e001425984ad096211ec0fc835903ba144c49083fb08160f6405d81b50786002c33680ff108e07a444b8108817700140938013011a013c23d835903ba2484005850d0cd9023605d847b009e11dc04640bb8176049a046c12701da08ac09380050276004c0cf8495087a0f0c49380d308ca179c2f285df044e05dc2d785ad0b1a167c0a0808d0786119420d84bb032a048209dc4b1024e03b409d40bb801619a2057c477001619c2009c04f024e11ec0578857031a004c00581fb0d71004e027847b0bc2049c00284b102f212ec0fc82d70c02113445b8927017617942f480130b3e148421285dd06da0d2c1dd82c710ce11d418785cd0126217441482a50d7d02be057804f024e11ec0ef86c503fe08ae00586e483bf013c23d88b70a0a05e418a86c0836b002c37840af815e05e60278127096211ec282800b03be1aea09dc00b0dcd02be24a8005082e049c1e189270bce16bc1cf85ad0716067c09d843b04ea119423183f9022a0b3c0bc80ae8277013c23d81270456180444c8005124e179424a813b0a260d6428286bc8277167c2d4894d027606d4470422b800a249c2f385ad0bca049c1e18417033e12544ed819d864a16341808227060623f449388c311f2177c05b85a3116622d41a1806d0112027c29d858705b60f0c1f24197886625420c6c277009d03d625c823908820eb2076c1df009d03ae20e82c90711013e11f8197000a249c09384bb009d02be08a80eb01e9023619383a709bd013e002841b009e12542f385af073a089c0a081270bca167c2d6819f09b60e3c49c80ed011a02bc23284d9064e0486231806f031902be04681210bca167c057408d824e17942cf8495009e136416b81210b86177c459808d047e1c2438a822b04fd02be093800b092a013c26c82d70b8608fc21e819d046e08ac057893b0d8d08de336893b0d91067621d848d12761b8a090c08d047e048421b86b08243125400281270bca167c02785e7096e24e447085b7036a0eba05dc4b70241023604680bb009e)))) (q (q (ReplayFast.packedGroup 6 0xff4206829a822709741da4103838203fc081411186b61872087c4ab02c5020e041846b04d60bca086c839109e0dac426410b85ea233a083c43d087610dc35f410589460e7a081c4bf037d04062528191083a0e2411485ab0b6221dc1fb81ce8087092c021409d8056009c19b404f809e02744ec40fd8936043207cc029125d03d60548199020503a643e805081bb132c19584e481b70f3c0b640d5898208e422082750b0a0a9a066c9a710e5024604880ee811f033c04740c7817a0252061c49901e902be24f88ac802710240094033849600ca054c0050359028e00281b0814300140d7409f82f6156a03fc26d026201fa04ec3eb09e20b842128279089e0e541c98001136e089415f8399121206044d1404f87d613c409882e1089e09e42b882bb02ce01d4130889108fe123c243804f065e030c18b4091911a0f341a6408f8b7e0cf201dc04d02a200ea00ac0cb00290236041888701b6139a045c421079e272a042c41900e307c41ea406983d6229443d40638776119202bc2d110c5012622580ae807f127c1a0401b831e006a01bc49f083e23ec0bf401d869e0a6200dc38b11b1005e24f8980802b220c00280a08013130c221400780ae002401f805700b60a1400e80150012015c00d8487092211fc00b808d006e2004003814b009206b427586410109001e02b8037002a016c1fe840f02a6124423f8007035e03f201bc01d0002015c40082ff0eb2031c0f480a6803b239400481690035005602b8009007e016c066400980ae006c0048037002a023c247840f0922007404e8209041e074c06c40378002089420683fd052e01c43fa80630e7d005600480570002089400a837b0329005600a8057069e0ff423f821110e5005600480570036016c2478491011600dc00e809d11ca1594029834f090e101420683fd07260e541bd837501b2005415d8245005607842af400980ae124423f80690c8225dc00d805700d2024402d800911ca0ff42068001044a013414b8487080a0e441c9847f02960d3c1bd8375010e13a41ec87d70d5a05dc3fb4091818e124423f801d0146022c0a58211035901a602b801b00d20074047c2130117268439d80630f8501a60d480570036016c2078009041e084c447401d872e0e544a1401b8e6e006c034801d00ce000c3c3805b000e019c00082250319007600e8069002e023400183930092022c12b82130eca1e3c110878b061218ba045c00304ae08fc045877b03761ef2045c257041609ca00bc487091e005c18c408580020e440ff82ff05ae1d743a3839b0e09007600e873680d3006c02d828500af000c3cc401b8e6e000c00d801d06fe0de43c8401d80d21ff200dc73700d2121c247801b06320c5c1ab810b0ff9006e39b800300360074042808b00ae1d941be877481171e3c1be8800810b0004112840d07fa0a7c1be879880af019c02e800300020e441c9803f0e721e1c3c58049020a0c2411086f504521c0a01fc37d101d007639b806900061e343fa83750fed006e39b805d00d20e4c1ca808d04921cf415c87f6802f09741564007818e0392001c01b0002019402f8003000e14dc38d8049020a1cd4392801d0e5a086c1d580170e3e015c390808b007e021411e82c30151021600e872d060e0c24399873106ee09a40658336807f001c03280170e3e006c29b805f0e36000c082872500921cd400e872d0756000410d805b0e3a00fc184873104d2036c0dd872680af23c4399403f937202c200bc065000e017c38d803f000e0194001805f0e360414392853700921cd400e872d0756103c24883930e42015c39481d50cda073400b4057800e0194001805f0e360414392853700921cd400e872d075600040a4872307360e441c9869c802f1cac0b585bd0e65001e001806d00b6103c248847f0296001c17e814f0f4600dc08287d90f62005c042877f03aa015c04780d503621d4c3ef81a3039a1972042c14b0f4602441e5875280af01b4003876f00060bf408287b100b6015c0de87de80af00dc06a401780da001c001814b0f460bf408287b1006e22ac042814f002e154c29d80570ede06f40dd87df040e1f3202bc7d9011e1d4c0d1809e800f017c0038742803b0ac40854007800e271c478880a800f00dc4558003020a01240a5805b0922007406e805702ba075c083810b000e03e43d54007810a00041c987630ece1da43b6825501d2086c080866d000e155a085c393072a090a07cc107006e000c04789930eb600dc000839b1156021408280f90346053c3ed40f9802e027c29d855301f21eda083c0030092206206ec0030092052c15a82b101b903560b58052800f03a406a800681bb000c082800107220e4c3db87a70fda204c1cd83ab0d39012613582c8803b00dc4ce801c8067086c11d401d8006041402d87b5003a015c0b581bd0fc1007615a880a800701ac3e440018fce25cc3f38391072a08c402480030002201408981250f6500060018049020e000200cc10f02961e72000c0030066044c06e80490fce203c115828300321ec41b58000803304940244001803a0064092874d0e4a1e74404819f000100ce06e8003003a006402487e7101e08ac14187c70eba00cc404819f0216000439a410b8092000c083c0330296049408740dd800601240d48033824a1e72001c7e7101e08ac11782830006) (q (ReplayFast.packedGroup 6 0x1e403983071022005402b828100be208c015882880eb00cc079816c80bf20c4058883280a7081410080f300660cbc265830702da138441e881110a2017c431884b002a25fc059811b106220cc05885450a7e14a42a482d501c10146304860d05f617e2026c269011900ce4078033062621aa019c051116e0b1c197832d063a22a401980770392085c0f7806c80670144265832d060e0a8c22f881110660054418804d016221d408f82870a8a216c0a38577055e00cc42e405188be0bbc1408053065a258c01d84cb00ea010428b820100a10106189804080a307ec028407586ca21aa028c0d900a101b6300810b0c1901ae41e8831106e05dc02f80bd011204bc06f80c50a920fc4419405f80d601b4424405989560f4c273405180a220dc41e8851104626bc29780c680a709a404082f6809b208c4188829106603a4058404180a2025441e403b80ee049a015c9c90a8100960f2896107fe027a006c00d019600ac012807d0ba20cd401d800d019611644c188ef06a500ee012807d0ba20034065833b04ca117c49081690b9e11ec22c80bb080221fc0bf402b91b6029a013c1c7043100860138862801b0104015803b004a2484006828f00420a54144805f134a0524073403b804200ec006802b00820084012894504060a5402c834e808300ac00680251242117c02085d101aa052447489a48083009404e403b86660cc42e3402b808200ac012804d00a60034010807b09e6009402685cf090e116401d404d80820034010802b004a248418e845f009a05a403a8383051a0294061407580820cd202fc8e702ca116a026c02500420104015845f02c60132029c04d05be0cd2026c38306690086029800d004a2484279845f004201f42e7848708ba052414780d48043014c015800d004a2484010807504d2017c0b382af056213bc02687130669017e03a8269004a0034029802b0042248447489a500fa116402f407d804a014c49080e680eb014c01580251242117c1c1817a80bf035c277804c80b312a44394053804a23b449085d1020e251407981fb0c0a17fc2fe85f50c1617e42608239093e064c07f803c8083009447583fb0ba20fa40a2402b805600941058945001a023c10585170a320dec1fd892108f625140a5807f074a05fa015c45f0056009449081690b6a0664047402b801a00944758945040a117c2e8802b00f2033c0728485137a0dec0968176805709a41bf89628043259403e8382801b003402f8025124223a419a8021005601640298459031a23ba015c02b001a017c19a834906f20094490831d0e26059c076402b804a003402f8335005624841c182df01cd00ae06785b50055003601288e900be2484279845f02d6173c30e845908f6122424381fb0082081c10180a101f201d44e28053080200341f98085057503e6012816b0b9e122430e80410406081c050892100be23a40fd847b08be0524042c0d50a120212020c0251242017c474816b021218740fd845f0082035407c814d0432076430486050bea072c2fc4041804a248402f88e902d6173c243845909e605240108040821311642da814900e6014c006827d082903b649080ed021105ae012892100be039a0b1c26909a103e613480f882131a2c34481090d090356134837901f1017e01285d101e6117c475816b00be089406a405f88120fec0b1829b06f2068a028c05100bd068e4428126812b025441940b3816e02cc41640bd816e02f4417419986f605da0b5c0250ba20276490809c826310cc44980d881ab0c740b5409d863a0352030c001080e04c412587e8805722f414c400b8c12002c2fc40258332018404e835b06ee0dc4012845f01ce0514489842f12160f8c015419980c20274479835b028905ae30585fd093e17b443d41458c16005c2fe409d813a117c442812708b20cd4079897d0bf217fc3058193098a127c4a388f4813b0cd407984c7013a26cc0b682070b6502762418061126e068c19a84f308be027404b8433029e05140cc8214813b120c0d1809d00c213cc0b58217043214441b08279028f10cc0a3841283470cd4079806106c20d3c13c80f082db0d3c0bb41398986127c09c40858bee17e430580850be90146035805082c70fec2a740a582960292030c16306b60ddc1b8806110c5058e19a816302d90666288841282db117c442816d00af17ec02b8600831b00341f9417f82a621b207cc0f9067903562fe80610bfe0354302417b921e05da04ac0b310460254414417790c6212c230886c82db09a417c416b88be0e4c1c881410549058e079835482bb17d42fc860b00e217da020c04100a610040068414813f0a642a3827904ca027c10e82ba81cf18142ff85fd0b2a1822030c5fd059617ea015c09302c6245c073402780c205741658680804b00ac0134021804a008419d416984da0f84013c027067505460a281510825030e30286030bfe17f4061860882c7244c0b1416784be091a0b1c4f312ae024c44a83b281e310cc14e4067930a03c4033415d80c219da0a4c2bd04be05220a9c1530d420f0434e41538786190a073c40301cd00461ca80108293116416082bd04f60912098c06d0751025601880951322152a033c3970925017e02f882700ba207a030c2d1059a19ca02fc06500be2072028c06100ce206a022c04500a1047e03e82f88233) (ReplayFast.packedGroup 6 0x6200ec60b10e2183200cc15b0c0d004610384ec8007063c001400780ba0082001c1f70205000640788e5069e00041b988148003016c47282e30022011406080450006012c1b48001090e1014248848b07fa0e4c23f8007006e00640a5801d0152095c00f846d0fae029c0148057060e088c31d82ea803f00040db8029014d0076000840507fa0b6c0018045003203240cf8391072e052c01b8007081e012c000839307b222bc0294019881e0ff440180188007000c008c02b06a5000e008800280330004202839107fa0e4c23983d905510046000840507220ff41c9814f08e60f6415286ad034e1f5a001c353029e0a04024804b06d20004202839107fa0e4c23983d9054a1ab43eb8125003200041c98391080a0ff423983d9054a000c00f858905ba1ff2000c001007600fc067801d010209a4016801107fa121c207847f009a09642734001901e00fc01d848708fe0004020807f09cd010601f803b06f600040678487080a0ff423f84e708e605e407240018076084c271840507fa11b4000822507220a9431c81c71012077200ec03b0426004420783fd046d0046243847f002201042734011803a09b440780110076033c1bd83368083083c01dc03b0086010424880590152052c20783a3012d01660218041012e00ec29a81b4808300fc020880f008600ec24880590146052c1fe847f007e03440008225090e103402f804d0535017e01d847f07fa21cc02f835480b300fc27183fd0076010c29a847f10e6000411284910722081c49487dd03ba1852021c03b0432071c01d8809038900ee407803f0022121c23f803b0196069c02f804280230cac0084043866e09b4273403b807e00ec0798379069d00ee02c848708fe139c01f805904da00ec02180f30002089420683fd029e0a6c1a84043812e00fc199818a807700fc02c803b080a0e441fe839304ee04b42398140807709b420283fd08e600ec001898b0086016401f8393072a0da4195837107e61e4c3e8875b0172018202cc05f07260e5401f801107e6138c02c8001044a0e4409281df03ba18da02fc03f00b70dc440a405980020894243848f09160e4423f812b034a019a001c0030f1a01bc3c3405780021e7428e83290aa21e943d980f7100900fe23f848709d200fc02240538f5602ac3de403b8076045c08a87a0806f0c0c01b404b8002093c12887f280931d543a4401d890e11fc20284e904020494460816f003a1f8a022c001044a0652021c011066d01060e38882807f071c064403b822e1efa01bc78f016a1d9201ac44d089e0d92019c32f065a00b2012c451026a0604219802502ad006e262801a80630e2c0c884a70acd00ae00082250231009640b819a804300c4022401d8bea07dc306401590be21bc1d58844802303cc008834f101d0046196832f0b8e132c0ec831d01e6004445b801d002a11342f08477135a0c3c0248025085207640c98020804b00dc3398679083600fa010c699004219f403486a2803b00441978015089a1094178847305d2026a00ac01d0c0d00460f081e900660cb42658025002208d4079842706aa0bb400a801d005611d4090846f089e070c4c783b100b601dc0aa81b31096216c418886d105220f4421811d04a602dc0af401185da12ac0be821f002208b2015c02501e600cc1aa802b09960bb400a832f003a07641e78235007600d424f84e3084e158c0ec894f1096216c41888510bce02e408d85b703e60eec336809b087e016c021403581e600d431a403b884e158c01d809a806b03cc1e783bb006a127422786250c7a03ac3144035863a0eec1e78429058e189430c863d0c1e07d40804033806a00ac0ec80330bf100d601284250ac600ac079832f03b207a4020834d0bf21864322856b0c1d00ae0f081e9005600940ec80348077109c2288171030500d6213832f065a188430d803b006a189a020c427079e026c174804b093a250420589a902a900ee2b18647071a127c20f84fb0bbe00ec23785e3089e18441f6862a80770eec1e7819d0c7d00d6265803508ea178c1748611039200b402c863f083601c201ac3cf013618fc174841b030601c4308402b81e6192a012c1e1004a00740ec802b093e07cc30f4033893e07ca015c01d01e61aba012c6b1003b00ac00e820d08be025c01a401d83da0072010c68b02721a1200ec033003a0d5402b401d803a00cc13c8021069e204422e80f08043007413c802b00660d3c010830f00a60afa010c14f0049007600e803306aa008200ec03300760994015814f003900ee0158203006600ec18880410a2a014e20483fb029e0d3c14e404186ca00ee0158203041a00ec42c88350372214a01dc02b018a171a019c0330a0e117c0158269130e05d40ec88b7058e0c74305841909fe179c2f485ad0a4211a41b684390d3500d61c8839308be054c1f3402b805600ce0f6834e8057203c0158033006a09b44dd403590d600d40f080d8806b117c019826d008200d40158307025e032c068806a806b0c4c1838963023e00ec1518279056604c40a387830f361df401a874480830104019802b025e032c068821703a20c1c035404190d6117c020803b856a00ea019c177005609a419f80cf01a2085c22f813b116e0c740f782c700d900ae015807509c20cbc40880988057132c019805300ea138c10b832f01ca))) (q (ReplayFast.packedGroup 5 0x4400488c50c01002600585ff1242181426080050c0e10dc016860b093e23a42fa80ff0026002401e83c1047218244b785fc8027063c0c985f70a4e17e2008c0050c0e00b43058419002218041ad80af0bf900460028607001600342ff802d06d20c7c23c400b916e17f4016860b000a005c3034005889a00142ff88b703f217f4300800b0c120b5c4eb8596801722dc2fe887b0b3a17a4016860b0846001e4938602800b0014300802d0c16127c26280070c12002c23b81fb099a0444302842b0bf9001e226802d0c1625bc4be88890846001c2fe85f90bea180c1b785fb04e211240c9813313a90016183844d005a182c1b4801112fa230444484230bf207bc0028603027e106c0ec815d004e120c49e4011889a150c0054007898e113442b8087000b05d40f7820b03fa080c1038037032606240c381850072131c0798007000a00cc27484ed127a125425583bb0022004c4c480190cb61a2c34c86630d4610f4166883b021a105c23381a10b8215d40824019883201040ed80711076194a009c359007d004635786570cc21a7c09981db0a0100160f781fd0406081c01b8039000e03cc2638185030e06240c980110d0e1abc32b8691093e131400c8485027e076c33080050056139c1dd802f0d4e114c0098020803303cc35784c709d224f4255866100621a7a008c1ef041607f41018207006e00e400384c7030a0624279800d09d213b4255801b007e006428883870022007413582a1056e099c01d401b8072081c00684ed098e24f40f781fd006e001c07981751312011434586990d2a0b3418f8860800f03cc26384f3054622dc22c896f0086003449e84e9095612540c98175008a196c34c86630d461a54099843d0716105c00d84c5063e14b42ac826f02c200a40034045883201040ed83d505a50106326843d0081010e0c48606807307ec0054007800e208200ec4f3111603bc0568453099a007401c897109a2020c0894021898e13cc00284e704da0cdc0658021035500c60ed8030803b10cc00e8158808313a4276849500c500fe00c8380807700a401081968057048c015403992ce09ac12e8092806f07ec2fc400f83ce1574007402f871a13044af84bc805b24cc012402b81de03d200fc01f1295008e06e80db06cd007e00f82ab02e5006600c8023004b03cc005402380320d24007c1e7001e10c409b81e3007203340118129077900460418010803300641b9836906a60a0416f82e7051e20fc4348825017e0194071854b11ae011c4e0802f00aa20aa000c001004900a60008150804300040a1401f8002090200ec00105210066305801d070a0d6c2fe80af0832) (q (ReplayFast.packedGroup 3 0x1c46485f8800f000c30580050c1a00042ef83db000e22c42fa400789ea000c30580050c1a00042ef83db0672169c30381ef003d000e002860d000e17d4223800311b617dc0798609096a142c2f8859f038203f2003c02503ce04f2001c005001e03cc02840018012000448685fa8003001c0008817009d000600389270c0617f4000860901160f3c255817d10d60244145889f002a1812000c0050c1a001c493860301a617c42b0895503120764002860d10d603ec00085f7079217d40018604800f001c004c8f50c0d001e003800500121824011803506c6132c0874009800a0fbc3064005800a181c005800d0bfe) (ReplayFast.packedGroup 0 0x1860b0002177c1ed80050c1a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13665 : (runProg 6 (evenMask 217) (s13665,get4 s13665 0) p13665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3973 u14 14) u15 15) u78 78) u79 79)
  have u66 := (R (R (R (R Z3974 u14 14) u15 15) u78 78) u79 79)
  have u3 := (R (R (R (R Z3975 u14 14) u15 15) u78 78) u79 79)
  have u67 := (R (R (R (R Z3976 u14 14) u15 15) u78 78) u79 79)
  have u27 := (R (R (R (R (R Z4736 u14 14) u15 15) u78 78) u79 79) u91 91)
  have u42 := (R (R (R (R (R Z4741 u14 14) u15 15) u78 78) u79 79) u106 106)
  have u45 := (R (R (R (R (R Z4743 u14 14) u15 15) u78 78) u79 79) u109 109)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s13665 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6674 u46 46),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u96 Z1633 96),(R u117 Z2740 117),(R (R (R (R Z4744 u14 14) u15 15) u78 78) u79 79)⟩,⟨(R u68 Z378 68),Z1924,(R u121 Z2933 121),(R (R Z5005 u15 15) u79 79)⟩,⟨(R Z940 u3 3),(R (R u42 (R Z2157 u41 41) 42) u46 46),(R (R Z3183 u46 46) u61 61),Z5752⟩,⟨(R u86 Z1212 86),(R Z2503 u128 128),Z3677,Z6274⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z6877 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u65 Z1698 65),(R u117 Z2780 117),(R (R Z4825 u14 14) u78 78)⟩,⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z1976,(R u57 Z2953 57),(R (R Z5044 u15 15) u79 79)⟩,⟨(R u68 Z999 68),(R u42 Z2245 42),Z3337,Z5966⟩,⟨Z1299,Z2585,Z3758,Z6358⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z7560 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R Z1813 u67 67),(R u53 Z2818 53),(R (R Z4894 u14 14) u78 78)⟩,⟨(R u68 Z574 68),Z2027,(R u57 Z3013 57),Z5264⟩,⟨(R u117 Z1067 117),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),Z3424,Z6094⟩,⟨(R u27 Z1398 27),Z2671,Z3828,Z6462⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z7836 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u68 Z1854 68),Z2878,(R (R Z4948 u15 15) u79 79)⟩,⟨(R (R Z783 u15 15) u32 32),Z2059,Z3092,Z5540⟩,⟨Z1153,(R (R Z2449 u79 79) u109 109),Z3575,(R (R Z6166 u64 64) u128 128)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z2717,Z3874,(R Z6586 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6686 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1638 96),(R u117 Z2744 117),(R (R (R (R Z4748 u14 14) u15 15) u78 78) u79 79)⟩,⟨(R u1 Z392 1),Z1959,(R u121 Z2938 121),(R (R Z5009 u15 15) u79 79)⟩,⟨(R (R Z968 u67 67) u91 91),Z2198,Z3209,Z5813⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2507,Z3696,Z6306⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u42 Z1729 42),(R u117 Z2784 117),(R (R Z4857 u14 14) u78 78)⟩,⟨(R (R Z515 u3 3) u15 15),Z2000,(R u121 Z2973 121),(R (R Z5048 u15 15) u79 79)⟩,⟨(R u68 Z1008 68),Z2267,Z3355,Z5990⟩,⟨Z1328,Z2611,Z3763,Z6394⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u14 14) u22 22),(R Z7674 u46 46),(R (R (R Z254 u2 2) u14 14) u22 22),(R (R (R Z254 u2 2) u14 14) u22 22)⟩,(R Z1817 u67 67),(R u53 Z2822 53),(R (R Z4898 u14 14) u78 78)⟩,⟨(R u68 Z586 68),Z2032,(R u121 Z3027 121),Z5306⟩,⟨(R u86 Z1113 86),Z2388,Z3469,Z6110⟩,⟨(R u96 Z1438 96),Z2693,Z3835,(R (R Z6490 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u68 Z1862 68),(R Z2883 u64 64),(R (R Z4970 u15 15) u79 79)⟩,⟨(R u1 Z814 1),Z2072,(R Z3101 u128 128),Z5558⟩,⟨Z1161,Z2454,Z3594,Z6182⟩,⟨(R u96 (R u86 Z1537 86) 96),(R u53 Z2724 53),Z3878,Z6630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1646 96),(R u117 Z2751 117),(R (R Z4783 u14 14) u78 78)⟩,⟨(R u65 Z418 65),Z1966,(R u121 Z2943 121),(R (R Z5025 u15 15) u79 79)⟩,⟨(R u4 Z978 4),Z2221,Z3257,Z5858⟩,⟨(R u57 Z1242 57),(R u121 (R u117 Z2538 117) 121),Z3718,(R Z6334 u46 46)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1762 u66 66) u106 106),(R u117 (R u86 Z2788 86) 117),(R (R Z4872 u14 14) u78 78)⟩,⟨(R u4 Z548 4),Z2010,(R u121 Z2979 121),(R (R Z5053 u15 15) u79 79)⟩,⟨(R u68 Z1015 68),Z2285,Z3375,Z6010⟩,⟨Z1339,Z2639,Z3782,Z6426⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,(R u4 Z1833 4),(R u117 Z2836 117),(R (R Z4928 u15 15) u79 79)⟩,⟨(R u68 Z592 68),Z2044,(R u121 Z3039 121),Z5384⟩,⟨(R u86 Z1118 86),(R (R Z2398 u78 78) u109 109),Z3489,Z6142⟩,⟨Z1476,Z2706,Z3854,(R Z6522 u47 47)⟩⟩,⟨⟨(R u68 Z361 68),(R u53 Z1874 53),Z2908,(R (R Z4977 u15 15) u79 79)⟩,⟨(R u65 Z845 65),Z2078,(R u121 (R u117 Z3136 117) 121),Z5582⟩,⟨Z1178,Z2481,Z3620,Z6214⟩,⟨(R u27 Z1564 27),(R u53 Z2729 53),Z3883,(R (R Z6650 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z6710 u64 64) u128 128),(R u4 Z153 4),(R u4 Z153 4)⟩,(R (R u96 Z1658 96) u128 128),(R u53 Z2755 53),(R (R Z4797 u14 14) u78 78)⟩,⟨(R u65 Z427 65),Z1972,(R u57 Z2948 57),(R (R Z5040 u15 15) u79 79)⟩,⟨(R u4 Z986 4),Z2239,(R Z3261 u128 128),Z5871⟩,⟨(R u121 Z1270 121),Z2560,Z3735,(R (R Z6346 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7443 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1782,(R u53 Z2808 53),(R (R Z4890 u14 14) u78 78)⟩,⟨(R u4 Z560 4),Z2021,(R u57 Z3002 57),Z5226⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z2291 u106 106),Z3415,Z6042⟩,⟨(R u27 Z1347 27),Z2665,Z3801,Z6442⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),(R (R (R Z7795 u47 47) u64 64) u128 128),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,(R u4 Z1838 4),(R u117 Z2846 117),(R (R Z4934 u15 15) u79 79)⟩,⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z2052,(R Z3073 u64 64),Z5403⟩,⟨(R u86 Z1127 86),Z2433,Z3539,(R Z6154 u46 46)⟩,⟨Z1500,Z2713,Z3861,Z6546⟩⟩,⟨⟨(R u68 Z371 68),(R u117 Z1900 117),(R (R u57 (R Z2929 u41 41) 57) u61 61),(R (R Z4996 u15 15) u79 79)⟩,⟨(R Z888 u2 2),Z2082,(R (R (R Z3179 u46 46) u61 61) u64 64),Z5701⟩,⟨(R (R Z1203 u22 22) u32 32),Z2491,Z3651,(R (R Z6229 u64 64) u128 128)⟩,⟨(R u96 Z1581 96),(R (R u53 Z2736 53) u61 61),(R (R (R (R Z4737 u14 14) u15 15) u78 78) u79 79),Z6666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6678 u47 47),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u96 Z1634 96),(R u117 Z2741 117),(R (R (R (R Z4745 u14 14) u15 15) u78 78) u79 79)⟩,⟨(R u68 Z379 68),(R Z1945 u46 46),(R u121 Z2934 121),(R (R Z5006 u15 15) u79 79)⟩,⟨(R (R Z964 u67 67) u91 91),(R (R u42 (R Z2159 u41 41) 42) u46 46),(R Z3205 u128 128),Z5802⟩,⟨(R u96 Z1217 96),(R Z2504 u128 128),Z3680,(R (R Z6292 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u65 Z1700 65),(R u117 Z2781 117),(R (R Z4843 u14 14) u78 78)⟩,⟨(R (R Z490 u66 66) u106 106),Z1977,(R u57 (R u42 Z2954 42) 57),(R (R Z5045 u15 15) u79 79)⟩,⟨(R u68 Z1002 68),Z2248,Z3341,Z5974⟩,⟨Z1305,Z2607,Z3759,Z6378⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R Z1814 u67 67),(R u53 Z2819 53),(R (R Z4895 u14 14) u78 78)⟩,⟨(R u68 Z580 68),Z2028,(R u57 (R u27 Z3014 27) 57),Z5267⟩,⟨(R u86 Z1103 86),(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),Z3425,(R (R Z6098 u64 64) u128 128)⟩,⟨(R u27 Z1403 27),Z2677,Z3829,Z6470⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u68 Z1857 68),(R Z2880 u64 64),(R (R Z4950 u15 15) u79 79)⟩,⟨(R (R Z784 u14 14) u32 32),Z2064,Z3098,Z5541⟩,⟨Z1156,(R (R Z2450 u79 79) u109 109),Z3589,Z6170⟩,⟨(R u96 Z1530 96),Z2718,Z3875,(R (R Z6598 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6690 u46 46) u47 47),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1640 96),(R u117 Z2745 117),(R (R (R (R Z4749 u14 14) u15 15) u78 78) u79 79)⟩,⟨(R u1 Z398 1),Z1961,(R u121 Z2939 121),(R (R Z5010 u15 15) u79 79)⟩,⟨Z970,(R (R Z2210 u41 41) u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),Z5816⟩,⟨(R u96 Z1226 96),(R u57 (R u53 Z2512 53) 57),Z3707,Z6322⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,(R Z1735 u2 2),(R u117 Z2785 117),(R (R Z4858 u14 14) u78 78)⟩,⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z2007,(R u121 Z2974 121),(R (R Z5049 u15 15) u79 79)⟩,⟨(R u68 Z1010 68),Z2274,Z3357,Z5994⟩,⟨Z1335,Z2623,Z3775,(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u86 Z270 86),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u86 Z270 86),(R u86 Z270 86)⟩,(R u4 Z1822 4),(R u117 Z2833 117),(R (R Z4903 u14 14) u78 78)⟩,⟨(R u68 Z587 68),Z2033,(R u121 Z3028 121),Z5309⟩,⟨(R u86 Z1114 86),(R (R Z2395 u106 106) u109 109),Z3470,Z6114⟩,⟨(R u96 Z1439 96),Z2694,Z3837,Z6498⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u68 Z1863 68),Z2904,(R (R Z4973 u15 15) u79 79)⟩,⟨(R u1 Z817 1),Z2073,Z3102,Z5573⟩,⟨Z1163,Z2472,Z3596,Z6190⟩,⟨(R u96 Z1539 96),(R u53 Z2725 53),Z3880,Z6634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6702 u47 47),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 Z1649 96),(R u117 Z2752 117),(R (R Z4787 u14 14) u78 78)⟩,⟨(R u65 Z421 65),Z1968,(R u121 Z2945 121),(R (R Z5026 u15 15) u79 79)⟩,⟨(R u4 Z980 4),Z2222,(R Z3258 u128 128),Z5864⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u121 (R u117 Z2544 117) 121),Z3719,(R Z6338 u47 47)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R Z1763 u66 66) u106 106),(R u117 (R u86 Z2789 86) 117),(R (R Z4874 u14 14) u78 78)⟩,⟨(R u4 Z551 4),Z2011,(R u121 Z2981 121),(R (R Z5054 u15 15) u79 79)⟩,⟨(R u53 Z1038 53),Z2287,Z3384,(R Z6018 u47 47)⟩,⟨Z1340,Z2658,Z3784,Z6430⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,(R u4 Z1834 4),(R u117 Z2843 117),(R (R Z4930 u15 15) u79 79)⟩,⟨Z599,Z2046,Z3052,Z5385⟩,⟨(R u86 Z1124 86),(R (R (R Z2399 u78 78) u106 106) u109 109),Z3493,Z6146⟩,⟨Z1495,Z2707,Z3858,Z6526⟩⟩,⟨⟨(R u68 Z365 68),(R u53 (R u45 Z1879 45) 53),(R Z2909 u128 128),(R (R Z4991 u15 15) u79 79)⟩,⟨(R u65 Z849 65),Z2079,(R u121 (R u117 Z3142 117) 121),Z5583⟩,⟨Z1179,Z2482,Z3635,(R Z6217 u46 46)⟩,⟨(R u27 Z1566 27),(R u53 Z2731 53),Z3886,Z6654⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6716,(R u4 Z154 4),(R u4 Z154 4)⟩,(R u1 Z1663 1),(R u53 Z2758 53),(R (R Z4798 u14 14) u78 78)⟩,⟨(R u65 Z428 65),Z1973,(R u57 (R u42 Z2949 42) 57),(R (R Z5041 u15 15) u79 79)⟩,⟨(R u4 Z987 4),Z2241,Z3263,Z5954⟩,⟨(R u121 Z1279 121),Z2576,Z3737,(R (R Z6348 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7452 u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,(R Z1787 u3 3),(R u53 Z2809 53),(R (R Z4891 u14 14) u78 78)⟩,⟨(R u4 Z561 4),Z2024,(R u57 (R u27 Z3003 27) 57),Z5233⟩,⟨(R u117 Z1062 117),(R Z2292 u106 106),Z3417,Z6054⟩,⟨(R u27 Z1349 27),Z2666,Z3806,(R (R Z6445 u64 64) u128 128)⟩⟩,⟨⟨⟨Z334,(R (R (R Z7814 u46 46) u64 64) u128 128),Z334,Z334⟩,(R u68 Z1848 68),(R u117 Z2847 117),(R (R Z4935 u15 15) u79 79)⟩,⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z2053,(R Z3074 u64 64),Z5404⟩,⟨(R u86 Z1128 86),Z2435,Z3546,(R Z6158 u47 47)⟩,⟨Z1507,Z2714,Z3866,(R Z6558 u47 47)⟩⟩,⟨⟨(R u68 Z372 68),(R u117 Z1909 117),(R u121 Z2930 121),(R (R Z4999 u15 15) u79 79)⟩,⟨(R u86 Z908 86),(R u121 Z2123 121),(R (R Z3180 u61 61) u64 64),Z5707⟩,⟨(R Z1207 u32 32),Z2493,Z3671,(R (R Z6230 u64 64) u128 128)⟩,⟨(R u96 Z1583 96),(R u117 Z2737 117),(R (R (R (R Z4739 u14 14) u15 15) u78 78) u79 79),(R (R Z6669 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6682,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u96 Z1635 96),(R u117 Z2742 117),(R (R (R (R Z4746 u14 14) u15 15) u78 78) u79 79)⟩,⟨Z387,(R Z1949 u46 46),(R u121 Z2935 121),(R (R Z5007 u15 15) u79 79)⟩,⟨(R Z966 u67 67),(R (R u42 (R Z2161 u41 41) 42) u46 46),(R Z3206 u128 128),Z5804⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z2505 u128 128),Z3683,Z6298⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1712,(R u117 Z2782 117),(R (R Z4847 u14 14) u78 78)⟩,⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z1984,(R u57 Z2955 57),(R (R Z5046 u15 15) u79 79)⟩,⟨(R u68 Z1004 68),(R u42 Z2254 42),Z3352,Z5978⟩,⟨Z1325,Z2608,Z3760,Z6382⟩⟩,⟨⟨⟨(R (R (R Z249 u2 2) u14 14) u22 22),(R (R (R Z7631 u47 47) u64 64) u128 128),(R (R (R Z249 u2 2) u14 14) u22 22),(R (R (R Z249 u2 2) u14 14) u22 22)⟩,(R Z1815 u67 67),(R u53 Z2820 53),(R (R Z4896 u14 14) u78 78)⟩,⟨(R u68 Z581 68),Z2029,(R u57 (R u27 Z3015 27) 57),Z5281⟩,⟨(R u86 Z1105 86),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3427,(R (R Z6100 u64 64) u128 128)⟩,⟨(R u27 Z1404 27),Z2680,Z3830,Z6474⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u68 Z1859 68),(R Z2881 u64 64),(R (R Z4967 u15 15) u79 79)⟩,⟨(R (R Z806 u78 78) u79 79),Z2070,(R Z3099 u128 128),Z5555⟩,⟨Z1157,(R (R Z2451 u79 79) u109 109),Z3591,Z6174⟩,⟨(R u86 Z1531 86),(R u53 Z2721 53),Z3876,(R (R Z6625 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1643 96),(R u117 Z2747 117),(R (R (R (R Z4750 u14 14) u15 15) u78 78) u79 79)⟩,⟨(R u1 Z404 1),Z1963,(R u121 Z2940 121),(R (R Z5011 u15 15) u79 79)⟩,⟨(R u4 Z973 4),(R (R Z2212 u41 41) u47 47),(R (R Z3233 u61 61) u64 64),Z5849⟩,⟨(R u96 Z1228 96),(R u57 (R u53 Z2518 53) 57),Z3710,Z6326⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z7052 u64 64) u128 128),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R (R Z1760 u66 66) u106 106),(R u117 (R u86 Z2786 86) 117),(R (R Z4870 u14 14) u78 78)⟩,⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z2008,(R u121 Z2976 121),(R (R Z5051 u15 15) u79 79)⟩,⟨(R u68 Z1012 68),Z2276,Z3359,Z6002⟩,⟨Z1336,Z2634,Z3778,Z6402⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z7722 u64 64) u128 128),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,(R u4 Z1828 4),(R u117 Z2834 117),(R (R Z4921 u15 15) u79 79)⟩,⟨(R u68 Z589 68),Z2038,(R u121 Z3036 121),Z5312⟩,⟨(R u86 Z1115 86),(R (R (R Z2396 u78 78) u106 106) u109 109),Z3471,Z6118⟩,⟨Z1450,Z2697,Z3839,Z6510⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u68 Z1864 68),(R Z2906 u128 128),(R (R Z4974 u15 15) u79 79)⟩,⟨(R u1 Z819 1),Z2076,(R Z3103 u128 128),Z5575⟩,⟨Z1165,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3601,Z6206⟩,⟨(R u96 (R u86 Z1541 86) 96),(R u53 Z2726 53),Z3881,(R Z6642 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R (R u96 Z1655 96) u128 128),Z2753,(R (R Z4793 u14 14) u78 78)⟩,⟨(R u65 Z422 65),Z1970,Z2946,(R (R Z5027 u15 15) u79 79)⟩,⟨(R u4 Z982 4),Z2236,(R Z3259 u128 128),Z5865⟩,⟨(R u57 (R u27 Z1250 27) 57),(R u121 (R u117 Z2550 117) 121),Z3729,Z6342⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,(R (R Z1764 u66 66) u106 106),Z2806,(R (R Z4887 u14 14) u78 78)⟩,⟨(R u4 Z555 4),Z2012,(R u57 Z3000 57),(R (R Z5055 u15 15) u79 79)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z2289 u106 106),Z3385,Z6022⟩,⟨(R u27 Z1343 27),Z2660,Z3786,(R Z6434 u46 46)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z7758 u64 64) u128 128),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,(R u4 Z1836 4),(R u117 Z2844 117),(R (R Z4932 u15 15) u79 79)⟩,⟨(R u45 Z619 45),Z2047,Z3060,Z5386⟩,⟨(R u86 Z1125 86),(R (R Z2400 u78 78) u106 106),Z3495,Z6150⟩,⟨Z1498,Z2709,Z3859,(R (R Z6529 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R u53 (R u45 Z1885 45) 53),(R Z2910 u128 128),(R (R Z4993 u15 15) u79 79)⟩,⟨(R (R Z885 u2 2) u22 22),Z2080,(R u121 (R u117 Z3149 117) 121),Z5675⟩,⟨Z1182,Z2484,Z3641,(R Z6218 u46 46)⟩,⟨Z1568,(R u53 Z2732 53),(R (R (R (R Z4734 u14 14) u15 15) u78 78) u79 79),(R Z6658 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z6719,(R u4 Z155 4),(R u4 Z155 4)⟩,(R u65 Z1689 65),(R u53 Z2759 53),(R (R Z4820 u14 14) u78 78)⟩,⟨Z436,Z1974,(R u57 Z2951 57),(R (R Z5042 u15 15) u79 79)⟩,⟨(R u4 Z989 4),Z2242,Z3319,Z5958⟩,⟨(R Z1282 u91 91),Z2581,Z3739,Z6350⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z208 65),(R u65 Z208 65)⟩,(R Z1789 u3 3),(R u53 Z2810 53),(R (R Z4892 u14 14) u78 78)⟩,⟨(R u4 Z563 4),Z2025,(R u57 Z3010 57),Z5259⟩,⟨(R u117 Z1064 117),Z2293,Z3420,Z6078⟩,⟨(R u27 Z1358 27),Z2667,Z3823,(R (R Z6446 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u68 Z1851 68),(R u117 Z2848 117),(R (R Z4938 u15 15) u79 79)⟩,⟨Z758,Z2056,(R Z3075 u64 64),Z5408⟩,⟨Z1129,Z2444,Z3547,Z6162⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),Z2715,Z3868,(R (R Z6566 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R u117 Z1913 117),(R u121 Z2931 121),(R (R Z5000 u15 15) u79 79)⟩,⟨(R Z914 u66 66),(R u121 Z2125 121),(R (R (R Z3181 u46 46) u61 61) u64 64),Z5746⟩,⟨(R (R Z1208 u22 22) u32 32),Z2495,Z3674,(R (R Z6232 u64 64) u128 128)⟩,⟨(R u96 Z1588 96),(R u117 Z2738 117),(R (R (R (R Z4740 u14 14) u15 15) u78 78) u79 79),(R (R Z6670 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z6685 u64 64) u128 128),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u96 Z1637 96),(R u117 Z2743 117),(R (R (R (R Z4747 u14 14) u15 15) u78 78) u79 79)⟩,⟨(R u1 Z389 1),Z1954,(R u121 Z2936 121),(R (R Z5008 u15 15) u79 79)⟩,⟨(R (R Z967 u67 67) u91 91),Z2189,(R Z3208 u128 128),Z5808⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z2506 u128 128),Z3692,Z6302⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6934,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u42 Z1726 42),(R u117 (R u86 Z2783 86) 117),(R (R Z4848 u14 14) u78 78)⟩,⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R Z1998 u47 47),(R u57 (R u42 Z2956 42) 57),(R (R Z5047 u15 15) u79 79)⟩,⟨(R u68 Z1006 68),(R u42 Z2258 42),Z3353,Z5986⟩,⟨Z1326,Z2609,Z3762,(R Z6390 u47 47)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z7632 u64 64) u128 128),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,(R Z1816 u67 67),(R u53 Z2821 53),(R (R Z4897 u14 14) u78 78)⟩,⟨(R u68 Z583 68),Z2030,(R u121 Z3026 121),Z5284⟩,⟨(R u86 Z1110 86),(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z3430,Z6102⟩,⟨(R u96 Z1433 96),Z2681,Z3833,Z6486⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u68 Z1860 68),Z2882,(R (R Z4968 u15 15) u79 79)⟩,⟨Z811,Z2071,(R Z3100 u128 128),Z5557⟩,⟨Z1158,(R (R Z2453 u79 79) u109 109),Z3593,Z6178⟩,⟨(R u86 Z1535 86),(R u53 Z2722 53),Z3877,(R (R Z6626 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1644 96),(R u117 Z2748 117),(R (R Z4782 u14 14) u78 78)⟩,⟨(R u65 Z415 65),Z1965,(R u121 Z2942 121),(R (R Z5023 u15 15) u79 79)⟩,⟨(R u4 Z976 4),Z2220,(R (R (R Z3234 u47 47) u61 61) u64 64),Z5855⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u57 (R u53 Z2525 53) 57),Z3713,Z6330⟩⟩,⟨⟨⟨Z175,(R (R Z7127 u64 64) u128 128),Z175,Z175⟩,(R Z1761 u66 66),(R u117 Z2787 117),(R (R Z4871 u14 14) u78 78)⟩,⟨Z546,Z2009,(R u121 Z2977 121),(R (R Z5052 u15 15) u79 79)⟩,⟨(R u68 Z1013 68),Z2278,Z3373,Z6006⟩,⟨Z1337,Z2635,Z3780,Z6406⟩⟩,⟨⟨⟨Z291,(R (R Z7726 u64 64) u128 128),Z291,Z291⟩,(R u4 Z1831 4),(R u117 Z2835 117),(R (R Z4926 u15 15) u79 79)⟩,⟨(R u68 Z590 68),Z2040,(R u121 Z3037 121),Z5358⟩,⟨(R u86 Z1116 86),(R (R (R Z2397 u78 78) u106 106) u109 109),Z3472,Z6122⟩,⟨(R Z1469 u61 61),Z2703,Z3840,Z6514⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1871,(R Z2907 u128 128),(R (R Z4976 u15 15) u79 79)⟩,⟨(R u65 Z840 65),Z2077,(R Z3104 u128 128),Z5579⟩,⟨Z1177,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3613,Z6210⟩,⟨Z1553,(R u53 Z2728 53),Z3882,Z6646⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u4 Z152 4),(R u4 Z152 4)⟩,(R (R u96 Z1657 96) u128 128),(R u53 Z2754 53),(R (R Z4795 u14 14) u78 78)⟩,⟨(R u65 Z424 65),Z1971,(R u57 Z2947 57),(R (R Z5039 u15 15) u79 79)⟩,⟨(R u4 Z984 4),Z2238,(R Z3260 u128 128),Z5868⟩,⟨(R u121 Z1268 121),(R u121 (R u117 Z2551 117) 121),Z3733,(R (R Z6345 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1765,(R u53 Z2807 53),(R (R Z4889 u14 14) u78 78)⟩,⟨(R u4 Z557 4),Z2014,(R u57 Z3001 57),(R (R Z5056 u15 15) u79 79)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z2290 u106 106),Z3413,(R (R Z6026 u64 64) u128 128)⟩,⟨(R u27 Z1344 27),Z2661,Z3789,(R Z6438 u47 47)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z7762 u64 64) u128 128),(R Z330 u67 67),(R Z330 u67 67)⟩,(R u4 Z1837 4),(R u117 Z2845 117),(R (R Z4933 u15 15) u79 79)⟩,⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z2050,Z3072,Z5388⟩,⟨(R u86 Z1126 86),Z2432,Z3500,(R Z6153 u46 46)⟩,⟨Z1499,Z2710,Z3860,(R (R Z6530 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R u53 (R u45 Z1888 45) 53),(R Z2911 u128 128),(R (R Z4995 u15 15) u79 79)⟩,⟨(R (R Z887 u2 2) u22 22),Z2081,Z3158,Z5700⟩,⟨Z1189,Z2485,Z3647,Z6226⟩,⟨(R u27 Z1571 27),(R u53 Z2735 53),(R (R (R (R Z4735 u14 14) u15 15) u78 78) u79 79),(R Z6662 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6781,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,(R u65 Z1694 65),(R u53 Z2761 53),(R (R Z4822 u14 14) u78 78)⟩,⟨(R (R Z461 u2 2) u14 14),Z1975,(R u57 (R u42 Z2952 42) 57),(R (R Z5043 u15 15) u79 79)⟩,⟨(R u4 Z990 4),(R u42 Z2243 42),Z3331,Z5962⟩,⟨Z1288,Z2582,Z3756,Z6354⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1808,(R u53 Z2817 53),(R (R Z4893 u14 14) u78 78)⟩,⟨(R u4 Z564 4),Z2026,(R u57 (R u27 Z3012 27) 57),Z5263⟩,⟨(R u117 Z1065 117),(R Z2294 u106 106),Z3422,(R Z6086 u46 46)⟩,⟨(R u27 Z1363 27),Z2668,Z3827,Z6450⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u68 Z1853 68),Z2859,(R (R Z4946 u15 15) u79 79)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z2058,(R Z3078 u64 64),Z5530⟩,⟨Z1135,(R Z2448 u109 109),Z3550,(R (R Z6165 u64 64) u128 128)⟩,⟨(R u96 Z1527 96),Z2716,Z3873,Z6578⟩⟩,⟨⟨(R u68 Z377 68),(R Z1919 u109 109),(R u121 Z2932 121),(R (R Z5001 u15 15) u79 79)⟩,⟨(R u27 Z935 27),(R u42 Z2151 42),(R (R (R Z3182 u46 46) u61 61) u64 64),Z5749⟩,⟨(R u86 Z1211 86),Z2498,Z3675,Z6270⟩,⟨Z1594,(R u117 Z2739 117),(R (R (R (R Z4742 u14 14) u15 15) u78 78) u79 79),(R Z6673 u46 46)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13665 ok13665)
