import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39417 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1139548161054572732) (lf 14765096972) (lf 90117)) (node (lf 105014032031887) (lf 12483338298) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 1116979577060278302) (lf 1531963) (lf 1531963)) (node (lf 6510305311) (lf 1144040757645852756) (lf 6510305311) (lf 6510305311))) (node (node (lf 1812045835) (lf 3522861) (lf 87970862596116) (lf 1812045835)) (node (lf 8486285992611741450374) (lf 1117005966212005966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 9298122879135705120814) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 1022405085873045518) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 3408231) (lf 90170288537626) (lf 1543675923)) (node (lf 6936768500368374268044) (lf 927828389891653660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 9371909862027747311674) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 1022408385884373028) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563942553) (lf 123154228576284) (lf 14765293604) (lf 14563942553)) (node (lf 1532083) (lf 131948912263196) (lf 1532083) (lf 1532083)) (node (lf 117661905731730) (lf 136354877866086) (lf 117661905731730) (lf 117661905731730)) (node (lf 1859795) (lf 2056412) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204363) (lf 3514795) (lf 6051252710184853962766) (lf 1204363)) (node (lf 123705863954585) (lf 1089620) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911276699) (lf 9372062969021915398174) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523472927) (lf 9372026971011221946454) (lf 8523472927) (lf 8523472927))) (node (node (lf 80999653353768227677749252) (lf 3359035) (lf 990895282047123476) (lf 80999653353768227677749252)) (node (lf 11879653541) (lf 117656804606038) (lf 11879653541) (lf 11879653541)) (node (lf 125907840344261) (lf 126455917625396) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803301) (lf 1130511268542185492) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 29139004465171) (lf 3482023) (lf 14765211674) (lf 29139004465171)) (node (lf 97318524510351) (lf 963865983540641820) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832738501) (lf 138552156323916) (lf 14832738501) (lf 14832738501)) (node (lf 7584210991) (lf 1044959919260631078) (lf 7584210991) (lf 7584210991))) (node (node (lf 86871821664394) (lf 1008893187010068510) (lf 103365904662576) (lf 86871821664394)) (node (lf 103916265447603) (lf 94568603549726) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 1035940071327088716) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114405) (lf 990873291277369356) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 122887) (lf 3178773) (lf 104463134605326) (lf 122887)) (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 138550008840236) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731139018789) (lf 8855473106447699329120) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370651179753903570950) (lf 3342663) (lf 7010456384819777716246) (lf 81605370651179753903570950)) (node (lf 11745452195) (lf 125353386082394) (lf 11745452195) (lf 11745452195)) (node (lf 127007486173379) (lf 1116991671688183860) (lf 127007486173379) (lf 127007486173379)) (node (lf 892971) (lf 1044959918186889238) (lf 892971) (lf 892971))) (node (node (lf 84023517438318590189256710) (lf 3375485) (lf 990893083829141536) (lf 84023517438318590189256710)) (node (lf 8781505959783715618958) (lf 14362001436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 15435874388) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 124809335210040) (lf 16040714415) (lf 16040714415))) (node (node (lf 10478020867438799962124) (lf 94563637493765) (lf 104466221613116) (lf 10478020867438799962124)) (node (lf 9002857885867424759956) (lf 112160789856286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865737) (lf 8265105228598277226574) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164280) (lf 6936696424625011425292) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1253511) (lf 3178785) (lf 6789095454835348815892) (lf 1253511)) (node (lf 8412526037914533249156) (lf 112159112249420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216607263) (lf 123156980039726) (lf 69823216607263) (lf 69823216607263)) (node (lf 65428391796839) (lf 1022408384273760268) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 2214731791) (lf 3277145) (lf 990896381692985366) (lf 2214731791)) (node (lf 97318390292645) (lf 1080989263820882020) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270279) (lf 126456320278586) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 15234973722) (lf 1958059) (lf 1958059))) (node (node (lf 3825410071) (lf 86870478536732) (lf 8560181050895361425440) (lf 3825410071)) (node (lf 1080961229026328744) (lf 1144027563506122780) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16175079625) (lf 16107044954) (lf 16175079625) (lf 16175079625)) (node (lf 958547) (lf 124809335308356) (lf 958547) (lf 958547))) (node (node (lf 2080595991) (lf 12080685108) (lf 14765555780) (lf 2080595991)) (node (lf 104465551376534) (lf 7896134291938117009438) (lf 104465551376534) (lf 104465551376534)) (node (lf 1117012018962432152) (lf 9372062995410194464846) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007707) (lf 101164465455116) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 548875) (lf 14093884496544902529086) (lf 990873291411587086) (lf 548875)) (node (lf 855771900802187414) (lf 102260219002885) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638576115739) (lf 9150593953745941037086) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523620431) (lf 1144050653250650196) (lf 8523620431) (lf 8523620431))) (node (node (lf 11476770955) (lf 3260721) (lf 90169885884436) (lf 11476770955)) (node (lf 3825541159) (lf 117656670355540) (lf 3825541159) (lf 3825541159)) (node (lf 8338874188302428700867) (lf 1144009971320176686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227497) (lf 15234875406) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812127763) (lf 3211625) (lf 6936804518712649908250) (lf 1812127763)) (node (lf 8707709974640019669132) (lf 1026907583170199580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197963) (lf 9372026955618059157562) (lf 13893197963) (lf 13893197963)) (node (lf 16175177933) (lf 1022424878559035428) (lf 16175177933) (lf 16175177933))) (node (node (lf 32437673631771) (lf 837756401035460638) (lf 8560081975002093977638) (lf 32437673631771)) (node (lf 12550824083) (lf 1144037459110920220) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 138554572243056) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 5903597691702104670220) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3227913) (lf 7010483402019495477262) (lf 1597587)) (node (lf 123156108132504) (lf 14362402902) (lf 123156108132504) (lf 123156108132504)) (node (lf 9224227824150619963546) (lf 98967589650476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961569) (lf 1144037459110920282) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 95117487743115) (lf 3506491) (lf 990896381558767636) (lf 95117487743115)) (node (lf 15637815465) (lf 1026938371845161046) (lf 15637815465) (lf 15637815465)) (node (lf 1026932878448541828) (lf 139650057355316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835899561) (lf 1044959918052671508) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801187861) (lf 3424627) (lf 7010501426313609642016) (lf 46732801187861)) (node (lf 105015240155279) (lf 98962086723612) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480269) (lf 13825163342) (lf 15906480269) (lf 15906480269)) (node (lf 8523735119) (lf 1022420481317765168) (lf 8523735119) (lf 8523735119))) (node (node (lf 837756402512576650) (lf 1080950781048127518) (lf 8560172052492199690288) (lf 837756402512576650)) (node (lf 103915996995733) (lf 9297942726354516951070) (lf 103915996995733) (lf 103915996995733)) (node (lf 118761685926038) (lf 8486529206778466173004) (lf 118761685926038) (lf 118761685926038)) (node (lf 16443547829) (lf 990874390789013516) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1171591) (lf 3162391) (lf 118756785979406) (lf 1171591)) (node (lf 88253503491431971867082756) (lf 16643981317) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 963864884029325356) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 9372081019704308629600) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 113810124972175) (lf 3490125) (lf 6936696430122569564182) (lf 113810124972175)) (node (lf 12550758539) (lf 136348368306266) (lf 12550758539) (lf 12550758539)) (node (lf 8486430125394151096454) (lf 9150611980239078457396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 1130491477735243802) (lf 811083) (lf 811083))) (node (node (lf 118207768879251) (lf 3473789) (lf 7969840204539308245024) (lf 118207768879251)) (node (lf 62125695688745) (lf 15435874332) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174932173) (lf 17046683732) (lf 16174932173) (lf 16174932173)) (node (lf 13577312605488510992432) (lf 16845832248) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 18144022454295) (lf 1026915281966759980) (lf 108864268189756) (lf 18144022454295)) (node (lf 12819308723) (lf 10603937822) (lf 12819308723) (lf 12819308723)) (node (lf 103972048137830297584074776) (lf 9371909873022863589454) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641238745) (lf 87970325725196) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1253509) (lf 3178789) (lf 990876590349172756) (lf 1253509)) (node (lf 56628003282983) (lf 1035940073407561804) (lf 56628003282983) (lf 56628003282983)) (node (lf 105015911243935) (lf 136351119769646) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214755541699262988326) (lf 1022420478901846028) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288604689) (lf 3440987) (lf 118757322850326) (lf 3288604689)) (node (lf 95119232770189) (lf 1080990363332509798) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012101) (lf 139650460008506) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 1022413883174158368) (lf 2056363) (lf 2056363))) (node (node (lf 5972893717) (lf 229381) (lf 14765260832) (lf 5972893717)) (node (lf 1080961228892078224) (lf 125351037141020) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080977173958426768) (lf 125359358771296) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 974899) (lf 1022435875957178438) (lf 974899) (lf 974899))) (node (node (lf 34636696838159) (lf 98961684070405) (lf 127556637229126) (lf 34636696838159)) (node (lf 1405154423310975000) (lf 9298086841542593069086) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6107521051) (lf 1035945568885194836) (lf 6107521051) (lf 6107521051)) (node (lf 2056379) (lf 990895281510252556) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204511707326) (lf 6936651389728249266190) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 1008908580038639674) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550600218) (lf 9150611968144450551838) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523571287) (lf 1035945568885227606) (lf 8523571287) (lf 8523571287))) (node (node (lf 13624270987) (lf 3375413) (lf 990888684977258516) (lf 13624270987)) (node (lf 7046766629) (lf 123154228576340) (lf 7046766629) (lf 7046766629)) (node (lf 46734412161093) (lf 102266661453876) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 1022405086275698708) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161191059) (lf 3457387) (lf 7969840201240773361690) (lf 14161191059)) (node (lf 26941189316623) (lf 1134993975837704220) (lf 26941189316623) (lf 26941189316623)) (node (lf 1495237412451287052) (lf 13690896460) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676909) (lf 124809335046180) (lf 15906676909) (lf 15906676909))) (node (node (lf 50029859659787) (lf 10603446279) (lf 103365233573926) (lf 50029859659787)) (node (lf 33538930286629) (lf 1144039658134208540) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 139654889193596) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131061) (lf 78074720927756) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 106501) (lf 3195149) (lf 990883187016384526) (lf 106501)) (node (lf 1335331) (lf 15033475168) (lf 1335331) (lf 1335331)) (node (lf 33539064504365) (lf 11543412780) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 1144040757645852762) (lf 827491) (lf 827491))) (node (node (lf 918813498284261508) (lf 3195205) (lf 107762072190996) (lf 918813498284261508)) (node (lf 3959791659) (lf 1080981567373705302) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 963869282075836468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063144) (lf 1022405086409916438) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 83418980840616371656237060) (lf 3252619) (lf 91270202834976) (lf 83418980840616371656237060)) (node (lf 105015105904783) (lf 927843783054671900) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 131955220676686) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 124809335144496) (lf 17114734831) (lf 17114734831))) (node (node (lf 15944730714125) (lf 1144001175697211422) (lf 118759067680816) (lf 15944730714125)) (node (lf 134702859493557) (lf 8486313008707584557086) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 9298194953222417596492) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 6936669403027247153164) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 139271) (lf 3293463) (lf 5682272796012252938260) (lf 139271)) (node (lf 125905424130211) (lf 16912539772) (lf 125905424130211) (lf 125905424130211)) (node (lf 138551150198964) (lf 98967723868206) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108474179749) (lf 9372081023002843512934) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113811198828687) (lf 3424597) (lf 87970996813846) (lf 113811198828687)) (node (lf 33538393350181) (lf 139647037456474) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 9372062981116543303732) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1022418280818081818) (lf 1958125) (lf 1958125))) (node (node (lf 10671546515) (lf 3383707) (lf 7231979448788838760480) (lf 10671546515)) (node (lf 11216124826914660876304) (lf 17046683676) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16175079631) (lf 126458199326806) (lf 16175079631) (lf 16175079631)) (node (lf 16175194289) (lf 1044959920737026108) (lf 16175194289) (lf 16175194289))) (node (node (lf 18144022421519) (lf 11677319175) (lf 127555966140476) (lf 18144022421519)) (node (lf 12416508055) (lf 131951999451166) (lf 12416508055) (lf 12416508055)) (node (lf 123709622509721) (lf 1135020364117262414) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905574121688) (lf 6936723446222775697420) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1384593) (lf 3211559) (lf 6493974571253223391252) (lf 1384593)) (node (lf 10847144907794660253702) (lf 963883579015348302) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17114325167) (lf 8486421103894734667822) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 120955675107340) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187983) (lf 3318163) (lf 6493974574551758274586) (lf 1187983)) (node (lf 130304007577765) (lf 1144040758250029158) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 927843783860142138) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 1022424878290599968) (lf 7584194661) (lf 7584194661))) (node (node (lf 10268893333) (lf 113258623778844) (lf 96768029491236) (lf 10268893333)) (node (lf 3557187603) (lf 139646433132572) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 138553498501216) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 120960775381080) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357615255) (lf 98964972716084) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622761) (lf 1144001175227105310) (lf 12416622761) (lf 12416622761)) (node (lf 15034196172) (lf 136347495645268) (lf 15034196172) (lf 15034196172)) (node (lf 1711436586065756220) (lf 990896381021896716) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 5903651735997144842254) (lf 1597573)) (node (lf 10625473221738958618640) (lf 13691297868) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105016045559979) (lf 9371981904228622581790) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523571231) (lf 9371954913417183887446) (lf 8523571231) (lf 8523571231))) (node (node (lf 1155085) (lf 3211577) (lf 101165002326036) (lf 1155085)) (node (lf 11342766245) (lf 136347495596039) (lf 11342766245) (lf 11342766245)) (node (lf 97926090784102505085681668) (lf 117659824472116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803303) (lf 846758100450377748) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013756563) (lf 3375473) (lf 104463939911706) (lf 12013756563)) (node (lf 91277957943850287122169870) (lf 94563637493788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980293) (lf 125358016593996) (lf 13758980293) (lf 13758980293)) (node (lf 1957999) (lf 1130506871703568422) (lf 1957999) (lf 1957999))) (node (node (lf 85232590831888008332066826) (lf 86870344761374) (lf 14765309990) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 1117024657037197340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 8412679180088710447180) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 6493920523659648335884) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1155205) (lf 3211535) (lf 101164599672846) (lf 1155205)) (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 125355869110316) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859779) (lf 1144052852273938522) (lf 1859779) (lf 1859779))) (node (node (lf 1171471) (lf 3211591) (lf 1044956069761974292) (lf 1171471)) (node (lf 11745468587) (lf 1144031962022789206) (lf 11745468587) (lf 11745468587)) (node (lf 118211393167559) (lf 1144013269855010868) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052578913616040) (lf 1022425977131155478) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 98966046916740) (lf 3449251) (lf 990888685782564896) (lf 98966046916740)) (node (lf 7010555477762724118670) (lf 1144016568389681180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040714439) (lf 14362001492) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 15235153968) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477269) (lf 11543814188) (lf 108863999754296) (lf 33537319477269)) (node (lf 134702859460757) (lf 8412553054010376405022) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348809) (lf 9372081008709192351820) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440295513) (lf 84671790792716) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 598057) (lf 3375389) (lf 990874391325884436) (lf 598057)) (node (lf 125906229469349) (lf 17046757502) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 113261375242286) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 1022399588180606988) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7600842271574581174406) (lf 3424599) (lf 96767089967126) (lf 7600842271574581174406)) (node (lf 90673421238059478307651620) (lf 1144037459580928096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 117660227125306) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 1022425977399590938) (lf 1941675) (lf 1941675))) (node (node (lf 7895918115861830975622) (lf 3506559) (lf 7305793446681575456800) (lf 7895918115861830975622)) (node (lf 132503030849681) (lf 1144026463994478620) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174915785) (lf 139652339056726) (lf 16174915785) (lf 16174915785)) (node (lf 16175145137) (lf 138003474792510) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214846479) (lf 1008901982968873006) (lf 8560181070686570725444) (lf 2214846479)) (node (lf 104465954128038) (lf 8412634118803669221406) (lf 104465954128038) (lf 104465954128038)) (node (lf 136904298930329) (lf 8486529207877977800782) (lf 136904298930329) (lf 136904298930329)) (node (lf 136904768684216) (lf 7305703363693911605260) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1646761) (lf 3375405) (lf 7231844334202947633172) (lf 1646761)) (node (lf 11745419427) (lf 1008919575289135182) (lf 11745419427) (lf 11745419427)) (node (lf 1597507) (lf 9298086850338686091310) (lf 1597507) (lf 1597507)) (node (lf 1044962122311188646) (lf 16845471756) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 11879587985) (lf 3424613) (lf 990879889286758426) (lf 11879587985)) (node (lf 103915460010125) (lf 1144052852743716988) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 963872580879171642) (lf 5167996939) (lf 5167996939)) (node (lf 8389501029) (lf 138003474546720) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780629) (lf 117656804573212) (lf 103365099356196) (lf 10805780629)) (node (lf 1482931) (lf 1144031961552699420) (lf 1482931) (lf 1482931)) (node (lf 5704933395) (lf 136354743648356) (lf 5704933395) (lf 5704933395)) (node (lf 2007219) (lf 16846094424) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282391) (lf 1035926879268028468) (lf 105014166282391) (lf 105014166282391)) (node (lf 16711622809) (lf 9371909846634584522782) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295948) (lf 1080989262411497556) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104664395965) (lf 107761535320076) (lf 139104664395965) (lf 139104664395965)))))) (node (node (node (node (node (lf 90119) (lf 1139548160517701820) (lf 127552744914956) (lf 90119)) (node (lf 105014031999119) (lf 12483354682) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638710399027) (lf 1134993975838195742) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510272591) (lf 1117024657037197396) (lf 6510272591) (lf 6510272591))) (node (node (lf 1812062219) (lf 3457327) (lf 6493992585651732906004) (lf 1812062219)) (node (lf 1384489) (lf 1135020364721520718) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 9371909855430677545006) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1130491476929937422) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3424615) (lf 7969786158045244817434) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 963857187447488540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 1008908577555562554) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 1022413883442593828) (lf 7315497005) (lf 7315497005))) (node (node (lf 14564139161) (lf 138547391594524) (lf 127554355527716) (lf 14564139161)) (node (lf 1466531) (lf 136347495645212) (lf 1466531) (lf 1466531)) (node (lf 48933972369477) (lf 138553901154406) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859763) (lf 15571116136) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335435) (lf 3383707) (lf 6493974567954688507918) (lf 1335435)) (node (lf 123705863954577) (lf 688135) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911211163) (lf 9372080983420424912926) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 9372062999808240975958) (lf 1843297) (lf 1843297))) (node (node (lf 81000833945388945089052676) (lf 3391803) (lf 8560136008302017871892) (lf 81000833945388945089052676)) (node (lf 12416524453) (lf 1008923973201428566) (lf 12416524453) (lf 12416524453)) (node (lf 918844288368394372) (lf 131953475846196) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789388489) (lf 120956211978260) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46731190509587) (lf 3539313) (lf 127553684439066) (lf 46731190509587)) (node (lf 105015240155303) (lf 1026916379263352860) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758931085) (lf 139651667968076) (lf 13758931085) (lf 13758931085)) (node (lf 8523735143) (lf 15235072038) (lf 8523735143) (lf 8523735143))) (node (node (lf 102265185853586) (lf 1026907585385365534) (lf 990896383437815856) (lf 102265185853586)) (node (lf 101716973740197) (lf 8412490003615593103390) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1080976068271882316) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 8559955859918876213260) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 188423) (lf 3195157) (lf 107761669537806) (lf 188423)) (node (lf 55528894275619) (lf 16107044869) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570745373) (lf 139649520484396) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930162274341) (lf 9150621011627589025888) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 81605370723237347941498886) (lf 3375437) (lf 990876590483390486) (lf 81605370723237347941498886)) (node (lf 12550791339) (lf 126452763508826) (lf 12550791339) (lf 12550791339)) (node (lf 127008023044291) (lf 1144013269855060020) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 15234940950) (lf 909411) (lf 909411))) (node (node (lf 10256777027746147745798) (lf 3391869) (lf 101165807632416) (lf 10256777027746147745798)) (node (lf 8781505959233624260750) (lf 737308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071970524325265550) (lf 16107044948) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9372026984762097385646) (lf 138003474743352) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10478020865789331144716) (lf 94566926155820) (lf 990899682778054716) (lf 10478020865789331144716)) (node (lf 9002839869819446395028) (lf 113260301500446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865689) (lf 8486466157483194499150) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466033208) (lf 7010483400919983849484) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1384583) (lf 3211553) (lf 6936669407425293664276) (lf 1384583)) (node (lf 8412526040113556504708) (lf 1008918475643289676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325103) (lf 125356003328046) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 792710506875322380) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473615) (lf 3342681) (lf 104463671476246) (lf 3288473615)) (node (lf 103915728511147) (lf 1117018059967332359) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012103) (lf 131953878499386) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 16845586458) (lf 1859787) (lf 1859787))) (node (node (lf 5972893719) (lf 98959536390149) (lf 108862389141536) (lf 5972893719)) (node (lf 8855234388183685070992) (lf 117653516222492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16175079569) (lf 16643981402) (lf 16175079569) (lf 16175079569)) (node (lf 958515) (lf 1044959921273897028) (lf 958515) (lf 958515))) (node (node (lf 34636696870927) (lf 12080701492) (lf 127556503011396) (lf 34636696870927)) (node (lf 1515577) (lf 8265069173412979130398) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843141784) (lf 9372081009808703979598) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007675) (lf 7010609501709550452748) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 286739) (lf 17114808558) (lf 81373390077966) (lf 286739)) (node (lf 855771900802187406) (lf 102263507550266) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 32439015923739) (lf 9298167906335885885470) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510207007) (lf 1144052852273938516) (lf 6510207007) (lf 6510207007))) (node (node (lf 13624254603) (lf 3309873) (lf 6936723450620822208532) (lf 13624254603)) (node (lf 7046766631) (lf 117656804573268) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 8855473078959908634670) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 16845488142) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 3228009) (lf 990893083426488346) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 1035914782559158300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 927853687049044106) (lf 9372062984415078187066) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 1130511269615927332) (lf 16175177901) (lf 16175177901))) (node (node (lf 50029859676187) (lf 837756401169678366) (lf 96768163708966) (lf 50029859676187)) (node (lf 1482805) (lf 1035953265466703900) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 139654083887216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389599349) (lf 6051171644292049518604) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597603) (lf 3260681) (lf 990879888481452046) (lf 1597603)) (node (lf 123156108132496) (lf 737285) (lf 123156108132496) (lf 123156108132496)) (node (lf 9224218816401005428890) (lf 102266124582956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101304993) (lf 1035953265466703962) (lf 15101304993) (lf 15101304993))) (node (node (lf 112711552835723) (lf 3522875) (lf 8560145015501272629268) (lf 112711552835723)) (node (lf 15637881001) (lf 1035945570965700694) (lf 15637881001) (lf 15637881001)) (node (lf 1026932878649892996) (lf 9371864822732938641460) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803273) (lf 15234924564) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83417800140907063963435012) (lf 3473779) (lf 990882088712699936) (lf 83417800140907063963435012)) (node (lf 131404458762415) (lf 1026919677798285340) (lf 131404458762415) (lf 131404458762415)) (node (lf 121509793800333) (lf 123159127523406) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 1022424879364341808) (lf 8523735087) (lf 8523735087))) (node (node (lf 18143888236565) (lf 1116979577932939294) (lf 107763951239216) (lf 18143888236565)) (node (lf 99517816152213) (lf 9371729702649489375262) (lf 99517816152213) (lf 99517816152213)) (node (lf 972895731106496662) (lf 9150611993433217990732) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523817079) (lf 82472767504396) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1237127) (lf 3211543) (lf 1044956069359321102) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 9298122878036193493036) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132901) (lf 9298240002412830916708) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 113811198713999) (lf 3539277) (lf 7010483406417541988374) (lf 113811198713999)) (node (lf 6862972516324592599178) (lf 136348502523994) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466154191170060422) (lf 9371972909123995729972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 1022407285701640218) (lf 811051) (lf 811051))) (node (node (lf 10671562903) (lf 3506557) (lf 990895282852429856) (lf 10671562903)) (node (lf 62125695688721) (lf 16107044892) (lf 62125695688721) (lf 62125695688721)) (node (lf 13893214353) (lf 14362034262) (lf 13893214353) (lf 13893214353)) (node (lf 1657386792662171696) (lf 1130512370738184252) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 18144022454287) (lf 1144008872278605868) (lf 990910677894496316) (lf 18144022454287)) (node (lf 12416606359) (lf 123155906297886) (lf 12416606359) (lf 12416606359)) (node (lf 103972048137830297449857048) (lf 1008919572671840334) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905641238713) (lf 6789140486433576091660) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1384581) (lf 3195173) (lf 8559982885914686996500) (lf 1384581)) (node (lf 10846892702916925472774) (lf 1144026464464650316) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 140200551866543) (lf 138550143057966) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 1022421578413490188) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9731956877) (lf 3473755) (lf 14765178902) (lf 9731956877)) (node (lf 103915460059277) (lf 1135033558861054054) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777865) (lf 8412634134196832010298) (lf 1777865) (lf 1777865)) (node (lf 1663147) (lf 1022418281220735008) (lf 1663147) (lf 1663147))) (node (node (lf 3825475609) (lf 1089564) (lf 127554087092256) (lf 3825475609)) (node (lf 1466419) (lf 126450682986524) (lf 1466419) (lf 1466419)) (node (lf 1080987069697327248) (lf 126458870415456) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 811091) (lf 124809335324742) (lf 811091) (lf 811091))) (node (node (lf 2080563215) (lf 98964972666932) (lf 1044956074325377112) (lf 2080563215)) (node (lf 11511308765289616048152) (lf 9371873817837565493278) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696388194831515674) (lf 1080981565829988436) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072701) (lf 8560136003903971360780) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 7010438366023221690382) (lf 1138821)) (node (lf 18144022470673) (lf 1026922978548154426) (lf 18144022470673) (lf 18144022470673)) (node (lf 94905178115550791936065562) (lf 9371972897029367824414) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107619359) (lf 1135024762163773526) (lf 6107619359) (lf 6107619359))) (node (node (lf 11476885643) (lf 3424565) (lf 96766955749396) (lf 11476885643)) (node (lf 3825606697) (lf 125353251864660) (lf 3825606697) (lf 3825606697)) (node (lf 55530505183301) (lf 112162266251316) (lf 55530505183301) (lf 55530505183301)) (node (lf 108807751488355205353373736) (lf 1022407285298987028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403111059) (lf 3506539) (lf 990895282449776666) (lf 10403111059)) (node (lf 34637904994319) (lf 1144001175226662940) (lf 34637904994319) (lf 34637904994319)) (node (lf 1495254455082893324) (lf 117661435084876) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16980484301) (lf 1044959919126413348) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738740763) (lf 10604306462) (lf 990896382766727206) (lf 50031738740763)) (node (lf 33538930286613) (lf 1080990361923141660) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401671) (lf 9298086866831360507980) (lf 5973401671) (lf 5973401671)) (node (lf 8389566565) (lf 5682263784414951669772) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 172037) (lf 3244301) (lf 91268994875406) (lf 172037)) (node (lf 2617548835) (lf 15033171975) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504349) (lf 117659287601196) (lf 33539064504349) (lf 33539064504349)) (node (lf 843875) (lf 1135039055815114842) (lf 843875) (lf 843875))) (node (node (lf 7527046280383705464964) (lf 3227973) (lf 108861583835156) (lf 7527046280383705464964)) (node (lf 3959808043) (lf 1117010364258517078) (lf 3959808043) (lf 3959808043)) (node (lf 98531217785703672605851654) (lf 98962086985780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 1022407285433204758) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 3375481) (lf 6936768493214165762080) (lf 810731505810817156)) (node (lf 105015105872015) (lf 102260219002908) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302181903) (lf 136353267253326) (lf 5302181903) (lf 5302181903)) (node (lf 16175194319) (lf 138003474677808) (lf 16175194319) (lf 16175194319))) (node (node (lf 33537051025429) (lf 1144001175831429150) (lf 14765391920) (lf 33537051025429)) (node (lf 101716973625493) (lf 9371756724247253647390) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 9371981929517390020684) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 7010456379322219577356) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 204817) (lf 3326231) (lf 5903633724897170210836) (lf 204817)) (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (node (lf 138551150198956) (lf 102266258800686) (lf 138551150198956) (lf 138551150198956)) (node (lf 134705543946405) (lf 9372081028500401651824) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 6420178585566483398790) (lf 3473749) (lf 90170020102166) (lf 6420178585566483398790)) (node (lf 26941055082509) (lf 1026943869269082208) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 112162668904506) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 846761398985261082) (lf 1941731) (lf 1941731))) (node (node (lf 118208171532435) (lf 3408255) (lf 990896382364074016) (lf 118208171532435)) (node (lf 97318524526761) (lf 112155823800348) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101190289) (lf 131955757547606) (lf 15101190289) (lf 15101190289)) (node (lf 16175177961) (lf 1130531062436134972) (lf 16175177961) (lf 16175177961))) (node (node (lf 34636831121431) (lf 11678048302) (lf 108864402407486) (lf 34636831121431)) (node (lf 12819259543) (lf 136350046027806) (lf 12819259543) (lf 12819259543)) (node (lf 136903762043081) (lf 1144027563506221134) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905574121656) (lf 91268860657676) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1646737) (lf 3227943) (lf 6789122476433113088020) (lf 1646737)) (node (lf 11342766243) (lf 113258623877198) (lf 11342766243) (lf 11342766243)) (node (lf 17114325151) (lf 9298077843139431333934) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 124809334849548) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 3514795) (lf 6789122479731647971354) (lf 10805715085)) (node (lf 103915728511117) (lf 1144046255673950320) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 8412643141396086767674) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 1022425977802244128) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805780631) (lf 5637373957) (lf 990893084097576996) (lf 10805780631)) (node (lf 3959840803) (lf 117653784674332) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 139653010145376) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 124809335472216) (lf 2056437) (lf 2056437))) (node (node (lf 88521357615247) (lf 1008905281503756340) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622745) (lf 963857187716382750) (lf 12416622745) (lf 12416622745)) (node (lf 16913268957) (lf 139646433181780) (lf 16913268957) (lf 16913268957)) (node (lf 1711436586065690684) (lf 8560145011103226118156) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 7010456380421731205134) (lf 1138823)) (node (lf 87046200935750735069642768) (lf 13825515598) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105016045559963) (lf 9298239963929923944478) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523538511) (lf 8486529212276024311894) (lf 8523538511) (lf 8523538511))) (node (node (lf 42333143932939) (lf 3227961) (lf 7010609506107596963860) (lf 42333143932939)) (node (lf 11879653543) (lf 139646903238740) (lf 11879653543) (lf 11879653543)) (node (lf 97926681079912863791333380) (lf 12080332852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404841) (lf 1022420479438716948) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161240211) (lf 3408241) (lf 990899680496353306) (lf 14161240211)) (node (lf 91277957943849737030778894) (lf 1035922479140667420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832738507) (lf 126457528238156) (lf 14832738507) (lf 14832738507)) (node (lf 7584211047) (lf 1022424878693253158) (lf 7584211047) (lf 7584211047))) (node (node (lf 102815008776339) (lf 963857190736281630) (lf 8560118009296671146032) (lf 102815008776339)) (node (lf 93091568025198314593337364) (lf 1144046255204073500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839052823) (lf 8486466156383682871372) (lf 5839052823) (lf 5839052823)) (node (lf 7852564533) (lf 6936642381429482881036) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1220741) (lf 3244303) (lf 990895281644470286) (lf 1220741)) (node (lf 12013838499) (lf 15301927012) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860061) (lf 126455380754476) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859747) (lf 8486529217773582450784) (lf 1859747) (lf 1859747))) (node (node (lf 43433863553039) (lf 3227975) (lf 14765162516) (lf 43433863553039)) (node (lf 11611234467) (lf 123154228576346) (lf 11611234467) (lf 11611234467)) (node (lf 127007486189767) (lf 963869282344288308) (lf 127007486189767) (lf 127007486189767)) (node (lf 909421) (lf 1022435872735952918) (lf 909421) (lf 909421))) (node (node (lf 98966248267908) (lf 3473785) (lf 96767761055776) (lf 98966248267908)) (node (lf 8781505959783715651750) (lf 13690830876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893165199) (lf 737364) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 11812167728) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537319477261) (lf 11543830572) (lf 1044956072177893432) (lf 33537319477261)) (node (lf 134702322458773) (lf 9150422816960100646942) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769431) (lf 963883575726997582) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440164409) (lf 6051252709085342334988) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 79791760605869320014184452) (lf 3440925) (lf 82473304375316) (lf 79791760605869320014184452)) (node (lf 125906229502117) (lf 927853682350473292) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576082975) (lf 11677630510) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003056068993060733092) (lf 1022401787203895308) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600842271574514024582) (lf 3178841) (lf 101165136543766) (lf 7600842271574514024582)) (node (lf 90673421184014633310388236) (lf 1144037459715145824) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047159881) (lf 12482986042) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 124809334964250) (lf 1958115) (lf 1958115))) (node (node (lf 1253401) (lf 98964972404743) (lf 990899680899006496) (lf 1253401)) (node (lf 132503030833321) (lf 963883575726948380) (lf 132503030833321) (lf 132503030833321)) (node (lf 16175079629) (lf 15033172058) (lf 16175079629) (lf 16175079629)) (node (lf 1085498367919587504) (lf 1044959920871243838) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 4228128799) (lf 1080959577141149742) (lf 108864805060676) (lf 4228128799)) (node (lf 104465954128022) (lf 9298077834343338311710) (lf 104465954128022) (lf 104465954128022)) (node (lf 1117015867454570696) (lf 9298194954321929224270) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056315) (lf 7969786150348663422988) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7379454317793767374980) (lf 3440941) (lf 7969714097152671875092) (lf 7379454317793767374980)) (node (lf 127005338427555) (lf 1026933973664432206) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 9371873826633658515502) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 1022399588314824718) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1319057) (lf 3457381) (lf 8560009910810986151962) (lf 1319057)) (node (lf 130304812884133) (lf 810734797835190300) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107553867) (lf 8265105217603160948794) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 1044959918857977888) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416393365) (lf 6040027141) (lf 104464611000356) (lf 12416393365)) (node (lf 12550840499) (lf 123151745499164) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 138553766936676) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 127558584336488) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282383) (lf 1116991671687872519) (lf 105014166282383) (lf 105014166282383)) (node (lf 136901614280873) (lf 1008893184392773662) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510305367) (lf 1117018059967332436) (lf 6510305367) (lf 6510305367)) (node (lf 139104127525053) (lf 108861046964236) (lf 139104127525053) (lf 139104127525053)))))) (node (node (node (node (node (lf 155659) (lf 9335178535360133824700) (lf 5682263785514463297550) (lf 155659)) (node (lf 7010483411371519295630) (lf 918836583665713157) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638710399003) (lf 1144001175227154462) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523620439) (lf 1144046255204073556) (lf 8523620439) (lf 8523620439))) (node (node (lf 9597722763) (lf 3211569) (lf 7010501419716539875348) (lf 9597722763)) (node (lf 2751782949) (lf 1144027563976278094) (lf 2751782949) (lf 2751782949)) (node (lf 14161600707) (lf 1080959575597465646) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 1022413881966198798) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3422724115) (lf 3457383) (lf 990888685379911706) (lf 3422724115)) (node (lf 8707655931444491223180) (lf 86867458637852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 1026922976333479994) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 1022418281489170468) (lf 16175177957) (lf 16175177957))) (node (node (lf 7969822190145161576596) (lf 139646903238684) (lf 6789194543922755797030) (lf 7969822190145161576596)) (node (lf 1466515) (lf 138546787336220) (lf 1466515) (lf 1466515)) (node (lf 48933972254741) (lf 139653412798566) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 16846225512) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597579) (lf 3178761) (lf 6789122473134578204686) (lf 1597579)) (node (lf 88521290481808) (lf 1106004) (lf 88521290481808) (lf 88521290481808)) (node (lf 9224227824150620029098) (lf 95669054717996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288929) (lf 9372081014206750490710) (lf 6510288929) (lf 6510288929))) (node (node (lf 81000834017446539126980612) (lf 3440955) (lf 103364025614356) (lf 81000834017446539126980612)) (node (lf 15637749925) (lf 1008923973335646294) (lf 15637749925) (lf 15637749925)) (node (lf 8412634141899923931268) (lf 136351522422836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388457) (lf 124809334915092) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 29139004497941) (lf 3359091) (lf 6789140497428692369440) (lf 29139004497941)) (node (lf 97318524477583) (lf 12080021532) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611405) (lf 13825114190) (lf 15906611405) (lf 15906611405)) (node (lf 7449927759) (lf 16845684774) (lf 7449927759) (lf 7449927759))) (node (node (lf 102265185853578) (lf 1026907585519583262) (lf 104465416306736) (lf 102265185853578)) (node (lf 101716973740181) (lf 9371720695450234617886) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 1144026463994593356) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 81373255860236) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 319495) (lf 3277077) (lf 990900779202691086) (lf 319495)) (node (lf 55528894308389) (lf 16107217008) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665325) (lf 927836087278747692) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280644) (lf 9150666047623862812768) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 96216999387275) (lf 3440973) (lf 84672461881366) (lf 96216999387275)) (node (lf 11745452171) (lf 131950321729626) (lf 11745452171) (lf 11745452171)) (node (lf 127008023109831) (lf 8486529193584326639668) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 16845553686) (lf 909387) (lf 909387))) (node (node (lf 10256777031044749778950) (lf 3416479) (lf 7010609512704666730528) (lf 10256777031044749778950)) (node (lf 1450033) (lf 15033171996) (lf 1450033) (lf 1450033)) (node (lf 13893214409) (lf 16643981396) (lf 13893214409) (lf 13893214409)) (node (lf 1974385) (lf 1044959920468590648) (lf 1974385) (lf 1974385))) (node (node (lf 10478020867438799912972) (lf 963864887183458348) (lf 107764756545596) (lf 10478020867438799912972)) (node (lf 9002857884217955877012) (lf 10603888670) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 9150548944137946316878) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 113643491687329514818043960) (lf 990879888347234316) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1646727) (lf 3244321) (lf 7010456383720266088468) (lf 1646727)) (node (lf 8412526040113757855876) (lf 1026932874152804428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325087) (lf 126455514972206) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798918) (lf 1022413881831981068) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731789) (lf 3359067) (lf 107762206408726) (lf 2214731789)) (node (lf 97318390292621) (lf 1144039658604183652) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646789) (lf 136351925076026) (lf 1646789) (lf 1646789)) (node (lf 1859755) (lf 1022407286104293408) (lf 1859755) (lf 1859755))) (node (node (lf 2214797333) (lf 102258473926661) (lf 990910676015448096) (lf 2214797333)) (node (lf 1080961229026328720) (lf 6040485916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080987069697327304) (lf 16912449626) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 974947) (lf 15235317828) (lf 974947) (lf 974947))) (node (node (lf 2080595983) (lf 918833288956182580) (lf 118760544075846) (lf 2080595983)) (node (lf 66524279119913) (lf 8486430102297896402974) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454455960) (lf 1008923970718318676) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2072827) (lf 7231970430594467725324) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 548883) (lf 140204511707326) (lf 5682272792713718054926) (lf 548883)) (node (lf 855771900802154638) (lf 963872583764852794) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94905178124558541550665770) (lf 9371954882630858309662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523620383) (lf 1008923970718351446) (lf 8523620383) (lf 8523620383))) (node (node (lf 10403045515) (lf 3195187) (lf 91269397528596) (lf 10403045515)) (node (lf 3288670245) (lf 6040485893) (lf 3288670245) (lf 3288670245)) (node (lf 55530505150531) (lf 9298194936729743179822) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500738601) (lf 693635713119502356) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403094675) (lf 3359083) (lf 101165404979226) (lf 10403094675)) (node (lf 1433647) (lf 1080950779503951900) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9372080998813587701818) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1022425978070679588) (lf 16980484325) (lf 16980484325))) (node (node (lf 50031738724379) (lf 10603446277) (lf 8560118003799113007142) (lf 50031738724379)) (node (lf 31339638579237) (lf 1080989262411497500) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486509076) (lf 138555109113976) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131109) (lf 6493893502061884063756) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 87970459942926) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 1089626) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9224227823600260169882) (lf 112161729380396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272225) (lf 1144039658134208602) (lf 15101272225) (lf 15101272225))) (node (node (lf 112711552868493) (lf 3350935) (lf 104463537258516) (lf 112711552868493)) (node (lf 1400875) (lf 1035945571099918422) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 7896134304032744914996) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 16845537300) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83418980732527781374738436) (lf 3506547) (lf 90170691190816) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 1144013269854748700) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629901) (lf 125358150811726) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 1022425978875985968) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143888236557) (lf 1116979578067157022) (lf 8560181059691454447664) (lf 18143888236557)) (node (lf 103916265447589) (lf 98966650126366) (lf 103916265447589) (lf 103916265447589)) (node (lf 118761685827734) (lf 9371972922318135263308) (lf 118761685827734) (lf 118761685827734)) (node (lf 8121147495) (lf 5903651734897633214476) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1368199) (lf 3227927) (lf 14765113358) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 16912449541) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 103916332548268) (lf 9371909854331165917228) (lf 103916332548268) (lf 103916332548268)) (node (lf 134705812644037) (lf 9372026978707803340900) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 96217938911371) (lf 3375445) (lf 7969714098252183502870) (lf 96217938911371)) (node (lf 1417261) (lf 138547391594586) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093574) (lf 9371981916323250487348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 1022408385213284378) (lf 614443) (lf 614443))) (node (node (lf 118208171548823) (lf 3539325) (lf 8560136014899087638560) (lf 118208171548823)) (node (lf 62125695672361) (lf 16643981340) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101190345) (lf 123159664394326) (lf 15101190345) (lf 15101190345)) (node (lf 16175194345) (lf 124809335242812) (lf 16175194345) (lf 16175194345))) (node (node (lf 34636831121435) (lf 11677319173) (lf 118759872987196) (lf 34636831121435)) (node (lf 12819308711) (lf 125354929586206) (lf 12819308711) (lf 12819308711)) (node (lf 123709622509769) (lf 1026933971449757774) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641107641) (lf 7010501415318493364236) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1646725) (lf 3309861) (lf 84672327663636) (lf 1646725)) (node (lf 88859811084653856798556166) (lf 113258623828046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866527) (lf 139649654702126) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777095) (lf 1130511268005314572) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715087) (lf 3490139) (lf 127553416003606) (lf 10805715087)) (node (lf 103915728511141) (lf 1135033558995271782) (lf 103915728511141) (lf 103915728511141)) (node (lf 1908937) (lf 9298077849736501100602) (lf 1908937) (lf 1908937)) (node (lf 9224444023323630321834) (lf 1022420480244023328) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972959257) (lf 1105948) (lf 6789194542823244169252) (lf 5972959257)) (node (lf 3959857203) (lf 131948912214044) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069697294480) (lf 131956428636256) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 811059) (lf 15235334214) (lf 811059) (lf 811059))) (node (node (lf 4228112407) (lf 98961684070407) (lf 14765719640) (lf 4228112407)) (node (lf 1405189058262794264) (lf 963857187447930910) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139103322218701) (lf 1144031961552699476) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711436586065756268) (lf 103363488743436) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 990874390923231246) (lf 1204357)) (node (lf 53328528793629) (lf 1026922978682372154) (lf 53328528793629) (lf 53328528793629)) (node (lf 94905178124557991190806554) (lf 9150620975343705309214) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523571279) (lf 1144031961552732246) (lf 8523571279) (lf 8523571279))) (node (node (lf 13624369291) (lf 3506485) (lf 6936804515414115024916) (lf 13624369291)) (node (lf 7046832169) (lf 126452763508820) (lf 7046832169) (lf 7046832169)) (node (lf 55531042054213) (lf 113261777895476) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789404901) (lf 1022413882368851988) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013723795) (lf 3539307) (lf 8560136011600552755226) (lf 12013723795)) (node (lf 61027123601455) (lf 810742494416699420) (lf 61027123601455) (lf 61027123601455)) (node (lf 12249124496039062568972) (lf 13690945612) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484269) (lf 15235055652) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707979) (lf 927828393583034398) (lf 104464745218086) (lf 50031738707979)) (node (lf 31339638464533) (lf 1117019159478976540) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986683991) (lf 9371873843126332932172) (lf 7986683991) (lf 7986683991)) (node (lf 8389566549) (lf 5903624713299868942348) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 303109) (lf 3260685) (lf 990888684574605326) (lf 303109)) (node (lf 3422855203) (lf 15033491552) (lf 3422855203) (lf 3422855203)) (node (lf 68723570860085) (lf 11543461932) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 1144046255204073562) (lf 1876195) (lf 1876195))) (node (node (lf 918828891447050372) (lf 3342661) (lf 990910675210141716) (lf 918828891447050372)) (node (lf 3959775267) (lf 1117010364392734806) (lf 3959775267) (lf 3959775267)) (node (lf 98531217821732469624815622) (lf 1026919677798547508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150634525732254580904) (lf 1022408384944848918) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83572884127876) (lf 3408249) (lf 7231916398394055458848) (lf 83572884127876)) (node (lf 131404458746023) (lf 1026922976333217820) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893198023) (lf 138552290541646) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 1044959919931719728) (lf 16175194287) (lf 16175194287))) (node (node (lf 33537051025421) (lf 810742499852582956) (lf 127555160834096) (lf 33537051025421)) (node (lf 134702591025301) (lf 102265185058846) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 9298239989218691383372) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 990876589812301836) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335889) (lf 3162395) (lf 6789077440436839301140) (lf 335889)) (node (lf 125906229436579) (lf 17046741118) (lf 125906229436579) (lf 125906229436579)) (node (lf 1135011022429913260) (lf 837765193840148526) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229124) (lf 1022395190134030348) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7600770206283894702214) (lf 3490133) (lf 91269531746326) (lf 7600770206283894702214)) (node (lf 33538393350157) (lf 1026943869403299936) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 113262180548666) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 1022420479841370138) (lf 2056429) (lf 2056429))) (node (node (lf 14429642899) (lf 3441023) (lf 8560145022098342395936) (lf 14429642899)) (node (lf 97318524526737) (lf 112156226453532) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174932113) (lf 136353804124246) (lf 16174932113) (lf 16174932113)) (node (lf 132507057856689) (lf 15235252284) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214846487) (lf 95666437783598) (lf 14765506622) (lf 2214846487)) (node (lf 12013854871) (lf 138549069316126) (lf 12013854871) (lf 12013854871)) (node (lf 136903762043033) (lf 9150593980134220103758) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905573990584) (lf 6936768482219049484300) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 1384601) (lf 3260711) (lf 6936696429023057936404) (lf 1384601)) (node (lf 11745435815) (lf 113258758094926) (lf 11745435815) (lf 11745435815)) (node (lf 140200551768223) (lf 927837186387722286) (lf 140200551768223) (lf 140200551768223)) (node (lf 1071984270166999238) (lf 1044959917515800588) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 11879456909) (lf 3375461) (lf 6936696432321592819738) (lf 11879456909)) (node (lf 130304812916909) (lf 1144046255204073479) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167996995) (lf 9298086856935755857978) (lf 5167996995) (lf 5167996995)) (node (lf 7584194637) (lf 1022435873407041568) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416393367) (lf 8926167068) (lf 8560118002699601379364) (lf 12416393367)) (node (lf 3959840787) (lf 1008923970718318620) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 126459138850916) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 1044959922616074328) (lf 2007267) (lf 2007267))) (node (node (lf 105014166282395) (lf 1026919680013271092) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622837) (lf 8265105202209998159902) (lf 16711622837) (lf 16711622837)) (node (lf 138553499295948) (lf 1144037459110920276) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347516) (lf 104463000387596) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 990876589946519566) (lf 1204359)) (node (lf 10625756950164884619280) (lf 13825531982) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399648923) (lf 9372026940224896368670) (lf 103916399648923) (lf 103916399648923)) (node (lf 5839118367) (lf 9298194958719975735382) (lf 5839118367) (lf 5839118367))) (node (node (lf 42333143965709) (lf 3277113) (lf 7231970434992514236436) (lf 42333143965709)) (node (lf 12416524455) (lf 139646433132551) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115943860034904068) (lf 123157382692916) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136904835915977) (lf 1022421578950361108) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 990910675612794906) (lf 7748434236364146507923)) (node (lf 97318524510375) (lf 1116987273641295900) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980237) (lf 131955086458956) (lf 13758980237) (lf 13758980237)) (node (lf 8523751535) (lf 1022435873809694758) (lf 8523751535) (lf 8523751535))) (node (node (lf 102815008776331) (lf 86870344810526) (lf 101166881374256) (lf 102815008776331)) (node (lf 93091568025196665124454420) (lf 1144050653250650140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511405016791359471638) (lf 9298122895628379537484) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 7010429357724455305228) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1351813) (lf 3260687) (lf 103363622961166) (lf 1351813)) (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (node (lf 33538661785629) (lf 131952938975276) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 8855464099248444571744) (lf 1876069) (lf 1876069))) (node (node (lf 43433863667727) (lf 3260743) (lf 127553281785876) (lf 43433863667727)) (node (lf 12550774955) (lf 123154362794074) (lf 12550774955) (lf 12550774955)) (node (lf 127008023060679) (lf 9150548929844295155764) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 124809334931478) (lf 893027) (lf 893027))) (node (node (lf 1237015) (lf 3187075) (lf 6936804522011184791584) (lf 1237015)) (node (lf 8781442908838841073806) (lf 13825064988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040714383) (lf 15033172052) (lf 16040714383) (lf 16040714383)) (node (lf 17114718415) (lf 16845766704) (lf 17114718415) (lf 17114718415))) (node (node (lf 33537050976269) (lf 918828890909671468) (lf 14765457464) (lf 33537050976269)) (node (lf 6936804533563976614036) (lf 9297996769550045495326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 1144027563506171982) (lf 53332287332425) (lf 53332287332425)) (node (lf 66527500640313) (lf 6493974566855176880140) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1106053) (lf 3490077) (lf 5903651739295679725588) (lf 1106053)) (node (lf 6641602578041397330052) (lf 112159112200268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705583) (lf 117659421818926) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 1022405085738827788) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187857) (lf 3211609) (lf 990895282181341206) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 1035953267547095140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512069) (lf 123157785346106) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 138003474497562) (lf 2056431) (lf 2056431))) (node (node (lf 1677910037) (lf 1089543) (lf 8560172043696106668064) (lf 1677910037)) (node (lf 132503030833297) (lf 113255738097692) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101173905) (lf 15301640282) (lf 15101173905) (lf 15101173905)) (node (lf 974965) (lf 1022425980218163268) (lf 974965) (lf 974965))) (node (node (lf 17044242358287) (lf 837768490630152197) (lf 8560262135479863541828) (lf 17044242358287)) (node (lf 101167016493206) (lf 9371864810638310735902) (lf 101167016493206) (lf 101167016493206)) (node (lf 1008925627905540248) (lf 9371981930616901648462) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1024123) (lf 990888684440387596) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1138699) (lf 3457325) (lf 990879888884105236) (lf 1138699)) (node (lf 15503515811) (lf 1035941172919189582) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 963865983809404974) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 1022401787338113038) (lf 1908841) (lf 1908841))) (node (node (lf 1450129) (lf 3506533) (lf 87971265249306) (lf 1450129)) (node (lf 130303739076749) (lf 837756396002066460) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107521091) (lf 8412679170193105797178) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 15235022880) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563877013) (lf 8926216220) (lf 107763145932836) (lf 14563877013)) (node (lf 12148170915) (lf 125351037190172) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 139653278580836) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 1802339) (lf 2056403) (lf 2056403))) (node (node (lf 87421577519247) (lf 1135006071070359604) (lf 87421577519247) (lf 87421577519247)) (node (lf 136901614280857) (lf 1026907583170691102) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510305359) (lf 1080990361923141716) (lf 6510305359) (lf 6510305359)) (node (lf 1139548161054703836) (lf 990910674673270796) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 286731) (lf 2089087) (lf 5903624714399380570126) (lf 286731)) (node (lf 720663361889681550) (lf 918836587491065914) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 33539064487963) (lf 8412724190796216795166) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510272543) (lf 1135043453861691476) (lf 6510272543) (lf 6510272543))) (node (node (lf 10403029131) (lf 3244337) (lf 7231862348601457147924) (lf 10403029131)) (node (lf 3288670247) (lf 1144027564110495822) (lf 3288670247) (lf 3288670247)) (node (lf 14161633475) (lf 1116988373153300526) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227529) (lf 1044959917650018318) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5570207763) (lf 3506535) (lf 96767358402586) (lf 5570207763)) (node (lf 8707709976289488486540) (lf 1008893184392282140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198019) (lf 1144016568389943354) (lf 13893198019) (lf 13893198019)) (node (lf 16980517101) (lf 1022420480512458788) (lf 16980517101) (lf 16980517101))) (node (node (lf 1269787) (lf 783713205641134110) (lf 990888686185218086) (lf 1269787)) (node (lf 12550824099) (lf 139646433181724) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623812) (lf 136355548954736) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1126034062429536434) (lf 5460875833932270125068) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 1335443) (lf 3211529) (lf 6936696425724523053070) (lf 1335443)) (node (lf 1008894837821472912) (lf 14362386518) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9224227824150620029082) (lf 783720899202629676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305049) (lf 1135030259721961562) (lf 15101305049) (lf 15101305049))) (node (node (lf 81000834017453136398098436) (lf 3473723) (lf 7231979442191768993812) (lf 81000834017453136398098436)) (node (lf 12416589993) (lf 1026938371710943318) (lf 12416589993) (lf 12416589993)) (node (lf 1026930679425286276) (lf 138550545711156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 138003474448404) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46731190542357) (lf 3391859) (lf 6936714450018637217824) (lf 46731190542357)) (node (lf 131403519221927) (lf 98961684070428) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738445) (lf 117661569302606) (lf 14832738445) (lf 14832738445)) (node (lf 7449927727) (lf 1022418282294476848) (lf 7449927727) (lf 7449927727))) (node (node (lf 102264984453258) (lf 1035914784640122910) (lf 7305793455477668479024) (lf 102264984453258)) (node (lf 103915996995749) (lf 95668115193886) (lf 103915996995749) (lf 103915996995749)) (node (lf 118761685926086) (lf 9371954907919625748556) (lf 118761685926086) (lf 118761685926086)) (node (lf 16980549813) (lf 5903633720499123699724) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 581639) (lf 3326229) (lf 108861181181966) (lf 581639)) (node (lf 55528894341157) (lf 16107233392) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 9371873825534146887724) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 9372026976508780085344) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 96217938927759) (lf 3457357) (lf 6789122477532624715798) (lf 96217938927759)) (node (lf 12550758563) (lf 131950455947354) (lf 12550758563) (lf 12550758563)) (node (lf 7896134315035445444742) (lf 8855464075059188760628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 1022405086678351898) (lf 909355) (lf 909355))) (node (node (lf 10256777031044682629126) (lf 3441021) (lf 7231970441589584003104) (lf 10256777031044682629126)) (node (lf 62125695688749) (lf 15301640220) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101190349) (lf 16912449620) (lf 15101190349) (lf 15101190349)) (node (lf 1657386792662171752) (lf 15235219512) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1302559) (lf 94566926204972) (lf 990900782289698876) (lf 1302559)) (node (lf 9002857885867424645268) (lf 117658348077086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048106303450790821912) (lf 9298122896727891165262) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496542763149099064) (lf 8560009903114404757516) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1187973) (lf 3277089) (lf 7231817312605183361044) (lf 1187973)) (node (lf 1368103) (lf 1026932874287022156) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 131953073193006) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 1022418279878557708) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473613) (lf 3391835) (lf 108861718052886) (lf 3288473613)) (node (lf 103915460059301) (lf 1144039658738401380) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270277) (lf 138550948364346) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 1022408385615937568) (lf 2056395) (lf 2056395))) (node (node (lf 3825410069) (lf 102263507337244) (lf 118757993938976) (lf 3825410069)) (node (lf 1080961229026295952) (lf 123151745450012) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1008919579920498832) (lf 17046683738) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 974931) (lf 16845930564) (lf 974931) (lf 974931))) (node (node (lf 4228112411) (lf 927840488210939956) (lf 14765572166) (lf 4228112411)) (node (lf 66524279119897) (lf 9150512888952648220702) (lf 66524279119897) (lf 66524279119897)) (node (lf 6107586635) (lf 1026938369496236116) (lf 6107586635) (lf 6107586635)) (node (lf 2089211) (lf 7969840193544191967244) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548899) (lf 17114808510) (lf 5903633721598635327502) (lf 548899)) (node (lf 855771350710796430) (lf 102263507599418) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550665754) (lf 8486529181489698734110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107619407) (lf 1026938369496268886) (lf 6107619407) (lf 6107619407))) (node (node (lf 11476787339) (lf 3309875) (lf 6936768486617095995412) (lf 11476787339)) (node (lf 3825541157) (lf 8926216276) (lf 3825541157) (lf 3825541157)) (node (lf 55531042021443) (lf 9371981913024715604014) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642313) (lf 1022401787740766228) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 3391851) (lf 7010609509406131847194) (lf 12013707411)) (node (lf 34637904994343) (lf 1116979577059786780) (lf 34637904994343) (lf 34637904994343)) (node (lf 1495254455082893380) (lf 113263388508236) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 15906676941) (lf 1022435873675477028) (lf 15906676941) (lf 15906676941))) (node (node (lf 50029859659795) (lf 10604290078) (lf 101166210285606) (lf 50029859659795)) (node (lf 29140480991253) (lf 1117018059967332380) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 139654620758136) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 990869992742436876) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1089541) (lf 3326217) (lf 90169483231246) (lf 1089541)) (node (lf 123156108083344) (lf 1106010) (lf 123156108083344) (lf 123156108083344)) (node (lf 1548349) (lf 113261241024556) (lf 1548349) (lf 1548349)) (node (lf 123709823844512) (lf 1117019159478976602) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 774698310208405636) (lf 3547567) (lf 990899680093700116) (lf 774698310208405636)) (node (lf 3154485291) (lf 1080981567239487574) (lf 3154485291) (lf 3154485291)) (node (lf 56630687948871) (lf 9371873829932193398836) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063176) (lf 1022401787874983958) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 83418980840614172431630340) (lf 3539315) (lf 6936723457217891975200) (lf 83418980840614172431630340)) (node (lf 96218744414351) (lf 12482723868) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 126457662455886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 1022435874480783408) (lf 16175194343) (lf 16175194343))) (node (node (lf 33537319477275) (lf 1134993976576671774) (lf 108863462883376) (lf 33537319477275)) (node (lf 103916265447573) (lf 8412526032412612132894) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211594469526) (lf 9150621000632472748108) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147479) (lf 6493947545257412608012) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1630343) (lf 3277079) (lf 127552879132686) (lf 1630343)) (node (lf 95119098552483) (lf 16912523388) (lf 95119098552483) (lf 95119098552483)) (node (lf 1135011022429913260) (lf 9371954890327439704108) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134705812644005) (lf 9372026979807314968678) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 113810124955787) (lf 3391829) (lf 990879889018322966) (lf 113810124955787)) (node (lf 24741897609229) (lf 139646903238746) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 9372026952319524274228) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 1022413882771505178) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14429659287) (lf 3359103) (lf 103364830920736) (lf 14429659287)) (node (lf 11215841098488869093392) (lf 16912449564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174932169) (lf 125358687682646) (lf 16174932169) (lf 16174932169)) (node (lf 132507192074417) (lf 138003474776124) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214846491) (lf 11678031918) (lf 14765490236) (lf 2214846491)) (node (lf 12819308695) (lf 126454441230366) (lf 12819308695) (lf 12819308695)) (node (lf 136904298930391) (lf 1080977167783510094) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 90169349013516) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1253521) (lf 3162407) (lf 6051252713483388846100) (lf 1253521)) (node (lf 10847144904496058220550) (lf 963883578881130574) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819226783) (lf 918829987535618094) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777063) (lf 1022425976460066828) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456911) (lf 3539291) (lf 6051252716781923729434) (lf 11879456911)) (node (lf 97318390243469) (lf 1144040758115811430) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638143177) (lf 7896134307331279798330) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1022421579755667488) (lf 1941613) (lf 1941613))) (node (node (lf 5973155865) (lf 112159112134684) (lf 8560081973902582349860) (lf 5973155865)) (node (lf 3557187619) (lf 136347495596060) (lf 3557187619) (lf 3557187619)) (node (lf 1080987069563076752) (lf 136354475212896) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 679987) (lf 16845946950) (lf 679987) (lf 679987))) (node (node (lf 4228112399) (lf 963869285229969460) (lf 15571058792) (lf 4228112399)) (node (lf 11511308765289616048152) (lf 1116979577060229150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553499295948) (lf 131948912263252) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347516) (lf 7231979437793722482700) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 82472901722126) (lf 1335429)) (node (lf 53328528793617) (lf 13690830853) (lf 53328528793617) (lf 53328528793617)) (node (lf 105016045559987) (lf 9298194927933650157598) (lf 105016045559987) (lf 105016045559987)) (node (lf 6107553823) (lf 9150593984532266614870) (lf 6107553823) (lf 6107553823))) (node (node (lf 7453250302387237781643) (lf 3178809) (lf 7969822183543728963604) (lf 7453250302387237781643)) (node (lf 7046897705) (lf 136348368306260) (lf 7046897705) (lf 7046897705)) (node (lf 55531042086981) (lf 12080283700) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835916005) (lf 1022418280415428628) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161207443) (lf 3285391) (lf 103364428267546) (lf 14161207443)) (node (lf 34637770711055) (lf 11543085084) (lf 34637770711055) (lf 34637770711055)) (node (lf 1495254455082844172) (lf 123158993305676) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 15906480301) (lf 16845668388) (lf 15906480301) (lf 15906480301))) (node (node (lf 85231410240267290920763402) (lf 927828393717252126) (lf 1044956070969933862) (lf 85231410240267290920763402)) (node (lf 33538661720085) (lf 1144040757645852700) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401623) (lf 1144026463994544204) (lf 5973401623) (lf 5973401623)) (node (lf 8389566517) (lf 6051198665889813790732) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 565253) (lf 3162383) (lf 96766553096206) (lf 565253)) (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (node (lf 33539064438813) (lf 123156845821996) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892579) (lf 1144050653250650202) (lf 1892579) (lf 1892579))) (node (node (lf 918828891648401540) (lf 3162439) (lf 118757188632596) (lf 918828891648401540)) (node (lf 3959775243) (lf 1135024762768031830) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821735768226848774) (lf 1116991671688134708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052579047833768) (lf 1022413882503069718) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 810731505810817156) (lf 3424633) (lf 7305703374689027883040) (lf 810731505810817156)) (node (lf 131404458745999) (lf 1080966172666970140) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893197967) (lf 139651802185806) (lf 13893197967) (lf 13893197967)) (node (lf 17114718439) (lf 11811971120) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143888187405) (lf 11543085061) (lf 103366441533496) (lf 18143888187405)) (node (lf 103915996881045) (lf 837756397747126302) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 9372026965513663807564) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 8559982881516640485388) (lf 2039929) (lf 2039929)))) (node (node (node (lf 598033) (lf 3277083) (lf 7969669061156398088212) (lf 598033)) (node (lf 99517413531813) (lf 17046683655) (lf 99517413531813) (lf 99517413531813)) (node (lf 138551150149804) (lf 112161863598126) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074085041039229092) (lf 1022398488668962828) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7600842263877932630150) (lf 3359063) (lf 990888685111476246) (lf 7600842263877932630150)) (node (lf 33538124849165) (lf 1135030260326170720) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286981) (lf 12482936890) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 1022421579353014298) (lf 1941707) (lf 1941707))) (node (node (lf 14429708439) (lf 3473791) (lf 104464342564896) (lf 14429708439)) (node (lf 132503030849709) (lf 1080976068271767580) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101173961) (lf 138552827412566) (lf 15101173961) (lf 15101173961)) (node (lf 16175177905) (lf 16845865020) (lf 16175177905) (lf 16175177905))) (node (node (lf 34636831121423) (lf 963865986829303854) (lf 127556100358206) (lf 34636831121423)) (node (lf 12819161239) (lf 139648580960286) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930377) (lf 9371954909019137376334) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121530463204868280) (lf 7231916387398939181068) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1646745) (lf 3309863) (lf 7010483405318030360596) (lf 1646745)) (node (lf 15503532199) (lf 1008919575154917454) (lf 15503532199) (lf 15503532199)) (node (lf 1144019321196232862) (lf 8486430111093989425198) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1071984270166999206) (lf 15234859020) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1187981) (lf 3391845) (lf 7010483408616565243930) (lf 1187981)) (node (lf 130304007577741) (lf 1144050653720461432) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107537483) (lf 9371873833230728282170) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 124809335013408) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877015) (lf 5637373959) (lf 101166076067876) (lf 14563877015)) (node (lf 11289668610479358230546) (lf 1135024762163740700) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5704933443) (lf 131956697071716) (lf 5704933443) (lf 5704933443)) (node (lf 2007251) (lf 15235481688) (lf 2007251) (lf 2007251))) (node (node (lf 88521357582479) (lf 1026919677798285319) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622825) (lf 8412679154799943008286) (lf 16711622825) (lf 16711622825)) (node (lf 16913244364) (lf 1035953265466703956) (lf 16913244364) (lf 16913244364)) (node (lf 1711436585663037500) (lf 990899679556829196) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 84671925010446) (lf 1335431)) (node (lf 10625756950164750401552) (lf 688133) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103916399583387) (lf 9298275992726942973982) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523538463) (lf 9371981935014948159574) (lf 8523538463) (lf 8523538463))) (node (node (lf 42334217805837) (lf 3309881) (lf 7969840197942238478356) (lf 42334217805837)) (node (lf 15637749927) (lf 117656670388310) (lf 15637749927) (lf 15637749927)) (node (lf 125907840311491) (lf 125356405981236) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835915945) (lf 1022424877485293588) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220629) (lf 3457393) (lf 118757591285786) (lf 1220629)) (node (lf 105015240155307) (lf 11677319196) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793849485) (lf 136353133035596) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 124809335062566) (lf 7584211023) (lf 7584211023))) (node (node (lf 837756402512576650) (lf 86870479028254) (lf 990895283926171696) (lf 837756402512576650)) (node (lf 93091568025198314593222676) (lf 1144052852273938460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 9371909871923351961676) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980582645) (lf 7231790286609372577804) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1613957) (lf 3326223) (lf 990896381156114446) (lf 1613957)) (node (lf 8338730055520019054755) (lf 15436128358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570810925) (lf 136350985551916) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930430971941) (lf 9371972933313251541088) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 81604190059559036492267526) (lf 3293511) (lf 5903651740395191353366) (lf 81604190059559036492267526)) (node (lf 11611234443) (lf 125353251864666) (lf 11611234443) (lf 11611234443)) (node (lf 118211393151171) (lf 9371909858729212428340) (lf 118211393151171) (lf 118211393151171)) (node (lf 893003) (lf 138003474464790) (lf 893003) (lf 893003))) (node (node (lf 10256524826167014998022) (lf 3219847) (lf 7969822190140798730272) (lf 10256524826167014998022)) (node (lf 8781505959783715651726) (lf 688156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 15301640276) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718383) (lf 1022420481854636088) (lf 17114718383) (lf 17114718383))) (node (node (lf 10478020867438799962132) (lf 927836090164428844) (lf 127555697705016) (lf 10478020867438799962132)) (node (lf 9002857885867424759972) (lf 9371783745845017919518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 963883575995449422) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 6789122472035066576908) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1187975) (lf 3522845) (lf 6493947549655459119124) (lf 1187975)) (node (lf 8412490009117514285188) (lf 963882479369502796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705567) (lf 11677679662) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 1022407284762116108) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 3227993) (lf 103364159832086) (lf 1140973581)) (node (lf 90673421238057828838834188) (lf 1035953267681312868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646791) (lf 125356808634426) (lf 1646791) (lf 1646791)) (node (lf 1958091) (lf 1044959918455324698) (lf 1958091) (lf 1958091))) (node (node (lf 2214797335) (lf 86870344319004) (lf 107762877497376) (lf 2214797335)) (node (lf 797232803100295312) (lf 1135020364117164060) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16174915729) (lf 15435874394) (lf 16174915729) (lf 16174915729)) (node (lf 958563) (lf 1022435875822960708) (lf 958563) (lf 958563))) (node (node (lf 34636696870935) (lf 12080021509) (lf 1044956072983199812) (lf 34636696870935)) (node (lf 104465954029718) (lf 927828390294700062) (lf 104465954029718) (lf 104465954029718)) (node (lf 1117015867454570648) (lf 9372026966613175435342) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1040507) (lf 96766418878476) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006739467) (lf 3506477) (lf 8560009907512451268628) (lf 1006739467)) (node (lf 15503581351) (lf 1080977169192976462) (lf 15503581351) (lf 15503581351)) (node (lf 13624713411) (lf 8855401021365870575662) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 1130488178395004942) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 3359079) (lf 990882088310046746) (lf 1204243)) (node (lf 130304812884109) (lf 10603446300) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107521035) (lf 9298122885732774887482) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 16845635616) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416458905) (lf 6040027143) (lf 1044956070835716132) (lf 12416458905)) (node (lf 12148170899) (lf 126450683035676) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 131956831289446) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 1859804) (lf 2056371) (lf 2056371))) (node (node (lf 105014032031895) (lf 12482723845) (lf 105014032031895) (lf 105014032031895)) (node (lf 1116994424494424216) (lf 1035914782559649822) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523620443) (lf 1117019159478976596) (lf 8523620443) (lf 8523620443)) (node (lf 1139548161054703804) (lf 118756651761676) (lf 1139548161054703804) (lf 1139548161054703804)))))))
set_option maxRecDepth 524288 in
private def p39417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c660bb83dc9223012c02683dc8bcf21ac98b877b0dba1dcc3ad87d3261a0a9c07e85e71e3201ec925804f0cee244457645e78bce3c6601e803f1f0a3c5c3208f668bcf1e4c37c80fd0ee61f4c98686310bcd24467c28f250cc63dba2f3c6dd0ef6492c33b82a700f6013c3f48a031482179c1ab89bb08723c641fa844e8bcf1f9c52c87b10e4628bc3f48a030fb6274c22e82b307ea278c21a836d081a229c45289211272244449486cf0bce1dc2435d3170ef61b743f4877310d648dc98886a10eb619543e98657054e03f401f807b2496013c33b8a511406290478c8439086a26ec12d89e29e333d4c78c86631e954c5e3b986ab262b13ac3e8531381f601ea988c86b1eae4c443f48cdea62335ec21d8b46a46f21ac3bf87e90ee64c343508f57246e1f547a4817d07823ab41c98c9ea46f1a846bd86a1246d4c363b987d103061f4a91bd237086a337a435c77310d64c343ea530f906224fc425530d9f02189c2f9530b8bde3e0256ac8cd0b112b4e5698ad500f54bf691c882690d721ac3e786ab25fa3de469f8f810fd24c2475685851ece00fc29084aa9057016c41588e0a6130ebc228490986ba01ea435d2fd0dba1dcc3a287b70eb61f4415380fd09d6060c7c29309059a0bcc1768e791e2e00c4148930b0d26242449f886b049608cc7928a3924954c2e26a84d91ede3d9c027803f00f54c263f48452a60f01241a152fd8ef61b743f487730d424bf43ad865705da113a982c0f100f54c0e0c1807a834b1df498141a3834a00840d153038b9e16a2980c6151b8d4bfe6bd870118714bf63bd87a30d421f4c1d68656a5f70d5c39a833ea5f30f841ec811302ea056297bc28d049122ae45588af11dd4bd63f3873710194a2e07c822c91b324e446c490d8d9e1d1c945890ca5e703f403d522f8fc6063491752f1915e22aa482c921120949ce3679273114d4bbe2628674929f253c45088098fbe20243b4840ca5db48744a052eb8e920d1419d52e981fa15bc973c07906d14b9607780d4a5c712bc33252e1854e0ffa96fc09f092e145296ec4e900f5215649e8854a5b7219c96cc82b00b54b5e432889b9262226a44fc8f1113d4b5633886b4a5a7244436749438e62202a40ec81d12854b461c0927aa59f0b0c37652cd8fd211ac39f8810a5970af493852c992a22392963c4c5045547e63f491f8a58b0b240ce92c388ca4a6a938c7e9070249c22efc7e90702119421345db8bb601dc2ef52c18fd211b4408436582ae08221b0c36500e20d8295fc7e908ce204295ec15707c14aee3858456a573055c2d652b78a12141c01652b58fbe1fb493c92b0a567131433d8543066603c406952b18fbe1ec439188088cd718cc33552af8c6e1ce4262867aa513140494447f78dfe1e543fb52ad853e0a6432b52ab8c6e18ec14048239046243436752a98fea23b6367894112a2243243fc8c911e621fa410c82111d9239e4a288e6a54f1414281802c8ad715ac47352a580520682243c095090e046c01652a388921c5418152a186460d9a94fc67f0ccd4a7631c863b00594a6e3f4838108594a664a488c79242231a94bc5ed0e26200a94ac6f709e64a4e04f8512a5231d24947c943128a246a946d1f112314a2e4a88918a5131c5c92752878e3a4a163ef8808a5071c3c37652818c6a1e943868656a4ff455c85681b71fe949f606882c308d20cfa93dc15707b549e6934894ea4ef1e142d749039272240a93ac6cf11d649ce4908910a4e31194212526f8db61b443d28656a4db144c4728951118549ae472926992a22502441c9211105499e06d80d9004201bc0ac526587da016c44e882b922e20aa931c3850f0e045c1ed4327809a19bc1938280878f00f414c823704c10ef61de8779078d498607c822ea4bf210c92ec93f10c504460728218821f04440878786a4b70dec212525986f20f6a92bc03b0f4604ea92ac4df0a7215a2929c03b02f601ea928c6370ce61bb28b0c23704bd457602682b905760a028acd15922c213448ae515989aa13648ac524f8fd20af4376524d8e721404376524b809a0a7403d4133821a04ca924c29307d1491e086817b026549160bf8224a487013c271807aa4830bcc1b4523f85f202ba91ec0af016248ee38b8302815f00e40575239927e21aa91bc3fd0d42327a91ac17f0459000600480030002016c2588825116f24f445b52338aae01ea918c82312821fd2917c413245b1dbc2f5481f848e10f440f522b8fca1c343d287fea45313b403d5227a44e1fd44a088231142249420686cb0ee1489e35e86c10ee21034912c92912722292911c10b0271207e24b8799013e18c432488f9103e21ec46291fd0d9a1452910c06f0bb9244e46486cf1042244a90fc7410a8548764a888a08ad720744a945658aca01cc2b5521b82ae083a90cc4f30a25485e25f802ca3fb1c0c8fe521582ae16a2909c37b078948461048329040d483e31a8654a41b2134498883aa4171f7c22f8189086e0ac4208520989ce1f42903c193082948161c08786a4071e5c380843f0fdd48063f48381084947fe4a988a3928a228a8fec09f05bd47ee1b6840ca3f30e041618424a3ef13a435b490f8d9e254c4a2890ea3eb11f426e87a1094d47ce3f08193082147c64a8894e845718dc39d827f0cf508a6114806f04551ac6037807506d11abe35780790d61) (ReplayFast.packedGroup 6 0x179c912405da2f60174527803f0fb6179c3cb87dd1472273c50086f9086a1fd44a089511142454422c845d1f9901768bd803f0fb628e402e806b0e9e4aac52780670bce1f2c472912922a923963c188e514aa273c02e806b255625ac74e8461131e4af44afca270c2228b23e5d08508ca263c009806700ba034c527803f0fb628e43a786370dca1dd401c803d0bce257c9a483090fa61f2c1e78eef1d823bec0e88e86a46306c4763474f8e9e45ea916c7330eb547ee878907103623ef28bdcad713c11fc63ee87f0a2a30acc8fd5021a10206c47e449c78d32270a3a7c03f0fb645443a78a39138e293a3a7c74f149e00fc3ed85e7204228e48aac9b9048e10fc1c5803d08ae45e28a8c5e712862952855c2e30dd9408603480670026017400b801900d642148948281045e1cbc927855b0aa2142a3a7c03f0fb61d3c51c4fefa102272e7e481b121f91d3e527838b00ce01ac2f3874f06be23ec4af844f007a26e421f824722f1257e033806b06be1be4318879707160e044728a55137210fc12389cf147e1cac15787b112be116481086e10eb619f432388f511f2254449c88ff10f6199c18782d892bf00f48bd846512be263a47dc6990e5e1d6a472c46710191d3e52785e70e9e239447d89c7938e273c22e8a00938f1be43cb87dd268d23ee2f38fcd0bce293c3a788e50df218c43cb87dd00ce00bc009805d0f6e11644ae89cf14aa2804239843505660db4069840d138e22844a888f5112219243238399073a13640b3829724c9239637c86310f2e1f7401c805d002e00f40358381057a0c2421787cb085a061c7e689cf12d6272c230898f145a1fd44a489471282248449c895111f6224c47286470c2219f451392bd24f60a041f1872f0cea49441cc84f124593f364068a54939700ec01c803d1f991f2e033801300ba119420d80d30f95257e30c8a2c8f9700ec01c803d225a42248178fcf12be44023a7ca4f0df21e5c3ee85e71396203452a89cf0e9e280421a82b306da1174918474f8df21f7401c805d002e00f40358381057a10b42128305030e10bc4b58fef0d321d3c140924f07b213c43fa87cb12821e1c4a8857111ca17ac5164fef8702273c02e801700d63fbc230898f145a184451392bd05021cbc33a84c5214f185450d4ff38fde253e934894e9fdf00ec01c8fef0c8242ac7f981b722a93fbe01d8039007e429c8a881b71fdd272e4e58459149e1be43cb87dd139e4ccc9a4c039007a0af49a2c75906093f067d88fc1036243d27d8c1ab036e3ec2999d3451401257e0d881cb12bd272e22c8a4f0df21e5c3ee934913964d1a833c5852665272e01c803d057a0c2420d896b20ce00ec4e5907f035a41aa9a4c459149e1be43cb87dd1dde4d1e50089cf268b10d4159836d2463103483cd23111413bbe3208039007a0af4184841b12d63bbc833c12914413bbe01d803f139641e40d690669d3b00ec01c8e9d1cd606dc77753438c524982894c381057a0f8421683d903e24912842c06900ce11941124fcda10a44a40db8fcca683113c8bc52258702118c810c45708493eee01c803d06ae0ae41824f8b85b23c9647c893910f52b5e3d18ad69e17220c4534ea1a44a1dc256bc03b007a0de41fa83c29507091c7834a6386420ca42164a5d80ce01ac1af49c7938e00e401e8f8b01ca40824e3c039007a271a406c7311019272e01d8039007e3e8c3208f9e938f038406f8fba93871cbc33b49b58b9e1f423edc6350fb521ae1c083d88fb71e8435086548bcf3c9401c803d0bce21ac3f386e90eb20c143ed8549136a298c4e549b594c626fc30a89c68fb71a643f38a5d0fb62b3457c89b50aa2185454149b58bfe2b5a3edc6fb0cfa18c43f387db0fd21e4c4da89c294c700e401e8a629cdb248447d4a639e7a3c5c1698e7894bb29ac53085ff14c6154430a8a5a9387282c4e18a5d15362a54547843905621c8c27b92a8936b1e4c37c803b007200f401f86310fb61dfc3b984970c8a39b47508f0b11f224e44a387f5085e0b5c1cb83c513694cfe3f387e9065211da99ec7230cc920a6498882900b54cee5d3845d17694bf602d92fd04914ce63c986f90c620f0c1e08241085e191c3f7933791f224e44a3531782ea01ea191c32305014c462d1820ca617087498885c8a4bb236c424c93d10913d2e0bf8f4a924f251449387709e4b179c98b925d1e494c069808c2b086a30a2980c439087e3242792c77326161f543ac86ad1e4a0fe403d4f79a6022132792cf791e7a1df437486dd00960124026804f1d8a3a2c792833d1ede16ac188859913ad4cce2e5812d11ba210e49f88428b97135c2e5532b90ca087a985d30b24bb158c92e532182d64992985c7cf0d5a4c2c9999320a6174cac9855335892a4992995c54926564cce026804b0efe0f72998c10102814cae03d85d50fce4cac997d32f0bf617f42ff8dc8a65f4cbc6eb860f1c314cbe30886151b814cae3f3932b1c524cb66e5861b1c194cae3f39327265338543018dd2a64f18143048dbea64b35cc6ad86111a9949762af930a9063497441853238996150a990c5d9263f158c03d531d809601341f04929927224a43b848df9262237a98dc861106f24f441b531984364c4646f9301926221926e8cdd12602384a6e8c6110c363742986c93f106148de0ab83dc9ea706047a5c0f900f5)) (q (ReplayFast.packedGroup 6 0x1e7c99c84ef0fa94e9640e8934a747060c2f253a185561aca9cfc78d0d021f029cec2ab0d6d4e6e0bd8136a7330b0c2125397811a036a9cac68125c71bec971539384b60efa9c8d26b0fdd499638087ee842f085c932538f892e47829c6c7a307814e2e0a193899092206a9c3c7a5241d4e1638987fca70702349725381811a03529bfc73f10154df6322937b8b0e235447e53798be21ff29bbc6ff0fd94dd6159843b0fde4dce9768410a6db03c406c535f8e261ffa9a8c0fb044d4aa63ee82b308764aa29a0d02d03a6405a99ec29324c94ce63cf87d2a6630aa4359532391a223a297cc78f0b7e1efa97bc82711160d42971c4970c894b4e15486b6a5671cf4405526781de0362920c47d099548f6409881aa45f16d43df52278e724aca903c7dd267145463ee92269f6301249b64f4b8c6a4d42531c0612681254600d9322928b13dc917493fa63a4be249ec0392479195631a865492731ed497149378fc6481a498c63326bd24be3f48a62925b06e47d8492b8fc64542492c04326612486319933c86470134191491f854e3d2a48bc03525ed242e025926691ff03d492046698c6619a2208c7e3082119163188644825700cc09546658c661992125c0350495092601a8248893700dc24d4499806e1262052c0310149028601880a0814700c405140a78062029a0a1c043028505060218140828f010c0a341458086051209fc043027d04be019812e817f010405f40c38082030a060c041018109b6022826c84df0114137426b808a09aa098c0330261127601b849c849b00d41264271808a09c2096c033025912ce02384b2896b011c25a44b1808e12c225bc047096d199e3198666919f251446748f7928a23da417c951105d23ce4a888fe91af254446b4817922e205a43ac91710e920d648b88349113245c444483d922e20f245ec917117922ee498890a916724c44594873926221ca426c931109922be49888ba910322bc440485f915e217a46ac8f311a9232647988c890bb23cc42e491592424b4a47cc921123d23c649c8936912724e444948d19272234245ac93911f122b645688b491c722b447148c1915a23021bbc8f106ed222e478888a90ef23c443b486d91e221b2416c93f1059205649f8814916324fc4584813927a204a437c93d10dd1dc64978770911f24b43b8488d92561dc2417c9250ee11b3e48a86ce86ef223c1bb482d911a0dda02dc82f00b5209e416805a904b209c02d481b904a016a008c81b0021205e40b8010903320640084815902a00429b8c4970df61e6428a809906120904324529f8e3618cc94f440d8fc6103220ac7e30829103e3f1840e88271f8c20947ed8fba1fb23f9c7dd0fe517ae3f085ea8c8f18c432346498c62192240fc703103d4d76027935c901b1f9c40652e580924b924e1c6371385179e3f285e6a5f70ae497d49438fce250a193c29b064d4ab631a92aca5470af4951527d8e8249f294bc7e5252d496e3f4925aa2c30a648b052478076491a099c03b02654dbe043923e8503013414044cb809e132a264c04f0991131e02784c6899b013c266480f8fce203a405c7e7101520463f3881084bf00f412f442d8fd210b2400c7e5100102d601c80b4816300e4058423f8c7608fa244c639091104e601d8138826b00ec09a40d78092035a06dc04901b519ee31b867aa44700ec91141598096056206cc04901b1034e02480d281ab012406a40b3807202ca05bc039016d04de01d8136827700ec09d46578c6a195a32dc6350cb519e631b86788cef18dc33b46758c6e19d212ec03d04b9099601e826484c300f41304263807a098a252c03f0949128e01f84a2895300fc25444a7807e129a255c03f095510963f48424884f1fa421344298fd210a2215c7e90855480e3ee92028cb318d432c465d8c6a1972402c7e51009200e3f288028fff1f943ff47fd8fca1ff29adc04926b544a601e91288fb71c143ed4fbb8e163eea955c04d255547d601f91f49f9f0b541688fce9027204c008536d81a6023c9b5c0910dd94da682781cb22454d9e7d39053036242fa9b2c6e505920b1c3c393638afa15fc01653618dca4d82833c169006e419a9b0c6e3012e4a729afc7230ccd4d6e078853726b54d7629a848309914d6e04880d4a6b30b0c231833ea6af0124026833c938f18dc13f89c68847108c37653558dfa091c16c4e278702119495e4c0b981618342ff8c029817389c30c8c0aa5df1ccc31b869925dd42a68549353809e16b29a8c63b0dca09841825195a0820c448ca517b87f245ea78cc3f91e321f6232ac7a1241219529a7c14f24494d3688381ad1fbd4d2e2d493498eee1f529a0c14d0baa4d029a3c72b0e463232991c0250a124c8a854c5ad215216a29a0c5ad0b52137c854c48509913fc67f890a9036e454a999c181045d3ed60d581b71f6949a60bb81750fa948962ea85aca2f70fdc03d51558d5a0fdc3e9512980c6007c1304ff7892e3fda857d0f9219e07748155085803600740d04ff7a15e446c0d88ff6a0f30fe40a583da9fe71f7483c4fcda3e223d2777c6f90f263a76159845d0e5623963ee8ff291431ddc2d087d490fb1e4c37c87ef8fba1fba3a7c637138d01768bd805d1f76293c01f87db007a0e2c51c89b9087e091c3a793408feb248443e47cba2f242941ca91b68e9f0174161838b1f76) (q (ReplayFast.packedGroup 6 0x1fcc3f6843b0f2a3152abdd57b12ad246e379891b085e1fcaaa5c37b24260efc0bd813492371bcc3f987ed2822110c3c4875d18a23094379871d057a496c22c928512ae23e448d867d0e920d14631825b0e220c0a48dc91b04b6318a48dd54b18c523de47b891aab0b52cc4aa55818d0a191cac087c0ab071a14322558191ee24d2abfc18126a155f68f8928492472204491557b91f21d22abcc3f524b155de3cb84350fdd55d60be85dca82b1c44a0a54278fd2509aab9d28d0e8d55c63ca87ecaad355a40bb81590b420f4cab3556f88e60562ab6c6ad00ba01eaab5c5650ade03c42a144cd8ada1a642665569822a045cab3c7c90f0d5596013802102925272ab1c10f2a9d558618b826aaabf045c08a8786aabb021407580af01625324069951f8a021d04a8f483f918220fa13dc27b2ab71cec19d555982ee168c0ac55578b0a5556080812eaaa719ec3595551870e0b1c215554f82f204d2aa6c66304d9552e3888656aa9319b42a084c8aa8f03940188043020220944219542aa8b13b42b7874d8ea61d343765543836e04b2aa0c103035604b2a9fc3b3026d54f63e784ef0d6a19743e795190e0a1ad2a9dc7a90cb954e64608852aa6f01bc058553588e6203aa99d1af0a6640daa98c0fd0add54be293856eaa5b03dc2b6552b80f201d42ee546980ea51a2a94c13f001609aaa93d37f06c154960bf822eaa4701cc11755218e7e11d4408551f8e2e50b2874c59b21d1547603c80710ad9546e33f849aaa331f3c35b5517821604d2a8ac0f906ce01d4117551381e64ccaa88d489026a17943d1810eaa1f11cc11452918de64a42a86c4d51051542e07e856d00f20d9aa84c37907b149de0ab92772579541e39d827f0ced541638a87a71009540e28e85290dd9540614780350086058496c4a6d94da185454754ff8a76035aa7ec119010e10740d354fb82321e1aa7cc7390ced53de080812ca9eb0de43c354f384760982a78c6270bb953be3278260a9db04aca75c005014153a62c785dca9cf043409a54e587961e1aa71c3d50f0d538632884a6a9bf148425154dd810e02c2a6dc093034153664378868a9af11f49208697094d535603f80c10146534e9868838a9a304aca3d8140a99f0e1401654cd90da2142a65c4c50a921ada061c07f018509c643b8270a993021407580d4901347c490e8808a98f1e0c1ee54c58fc6530c48a88a712ae2022a61c7650eda530694294bfa3fe103290bd363293a169c0a99216a97b0a841305291a5221fb2a5dc2a304bd52e607c9234a5bb00fc96e54b78ca212aaa5acca7188210c467354b391e21f02a58c5ff18f952be3cc879b0f1a32daa56c6bb250952ae750892aa95320bc49954a7821204faa52c17b075e0ffaa51c0830181421e0198037006a421a78ecf691e3a198c7ba54a190da209aa4fd49f19a21e74704549f8f1e1e4465c549da6c616a29e8c79727a1526e3c285a8a4831374920549991e22552a4bc2ef04bd52563c085a8a9273aa41cb8f12a92310dc592548fa91e10c42198b16a91f30ac21e8b2ea91b110458b548b8e021fcaa42c2bd290a5152902c7e9240952260be813aa90f0af421454858ef210aa0e2c09f0389519e1c09466a9070e24215548181e602daa3fc0ed01b151f6095947b9086212aa3cc087034147f612091fca8ef03ac05b547583ba40a2a39c7a7088e0dec3ff86d9085551c6094839aa8df0a4496c546d8f161fc2a35c44324cb1e54932544b8702119ca2592bea8571beca15546980de0d9aa33c463058610b2a32c82d1049518e27b8514a8c304a42c5545fa4ba171aa2ed2c910b1516e08d8581004a0682a2cc79f0fa1515e9b28424a8ab1c5422487fea8a709fc1f054518dfe1fcaa27c11302b151360d190f6a71b0fd49c6544b8dc210b2a24c2b323e5511e38a87fea86f1e8ca1b54458e72131433a5443848e1e6c3235441886a24aa9c6c379271950fe3ca87f0a87b1e9c3ff543b8f3e1f52a1cc7ad125124de22d82b3126d50de1fa87d4a86b0de41fa83bea8670ae4183543185720cfaa17c7a90f0d50b615c86eca857125c324542984b60f12a13c37b26ca496aa12c41d0f0d508e10a8b4aa8434adc37643ef910e226c1f753938f524e4aa0fd36508555076387941b8f52483aa0cc08500594ee63cb93b8a82f16d42c3541584b6195aa09c37b084d504622087970fe10c6605e872d0631503e4178940a5b74b6c10c540d80f2502e03a85e4a8131bac183540780e201d4113540580de15baa01c189081d50061bd83c0a7ff106c0d142fb85f61bb29fec84310494fee12d93f98e2219729fbc6bf0fd94fd61b68412a7e71d0437653f18b620f8c3e153ef8ae6161a9f6c2bd08494fae1bd8786a7d320743f653e78df24f963c987eca7c7023c06d53e1857a496a9efc089015d4f760bf807aa7b7120425153d98e6e202a9ebc129037d4f5633e85b10f7d4f4e93c87eea7a304a4220858b279f1fbc9e6c8d512954f2e078833ea79311f426353c7892e161c28793c5918e234a9e1c18926e94f062f69384a77f19ec33a829f0d714ef62eb869d0fa14eee0e490e2818b0b14062833ea77311043f753b78f2a4dda9dac70d0f4a1ff29d9c93927631efc9d7c8f312651956353865489431c3c250920ea75b0b0c1a153ab87c60efa9c3c70d270d4ea604680d2a74f) (ReplayFast.packedGroup 6 0x57e496a871508960fdcb0493152c16581ca9b87d50252278c2ea961319314df637d849726f9584e22585fb1935278e09489e30dca01ec35682a5055254bc1825537aa6e007403089e312da04dc7558129144954de15587cf00f6494c75595372c1e2cfab08c5851ec9583e7b285851eed54de77e81b7035639dc7708527010e54dab05c71525aa57e4b0486db0dca1dd43e987d12c1601e4031806b2bfe54bc6e04e9f8252125c74f560d9402005400981a7145a06347638e8f036e396ab05d2d52c121dd422587d129121dd431a863b04c21f44b0584e71e2a3d947c18641193e2d1c69f81291d55582e3ba87d30c6a581c78a8f651f06190451d8a3922f5582638a844b2c09581e31a8639094d5816033807101ee03f47a5531597324c52b01d30d0141580636d86350c721d6c7c182ed1e2a19047b2852109514b5696a83f6abff0d6c155875aabfb062410a8ec6a5ab4b546c795fb8bfe358aafcc7750e2a1ff2488c7831221579e01d95e6abef1e0c31b863b07b60f742378280abeb3c4c75483951e892e660338069045d2e5631a8637171f2e3c5cc867f172957ce0bd813aabdf139407b85230add57b64a988a3081d505631a863700ca018c35943f79ade0fdca0a55eb9ce606dc75255dfabc61f5a9d3c6350c723c6627384a693e757ac0bf8067045d0fde78c83f70eea1c543fe86350c6e27cc99c93a72bbe57b435955df946a28c43c187750d5a03dc03d926907b527ce51a82f314621b6caef875b0d5627caaefcad3265b03dca974f5b9052577a78ccad307ee57bc22587830e2a3c647ad931d26593d6e51886350c6e01c47a5835d266235a46b58d6d18c219fc22e8f5aa65b3c641fb8a310dca1e0c31b863b0e2a4cb46e095ed05020f62af6d33907ee1e0c9a2c29f07b137060c1807b054e3702996ca310eea45ec3ea53158eea57ac99987d49e330fdc22587830e2a4c5498e8a311e314c5636d86e50c6a0c141e3833a9e3318d431b835506ae45ec99893389b830a8c182492b81ee159a1fbc92b07ee2b4e3ba84ed262929e630d8be292a318846e0492b8db61b8c3c0804b0092013c2d78543154a186c53c43f78eea1c543fe88070892112c36d86e50c6a18dc31d892b08ee0fdc99c87d52be61acc13083571f760c1429380f70ace02c403d80850baa25421fbc6350c760f341fb826115a60d54518917a95a71b6c3728305067a00e4075917a9257112c31a863b268a24ac548c2a304c124ae49593450e2a1b94182803913e703dc8bd492ba68a1164af7844b085e1e0c31b863b054e0c8caf68f1908de03f449549d9900e4cbc996492b87c618d48bd8ad313e626044ec879b06da24ac4528893073604a454855ed8c6a18dc3ac93a0a68b1dd438a87fd08961b9431a86370c764ce4af982610d6657b401c9344abe7112c03a8b45193a04ec75595f1825234f2775ceeb1dca0e5474855ef88923372af6c7750faa1b6c31a86370d6657b47a5852701ee159c03d80b10baa033c4a855ed8c6e18ec3ba832306ba01ec93494c6abd75784a9255e986ae1d6aaf3c10d2bcb021c94e55e38c6a18dc03b80750d65578603880f901e63d2aa2fc071045d50566b992d58db6202a824c0fd0ad93a2e38e87ab2509340e3d4941499f718442ff8cfa95c733e43028d0295330ffc3db945f02850eee02183bb202d20ae41585c493ef1b4436c833e93db0e54326c13720150f56388920e877701148198047208e0f541e890390c9a1e8c3d48653209227b427184dd209e0eec82149ed8f521e8c0229033008e411c4fd90431d16413c1ddc7bd15c62a6481785850776402a329c1770b4613842f0464d808a40cc1e8903907aa011c82392232016193482481770b4613842f091f50f421f2482183c713ee413a326d2232016011481983d120720f5402390470ca6161482184dd0c99194e022903313da0e5481783c70c9e1e8482787bd15311936911900b07aa011c82391f508fa27ec3268653209d3a2e14f92d495c71ef43208ae293f711f4253465387aa011481983d120721ef454c89fb0b0a0e54821902f0ca6129a4fbd02f072a19044fb43d5808a40cc1eb83d507a240e21eac3e3008a40cc02390471d163a241ea92632bc21e1c2428580abc316943c355df90ca0872aeec6710fa1576e11b825c8cf30a6c1548678abb30e041ed55d7870e0b1c21255d58cba0a9490755d38e2e0c22ae8c17d0265560e3c69582ab9f03b49d455cd8eae1d4437655cb8096012410755c981f24ccaae3c4972b2551563cf9454ab8b20f442b55c38e0e5706223943c927318cc49c55bf8e624afaadec17302b156ee93585eaa5831cf496055b98fda4e943df55a1ab421d1a9d9c71f0c661a0c9d955b78e7a2042adac8f3128156ce4a488f90e8d56c626285a6a65720a499555af8e220c1aad6c2671c4d56ae34287beab53119c97a524d8c6e4932ad3c7bf2b4b4ebc33255a3a50a1b1c20655a191e22472acfc11b0b0156763de8586ab37208c43c5599a9324a12acbd3db094611f42d355959cda23aaac9c6452b23143c464c8c911f9482625584e92411563e1528264ab1b4e6c3ea558b89d21292ac4c6970fad561e1f185b10fa955ce3f394f4a7cb0ac420653ab8e3a1eac34295732509246e37993e5123531564ab89551cda23c432387c104824eaa48dc6f31236)))) (q (q (ReplayFast.packedGroup 6 0x4d2910c0732441592e140802301a5592615582a30cad591e29287530ad15916047832101ad590e10d925f025948a607e9228ac830c94140802301ad58fe01b84d725b1537e27294deac7b020c05f563b876a57ca496c92d1f2606bc7cd56398f4e1e941304ed59daa06ec0d78e5aac6f0c0c18480f5016158d63128f749e7f023494e4e978092017c1a183669d273a4c7828f3f072e3a5ab19c3f51c7537de3418df6ac630e4c0b3812aac5f0574080813e95cf2b7c9588ae6ac4f1e0c0fd81f707c136be31a86371af258a46bb4cc78cfe36ba662ccc519921a0c663561180160922b06c0eb010a034aa05d40b04313b5676a81ad1cd1551e01e803906114bf637287830c6a18ec3ba83070606579c97e553781ca548e04080a0aa2f18d431d94bca9db05f42f254eb826a0f02a50c0772a45419e83383c0a5fb0f04130506787b63d7e0b895169d3703e40bc822e9d273d7c74d83911d253d7e1c983951e0d041e38a8775020e1ffa790c52701613c76a50824c9d3f00dc01a8f089c7b08cc97e4c9f993e06e40d78e8e993f3a6c0d58ed496d705eca734b53908653b21fbc3f71cd206dc74d43f783720fda511c3cd286125de00d805f0161190e1d98e3a8b97021406b43f78376395a122c18309c217920adc84f0281041e08383f70eea1c5431387fc820f589c2258e9f07ee188c22487750e2a4f04af9815b0f6e3bf47558f7702ca18d431c84a91c760b3408382451e12397c2c285cb01ca23740db930d29d6419a122cb6b020f581471d95f30c6a18e4254908729ba3d9431a8585020e34ec66b8b3f031a3b2a083c16509ae16142e58c9f020e34445118d3f11c209141218121091a4b6440b80dd00fa02c2083c58516d225dc5938b5316ca190c122810696d718d431c84a92c222daa5c5c915114e104a5b5ce3b2be618d431c84a9210e58345b48977164e2d4c5b282450df63d94083c4f702ca135c2e5906711c2040c08392d90bd60394936415bac4e3bf42258e9f2c5638f438a83f72be618d431c8775278212a471d86db0c6e18eca9b85512bfe1d6c26483ff05e60d5c0ad817505023aac790960d0c6a18dc5b596111e1e3d7c78e864117152dae31a863716d62da43408b6e9e433dd47898ec11ec639d479084d70b0a0a14aa3553788963a7cb168e3d07ee57cc3ba93c11d5654dc5cacb951f0554de0db953729ba39dab16c07100de0ffa743cf211e6a0c44743562b80ee01e41ff4f5b81d23d6ab14c6831ae94eae37893aaac4f1c543ba962507ed3a7e38a877507ee3a7cb12c62b0ff9588e0b981f90449578603395e0ac4307d40f883daac3f05e409d561d881e06fc42e88a8ac3719fc6c34dff9bf619fc6ff5613828249742e24e9f9d3e3d1aafcc67f1b014c56341868517153a7e74f871507ee4c543ba87fd0c4e508a74fd5f9262a0fdc2258e9eac1b06dc73b4e9f8eea4f043e98e9eabf357e477e560b81be4b62afcc16b2bf158260868138a5ef04cc03095e6972b4bdc5ca55f98896488c1fb86230eea0b349e08ec3027604e40378021021a02c47708e77035a57e274fc6350c7212a45a68d79194a347c74f8d44ac032cec59f8497168d327e64b8c9f092e324aafcc0e501020724050952f9062086aa05c861109204fa98ac4ed089658541fb86350c6e18e43ba8715059a1ff4b0393150d5e1ad43a2807505060aa409d85510c4e421c77e84c902d63d947bb8f6d1e72135c0238eeaa62b1dd431387d49c831394b034e3d8c6a18dc15586b500ee0ffa71dc6350c762a424f9c9f31c761a1472049f38d021a0c71e43f7a62a27cc1fb86350c6e35a46b586811f054c561fb87b70c6a18dc98a84ed0d694c563ba87150ffa1c54372844b2c2a0aa4182807500f218d44f996070a4e2d146b48c9d1a7a04ec74f8d169da300840584de99da23b2c1ca8e8e93e70fdc3db86350c6e37a427589f328161ad2778c6411de14bde31b93150d062d2296ac15f028127ce6f484eb13e60fdc3db844b0c6a18ec38a85e5291201d40c182612bf23bf47c186db0c6a4b543ad82f31e8e3aac78a96011cee0e540db8b2a9dd703a497b4de987ee1edc2258de900ee01e427683ff284537a61fb8de90b7e3dda6f4c44b07ee37a47758f830db61c54a974eeb889601d409d89f30e2a581437287752c2a0aac15487fd1d560c1459f8c970a4e02c477580872a6f06ac770552fa5aa0d6c3ad4de98c7218d425387b70c6e18ec13086b51bd23d7c7878f750c8234fa6f4c6370c6a1edc35a85bb28460ffc0ba94951f0618d431b8de90d02379a4f9c715089658141fb87b70c6a18dc4f99333045e01dc03a86b528473e0c7bb87bd1e8d4b5696a86350c6e35fc3408d76a62b18d431b8b9397261a045c652d58c6a18dc34186851ae9278ea118bd087ef4b54569844b0e2a4b54b04931508920fdc01c803b2c1a25aa1fbc7150896582c1fb95f925aa58243ba93152c0e54dc3ea89e32c261ab4a9756198826585e36685eaac2725b403d85d5168217ec5a149e38e2a57e4b04844b25aa4c54b0596072a6e1dd43ea94891d56278c77e9613192d585631a863b054a0982b09c1ab0c6a18eca9786ad0eb209847a585270162021c76883951d9554be37286350c6e1acc998952f054a0c124f1d5f908961dd496a87152c124c54b0596072a6e1f54a448eab0eea) (q (ReplayFast.packedGroup 6 0x10418d57619d16255c736958312aa23c4abd86850f565d843df816f2c7e22749245763857a0c0aaa8d7532aa15d863429585ab0a3a2a703c78d0f26381a5c5c7e317155d7e15586b8aaf71c743788e8b0d0a55eabaed2bf0dc25c6abadc2bd24015d6615c870b0dd95d5e1159507098f138c2635755870210aaa5ec7172ba652f418357538046009c0d0573d8fbe1cac159845d122a229c47584150ede17aaacdc347055e566c16e5499a9323a2ab99c43f055e0d1c9019355110225329e9d3d325094c7e2b0931eaaef55dc9769440a8070db42199402a7cb0db421893e49bef1a146fb556d8d5655b2a0fc7e9283d515e3f49456a44f18dc913490f8fbe243a266c4eb0999550e0b29542ac870594b2156df82c25b7a1d2c17b07493a5e0318e96a5fb1b4c97e54cb89c6532a9b2c7e926c9593e26d9732a7df1e549f74cfb82be593a46bc5b511ad2b8e67d8ae2aacb01a4ab2553d855654f2a61c6c329853d2e3698f4aae73058cb9e531380964c4ab2cc1672cb1595e0739656acdb1364b36542f8c6a50bab5cc29f2d71596e0b1965aac8f13b4b23564181de5902affc70b2bfd535606f94d4aaaf058caab554d85165532a8cc2ab2a31535e27494d6a92310c4a48548d887e52329cfc7ad273d5cd62719738ae3b0a94b9a56f389c65c72b72c4472de553be15294ee8a0b1414b7243a385460e8ab47c1712d1d59d62749674acfb18b4b3e55e18da65782b02c6d32c09560e3789582aa6f06b4a9b553f82f654faaa4c4e32a9154261fa950892731c9449c548588925212061c0df0185525e150949692631ec4498492582ba2492490c7b112410c8e14d832291ff0a9c47f573b81d65ceab31c0852cc55d460bc94e6877701041dd49fb89ba27ea2e5c0eb0b955d3e23995b6a7f71ea49fd53c989ba4f229aec4df26b9179e36a85e6a2c300f48b0574d8e8203441a1490f8c66243c958571b88ce4802a19c37f2e351a8e1ab943289431a8c250574b889650f2ba4c8ab08255d1e27785e4a6070a9c981563b82f658eaba2c4a32dae129aba1c0f7016d5d0627585e0ae7f1c4c402563bac765a02b9ec5990212050ab9dc08529921d04069541b84ba506c12f424b85161904119824aac8b1e8432b536b81de035cb22936aae7319c426457378b9e16b2a5bc4e9296d5cd63288260ae670a5c0b78828ae6304d409d80212d0a095c057572f81ea5b9ab96c6e10dd6150a266c06f0baa1332b95c0fb045d5ca607b852729b95c9e4318218ac7b072cb1e447f88fe128a444c88910cd5c9607d9332a4530aa49145723812a024c37657218a1a5aaab8fc0fb0add5c76336853909915b2e07b96caae370df4016571988fa537ab8bc0f10acd5c5639985012e271c2437657118dfe5c3e27b850ea62705cc98953eb8fd24faab86c3212e1703bc7d8570989e6143ab83d28f0e955c163cf93c0ae0716b445085a6ae0318e431b87810b4e5bfe26f84c8adfb5bec5fc8beb0c1e3012b7dd6fb1b92185c70a56fb8c3a184c6e956f982f208921a0c83710920304002813e86730d043708338adef18cc38d8822adeb1a5ca8356f3a4b61e9cb78c6d910095bbe4a48e6d0c915bb60769380add71de41ed56e981e65b9e04380aea7671ed42da93b2adcb02acb71c2bf012d53de0ae94f6adc34b6447085c884e309c445f56df87d65a7c09f56dd870a0472b6dc4c729f2132aa7dc11b29f55b6603f96d8a8bf01d4a2f56d981be028ab6bc70f0cad5b5617486ec801f003c12556d389b24b62b68d503016154bea9780a2ad9f138403d56cd8f9a043ab65c52301615b260e38224ad8f4b64433821a9e4303dc79056c589da1c44b61c7530d715b061ca964e861718a40c085e486030c0436c830aaa8701fc0db8057261a210c05184912a855afe0a196bdaa7212d2b5dc02929c159860c09660ad7319bc14087350d6d5ade01080aead6b3de410e568b83065a2ab59c1b12d4d5ac627484a687ab09741ea8260ad5f03cc05856ad8256497c10c542f86f250bab55c47d09ba128ab54c5230acd5a9e04080a2ad4b0aac03d56a3830203b411656a1827e0fb4b4fc89f10a1513e0f8944ead3b01fc06f80c0ad371a84b4cc7050eb55a5eaaf8158a5af086496b83ecad2b0f4c3c3569389c2131ab48c08501d602c2b47c10b04060562b46c3c90f0d26ce1529242936326cc4d8807aad170aac1ff5689810e24f2b43c10d2c995436023950cad0b005400e807aad07004c00d807aa4af495c09a5681821e04d25a9d30d16a559fe03780730bc959f627580fb0acd129623f84a4acf700140515679826e495e92b810e876b1ac415c946887470e8c13043a5826e0e941da8786acef075496a539b875e4e6aaa0c1652a81022e1d792468113022404586ecaceb194425254e189d25382b39c317017d576e14c95daace30094251566f83ba528ab36c47b0cc612cab35c201275159a617a8360accf05dca27566596022c1430a8b12acc703ac0575661807203cc03d565f8a6e14f4376565d89a211ec2588499116222e246bc7af0ae61e3c3e1893311ae1672a82c78b0fdd150622595048a7f1204254432d8a7e1504376432186420cb4376565b8b320502b2cc103072a04aab2bc2d30149193e32783c6acab227c1f4565390ee09bab28c03502c6010c26d946eac9f0a3c1f4564d82fa) (ReplayFast.packedGroup 6 0x23406b58a3a07a07648a74be3981a2fec30a8be2a59f1cd496758a1a39a47142c290a4a7d74facbd1589f80fe037c05257598e6a5d62c4ec4e30b59626e2e582068e7f1f9c39f92ceb03f5c8cc0f5899a2d2625e85d81b7200162569649824b12711cc4065891a07a07ac86f5861b0c210b2c47c4e5095562362398810b117064cbdf588988925d6aa3ec10102ba51f2c43c4472eb962161df963b0789620ea14963b27256206b9197fc9f5b06f47d6587f88e649ea9f6c44927d961f6b3f9332a44f489c0478542b0f7451cc015879830208b2bfdd74709de5fea46bc13d07c6235aa16c715020e50b2489c9132e1161de3d2870d0cb961d601f803d0cb94dee3c7849726f6601ac39c47325e961c6239986f82ae0832c36d62b274561ae120839cafd315ccbf4586982aa15fc08e559da5c6125cace58678d2a541aa1cc63328715ffe12d953b2ffe50a2c32c38108ca4b0c0ce931d03364a72c31c08901695fce4a092c92f7e15d44a388d11292231cbf99462b0c30af422b57d7afae104ac2fc18d0bd5617639c8674b0b71e543ee85732fe161660c98189170d10a6216842906f6115ac2bc641093561563d09778b0a7135cb705851858611a4214584f86f65ddac26c1670b11612e2798914b093340c22958478e5a2452c22c18d2fc5610e12d8452b0831efc2c19582b07f48749648575031a6022c1ec04d009e19eac1dc6eb060921d61358875109d5f0638d97c0b04b6094bf1583980f20a02c1bc4ad0cd560d611b83dcb06708dc14058318e361a0c3d68666b05f4c6c10d552f810203940d6952eb05b1c3c907412b820604aaa3ed47d027d497e92f821ab05700cc01b858aa537116494d58298d061eb43e058278e1e1962c12c18728955c6e15e971ab047070c1ce889310b55fc631997f0b043043c09c576987065da244ac8d51129607ea7d819eaf631e6437a97b125c5607624b84f70dea606e463850ea86b1e8ca1a581988de514ac0bc46f24f512863d484a0830b052c0c24939920a24e28b2c58522c960560ab820691932324a31581391aa223ac08c18d2eea603e4558410b01b4b24bdf522f8f1e48bac05c8e7114660262f586cd08215e763c7979ca82f15cca0b5807892e560ac02c087034d600e13f83d8aeeb0634bdf5147aa0e5dd4115509da28e06dc84e5619a5924874b0c580183ea0892bffc48b023e162a917c7af245d248e491874aaffb53ec0d357fb80ea1ae2a2ed7bf28ba070abfcc71f2fef1a1437884972b0623de47b8746aef711bcbbd5749ae925efabfac18d18095fce0d8858aafe31ed449452eb8e361a14378939f04a224ec13388f925d55fbe13383e307b15d961be9764af9f15d439082b30fc61bd4bdf97cf0eca1db4bf257ed8e6e19dabf5c26707c60942bf4c5b50b115f9e1568914afcb1f8c47488ef12524bc43658414afc715d427d85eaafc31f8c0c997cf89ee5f3abb2c2bb2ec95f6e24097daafbf00f401c8300afb354ecbec8656afbb4fec681942f09025f62bedd3fb1a065f6627484a2a8531ea4a1457b3892e5ecabebc76d12295f56b16924485bb027c38182dcafa701d4037835eafa303d405957cfa4ea5efabe6d0a11fd206dc8a557cb8e062452864c2a706bd409e81381eb21915f260de914aaf8f40ac0f590cea00f07540ec90109f4f3e9c0de905303d6401a7d3cf8903d63e9abe2c1b321e55f0e15e837b088a10aa9f0c44527c15f063418748ab2b1e6424b95952f7f15d4bdb57bda8d25e3abddce6d118e4dc2ac0c6f12b015ee60dc81bb1f455ede27b85eaaf6b02240585637ac6e021c18457b38de21a14ac197b191ee1d22acad5950c915ebe07a80b6af5b1e6437886850aea125c27b86452b2a17aab78d6f108555eae3429442af531c843a457a7a076452c0e890dca3f3118c8fc57a5aef24e7425152a5804a4a92bd1c4692ed95e8632b865b09ba11f438784a2af3f01cc03b8224af3b1ebc2da87c2af3705f409b5799809e130c0165797853a0a02bcad2750bd55e4e07b96e6ab4b56943e057919ebe0f0abc7c0f904495e3613392bcaab709fcaad578ba9f60682bc4c07325cd5e1e2ba85eaaf0b012c024820caf075aac90784e32ba95e0607e836882eb4b0c0ce819b07021124223870d0f4a18d43f4931d240a49bc0158581257a09f40ba56b986764b941a15649870e5d4c21655d5abaa1adc907526f8e1a1e94bbc803f273a18d43c394fb090e120437685812c920f64aed96b924dd59263d2870d273a592412e83ff24de053cb5c83e0a73b5de403c84e927394ab69568280a73b097432b42518f5a1c6c3418667275e1f020bac381263a18d490291f70afa00f4aed802d07b20f84128817507fd4d1638882ed0cae197427492d2a3ef195c32e84e923ee4e749a2577f80ea0a7409a83c2aefb03bc1b453b38f1e4ecabbdc0d104155de632e95d504b94fae1bd9777033a066c94e84691c4e49ec13c83b126c64faabbbc2c308d210b2367c4f70d9e245497888eb12895cfe04380b4a9d717b4b9f54bb86f653ac086921329760f02a75c37b2a96097c03a82a329d55dd6155977389c61ae2bb8c27f2a0e0f6433e83e30f815dbe33e8748aedb0b0c92d576b82160562bb4c2c104f208fabb3c6f90f26191abb2c253047d48ce2ae9232aec355ec74583490696255cbb08883008a))) (q (ReplayFast.packedGroup 6 0x48c23298471ef9048e0628cdd1ab62d142ba878f02ea35342da8123193a04a42c488cd2592183c6959103221e4b040c58bca824705d46a680c519ba356c0919887220505d60628cdd0246622461b8381146a28c46ad8b450f1e1f1464e92270f5605d46b48247103e345c30a8d2b0a9235b4ac083e30c3249ec5e54175a44e1eac5a28123146228d40628cdd0f8a327409498890702356c2ba87e50f1e1edc3d2870d26ca515c216926f2c92389c0ba82672bb609f4c3386570cba35ac33e848b0cce233c2c55227968a048c5188a35018a33743e28c9d0252622461b8d5b0aea1e3c3db8d7331ca56fcadb86f71a56609447588e91cda231c46892950b16345c2458713244e5eac6b452278f8a62241c087a526ca5de4a2b81752c911f163d38447284d0956b9181a6818b03146ad85750fc2048c3f28a35168a32740c6812908661b24c5d87ab0f5a1ebcbf197750bd635cc6b58d4d1a56345c278910f0c6e1cdc262974f0e26489c37640c5818a356c6a68255220611cc3098bca84ab03146a687af0b6a356c5a2818d0f6e176c09182552206356c09187a706f215d43c7880d1ada1bc4342910f11d623a473688d111e2191c2c487c50482047c1f183c2a21f5f8cadb8d2a84ab2d140c68d4d1ad20954881c6111ae5095631a87a706f210043f2880d2ed6620c6b68c3704aa4dfc6308361068e440a12ad4fb0b0200940d340c5818a356c12a8459221e35cc9d58d6d0f562d140c68619179611bc630872b250a254c47397e32eea34aca17c5491a2d443e6ad98e104ab356c062863d06f2048c3c787b704aa35cc8878d6d2756186422e8bcb18c2055cc3d97eb1ad5443e3838d73168a063451a8a3106f21f9430c8bcb02ae49ec95e83e304ce12846b586370e5e514c13e97e718c24d8c22e9723223109566ad8b45031a18c43f0880d2b6e35b469586f12fc61c7c27d88eb122a0acc9bf8c60818b1e3c0918d5b2ffe1eac1bc8575168a35a40c69883186e10dc06284593016254c7458d6d30ce4a12062c379310630dc3868b450f561e9c0628d6d31e648ac5e5815724f65fac1f183ad1ad6195ca29867d18c21174ac240c5968a0de4c418c37086e1f94a17857d0e1a063451887a70c322f2c93d92bd04ce09541d686572fb219f434a80c51ad63184498845d3016240212ac7e50c6a58ec5a28379310630dc21b942f0e1a28d451887a710020f142f88255018a4d8c9568c610e5e1174b91910eafff0de45a28d691ae65ffcc70c47331c22f2ac41c6350fca112cc4157ff8e1a06342ba87e1101a56dc6b68d2b2fc61c7c27d88eb11d223bc46892f12fae30dc22597feafaf10dc15886f72fad63d622c8e8ab1e7117c90598f1a3fe3a2ac77c6370d5e3e0ac76d0a52c12445a9aad16107b93c967929354ad5f021cb5748cf919e2402c75c45d1d1563a69b185aab1cf118494258e59ada35ccadf8cdc95ab1ebc56a54c188ba1cac15994c0abdb062422f95ed25092b563c785730b6a20bc56a5841868e1d22122c24524f50e3634286f10f561e3c4ab8955308239b44788647071a1f02c20c6850c621eac3ef878f12ae255473688f1308224a2c33c72b0e463184c338d6ab1c7487447a57eb86f24964bf583e0b1c34accc6fc6171a5563761628342ad6b03a4b5a5275a4ea5f8ac6dc6950eb5636639684f31045611e2338cdc9d4313ecc234123824635c2364c57502521e3c1b6818d086662ec2f586cd0d923a8420958d781a20832c6acf790289634e3708306b1a31c1490758cf928e23442c454ada95a1fb2c66cf5f07bd632ebcc849f893e1222c62c0e504390f9e3c785c307ce1f0a9ead44527aa56c2c5fc70b060d048ec5f98c5024611946ad8f7d9ae619ae30c8bca824762fc99298c507021fa4c5f87b7263a17cc6ad85751ae61eac30c8bcb02ae49ec12287812c76048a118c7230cd5048e3bb84010fba1e3c5188b4528ae4d947be90eb217610bc216962f0252048c3f8819d10a2251c9b1892904620ddac64c4272c1242825fac61117e94fde473881d27ee5e1ac63c45d314d6316c5f878f19ba356c6b986151a5617cc5a28f811efe10ec3f891cf1282114c964983f2eea117468b951f18c1630e8fc95d7050162fec5f98c188ce203ac5fc78f101e1164239847119ba35c45a28bcb18c210ec0c482b326e61fc2122c5a9048a16bac5ec2b3082509663d48259078562ee1b6878f11d223bc41088d111264bc42c4839b08261eec365888eb17310ec3f858b788724992b20c29b2c814e769ce987500f5512622d9448a99f0e0ca6758b5813e3f7ac59c7070ff90e9e1d38786b16306ac84f58af807a00ec1e257e78f4e53d2bb5c7a72ae54dc60b8976a921f1c8c487521b816a5cfc16492c29f9b231c73686310df65f9c9b843759d163f34c03425984b20954140437388de486a124c37506e6204c43482489c1b187c70653798f4e4de2c56c4ab315742ec8f6858523c162a607995248ee31f7c3b858a78e564a1253cd1f11d1525464a8861f14f125464a88bf4ab471c7437993d2aafb1c7494854c3aafa25029d7c46f24b1372e10680d121511dc66e5877112524bc44aa95a29b971b2ca6144a18d024e7c9d78930818b1cd413c83f306f24c74250942f24964d8c1ac80c497c72f8cc5386210c32372ac53ce290c2e375ac52c20d0412) (q (ReplayFast.packedGroup 6 0x1eac20487890ef2251c47884632ee133f65d187ab1c0610243d487a30f121de466f827f19fa5dc45098935228e2074c3d98b7187133f62378cf3979a18646ae4ceb89c60a9435c4ba397461ea466f87a91c06656c20492f519d611643c48bcd26fe318c1599373168d33ae204987332b52f66a2295b11efa602a5d1d95b2b521022533d7bf24d64eda509c7793005194ea29865304551026509840914ce380c3d487a70f121dd43b98d75129e337c5d193b70fda346437992ff1aee0af4b8a8d2d0c2a35725d1c6330e561eac3ee8949128247c4942845927c230e497f82af122a357427b84fb1746346469685491aed253e39582b308ba10ec4a7986494cf299ccad4ba38e4e1bcc34195b30fd912fe25f85ae95cf4a14b0b895294cf102470187a90f121ddc6ba87ad0e4e202c398873d1aee34b434193b31a9e299c2d385b13299299e37984ad2b6a1992204c7a918c64dfc204995a94cb1c249674409b2b2102422c8e030f52118c5a38a6719c2619421d894123e260fc5324a67a562254c40e8a15b0ca337a204d9591c06653c06287a90f121de42048a1514ce34149cc842f0fe225048f892b11ae9299e70187a9142a29944a9881d30ca2df2532d2b11c5528563d58e03100e1ea43c48615048a18643088a152c2e254c9588ae715ba655250ace030c321ea43c48a15181e2ee495a93e10e022e8a50ace030c2218543d487890ef2285495892b512a61bfc9fb81872eee33ac2a38cf2942b1ea456f8add32a63762204c40932a1284e3d48b46881365643d484090c2a284c30d8a1515822afc9f58e0e942b18845e64a139c061ea45098bcd08be337a509ccdf0f561e243bc8777168e61944a388f10c36353c447d27b27e24852204c7a91a5a6564ca780c50f52357470187a90f121de430c861108120b0c9cc842d085e061c3f8894125925efc2a38a6717b23664532993e8813184430c87a90812284c50a8bb9327e33f2204c7ab1c0615d431987dd0f521e244478947128250e496484092f7e151c68c488f8aea1f743f687f10d7e100c202888f10425e1acacc7a918c5653e3d48c63329e6564cadc7a91af965663d486090c1a181451d8a391a5a2f34c9f8d4eb2af1eb49d88930b2ab37646079953b27e386aca8c7a91ae9653e3d4937f18c565363d686f30d0656e2adad5b50fd9227644e83e8b29711b44074e038f4e1ea46bd4dff8e3e1c8463d4dfd9ac61a146ae4df99bf2380c3408dfc9bef37dc6ff42cf859e1452ca4c4e10995651e07c8368b28b068c89056a589da5a92ca1c1292175650611e83dcb27f055c3a080d108de0dcc10680fb327e09e413a9941293a4ae42d4809309721e1419f891f07b565060c084eb00f564fe2379277257a5d3425f82c5299d61ae094986ab27b008c01381a6b2771314bc14e3d8f1e1bcc6b5922e850b0a1471e5529909a21cca94593980fe02fab97c2f32e5d64de3cf87fcb26b1f342d08786b26746c48498585235564c68af91670b0a4202099c17902654ff60b4810327f92116422812eb25f03d41b4592da5c6125c464592b892e38b2c94c1872f59649e05a973f059210aac92c02100de04da9f9c2c327e5648eb8a8d36b2435d9c99b93e6b23f0d5c182591d89ee2452c8dc435195163be9d2887cb17318d4c7752cf8fd24b3ac32c79531715f9e3f297e6b0af1364c2b57c9836e5f22ab2c0612ac950ae3cc942a84631ec4118542d8fca50b2a8cc6e530c94b8e3cc92e29c0f1e6470354438dfa510a1d1c4ef2a3108ee11d83a29533058c54c4c558f1a3152c8cc7090eb5645e219843719523644c8ad74b1885644e368880ab223326cba58c348d9723a4477892925e21b2c209590f8f4e4e12c7fc07731fd64360db94d4b2171e9c9e059098aea15cc70a58fdb1fa4f9ac83c70d30e964160378566b1fb1a04c7e59038d0656cac80c0d1243d244e2798912b1ff01bc2b455a18e361a0cad058fda74a4be2ad0d5a125f1328e6518c51068e30a2a54c631295256aac7dcd7d0d0a362aa68c10129a163e66b685ff1ac163de69e98f38bfe34eac72cd290bfe34aaaf4c70b0e6a57a2c70c71d0e8d636e27284a28f8b1ca43e258d991120862a10c7332841584e0b19612b0971bfcc2558cb8dbe14bac5dc7e30e560acc48a58878f4e2002ad5c78d2b55530e3f294c2ae971c54ba558838e8250c2c3dc2b90e6a0d5c19d5867895a2482c23c09f0e06144a9fed3fd025d5f96bf285eab04b0634bdb580b898a16babffd0a5210206bc0dd906d29ba3e92178c2b906790b8617082f10dd95fae0da8fc8afd3221c1a757cba6c64a9cc65802caf5712b42ce55af857a56babb5c43d2c930abc1a382dca6e710ecc5c818926e5585e40e93f7080e1fc2ac2c2bd06bd09162ba8244ab03062c890554b823e0ef2a61c741285952b693c93e6873704a4219839aa75700749d54d178e161d6a361cff308191af63978d16848b091435e86c329861fb2a13c78f2fd14fa637987eca757018409b5395854e494a937c37b078a0434aa552278c62503c9f3510f897e1222881c5e50b553df60a697469ad74fa449a4d178e0a636a51ac2b331b11056b0b8414924f111c92d86d92b81233e3f182b10f8b13ccbe546578f1e4e52122c7dd124e24a44a98947295905d61a390928247055c3bb8779048903166ad80c519ba) (ReplayFast.packedGroup 6 0x5dc46a94a658a8e0b3c57583b92caa1eac20487890b6a18445328d61293256aa532c7df0f56312c2b9840310fa25244a38e6d11f223444788a652f3a56746d14c4b8ae6489a590c2cf15d60ee4b2a87ab0fbe10241c58789164216d43088573189631cc642871d2b5652a449a8933103a47c443e8403250931ce395894f05661174bb08b8098970b3cb2a86050aa203125bbc61118bd2c861678aeb077259542048b2108ba3172590cb2118fa253c5b94b21ae224f9c362872b12824b24bc3818d16412bae3d3978d0c22355cbc68aeb0c2a1e9c69a4aed8f56585a575c2cf02ae391402784ad0eee3f341dc840108121e9c3c4980b15d60344c9f8373002600540d34aeb8f564d1c6c188f38d02569a1dcc7a7077235941dc8e172caa0b3c3d385ff0c2a03144798b7715d62bb46828c7295db0b3cb2a85ff018a184430a87a90f461e9c3bc87772f4611a41d88aed0a8e49ec6e34aed88d20b0c6c98d9d1b6249f4ba694452b620a6c27787590d712bae5bb8e17077223cc30a87a715d6376c6cc8c7895d7312cb2a8b771c2e0ee42ba84090f4e4a645768aeb327e3232625cb771c2e0ee447986110f4e32046cc8e1c96ef385c1dc88f3059e59542ff80c50c2210243d3868119da32046e897a30a8e11146ce8c4b16ee1bec04f992c99db33b420482cf0d021e24ad6995699db1ddc7e648f3859e59542ff80c50c2218542ba84090f4e1e243bb8cf519fe151c676929919c21a0432b937d11ea16c447998670b4d4a663c48777288a56c433e85b126f90ee616787ab08120ee494c86150c224f9c4a388f13006338466a8a1519b1600e167840927ce1be43c493238d021c8c95a845915cd4a6666d83b9859e385cb2a87ab08121e241dc93232f4611a4217887d1292251c73688d111e24a64302861b0ae65e740628d292b3a151c68a53239c2e317c1dcc4092caa1e249f38949118e0ee4c019323163d600e30a82cf08124f9c1dc894911f229946338c570a923162bf7c68d07d1299637c871d0d0a1d1a1dcc2cf081259549f389412592251c47889491cda1eac2ff80c50c2a1ea43d187790eea5e8cbbb83b9030e5e1c53384f114ca1d1434295832b56161485e8cfd0d5d2996bf7854714ca34c2bf7cd1d0aa2343abb8d80725ff4cdc9db4e179c2e0b3cbf796550f5610243c492ff0b6a184430d85731a524f9c4a388d111e2161cad584971ac2152468a52ffafde5dc416784092caa4f9c4a388f1129223e4463872b2e2211649f086150df21eac3c492ff1682349c61993231a2615246a9868530815dc616797ef08125dc49f357ef859e10243d387790eee5e3430a86111a6a355c232815724f64af4c0583e304ce12846c1578d8f4e3592bb8c72b0f56251c4a088f123e24a1422c92989c2f1e9c6738e17059e1eac2048cdb0c2233649f393a5111d385e39582cf0812116470b97118f5652b6a569284ad5b52b49f856559a7656d416787ab08121e243bb86150c2234e40ab8d250b52602c72285b11a8212b4b0bc68127622482adacd3b28d718645e253f18e56639a9f5c42f15ce21f2346c68d051e5d9a9d9d65510a14bfe232888ea533352c447c7890ef21ddc4474fcd8b62485240cc5bf01890dde1bb88189c2f1e9c6734d058a8e31e2604c7a71a8d2cd63d38bd4859f341416787a32bf51f160f89258859f1e8c9d98d8f059e1f1460487a30a9234ca3e2c6151c2d0b3e3d18d6f0f4635142049299059e2cd228ac1a329ba0af418342cf8f46347c94c8c0908121e8c16787c51cda50ac1208497118e1be43ee86311a6630fc39484f30e16612c28a8fcd055a0264c8f8c689f9b1cac31893eb1f990b3e3e2840925321be424b8e6d285618c43ee82cf25fd4fae22298bb19c91f162a88c08859f231c27982cf0f894c8e24b86f928c65fcc3f781b5037a5efc9918f7ca7ab125c4894ea185663a829dfd3e71292231c24b9710a767250c604526b857a11149384f7d8aea125c2c54e458eee16ba464c497119250aa604cc091c2d305633f8c149c87145c073874a82471e8c0914e178f46358a707c6f11c07125c93593b69bab4f9c2044c099a0a1e8c7018c090bfe3912604cd050f46380c94c84090df21e243bc87770c3217fc30a86111812375470b8bd927ce390c4a487b1256a241422c978d253d380e3d187a71b1a380c20487a31efa35149f38e0f0a8e347a2f4c7390f521e8c3bb95b1098a17349df441588ba62ec94287690bd2105297fc7a31a65380e68287a30c2a34ca682cd050f4634cc9598e029a0b34143d18bd30f46185c6b152998f461e9c6c6526ba5325c227bec7a31b0d383ec0e89489c071e8c6c74dd9a5c64cdc3f74d058f4654d46c74cfd8f521e8c2379147142533ceba78d3297471f743188ea1166b25249f34b2382ca5ab2204c7a30f5210246bc4ae7928e23c44a489050f5a1e243bc86672fde1f02204c7a9081234fa35dc5ff1ab9102635d894711e22e8c3d584090f52357430a86111a5a353c50ac7890eee4f5235dc6bb0f52383c70146bb99e62e8c3d58e030f521e2435d8a15166a2c8c5be872b08ba2b9c12246bb9c061ea43c493e12f8611640c387ed0d764a144a993f71ab933ce5d187a919fa0b0c6828dd908d233ca707cb4728d630e26ecce030f121de4212842f0fe1366623191f90762284a682ccfd1746))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c9bf8c748d474acc0c7468d8812302437c87890d1a116c0c99375167d1a361dc8cd68b3b4bb443e448f8f5e12bc39288f2877363040c743b1ab7e350a1bbc72d09f64aa20c7c3b9031e3522135c70b0d4506463f18a34831f31c41dc87a7031e308c6d187a7031e0ee416781910b6a38942d8840904d6394c378859d0eee378cad885a71ca212b43d6871b0cca240c48e8746832306441dc818f0f4e38e42ba8c71184609ac72982cf08124dec6dc8da30a8e378a0c8c3b9031e1e9c6d88e38831f10249f3826b18e216741dc82cf128e23c4917818f032230741bb8e470c0238d20c8c2cf03221da43b3818f0d1a10242ce8789128e23c49178941259209ac63883b90f521e8c41686c50e321c8424780c51ba210bc1d886c315da1b1c70a8a150bd52bb6718860118311b1e26294450cf60a7c2a286b88d871c7c36384090df20ee43c48dff1bba36645098cf708b21b0a50ac3b917f2387c64181931b323402416c59d129223e420487c78df21d1a2c1c5c3309a1f1a0c8c4090df216744a488f90322160c3a34191859e251c478859d031e48bc1358c71077230747108e4f142a06422c1c26b129239b420486f90b3a1e24322818f059e251c47887bf0b062064346922f12824b241bb848f8e3e31c41dc854717d61c7c3628c71077237fc6e98cfd1b3217ac0c98cf686ef31c41dc8c1d1c42393c2f4819199da38d20c7c4090df216743c489491cda19142479767006a0b3c4a388f112824b243ee826b18e20ee41c587ad0f7e160c9138235105a1b1438d8af5183a38d42f581910326063c1bb482d8f121024167894711e216744a486f90f5a1efc2d8922f11f2241413583b90eee199425687470b4e3882346c4090df216744a488f91b3a09ac1dc8db715da36cc38d87468cd31eb4c7e426b99021f747018c710b3a0ee4167840907161e243bb93e71292251c4a08e6d120a23c496492e32ece48bc5ee8aed1b4a367c6d985750f5a4e7ca1c87bf0d1a08d42d885a7095a199433486c50e4e09ac2f588710326063c4164e038772359c63883b90a92376e5eb8dd58c2e34da6d8cc71184636c41674dd19032031437c95711292251c73688d111e25d9c97c87c704821d9c1f1954b0b1136c630080c49b47185c71c4d058346106caec4cfd9bba38c430b8c1898e331c46d182cf1032320420486f92ae216744a48e6d0f12251c46888f10f8e5d9c3df87670b1209041f1811f077a10bc6828549077233f26d1cc811b46156c6384da38772348c2ce84091b3b4bfc9714d0588121be42ce83b9059e1e243bb8dd915da36cca8287ad128e23c491787bf1f9a367a638cc71077235640ab8777059e3f342ce83b90f1234144a388f10f8e0f8c92c8d9d08de31b26cecd05128e055c1dc925908ca33a4159859d02ae496422c82cf19021ddc7e683b90f1223c43df87691a0a250490e840d1b2710ec5a84d059baa3202638c4090f4e0b3c1dc859d245e24d440e8c710de255c46c84c71a7ce394a2cec409059e1a041dc8d850b3a3412447c45b27851676640859d15da1024167867d077231c44478d59288a34da682c3b91a9133fe3ad80fd0acd33f66b98d67191717f469b459d8812320437c87dd0cfa0ee43188c8b1a92359c9f395070b3a25244a08c6d1ab24b24a228d372fc6185c7508ba3030e2f5c67482ad258533d627d927499db185c6ef4c8da35619048b84c8b88120b3c34083b91b0932063d383b91b2131e60f996ec98e3102437c8e028b3b0ee416787dd0ae61ebc2da84090f520e2c3c493e7244e25244a38e6d11a223644789427245e5e740b381050cfa63ecbf7872f112e19d442484ad0b3a04fc30e8b358a9234da576c3b91a46084e1098737311a2f02109c40915da1be4109878925ea1164669937f18ae4f0c59d4aed8f4e3482575c6850e420d1c9484213877256a469141c1842602740e04a65a13a3f9220aca01139e253c4b543b9acaa0b3c2048789077210542ff86150c3218440628a650df24f9c5e18bc70ca64c8c5e74a65882a18641dc8b34882b0ee4b2a82cf0f5610243d387891aca2f2437c860d0c3e18840628d4b1a52194c6af84150d021c8c62f8a65186a2bac66d91f908c64faa575c45f08724f4a532c78908120b3cb2a83b917921e9c6b2860d018a187c6a586211a52194c6af87230df2299466d845f2569299616784090f564f8422c94ac911f16d459046538aa217a220ac7ab2d590ee620a8aeb0772194c21d8b428ca70ee457584090df20b3c53284150f121ddc7e681570b5e12b4576888f1a521ca46af85a90f561e8c3bc8e9d27a6317c22c8652911f1ddc0ab980b1abd105653282cf15d610241dc87ab27ce251c478841508de223a20ac4090c621be416796550aea4f9c4a48941259247c490e8415128e23c43d587890eee31e450a8c711f9a56ac3df8681191531e620486310df259542ba93e71292250496491f1243a105430a8c5898e30b3c20493e7128e23c446896550f561e243bb8a151f9a161c3df84970d0215246384a6594ca312c63c8c7d8c2a349a20ac72b082931e65328c739a96312e308861b1a512c8624b93b7279a4fba532ca650aa229942a482cf2caa1e8c3d388190bb617bc8f64a6596420b3c57596550f56102453280c50bfe1814c7e8cfd1c2129961678aeb2caa10242a38a651a26) (q (ReplayFast.packedGroup 6 0x156ca928c08944333ac67681871441367e2f98d998ab617da690ce771d5606dc77e4ae9813647e40348e2708ca4b4414e84451b3e0ffa570cd2102ae11941c0809b28a601b493e8067007200fc5708ae90ad12b86690815708ca0e0404d945319d601b4968935915c207cc1d18dca95d31b4436f852f0ada189c3158dca95c334840ab84650702026ca29801900da49f42648ced058647e4a908ceb007a00fc96883e31c4e099c9ac81f30b5e36643bb865b08ae2b5c5708a391c0e2ba457b861515012ba69758a3e95c3361c5798ae909422b82690c15708ca0e0404d9453003201b493e84c919da33ac0348039007a00fc968873526b207cc6e585af0eee54f4c8c8d20944328845278a671431367e04d91f91f7633b40ab84650702514c161806700da389c968829d1b3254942e7921521521ddc93e87d105ea61d43594d9980d200e401e8d210e2e0c14192820c9a4317dc604cc09200133b64b5809b23f2111c4f0838108ca4c7471392d1053a622404d91f9088e01a41ff879f1a4233b44dc4d2180d2019c00b870d273933b6510803b007a04a484482471471286e4c1843d13f9257626c93888137119400b8e2725a20a7414092f519d6061c034838101360ffc05e98af088e28845168a55149e299c30a85ff1432286c2a38a3081371194676975b085e622415e81572af2005c71392d1053a0a0497a8ceb030e1fa45168a2112d629544f08a4f1a421ddc04d8a390e2261d204dc95d005e026c50c8717249a429a690c46502ae389c968829d2556481467ec7cd0b5133b623281572af2389c9688ced144225ac23281572af2278409489b9087a0e0422b8d21319133b601d803f144225ac4f08129137210f44e780672192005c14e8281007a33f46768a45068e424484790830ff6091cc2a8a389a4311940ab80670be617dc2a3862b314933b634c8cec99fb1e7ca9285cf2bba5cda676d445314933ae03380171c4e1194968829d0702055cbbb82810412549410480670026083c06b84c50c5a16b2640c67d2dad31d6a67878698e31bfc3c586832b664dda635c6ab0d5a01ea604d169036e06b485d94e722412ffe615809f165d2fa63bb824297cb15a431398b297471cf45b5c5010a852bd63cf938495db4da48b549b38ece6402241c73b04fe120ca16458d8d3219d22bcc4410c8915de01e89b28487012c02785ae813704a4238894b10ba070c04d809d037e251c46889491cda1e5437f84971bb250ac9e8858d0522136c12185770af205b491e4a259442289403d4a35816202dc3858088942b137c92a85690a6a1bb2491c04f2d9d23ce4798c010c1a38da479c5ff0c023082472d62d2a49220e8e190a10b0a472a334c72b0cd120b638084430fdd1f1e1ec81ff07b91e9e0db8fe28f471bd4390834712460b723b3c4df09951d761a283388d8f142406785428d8b10cc0c693f486330acc18c8f0b23e5104e7f984128a2f1dac3af87650eda4542288c5170d7e1442346c6370c6a1ad2345d3b7266e50aa334c8e50cd21d8ca5f4669a50a1d7447246458de61fba2f4c79d30d5131e37d87930fdd120e33d86770906131a2e1c2a504bd160e1c382c7085912563ce81290739123e09c9609290511c637f93b888131114be1837b28522dac9c943b9810e00b21bbc209011a08321a5c0bd007a00ec1e1431ba65e4ca2167c0bd3109084e33d8ceb0ced063e14c977e817b10240c782cf017a0ddc18d87af0b6a084c1a593e7128e23c4ad5861312862f421a5c213017a0c6c3d3861317a9084e1dc865f08120b3c1bb80bd0b6a5e345908213069634a437c87af0f1235acad585491ac10ee63d38d5f1aca102437c8789059e02f43d783770b6a1a04adc434b817a187420482cf06ee02f42da8789091e0c6c0c793d917fd0c6ea9a818e8427063c1098da0850b0af4222923a82471a143408d7e817b048c322818f077211c42398467081217a462f818f08e6119c05e818f1286102437c878917a2338c4478b4a817b063c2398bc908b2063c233872d017a0b3c20486850df20ddc1c5878927ce2bac9488949128e0d2c73688d111e21254ac18647006e0c6c14285c30b061d9cad5431b91060c6c1598cda850b011414245e98bd2194e30b8ba68bd317a430b8bb48bd31be41598ba28247102432286f9031e0ee4238847308ce0b3c1bb8123018a1e242f48cd9178e31744478b408bd30b3c20486530d0a17a43348c588bd31024167818f128617a434293e7129223e43458c650e361f1a345c6850cd34f9c4a488f90e421f1a329c18f12864acc6984645831e0ee423982cf06ee048c06287a70c8a355c5ea8d830ca634d430b8d648c8b1024167818f077211c4239846706ee048c06287a719ce2f5463589431b121bc46b28727056618c4bf08d210c2e151c69a4123831e203c091818f08e619a45e44495892a1a2c32246698c16102416783770d1a19a40c786a3a566202c39b8d2e8d1b182c0c787a70d45048e3118377031e0b3c20487a70c0217f436292f52b6e1b1c34681230cd2370a363cbe90cd22f92362c18f0bfa1804239818f0d874acc5e146a3a56634d2346c18f0f4e5d3c0918dc68773203c0c743778d1a102460486f9077218c43c48cd71a761a8c62d8377167d1a8e69d818f2a422f1430b868d9a761a340c78d252e9e2f12346c68d031e) (ReplayFast.packedGroup 6 0x91c78a4d1b9e2219047b04cfd82263cfa67ac7ad0f1a1a049d8866699d713bc3594ca18c6a18dc03885550d6530eeb3f8c0989d615b2533c4ed0d19260e5ce8b910d022e5a498c5cf28b1240636c86e10eb5239eb5a89248b0703940b281b7043105d60628df481934b14064896f2a32389c23292d1053a0e0498e817504fa160c9b183ff0d7702f4902458392de0e04232931d25a2389c0ab8183126206740cd86ba82eb0324713846525a20a740ab98c302ea111c1ff818302fe160c106853b0b59160e03b898282eb1194407817484a313dc27d8d0e82eb240447381750702119471392d1053a160c0c398c3083e10bc4b7951907c6099c3f48d671b0a364412887f11b1625049648d4914ce5f8cc918d22930b18cc3928cf4920303244808d8c9307060c854490191ce05d4713846525a20a74c61842f0192358c6a28d8f0fe24b044a098951a65239e06488e712021e546a249019b1a239e3c7878b1a8d05d61c084651c4e4b4414e8583033a630c217896f07c6099c98e8157130a1ec44c184a11202055c713826708ca4b441f18985130605d412884a118120e0414e8583033a061cc61842f019225bc98e893b126a24144738231095a16bc3bb857126c608dc3f88e331c965edc8fb870f1b6905d63d88949128e241447887c30b6205d24c1cc09130a389c23292d1053a630c21780c912de099c1c0931d02ae361c6c68d630c8a252430a85ff120a34cc6b781750ba217344c1807a9813302423292d11c4e0a74c6183810b06061c20f80c912de54643f48d451b1a358c30a8a671a665c5468f4c09930a1ec41c084651c4e4b4414e8583033a630c217896f07c6099c98e815709423024480c7c30f8219f42d8826702ea2404a4e85a90b5a207411b87772f421fc46bd4c09930a0e042328e2725a20a74064896f04ce4c740ab893b120a05d40c18ae989d64c7c2f24ae189d64c124c2cd83130a0e042328e2725a20a742c181873186107c21780c912de54641f181570fd236046af87ab0fe2251c4a088f125921f0c30a85b11a5e16a4b8a85712f6e346a4c2ce2708ca4b4414e98c3085e03241f1815715c20eb46c08d831afe1eac574898495c335fc570838108ca389c968829d0b060674c61842f019225bc1f1931d02ae36046c183ff15d2060c11b949c95d31eac322894711e21f0c3e085b10cfa16a42d687772f412b860648d7f1b0211949688e27053a630c21783e30f5626166c18d751303191434294b3128d24c623292d102f6060c4b78e27053a0e0498e8157085a160cc3482c90d75241e8968fc905a644ea393c0c51add1aee13e979931d105d611884ad0b590326232896f070241e49688e27053a26041c0846512de5464064988902ae55e43f490792cf21c9c2f998f702ea2d14ca18c9c82eb1c9c0ba86a78bfe2d0a0bac38108ca055cabc896f2a321c9c064988931ee17cc3f490792cf205d4ca18c9a82eb17fc39340c99c4e0e04232931d12de5464570879f240a15f49b292c3033a15fc016827d02ae55e43f490792cf24b4414e89812bb61c9c60485f101922ba4b8a81750d4e18546968d25185e33ac59e46a79a762d0c61a8ceb1ab905d664a8c9d0bfa326a064c98515c211949688381263a389c133829d12de546439381572af2576c83c89810fd259e43cf920526ca4b0c2be819d0afe00b413c827d18121fec0c3842f19fa0d840648b49187635046328175194103263cf98f71b3e1aec940865d0d4e19f41d192dd126242a40648907041a084442e8db10bfe2d149eb8c9c9b632d0c9eb8c9a9b3f1ec438e867f0de24a7c481891d0e92367c6d1c5ff1b43317c1a38c349b3f2d1464e8ceb186d1aee35d8d6899fb11941c08e2725a20a744b790790e4e2604c7c4c098f3e4ed4c9b86d10dae1c1c3898c0899db03eca924c099812174c2cf956a98131f4435984e325712b864c2846502ae55e422b498592de0e04232931d25a2055c2ef927128ae26143bb87cd0b551c9eca58d491c4e1194968829d12de0e0483c8981263a5464393879f26ca055cabc87e92cf26224aed994b15c21c1c3fe85f12e2a2ba46048d7d1952310c675c129048e4222604cb87171217f45b04ae98d424a02570c46502ae55e4ca5872731121fa44b79519070241e4b3c8e27263a1e7c902857d26ca4b0c0ce857f005a09e46c58361188632a45a88c6d02eb04a40ba47278e4e652c6c84727b2961c9a2c1d7770b060a02510d861084d26160cd819d12de389c23292d1053a107c16397993185260e06480fb04191c9e23292d102ae55e46548d490e4e1ddc67e4727870211946b3857513061e5c4b7951925a20f8c7138267263a055c9b29205258615f42bf8187033a00b45a8827904fa04a46368d850e4e50449fb894712022344449858928e216c43b498370b59260e217843f2eb6310a4c0c1572e6e173c90a87770afa1f4492185532e6925be04d91f9085e055c232838128a6548496883e31c4e099c676896f159a2b0c56787b113022a3c3ca87f11292251c48288f1046212b42d697370b621f0c564498188ca026ca90896f159e055c03392d11576182453980d12a4a08324b7cced0136548467581871442260c4c2896f0bfe26024b7d521130a25d4533861512de151c4b84a2199da119403480670072389c968829d15c22ba41b48d9f1442))) (q (ReplayFast.packedGroup 6 0x18ec6be839f07f2170c621878314ce0aac14f83dd1d4234cc65443f99ec2367a1cfc0fd073e18dc31a8d7d1ca202640838c4314aa29643c186d30eea0fe43ff87fd1b02189c2758f13260653b412383c319510fe61cf86370c6a35f47288f751b1e02640838c4314aa29646cf86d30eea1ffca118d81054e3c4c1238ca907e64c7c40c8d48873f0aa453340998c6a18dc2a783e31afa36446c286f90f260e7c21780991b1e360c3f74099873e10bc6c886351afa1be452a8a59126a153c7258d9f07ea0fe463587cf19520d64b0280992406310a1acc34506ba0d646218c6d048e510c1578f8a873f29546c88a590c6a35f449a854f1b3e3504b1983f507f231ac654839f06ba2a0a1cfc54f1a820fd465489350f9e58cc6c886351afa0f8c37286d30606310c1cf92029a83364431a8d7d0f261be431b8d850a9e0f8c6c78d6b273d24d66c889350a9e392c31a8d7d1886350471d8dc69a8318dc6c286351afa24d474f854f07c61e0c31d877507ea0fc46c7825f078a4e7c21798ee926b392c74f86350eea35f452a89352a3235042229213048264826a0c54f16a2392c74f8ea91a823bec7bd81b7035639d4b948ede926b3a7c2a783e31c961e0c31a86370eea35f46c28eeb07ea363c9cf893b126a39b440e976710fa090421783c49dd733a4725991b08a23d4274fceeb0a9e3a7c72583af1c763c4c31a8d7d1952091c621808b1dbe00eca8c8bd71a82488c77d81c91d813bae2a793091d3f392c37287831ea23a7c77592f708563644c8d8ce89dd7392c2a78e3b1e263d4437286d31dd53a7e7258f510a9e1b9436983b31b223c4c74f8eeb9cea0c2416b8c429d3f296437287832bce10ac6c98ce89bd3583c7554d83a74a4e7a488c25f075a0c1a2a7c54f0f06294c52b8a550c6a35f47858e9f1e3624447258d9f0e8a18e47f983db298e37a45eb95192bee114c6c18283053e0b347a28efb1e6a3dec0b594df0a4e3bac7b184931a4537a67f994c70f060f6c5a8854f0eea37a41e18a551e163a7c78d89111c96367c0e38f3f08a633a423b8d8303120cccaf38e7d9d5e39f40e88ec69fe7153c3c187752f2237a27f1c29f050137a652a854f1e163a7c78d89111c961b943698ca908a2115ca8c830517ae3cfc9118fe31bd2044caf24fe396a2062c6b34f3f8f0618dc31d83db298e106c2318281053e3bec76081c91dbd3c6e3c186350eea0efc6be8f1b1b213a7e2a78e391d3e1dd43c183bf24463a4c6544e9f9c72153c7258d9f1e7e3a7c22292231fc632a27f2d2311d213f8e3ac95f49d3f1e0c6cf8f3f0a9e3a7c1a584509f9b0a6c9554f3f9c72153c3c187752f22115a785cd9f0c6e18ec7858e3901f205cc79f829b05020d5c7e6845328ce07c41124fcd9b3e3c2c79f86370c760a6c14083571c720f5c2a786e50f061dd41df92011b224c047aa4f3f9e1638e40b9878307b207e4bc74f0b9222367c3c180fb1e7e3c2cb1183dc9e171b4c36d875b09da18d431b87751e160a7c0c087d50d693cfe488878307b60f640b98f0b8db618d436986370eb613b407d829f2ada1ad26eac28f05263c0a484c8b70961153e6cf854f2a2e58547b0454f807a24446cf87830c6a18ec3ba8f3f07823f3471c82a102e2097c484835725560f6478581570a9e2f5c6ea8d669f9b1e0c79f82411222392c6cf86e50c6a18ec7b085c3054a4bf421586351afa36446749767116a251c6c9887c9ec31b6c369875a9e7f0edc72587830c6a1dd46be92071b213cae9348e389ca71dd43ea4e4b8eea19f472587d31ca53c6e37286d3060632a4541ca831885242631a863b007a0a84484825e9e1f18dc31c85a30995387607c8e1c9e1718dc31d83231c7224443c186350eea545c6c094970782042c9b8968f0f8e4d82780cf010c823c6a778c17304493a863c187752f213a7e488878306ae0d6c17992ab1b060f6274ecaef0d022bda541c43f1505392e33e86d31b3e1b6c725875a8133367c52c8a5507ea32a4b1986f907c61b943698949118e0e7c6219605060a45ec04c854f0ab234dc90c8d22873f251c44989491cda1e4c37c843f048e3c3c324839f0b0a3522725ce4b1ca718d46be86371ca336143408d8e9c0338043408e089c97296452a8e4795a603f48bd4e398f0618dc31d83db0646531a719cef11dc9360e37287830da60c14719835706b60f7423b8d8302a2080c9b04e338dca1b4c182835706b64aaa2bbc2a50aee13bcaa94df382d220aa6e3cdc71951372e74a85851e55371e1238f129b3f367c6c58dc71f0618d431b84ed2741367e37286350da618dc3ba8d9f0d5e372c3ea84ef0d660a946f98f7f265a0c146218e279e2a3ce41698e769c3b07e41164e179e2a3d1c1ca8eaa9c23182c69b4e079ab2183c69b4df39be63ce2701cd591bff34dc6fac60f1acd37ce31a86370d5e1dd43ea84ef0d660a9431c96b11d3e0a0c3db862d0c4e35f452b8d491e823bdc7b080e902d64cd26f1c29f2555376631a86371ba301cc03886b29b9718dc31a8d9f09da4cc26cfcd8b0eea1f4c6cf4dc78c6a18dc6be867f1b09370e6368347188536e62fd8d669b6b19fcbd84db39bda36c66de860f1be5367e31a86371afa361433f98b89b071e0c31b863b05020f643e384769b0318d431d82ed0542097a6bdc6db0dca11bcafb81f7067d3506af092449a67) (q (ReplayFast.packedGroup 6 0x39ba202ce41032a39bc23d8ea91cae07542cd96bd124901f607281491e264a4473a80e11caa429c73081951cde198c202804919fa01f2202ce410c6a18dc01e885715b901f60a480e51e26038472a90a71cc24a4473a81951cde198c0248e410f021b943c186350c6e396c03e803b02e2205c734842b19c2101473582032d1e169c57081cf0542303c42bc6411cbd205e0a480e51e26038472a90a71cc24a4473a81951cde198c72086350c6e360472f86411ae901f607281491cb63c4c0708e55214e39849488e75032a39bc331804901ba390431a863715f6360472f864100fa2b74982929d1cd607340a88c0e80fb05240728f1301c239548538e611cbe08cc72092911cea395c08181ab032a39bc331847b00a2015c01b807d15fa39ac0e68011102e230442b966d096a183c0cc4afd9c824a4473a8e5f0c82395c3c186350eea080c1e78e670786073c1ca8bae95f7396c72b81ab214e39849488e750dca1e0c3ba8e69085638ac57e8e6b04060f3c79f83bf1d26073c57d4afd8c6e10140e68ce115fa198c0678bf71cdd38ae8538e61252239d40248637260a39ac20281cd12ce338457e929d0cc6054c3b38e6e9b9722641f44c0780a6015c793414981c2052474442718f0216a49818e38832b14ec5fb414982925ca402483b90072021494e80ff032a3af40ea8f6a832b0ee47898783010a429c972820107c105260248039010a4a7478990a7252218ec31a949700a203743c18f1f02924b9406b830d125e09c45fb815101fe390431b8eaf1d663ad475c8e51046611ecaa68ce1032a21c25fbc6370c725bfa138cf1325223e0a0a4cf1325223e0c31d8f130c6a525c0428f1f0a6214ec06e8271039e0522138d0a71c821b6c37287830c6e3b347658eaf1db259b411993050cc622fc408842d1dae338443b809908ba55320a4c63b1e2618d4a4b80851e3e14c429d90a700aa0374720848b0db64b7498288111c560264069830d02923c046e5966d0cc609c20a4c53b009200e4042929d0f0218d45fe86110bfe2fdc60385a70292151c570835328ed4c16101832901a54b767908ebc9c5702140248039253a08440a88208832b390401b86350c6e08cc3208815032a38aa948c4ed25213c7e7898085009200e494e863b0c6a525c07f8f211e3d3c9e7938140a4eb11ec2584f1f9e26429c029805501ba3c4478f8edb046607247b580d7061a21d643a813e9ed704f402980571c8214c429d92751ed6050423d8f27909e22f42584f1381d23c4c96e80851e423cc2488c283052a0a5c14889111e4d087e074821ea5ff135496c49118dca18d4369863b1e06244471d4f7581de3dd297ec825261a4be60d696a69ca7394c34652f78db61b9431b863b053a0a0492583cd01fa4f2a976cedb03563a92975cedb035e3d32444c889069d4b7607480e51cc93d96084961293e727cc6b74e419c823d92968c15d29a14aae298860917c52766298860913b14aa66e38aaca53f03ec11252998c6a18dc3ba855b0c5a1abc9d087d4a52318d431b875926614a3e2b9858aa50b03cc0c08224a503018411752759ed6166c75e52558c5a5c927b4d32713b13aee75d85930b2e3ae275dcf690b363aea91ec173289d0ee60258113077148eea6980a0a46357140cc4f0f89c23c3a90cc7810b57012c02785aaa4270124a0c51f78a4e17e28f9c4eb29d927ce31a863713e5470e2939742a2ab05e4b95515180ea539a754c0491d511d9e31b86390ecd44b62e288190b9135ee3c18d7b2c42501a6bdd2ab1af608a21dcc63b0c7200e41dc50a785360c94955509d82ce5b027f9c30508993f9637d95929f1701fc0504f75865259aa7b1c0f31ec305fcc004f5d81da49127a2c17f2f1d3cfe3c187751b020f04a8b4f2b85f2598a78dc0e931b20d3a789c0e101d23a12786c29f14cd3c2e340961a9d833b040e481cb1cf53c26024804d06853c163a4928f0c89367e6cf804d0db61b9423493071b3f1e0c6cf4eeb80ea089276fc0ed2df13b0675881dd1d013aa601d863b0c720234086802c9d436164bfa8b129d3f06049a14e8f90c20862686ce8f088210cc6864e8f973e10d459c4e519d6a3b043318eb89b87370c6c54e479c8e3bca725c17f24c1391e77386631df5371e6e38f829bab1be43c996ef27cd372e7ae86411e19371e79186631ed9367e69997769b270ebcaf94d839f063d943208f149ad738cc77d4d338336067494e4a5399d2364c6c8439f9b963cba1acc1fb2469026604c8d9f0db61b4c1cf8a5914aa0d643ad8e4726710d6604c81071886295452c86350c760e7c6cf877522aa097c355835914a645ec07b8e2694a7367c04c839f06b21aacb0381071886294c52b8a5514b218d46be863b0eea455412f87b70faa34cc7508177262632a4635824701ba157c7848f051dca348c2498dd5264134ce6cf86d301321dd41cf87fd0faa189c6b9867d020e310c31a8d7d0c76455412f87832bee0f6ca638bd708b2378c2318ce91a6632a41e18b5104525a1cafe4d33a886638c9f243599b3e0e7c355867d0c6a35f404c810718861bf452a8a590c761dd48aa825f0da61ffc2178d3319520d64635917b1e5534ce3ba878307ea34cc1e14d41ad0602ba699cf5f1c712a0e7f28935836e06b4747454f8556299a1fcd525045e05cc11480752bed0e7e04c81070c6a) (ReplayFast.packedGroup 6 0x99c93d83e3138a271c5728af3150a2bdc577871f19e9271e30a8a7b14fa128454049c5957e2b3c5628ac315921e6433f995691af25bc0ab846f11ad26fe2ff861514ed235e0d38b9904110c76265815708de006439a87090ab617944e384c90b5e49dc3bb877d0f0a1e0493d87cf3232017418e87fd0a365732265c1570b5242a43c29818817726b44cf807b26fe02ec26588d7137e27142a489e7159e152453749bf933e01ec4d680bb0996235c9bf89bf138b29ac3088a60937f267c03d89ad0176132c46b937f137e279c5378ace937f26b4237899f00f600640688501136609fc55048d788de00649bf8a5f154e26fc46b950704fe5d5c33e86b92e9a034456b82ad05720b0c19c89ef138a28341a2944308623c9246bc01911ae14044d949bf8a92235e4f38a9e899702ec4d6846f133e01ec01e803f26fe28742658ab914be2adc38798750cb254ec3d0867d13de2acc46b8aab0d6e1c8c7dd8ae72406271246bc70f30ea1e8401e803f2a7611bc1ff8a128997267c03d80bb135a11bc00c88d70c0a184430d84cb2a0e09fcbab86952e9a034453f44cb803200f401f89bf09961e8432e86d70e1e26cc52d44cb807a00fc39386b7099619643878a5a937f00fc3ed8727099629ca46bc03d007e4dfc535870f30ea19643d08af711ae1adc2a489e7159d235e3bc846f0456284ca2984ad11ad02ee4d6899f00f626fc05d4aa1ae9a29fe19c82b906d126fe9bf89bf13ce2b3c54f8a6f8c3629ca4f3c9e70c22183c54249e793ce2ae24dfca1d08de4dfc0688a6f15722a7c55b85ff0f2a2a8c265950704fe1a5433e8339137e2aba537ca1d26fe29bc57c8acf0bf62b6426595072dea1a5433e8af71c7a2bca537c0d1143a11bc302861115762b343ca84cb2a0e09fc34a867d06722b144dfc3452af9132e00c803d007e26cc2a886d730ea19643d086b6817726b4237899f00f600649bf8aa1099602ec4df874101a26404b96833f09e20d1453786050c222aec55f8ac30aa21c8c6da8ac494df2a7c5538aab0bfe125c37d87992b262a8c33f8551155d26fe9bf899f00f626b455080bb137e2a7c4f3c61514dd26fe9bf899f00f626b455080bb0032132c01f861b0ae629f453d84970f3226fc53f86b30cfe47642c9937c937f186c53d849714fa0064265803f1f7626fc560859313ce178454086b50d0247724f3c03d007e2b5c4f3824722f92b0624b803f23b502ee55c8aef15ca2b3c3cc86fb092e13dc30785fb150a2b642a880bb15e52a8623780192a0e09fcbab80d12e9a0ce415c875906d129d637992b4943b1e94c8349d9817a0de4c5749ad933e01ec9bf8a2d14aa18644c7499fa6fe267c52c49a5809a012437586df0685267e4d2899f143a186c5144997935a266c30d8996935b187c3108a70933f013c026804b0b5e1e141f0846f133e18643108a74933f265c30a899e934b013c115804d0092012c3a0921f0a025cb49ab86d706860d1422c846f13b216bc5f493db1542267c2ff89a10aa25cdcaea89a9135a55ec4d24aa197d2013c02586190c1a2af42a897372baa2b1c565957b158127664ec861f0c322a824ecc99b0c22267a45fc47b00b62304a7484b0801f19040079856902f03c440b481581e22052271c29f09c619c4359488991120872438c0d7004a008c047809124a260e4264438983360e24bbb4857864a0d9a40bc4df102b14ec2b44767864a0cb4b20867326d5101601880412c150e7e636835988be314a138d489017a5a02113c1c902be502a102cf79043106563f287e908a105263938b66817719fcac9407d8df6571a008cec30022101406e83f900210156315952480a718a411740519c82122c6f4401180fa0654763810900a6052403e8ec700a600e406e86350c76015c74080e301063ba4a4b92911dca0144008804f0ece137c13840518c7618d4a4b8e4109164a446b58ec700ae3b0431b8fcd0646519c1028bb9161206345fe40119c8201f4779847b1df6014402a80371dce391c1198011102a2304438966d017609b20cac07d00a65ca477b414980423c8477b4057807218ec31c921280a739dc0738817032a52543b380531e5a3adc0738f2f0b32390423d80df1d0a01f477480dd0db6015c75481791d9e089c08481c703f60524603405781ce037c742807d1dd20374720848b1d2a0e7c5b181b1013a3b3cb2e81f30a624e02029ce39102e39dc06f807d01ba014c85395251d01014e71c9291032a52543b388171cee037c03e805300ae015406e8e4106b2215c77a8ee71c8e3bcc23d8599096a5afc45f800b2ca5215e91a96271d110d6671c88171cee037c03e80dd0f063ac473d835907c1065640b80dd266639dc07380df00fa3a04774819500fa4a448538e471df63bcc0248eb109d60374720848b0f0218d431b85af0b36386c5558e3326060a8479f817d15c1205e03e88170c5a189c77b48178f0216a473b807d0ece215c4ec88171d6218ac75e49d99dea18ac7b948579c82122c37186d30a5e18ac77e48178c46039c06f807d00a6015c72086350c6e10147408ee91de64a44853847b0b32391c25a8d9b1c3622dc24b88db0b8910163158f7e829320444ec809880fb015c72080e501c23c4c0a48e552522429c73a8e61032a39bc23d866300fa39642028e5b0212072440b84b52a724b5240bc1950b36)))) (q (q (ReplayFast.packedGroup 6 0x4fc4c53898f08ba11c4500405d8362441a017c8f9007a00fcc3a865b0dde5dba00bc05d149e14d40178069007600e401e806b002e10bc16882d513b213e47cb89e107fe0e4c7e54017805e287451c86fd0e0e1f9429a834513aa0abc166872b003200e40098017007a389c32e89e113b2111c1658a0108ba2024a62893309e22b5c1bc86ed14960d2c39783e3273e28fa32eca1d147229b40174535805e14d4217865d143a276427c874f059a0064034803b007a01ac52e8a3907fe091c8b683932105256e01d803d07220e4c844481d807600f48bb839721311d3e29a842f14d5197629a842f00ba19744ec89fc8cbb017429a802f0716286a29ac05d0a6a293a2c6c36d298114d629a802f143a0b3400c803d14ba278451c824722e114d64ea802f055e1cac034806700d601b405e8269143a27642238a3912d6280422e880910f224cc56b837905ba292c1a58a190f561e341f193c10f862064512402f80ba00bc52787070a6a26f44dc453593aa00bc29a89d913c2292c1b687ab298210cc4b54535805e017452784f98e0e13d63cf87fe805f01740178a4e84d30174527402f8cba26e40178449085e28044f089d506da53043d58a4a84930e54849402f93721124500806d0fca1c1c4dc879f326e14d432e8a1d085e2754395845d056600bcb82858d298a1d3ca60836d13ca13dc4f8402f80da1f9438389b90f3e64dc29a865d143a10bc01c803d103a0c14480867d005e15244b8402f93aa117439582b3101223d400b806b00320a042c6802f0f622a2453492e3152900be4ea845d0e560acca62880911ea00bcc5394c112ae1d8c1b6890513ca256c4fa89f909f213d4323866704d2092240ec9d50566117403687e50e0e1e7cc9b8535020e2874217872b05c625c439985490dda163427894c48e9f1ec451f458d802e01ac00c828113aa16341b694c10f622a2437d8a688b1b279437d89f48a6b1cbc34c88fb0e9e163417187d124a2189c29a851b19fd197622589b8882b0064033806b08960d9cbef405d80ba275204dc03d007e609a02ec09b00ba1bcc38e8415068e1974b8393e8882b01743a2809b082a1c044dc465d8f121e543c9865d15251c0600c8067007200f40358717057a0d9c182409b93aa026c230898f0e0211c64b7895e81370174238881d01362a5c5428e8a81372864238870100ba00649db894123e23a2c94387b31566026c4d58619159120763c58795152d11c650c8ad7132a254c40e93b713d611c44ba499580ba4a1c95887b3144e1c0400c809b140e26644d3899d0c2a2654a22867d0d2e36744d14a078c3218845478ac314e6511433e86971b3a2afa4eac019139d1c0600c89cf00ba1bcc503870108ba2a6a380c70113a9282e09494268e03282c9db8941243a1c04503c05d0de627642178a010cd3117433449d580ba1bcc503845d0cd255dc2178a60882b105402e86f300322754505845d0cd255dc21789d913d52a7e15e92c2953755dc4f049bdaa8e0af4500497d8e5e1632334c2b30cd101764be8a4500ba1052380ca011536278220ac0190829017602e8381137a27641a58445085e0f8c3ca80191496273c4dc87ab0e561c0493293d3128e1184478898f2f3a026c51349bd9496278454f93b7240626e44de82bd2a8e10bca1f4a9f8f5600644e7894123e24fc44c7809b12bd017600c805d128247c454f89ce80bb4edc02e8a18953f257c00c809b153e1ec49f8898e953f006404d898f0c32188456192ef14e52a6e22e944080bb1fac02e49bd8e121c2c4de4a89807e1f6c3a78adc950b49e49f4405d8e120172540c15707bd197601e803f0e1e197253fc6f90f2a125cbf94a7d8e3a1d2253dc707326d29de38192de94df541c115827f0f9e0f741ec846f2ab129b6123806900ce00ec01e806b00da28944b58129211129ae4ec89e094c327644f24a5f825225aa00cc06b00d2019c036801894b7010c9c5499592de2652509c2c328ce0e04963827f2e9a24fa506c6f30fe527be0f0900e93cf44941cb913c939343dca3a90ca931306340c58988938f456c8b2907c938b1c5c18249bf9f3641d40d69062935b05ac84b499f81a25cb4ba6497d80d2019c035806d144919661bc834a867f1be438089c8817701fc06f923b327100669bf899f00f6006454d8019133e01ec05d8a8f0c222a2218ec0d10e8211bc19f83390dd609fc4d940bb935a02ec068899f00f65a0cb4289c706e502ee00c899f00f629b400c899f00f64dfc54d4019935a267c03d937f2d065a1405d831d0cb200644b88a8515b217f45674971937e2aec3048a72803300642378157138a132c2e78971257a0de41ff49718996173c00c846f02ae27142d8803d007e4dfc13f84c90b5e39142b8953d0cb625c45358ae51d3a1e649be4971807a00fc0ab801904fe132472284cb08de2714a9e865b007600e44e382090c5225c430a8a61157e3fdc4be4971807600e401f8a5b12e23fdc53d49c792de069a4e2c3db07be1e1413f88d7899216ba32cc99f00f626b405d896f2d065a1406881a706e50c7605d899f00f626b40ab846f063a03442a38b9904190c7605d89ad02ae11bc4cf807b003200f401f831d0e1e61d432c87791c8a5cd495e431dad0a5a0c4cf807b135a02ec18e84cb0b62055c237801926fe235c2e786b92a0e13242d792770f0a) (q (ReplayFast.packedGroup 6 0x34ca574c01315d12bce0098c6a9247004c4914aef802631d2575c01328412b9e00997ca95cb004ca674add8026546256cc0132f312b5e0099232959f004c98f4acd80264c4a565c01328652b260099302958f004c9144ac580263702561c013242d2b06009941e957f004ca4e4abb80264d8a55cc01326c92ade0098f4a890f004c2434ab3802645ea557c0131ea5247e009891e9557004c95b4aa780264a9a551c01324952a860099242805b004c016407b802601ea54dc7e903452a5e26888be952b0c1c15f82bd033d2a4e7f682d322f1142e20d8450812b02542854a8f802664fa544d6390ffd2a1600984eb25e529ce9a081e903ae4342536c161027d29ae3ca937293eb02f44fa49eb8e4227aa134c16b04d11d9e8538766844f0424113400f8522003a18cc45b063129a63c58aea8637188c18d4a618876645a4f0c79313c1223e3ca888e831f02f40c74701a74e1c0252fc77d04e111863f493f286b311841ac4a5d89da394a52ac4ed253115e63cb8578949f1e3ca0b4a4b8f323df2522c6fb3259232637d88c887371e741cd4a3f8f2a4fda51cc6fb2b2925c608189708e9303c43a44a3189a249d2509c463142528b6070963c944f01cc6504a258afa443a50ec0df3271286e1c29868943302f4a0043bf817a0efa1e2c0bd07890f0605e83c0942307ccae74a0f817a53ba503c7730eea1ddc1d24a0182f605f43ec49fd817a31524fcc7e32fad27d61bc906693e302f4a5d49eb8dee566a4f2c7ad2b4127863ee9226848b1e5412249d9817a481a4eac0bd24dd0e6e1b6839a939f1e74a3846c98fc21b223d4c7a92fb113362ec84cc937b013474b49b98dea5c224d5c01309de0aa47a9464f817a193a0adc1eb02ba04042cd880902b5269e4d38bd49347268c8ab81ef2059269e5da84391741268e0ed81d9208126763068609178520464088443088230a24cccd6f018a34f24cac44723f1263e87581dd20992626188904a93031e7c030804f009601943bb910292eb05f4a88496f81d2074c187896f2fd125c60d9963092df0c3c1439528878702f41e1496ba63244b24b3c013299e4af24afd35b01b203542b68567011e1cd4b89495b8a624aac5f185fd1809255e00996a4929b00c497e481d83920502408d48d1649202641e88bd01820024258476983b2086a3a7c03101be206a3a4c53b01a91c060be84e70bca17743e687cf2d9a0e94a9f857d2e891bf600987d126920aac9ee46df802648a43ac86b08d9f03443a0846927591afe3c587951be11ae607292f88cb700cc0188f9484e305f4138465987ea02f41c0938d078611148b0459d81f65be229ac28907da5a7c0a2443f86260c448c94415a06a40c4187903e85b31bdc157834705b1103685281b71fd90cfe0128029034d09a60d681cb0221026e07894fe80db1c5c15f80ab060901ae0dc963080d300d4a37406782c6050201fc8a925e220844a685eb0d7e1fca01ec71506020c1c11c8260805f004c017403b802603f4017d22926061f4a00cc7050d42591200bc01300964c5a00ac79527225e1a009c0130cb2005c52a8067149600643b487ad002a28fc22c92f480330f8c033801313b210bc525803b005e1e4c03489811489005600989d9085e00545008019139e0acc01d802f0b3a1032017c0151402004c01f802f27f628e2017c013007a00fc017953b147100be4dc806b00262b5c01d843913aa00ec00980bd1472292c382878b148a1fbc3908347005e2522035c03b002600f401f86ef2a760cfa033cad70027004c527806d1432019c4dc8019139e2784035867d013614d4b998a3880d701a452289d500da27840098721149e28643cb86f300ce26e421f83471e09019e00c806700d601a41b380130e0209a2036c06700da01a420a850d0ad113c63cb93e8882b1054278453580d2291220ac069148a00ecadb89e10032273c37984592aee119c500426988a25f7a034c0171286295201dca4f002700ec00989d8807727840098069007a01ac1c58415007609a48bc839507fe46da134c415071601a40358268807710541c5801300d200ec03590a504d30ffc134441580ce01b420a801309f21e7c3ff87130add09a64ad881c81a746847ef82d722e1004e069801309e22874035806d15ae250c35c40d380262b5c27880130032112c52e826901a6287452589cf1472048c52289b9068e46d2116c1b703563eba069d2f52fda0f3432c40398ffa1c542264013802600562788467101e13c2009c4f10032019c01c803d00d6004c23998930a69004e32d898f002600540cf806900ce105411689e101a628444b38a0f042a262487e40d380d2019c20a822d002600640698a2d146225ac10a803b007a064c877905d20320e5487983cf0cbb07ac85f465b80d6006403384f1007200f4406853590220d9c36886e11fe513c600b8a5488e302f4ab94415802e295420a89430a1a019c03692b30ad110564058a190dbe1b4401c803f0bda14ba1a5c7e10d9d09a638387310eb5005e4ea801704d20d2c20a8a310bfe28b220aca1d1472291400c806700d60d9c034803b007e01b4b828a251432125c85891ab068e26e420a8a5f13c10d2e52587ab0696255c47c801900ce01ac00b836704d228744ea872b007a291451c86f10d0a1d241a389b9082a5f7c95189e1140210bc2c6434b93aa) (ReplayFast.packedGroup 6 0x3b2e0bf80fb12ad0e9e05e83a69d730434a3c4ae180922b8275bc0df02b512ce23d88af1166546c2594eb584720972759c16902da05bc8394eb1978e3abe5eb861117913aa617182f50659194607b84e52d5113a607e875909da15a2252c237064e0134274865122c20b8455384a49d3b0404b3b4e978302177274ad06521ee06dc7d949398cfa24e2742c13d215e07240e8901c9d031b4c3fe4e7b9d422efa5bacb750c222dea73acd010bf6341a737c1b1035a41da735c0ef00f5089e840906d1f4a089c82d4bf586ee069a303c60717ea303470c86131c51399e328958e9cc3012c02683de841f572c107820901da01ea72cd7431f49395604f86f709ee49b4bba4e53918e144a728c04d053e01ea71ec36d0aea0634b0c89dc9c675224ac64e2b8ae6604c9474bfb97f64d2a70dc79f1c1b20046fdd35f0be131de390871f0e3631da6f8c5530a9a01ea6eec6d70da20124027854297f716b46ea87d1098a4e825facbf51c1a2fea5fac61917e931eeb3286190c422d725adc6110c2a2d6a3d3c7a71f8645140de90768f4f1e9c0dc8c7a85af0b5c6cfc64118712fe606889f697e710dc6cf460797e6183430386011c292fce5f98c050bf62fe25f9c6050bfe2fca6ead89d0fa12f8636c86d11e1125464a8860d0c1218145f0431ba65e0c6a6e0c82f13b936d6b419685034d0c6e7b4831b1c51367e158870306950cc6198935b0dd9366e05e837b088e5bc26bac4330b1935ae85d948923d91e9e3d3909a9a6754248b08cc89a5f02f41fa87d299ff0acc22e841099fb02f4223880099eb1e7c9af4ce1859e02f403a82a32d020f02664c37907ea0f0a2c8c7af120623c4a1c86650b221efa650c1b91f91323e08681a099171e3445a88f10c8e1f0412083e3077d31ee83b81bb1f3931ae24b959128552ebe21e8129013e51725ccc7e12f291e8e15787a286870d2c3b6974884ff1cec161846304fe519c50996b9011a0d0a5b3c077280926ce15282ab07851bae4d9846f0dd62c2655582792e99032e065835505e12bc634a98d0858b09fc1624a8da95e33243ce8dfa950f0b441c88c28949b0eb412e4227835a089a524c2a705460c02174c0f705d20224b684a438062039c96c4a3d80865ce42699388946f058c2e4925d00cd194e62f865318c217fc51b8c6c8ca718f451e8c570ca631b430a854718b1194e31e8a3d18ae642c628929718b62c7c329844918a61b243d693d918c9194e9598c59089a652c3294a3d98c6316c34297ad25c6291447e88d5149606c458f4a378c0217f45d3974f18b128ae31b86c6943f34741a38c56942f18d43d0878694131ec450480c9179d28263d987b11aa127e647588ef25e227e243ac379077d001e1439529107602fc002800710e9281606f982f14390b1639c867b098203442378343058a0b04572802d02a260624ffc2a1077d27a63d087d293bf137c29d97168edf1e7c34c88fb307a4ce43e884eb030600ea207c76f081d277646688910f3a04a41cd95870b112736c0797e28d474f643518617101e11cc5e749c189ee56ec9bb44c38c0217f426189c10e6e62345e18737311a18dc9bf86010bf6188c3638bc69383130c2fe86011a5e5d3c5e744c38bfe130c6c249b78a9217c24b9c2993065130e26185ff1915232e3f2872f0e0e1bb2261c4c30bfe17ec4654969a41a5a7234dc2770d36270a4b2c4ed0add232e3118099061a3564363c739307a4abc262944504fa0a7c36386df0efa2aec284854309da03c4047807b1f6255149a7870f2d851b7ea2292af053e09f42628739307a169cc05815502ee2aac57085428d8f055c36344c38bfa18042ff85fb1196130c39c983d0dbe320c5d592af098a055c13e86c78d8e2aec2d746df8e7260f4a83822b04fe4b1c2608bf908de0c74ba682b90dbd130e2fe86010bfe188c9978beb150e31ec2378157045609fc39d945309862b9406698dc9197323c70f8af118322a3c6ee4881868e5ea2288c7e132390b7e2888a2b006200d40198969175e28dc4b289c1142e1bfc4b988cb118e217c440894903864ee40c3818b031a277c4c689ff06f65f0cbbb89b7139a0abc16f49c1975e28dc4b289c1143e1e549e78b6693831bcc2ad8a4292e71bfc5cc496592d2110421d844313be27fc20489b692c71a8468148c981ee15a244ac087033d1d8e27285688ec300d40198b088a2328f45268a490f3e5c144648973136e1c54ba594550ffe28ac2178035006614444b2889512c514462178031006e1d8450289dd0f3a2d9c46988c70a211d860188033031a1d843b181c292e723243cf8031006a00cc4e087152e9651543ff89e9141210bc1b68973151a06343b098229193287c63597051486285c51586f7006200d401b87e1119213dca318a37118a230c91588d12dee2d9c1588ca098d75c14018803309f210bc50f8a1712d228ac381945d18d60634650c79d13fe111c4ef4c758e06518a635c031006e518c9e28b6698ab3d7c1e14bfd8442088c03d4bb9821e5e6a5d7c035006e37525ccc031006e518a44ac36d0aea1e74c1588950739216e01a80370f3619223b1c85b0aea2344c1547618ec61d840188033031a070cb0c885896cf15d4c154b0991a2224cc15876f07392bf60ef816114da5a7c924401380264bda570c01315c12bee0098cfc95f3004c6cf4af78026))) (q (ReplayFast.packedGroup 6 0x4bbe3a28564a5cb10dc21d8c40a5bf401c8a74a17942e3c6296ece9316494b5e0c185dca56f4ffc91552b5836e3f7a958d13b205a434400391308b0312042c049cb939642ea955c65d16054a9e4308863106e4c34a5186b91f2149de0d581b9222d47ee38b82eb0dd908b611691faa4df49bc8da4ec18b02285a73ecec11cf93e260748f88939745a40d59120844f089c93b89caa53b06c40d98feca5331c5c1835277844e06ac93ac1b71f7149be8c58663235d497e38b82bb0609494636898caa4970e547a94feb81c63faa924c79f288d490e3cf8800931f263c890523ba2d2473c0d79120a46703d401750a3835e06ac8515229a45243f486881df22ad48a6914911903a64312914c1cd2775178e03280610bc5489e5b385e296072c04582860f160502fe0af9001017e413290bc0bd075e1f4a909cf7f04e1483617997ae8cbb19740e7901f03a24312485d37f1215323664691b4a40f13ac2b75203a03e3ee405f90c49d1f01fc74751a381de00ba7a5cf4b22d1417ea258450887f1a7c03d4415887e105482f91a2885310a422951dda12606ac88351d9865e3ec2899c1372cf2008405791a6a11f19c41ee4fd58f0a0f727ccd1331faa3e640dd908ea26744cc7de81bd20e146ee28085ee9fd705840034fd5836e06e47ea4fc783fe599a059c08701653ede1bd99269cb7396c7e34e579cae3edc835422d9fd608b40d68f989f6f06dc7db51ad88ae5d728d4cb3d0c3a2d02164c2c901ad43ce8799008a34f1b4c371852ea30f2d0c59e860f168145f620d8452a1572c5c1a38b1ea0bf0c5c8c3505d86f20f0282cc1b321f12b2e56583c09f6b5d4c0d1844504c13c7e039806f0bc13a1678f8e8521853eb617a90aa9f430e9c1ea4f4b9f6a41a40d68fa0937f05dc8be492d925a26fc7a58fad20b93fae116905e9f472ed421d8bd49cb75ee47f581b72145395e0d581ad1f452a0e1ca8f12926b2a0c72e89351cae06ac72d4fa99f5206dc82c50058cba3ed4802443f887e10528c9cbcf0cfe2f328c7c4330882339a8c6c6d30dca0c228c4c2a129e60f1c1ec5185a9f6106c12a517f8da61b94183517d8fce5a5a8bdc6d7281145de36898d29f8b45dc7e2907ca2ef5f340dd81b91f413f16be48fc4a0ab11b41064fc7a29a41fc0de8fc69b531a143418da8971f1d145c74e65a0aa3992892d07f1f8e06c487d4b8fa62a2e3a17dc2e705f543ce0db8f8ea18f0de41e14c638ca6318a841d083187d0bf617e96d4a0eb1b5cc1d4d2d9a9e34b43078d5c93cf059496d439193ce41bc839839120e942fe41996d8a0331bccad987970c893e7e0b592d69e6b0bb41b04f298e1a5de2781c033006e00c47cf43d587aa53cc8924e65a18e414c0b090729af34064b148d78982b2e9c1a38ba0982339041808e651e523cd416b8f02981f30546088683181d3cbe879828f052e45fa4e4cf2f139130563428c14a0af020c74750198d0a57e2796d37f1e5a5d3cb064f2d81d6021482b94c893932724796901903d242fa8b9c32106c141560b29054a2df057cc6a8218a2cb105c3c340bf80fe074408880bf10c60d1cb0140c380fe00c441480c310660d1c0505145a28a46a426891aca28b136426a91a6a24f03742b751258c761e1a887c28f052e45ba881c2d11871030e3a78837018543ce8b98291237543be026829b00f5279e4f38393072a449a539ca732082455c0e890e2935b3acc4d650c782ce05940ae90c6a19b3cf479c87869cd70124735500d809a01ea797cf2d1e5e075c0e9900ca1970424b6f50c1a6fe203c9598f00a15f40dca6a8fde877b0a8415383bc9f1b3e3481180df1f79401678f9004a0ab05ac0af9054a14f0a8415383c29f1b03940708f8ca1372f4c3428bcc84b30f748b0869704b13c16379878b1e09425e5d38c5f0c2e3162841c34718d126ee4e983471375414639d983ca09705948255005a00a41740e8905087df0fbc1a750778a4659d2833c1650431367e1698d9e9f13038c0738f88a0cb04040a15063862602ea098c16524be04c282bd52101ad412e0b4815d21993a3e06088371d1d40fe0af816d20ad40c602392fe98c330dc1a38c60a02703c4772500f81ee15ba57ec10915f93fde3d0920e9fe718142fd8b869f9f21240a04fcd808600cc40d8fcb909217742c789249f832494a3d94f69f7713842d181770bc53ece3bf83da9f37188c7cbcf810fca17ca7bed223017a3c9a1d5c0bd07561e1a7bcc2ef2fa13dae7b58f79052a0a1c8c64f799ed64614145919a9ed70a2414b829323113da68c78287233933ee0fc95bc817f086498d80be913311ec603413f851e33ec44b8899109248e4b08813e9ea705749d9962e95730e0455c492d937e06ec4964f4b836606d47ca49bf9f8226fa797d0c121ee074480d4f2d9e5a078c0e681df201d3cb64e481cb0392404a003c311000d3c9e2d096949e4b06b40d58fa49e3f073c32e415b8a66056a4f7cb2f15fe064c5a1465d8cba07944f7465d8cba4062789cbad193a0854592453582c214d2784d22126653ade2698eb69e0307eca3f47558eaa1c541b44eb78a663ada774cee90c563bee3cf8ef5b2261ff2779c23f15753ba6a87880e95270a3c149917081a7034c7e78a9280bb01747ef4ee78bfe2dca772c4e50add3b663ce94609daf02f431b94f49d9f112494b4ecd8c5e) (q (ReplayFast.packedGroup 6 0x598c17c90bb237a46cc87591810526492a747d687022e07cc0fe81c70b1e62648b491b321d603a48b74a1d9ca20cea1f6d8992631045e3a2968707da203c40592b308361b4408b94fd1f4e64dc61d411787da4acc3a28c3b07da202c37086d1101e4f643a285d3326e142c08b917c87db5a1c1f6967f143a021cb73923f05d659fcb7382cd29ba42ec8de91b323020a4c1ca93331f0242ec7bf81c70e8a163c8b48e8f187657bca81814d0a723e32747d7472ff605dc31e90eb049a0404a6692d4829b0534628c4eb0bc92876b4381c70b1e31442988a1d03e2115250eca1d18a30fb43a28c3a87db31440fa902507da31440f885312d0e071c2c7845495ef1fa40ce841f083a2bdc779956688ab400485d904d08aa43aa628c74507da3744b438e8f29fa3e9c85d904d237a46cc20d927d1b46475417c8445062646041ca8c509d1f0fb450ed687143937463f29339276a64dc57a86d10da61b5c36c85432a8a13146e84a1d942e14c40e3989922d2413480092f91d1d25a6c4c80bf942e02fa22ac969124902fe8b480bf23650fb62e99687038e1d1460485652a5a037407d850d3132115416683ed03fe168c33b930925f2086450e8863261a029c7c883131fe919dea9990ae87db115416687450aca143460480fb01ba174ca9687b72d0e071c2c78e65313219dc78d83491f3e420486883ed12493e7e8b78f9f21b53c6e86c916f227519de73298990cee287481680bb1f91287610c8f1b10c20a4c41b8fe1143a40e233bd899206911560ab84550e8a159457a8c0901f65a1c33b841b041919de2278259041914be86c92d121250966237837904b2332222ac7450aca2bd460480fb0ba654b4b4381c70fa602f422a84573132400482691b323aa0b348314455817a1ddc20d81ff08aa16bc38b87a1017a47d492890750a5e0f1c33b531781e23022812d4fd24f53efe3f4942487db214444f83ed1f7e4c7c81250758e2e41d429750d7a62e42462fe86091acd40d67ee90d7206a4244b6c930f12494c9e98f89249b471d146308da31b854c8e492884910c2419a33bc67726b94c7e425884f261a20f4c4f834714394c665a88b3d0c122d1298bd8e51a6d4ac689d902d01c64ac298ac7d3267202f4228531381d24c1a984d02d1f92418c8ab530785263e7a953c4d502b5480e90192a704314c0685890b320b6166c51852ff81c640aa979d02d29aa3f22969c7e529f6021cb738449034d4aae8fd80aea51b0384074903491ef23dc32349f788de27da6d4cda916b62d7430d8b729b532de45c3860f16c1331e6d48cc6a4eb5324b0696912cc61404a61514ba50e4a3453e511383563b7282ccb51168618445a0435386aa0d4c03d4ee784160f4c1034b7596ea2e247f98b7896eb2dd47f98ee69e9f3d3c82c907d035e41a282ccf4f037241627a7d0a1229606ac889493d9e9e06bc76e42cbb2820b2a284c5092dc508f6011823d1279489e82f90fd03c243428d6c0f12751417e0e7905ea35345a480081ad224136ae98094b4998f331c6d54ed19da2553a8c3d9131005045640581150db61f9c138502789de4b4a6b5c1d903aa405a08ad2b3022a1d146b5852725fd40168ee913a9ad7045480290272566202c36d880f2a6a021c2d881a103464ffc08d86bb1ad6461a813d0052566272c8c35005822a03cc0c0953504493fbe3bc83dc9f4f114c22882f9078535ae8b48d6b0372473a7c6d0bb23de45a48d9904d21d6479c8ed80e902b527a6a6e8206937f03940514115822a26fc4f48f8d0a8e461a7c6c62731313e2689090eb039245a27c3c4d514853cd686881eb20593c7e1988fb0822b4acc08a4b0389d6489a08ac745022a13ac78f856893d304542ed49bfaa6a04540c08f1f04491036206914e89033fbc1d3cf2524ea41b201cc03908a1045608a938d10161b6c08a92b30fce1d144df8b0307ea33241d3848113d13c667d581b720b526fe08a937f0e8a26fc79a8cc899eb54d49ff49bf9016045497998c10e8a4f6436886e10bae045c22992b325fe64da08bc0bd060a0eb412b825b0d661f4a08accf5101e1d14959880b137e2c0c08a84e7204e1b849bf946906c2045cae982a11cd611ccbae81a3125a4aaa4f4cf1929c227a2760c201272d33d667a81170e8a4acc813937f2a6a4e5c49691a915fd33d667a89bf10161b843688117060e203c3a292b316060454813937f2a6a3b040d192aa99eb26fc40586e10da2045c1838cf523593b067cc8f871829045e3a292b3101626fc581811726fe4acc4078ec11f124884b8284509f134acc9bf953501b13b063f3841708da036c01280211d823c62581d2510c4e3e9a08bc7452566202c4df90270da2203c08a8521326e142c08b9005230d285e7c48f8c822f081c4e58b02822b1f9c0bb956f0052045c08a8a16a04f18b47d3d22118113e1e7c38fa7204d26fe4df9535200d4c1627b8014a00f63040d14f87a00e06ec0dc81d91f0d4c0e0dd81b91f494bfe3138564817f02fc87552fd82ca057c82d51db89b213548ed52f982ca05ac84c49bfa56626fc3cf92f90bee3d2c8c352f9a56659f297bcb4f164a2c7cabb8b2ea0bf075486249bfa5e6189c959905f137e24b48c349bfa5664dfc4078f0110161b6ca9a89bf25ed417e40586d1326e417a97bd2f5131e2c0a97ad121217606c480052f3a566) (ReplayFast.packedGroup 6 0x1a47e6838b22e20a2c1e3918a801714942908ff70ba6436c2ea858f01d2057c2868745265a002c80190bd036e444a005c0e902be010c3a2932d0a423c0c2868295106a30247d290b109b2209c412881b10ee4c34458884902820014005800d014a595c24d82cd068e422433f916104da4232604c15f008624940db884f2da63fe241ac0e902be1d14996850d0a4220d48898fa4906b0a54074815f124a3f3442484d910c204447fc4003a1b64bf47d590d901ca436c3a290ed1e320a5400188670221000e018883d2062439c001856513be14c4b4e9016800720d4018850d0a42028c87280032da5226605f90db0baa174c2c7889921a2489c3a2932d1f5e3ef48789071124a212c427930d107a22f47eb80dd142e449c60485210a6214ec89a8a31226d3f5eb59850d240e159407885312cde408a7d7d0fd1f92039c32d8fc9210245ac492815d052a212c4278fcd20624c3426c91632d665c848af4899a0be1d142e980bf265a163c83a80dd01ca03a450b8c090ade3eac7d785310a7614840848fd911323f5a83ac0bf21b61d142e9932d074e163c86a90750a1a438283ad08720ea057c889c219221f21844318849261a59ec0a050e1a40e03c410350dba42e522286ac3a715fd41d686292fd20e9421e7d590651f7141d635c930d2e4d41960af8109040a0502822c925261e5aca40ec10910393cd62d085a309122712605cc0b184502fe7bf80be9ad735ac79a43a196f60e8281fc0f330f131468b481d92099045e0899478817f02fc08b817718a13e36a7b88411d1f21247df4117817e13aca7680bf022e13ac11487452cfe30ec2f2856f0a0201d47478f812bde557429480890e7214e435b8f8c95cb2b941ed4b898fce3c9a5bdc99d171218645bd499d8c0218345c3495b92b62f8c4ce8bea8ed303843b4502585364a824d6c16513591d5615487548edf1c1c3b748818dee22023b0c79d0ec120760af881c8e9f01043a7501582ba5552768c0f31da13efe0ae90649f6b0a4c8874f418f9e5a2a465c165207d140e31b88ca893f140c24f4a4d8546293270ec1731c392bee0248afa944b141c5124f2f89d600ea5f2d3c117c93b9e01993fc9c871bd47214ee382fa495a4a6c0e5129926163f0898498e31c6c63842d39f720b4c8804ea79dfe073c7714e73a2d2073c8904bb9a09a45a40e59120960f0e849ff89ca92d33a9c8898ef887db5f1c0ed81d521c1074689890d503a240ca134c1d503b2405205fcf811efe09a43a280bf0f9e57bc08b85d526a2163c1388e1122d242ec8d991ef21d6478497e8033052a136474e884901d2010c40d40bf9efe045c2ea935104d21f343a280bf0fce4acc98b8b0704d21f9c7088968817f09a43e680bf075e3e045dc40bf9f020fb408b85d526a209a43e785d31c2262648009169217646cc8f780e502ca0a5487580bf03aa3f3429d84d523cd38461e5993487db045c2ea935104d21f347c083ed160f0ebc5dc42699efe09a47c08270960b06b47394b0183b2407257acb01160a17f458347739f7e068a1cfcbe3133a3842124d1710a5e09248ce4269873e17542e981170e8a2bd43b98775017a1f2422b82692bde403c28e952d2aba0be48fd8531210e14e4797904484d30e7c57a80bd08a2115c15e87a1022e17549a887451d1e4c5ca8e85650a1a1c5c1828fb504d12bd62ea85d3022e1d143e98af501ee57bc807851d2a5a14a47288a250a623dfc8f0919923663e0401b82872aba0224b79904495eb045c2ea93510e8a3a3c57a85649d1f4accc4c8b511ba32bfc589c61916852bd608b85d526a240943a2931715ea14341348fbf0b4225a257ac50d034609a21cfc5d30e8a2bd42b7856501e23742139c27307b90d661cf835908b633a2541cf411dee3a945418f10938b012c2d08aee8b3f1e141ed408981124aaa29bc5a12fcd0e865828b070bfe2c4a08bc1171b260e8220bd1632cba457a1d0c117030631441d0811703061d1498b853701e214f49038ae115ea0fec151845708a245bc15e89c4874349541d043c984160f3c10343a1822e060c3a284eb0bca1f341e483a101ee57bc807851d2a5a2a8c51284172f26021ca7e936f05d608fc2cf820d2f0a044c016459f87ea142a20bc20b040e16842d186e71dcd0e863a28117030613ac2f283c90f9a1f3c1d08157038e1d142c7820d083645f428583ad067e5d1483a85650a6211521e4c7cd0fca3a043fe8af50da21b5c2b285430b3e5a3498843a1830613ac2f2820b07923e047bf8207326a0e8420b84508793082c3f28e81079264d41034831acc60bacb2f4117822e20c43a284eb201e1474909952c822f3a3c08b84eb0bca06040a64e8f9062544c7475045a08a42ec8de91b3209a479c86d91e09a5735cc69586151ab53a3e2e988310e8a403c28e952d1d1e484e29e916facc63e047bf91faa08b011c0209044a1b7059c0718a96829b05341034ee784063b9c2a186db0f0d20c64188f8124253a063ba8e80a0c71f9413846e78dba1b9c2a150358fe61e54c675025a74e469a418c11724aa20c49598f4b1f3f2d145a18ef38bfe2d42418c7451de64c5c2b2850d04d3285c8909169217641348de90012d6620c41344f1b82ba3f32779c4eb083303ec2b642cb809214ecb2f85af08321e1455d82bb05953a3ec0a8117838e045c0fe8e8f2d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83420d80870be61f94bfe400b817e001c16080010f9203ac96985f2800f02fc2f88745017e000400182c100161434b4381c70b1e001c034400b869a4c5a003c0bf00021f3c16096871cca000c3e487b70e8a163c0058f1905224c5c1068745262e5a1c1858525038e17cc3f29185000e11cc19a866f0e85001e0748006852314943e487cf0baa13bc2a5834d1ca2083420d85f30fca0a441a4c5af0f0a1f1a003c349036e3f4c0038f908017143400087cf017e0b04b438e650006071c3a2858f06fe4c5c50b800a86ff1434b4381c70b1e14c41a690af01d2002a1a6c4ef0baa152c72885250f9201242f98ae10a7a1f941528af73101002e00582188693426429a908c86174ad484942cb901e4c62160c0bf00021f3c00187450be61f943fd811d8412081c98b80cf01a20b2a04bce65038e163c04b913b1f92039c1854097812e43647ef910701ca419204bc0e9023a025c10c411d81d2416c8628fab0a5e5aca04bc861109224940a0910f02123e4a005c86110c62124986800b2db2443c80b400b9f4a24947d54003818600043e487cf09de02fc3a280030a4a002c359811d15360534b91866f0cda025c2d08772823b17540058ae1017e148428d80010f9204742d085a309120b0208ed2270002000c005874509de1754359811d27b2256a08ed2af0a963942005c0bf00021f241a485250e8a1f3c152951d00162a6c0a6806d2e4614e408e85a1240a3324226411d853e025e7ea85ae801702fc29087452a3a0004298807100c61f241a4851b0a4a13bc996850d0f9e17cc3f28097023a285c73282270015025e2d18f35069a5cb404b434dacbe023c79a4349a0c617ca185d0811f9243f482290d0817702ec76481e51d0502ee0e781d91cfd000e0018527017d000e38780010d2e1aa43e485d509de02fc3a280bb009616842d1800300f6127c570854b05822a6c0a68f272e46538c19c8742858316842f987e50a6e48144e28505089902ee00086a90baa2b846b580010d5217545708a170f9202fc277869701760b043e78af5044e053401284c90be616bc95b859e8583593452f802911ad053654d978a8177000435485d509de2b842a5807b1ad6264a034d13b21023f2486893272059002e32e834880072e244074001800602fc27594ed0e8a4cb42c7967f18760c2c2f2856f0a6205dc29285210016071c05d814d142e083420d80690be61f943fc8001052314e4c4040bb8006002c3a28c3b038e02fc275967f0ade148429285e502ee5114298830b29da4cb42c7853d0a763914c1680bb052217cc3f2965f083e095407f80691e32126c96a884f117a4c0451881b71ff101a603490d085230e9c034936681772e3c148400b817e1d1427580032cfe15bc290850d0bca05dc0308c3b288a14c418594ed265a002c16085f3270e4ffc53980ba85831d1427580bf265a000c18594ed2cfe30ec2f2806102ee002c2b785210a1a511429885f3270e197405dcc0f017645aa005c4eb0ade002c08ec53d0a42289429285010be61f94b2f8fb1011e547c23082c1157600b4226837f02390d2650b90af24064bca148d1b521da45ac85e80e9264509b642488610b05030e2f880be814f17cc05f4003a4aa000a006c9251012213a001c5d50ba602fc3a2858f000616842d1800d04da436c3a2932d0a1a14840538a1722b2196c7e4908122d644ec8b1915f205a0a54299805b082e12cc09390be814f2b841418745262e14c48ac865b1f9242048b5913b22c6457c20b80e70966030c4198167024e450c05382a3120d09b6903856501e21b9c2fc879f29ca4ce202dc047104a016c45888c10969087e14882971ed60f1c8b640c3808e2a5a006c745017e000c2d1800d240e159407886e71c224ce42fc4001818600047ef91af2356087c81b40c3a00647a48f1821f209d000678191db052a030c00081651f4a42c4805821f946201fc41f80c080030eec4148001103620ec45b80c11462410a061c3bb21663fec24d904702ca030a05dd003217a6434827400d8e8a174c05f932d0006168c86d858f0a1a1494290800d038e0d24136834d043e3cf40ec81db206e02ec8d2434d838e3e140ec81db209e02ec8eb421fa3b60a5407480471e06543440d882510ca20cc45b88b1096a3fe485881b7043e028c30580008693071c7b781d903b6411c8e980bba62e03c429e8f1e801b1d142e980bf265a436c2908f030a1a000c2d185d5001a424c7ef91af235645140b281b701ca011c33b931715c214c414188be801b436c2908f030b4617540069003217a47a48f18165036e011c268874905060d241a68ae10176413a3a4c0e925b514be98688630b050036074852121b63c0c28685a30b1e476c14a826d001a126c023881b104a22dc45884b51ff206dc85844b588f6546c25a449ba16606dc7fd426d8b42059497c8ead0935003614a80e9001a168c2d087b71ede09b424dc7cd29c909b607493072371003602392da800702fc86d85d30e8a163c44c800321a24cb42f88521001a01a632d80431f9242048b5913b22be0574492829501ce2572001c899017e1d142f88003001b071c6b5800b9536149498b853d011a597c3a4841f0b5e1ddcc0f4003817e1d142f885250a423fdc2e9932d21b617542c780030016057c02190931fbe46d48d5892501ca06dc26c884f0a5e) (q (ReplayFast.packedGroup 6 0xd6c1ab835d06fe11dcb41804b029a27244c9449b805e01a41a6801914f63a7c0d1844d0f3e14dc2ea85d3058219744c98290805f174c2ea8069069a126c1bf804b003229ec3cf835d1d3e0b0401782068937006412cc7e504e2096200cc34d00d217542e9842f0936114c1ab82ed06fe00645288a0313a63bbc51d449b89360d321bfc35b06ba01ea1a6c0011ac217fc1a6406980d2250c1bf8535800235b2296c3350be10dfe034894306fe00045e8849f8c0235821bfc06900020dfa227c473089d0dfe4a18d610bfa5d3c69840698baa0dfc034849f0a5a14d46ad452d8baa0dfc034849f096b17fc335449f9a9210bc24f870714f617c42a48d730a5a301430584b48a5b18042fe8bea893f359c2d885750a5a392460687950c2e375c2a4849e8a5b18042ba85b118461e54a1f894711a2161c2fe852c8aab19ac6ad45358c1a2f22297c619178512d656884b51ba514b62458beb0fb6152460993bf17b901a606480688967083420d8206818f1cd40639430893f369c37f87ef128e23442c3848b092e1f6c71f446187f601ea034c4b331ee11843f282710a5a2d143cf842f093e01a2296c37f08c229ec3f282710f3e10bc2f88549212234a459e8cd51c7a127c64a425984b21132230c4b306fe10bc228845312c611846a38cd71a7e1be43348c5b08de113a230c37f08a2114c4b1842f08c235c45a28d5b1ad221f453f942f1a5511861bf846109670dfc674849b0fca09c425944b58e661554579875a89671e7c6a48b51085e359c71e8ca9093f112c12c449b885e11442298d9112c635f443e8d491b2235cc5a88d6714fe17f459a8d2288c310bc2ff8d6519b628bc2308d150dfe18243348d29151e317a230c549212234a2227c1572af1107ec7c8d8a882f35846b6860117a10e9e5868b3703262e021d1d74b04b3055c12c437f800263e41a6c0011b1509661fa8d2f04b255e21a4c5fd1bbd0cd6c8c855f15e5029ea40900080230f0c22b40018002029c6c092911c82122c3a28f831b0636bc94886350c6e1dd40088291009e371c56f432b9e324342034c06919390ca6159834a863f19744ad42c18092468a13dc0492706499c1a9844f070224ba124c181251508b6358967f25ce17920f4c6f30cd1029e000874509d654c48248501014e1f9438981e90a7a3eb48b941e98e8a000427590492a62140405380bf01fa08b427581e905221792116c063009e487c1b341dd863e0cac37640bf8d62530ca34402f8fca17543cf94fb005e006c0d340a7817e55fc3a2800109d6412411681dd2a62140407e842f014e012429d853d1c8a09ec14890270bca1d1435882f5249e3eb49a281a31f0a3a9c60740a78e8a13ac82495b72afe29cca9885010492029a148c5d51e5d09ee957867910ad029e0538345044e2f52124c4c50e72150a05fc745000213ac824822d03ba09240689469017e1792124d255041908b692a8745000213ac82480fd204a4abc0ee834504f60924959842f1ad608b213dc745000213ac824925503ba54c4280827b0be6081c908853d06c23e047d6427b8e8a00042759531209245f4285968705da09ec0c1946907861dfca8f427b89d633242f2426984d25f1a124c329267e14f4b34970a845b029c60582278de65c1c50640bf81fa13ac02480be83bb000427580fd009605dc5648ac703ba4ce42f241e98f3e17920eec1dd000213ac0bb804b01fa43bc5638ac90bca21ac98a41dd8b461d1400084eb2a6241242808e1d03ba59a41b082e32566055c23b87e908363df4b2f85f317722c1a0eec329243d02fe29d8e45005d029e38e871b1831016e0f29028802313ac3ba85d500261f4a000c0bf0002029c27581dd0e8a4cb4720925500b63e0c73b8efd1222136476180431d560044720803725fa06dc0ea92da83bb436ca76405b8002029c05f92550e8a13ac9968e41006e4e9c36d86e30b1e3c3c7af956b0a1a3ce47c18efd1d563db4074891123b6059402d40a780021e0c31b87452bc650546ec84ef074601ec72880a7020e0774b4389b3089a106c1ec41dd80021d142778dd92bc618dc1d18e51298e0004053810709de1d14af18dd91ca218d436d85770dca3d7c405822f03ba598c19e8da31e71077649a811d9c4e2c5a061d195061e0c4c819409783da07bc80b4001a4aa0002044c157045101768568ff503624462003c05d2125000e001800703be078c80b4007a03e07a48624003a082438c0ee91188003001c044800100065d1c0bb81831a09022605f85f100061d1400084ef2e8e01d435b817703060184bfd967f017e001c38785f30fca1fe4a7d80890e1e0ddc0d38ae7083e493413d98a481134614336866f0691001e3a28001000613bcba380750d6e05dcbfd967f000e30ec90394cb255e1ce438780890b5e1df48ec924c8113000c3a28c3b2cfe481c00084ef2e8e01d435b873929962daa003c001017e000c3a2800709de59fcba385f100ea05dc296851f0d6e17cc3f280890e761ce4c4d400782ae0004277800329da5d1c00381830e8a43f481080970a1a2d9a003c0c3000e03a4001800109de5d1c0ab818329da14341138096800f000c3a2800109de5d1c0c197fb02ae071ca76858f045a092479e864b0239000e0018157000d01a666e8d5b1c7a34f2005c2931ed1001e05f80070582000400187c90016) (ReplayFast.packedGroup 6 0x10ec37986691236251c47888d911a21ecc62d8c690ae616d4917979d284e19f434881290cea3d4cbd5454b867e044c375403f957a00fc53f43538a9631fa01fc03f08760d4c2a38d2328a225046a48d6725925dd21a9c43b06a6151c6898d4b0dfe13dc0c680151a71152e4a78dea86a72e242378547087618446af8d15145e51444a385f71a76473cc2d845306d641e41a9403f88760b1401f8d591aa607a462e403f858a10ec5c48d8b18da359c159857b031a2cdc506803f08b22504c5e92c906d60db4c1290791952348c05e8d2f2a12152c9de8e5097132e245f1c6111ac12e2621d86f30cd22dda1a9c54d06a50b1682882c496d71ecc3da8d84966f10ec2bd818d007e104255ecabd31262c8a59accdb0c223362591cb230d42381a591cd670d4331cc3088c7c80d30de423795791a5e41e47af86a10d5601a46994adf8c222b7a584c76b0eca1db436585ea949f184469448cfabd219f47f247258fc60db43ce94aa8caf39b46c78d371b0a293ca1386330e4a195c2458129119e35f465493fb18852c1e93c946c939f0f8c4e74af78f56629a541c36d15052af6a9a8abc95eb1bcc3c586832b661912573c43b30ca19143c58e0895c750dc138938c95b718446f7894f19092af655e8adb1a0238540c68dc909f6389421d8e210de600546f64adf8c2a33ba56dcd2715a318546a54abd989637fa54bd84920b92a0e0948ad494ff54d4992440f881e602243ec45d10f90f86bcb83e093eb47342cb90de88970fd422589f494930b1437546cb8fc61b2a063c57b304901a62378357018e01a2512c0392485287623782b91612530a501c78b0c8a25244a3890511e21efa490c45d31e233fa3dfc6831242164c3df49fd8fba1e542b9940f30c9278e3d09588939b0ac48fe49c9858656124e2c9c5035e06cc83f49c5a0d606e487d49a1a22a428c8a649659e4a40824b0c46f31ad257e0de8ca092bb4bb477b4951993e3bb2497d0a5229e06ac88b4929a69a44ea483c021016246a246bc449290d0d4e0688352917f31846b643538e820d4ca1848999d2a39bc7e181ab1f390df6228845306fa094c1e1487db14e47fc67f4877861644ea2eac5d5239d0e1e1638387047d21ae13b94f8843f3ed410f9175051a466a42bd1d521d646f48d98afd224120fe7308ae4906b232c825907a90230a24149918a843f0a5410f4809a28241f41ca912a8b7f35e46bb81231b0d16ee151825c8b6716ec2df85b3197916ee65885bb196d1e4e524830107670ecc1ff477f8eea1f5a3abc4e527b511fe272847e8e934d6c3ab87512e191d0e31290fc8d331a647f1426ba2ee0c04135870b1a2e193c1e382370d7a4ab239dc5490e665a6425442738f0a09ca37ccfef0fa90d6e07e875912c9078e87e902d03c6455a0e5c1cb06b517262c984d30b911b9e4a88e19181a18746eb46b78d0a27f2354d31b2945104e3cb836d082519de1c98b228cdb03dc33697428cdf64f412f466da7be540a335d1ed21d616648f3465b95c639d2325d169037640022ead169037242ea2e9c0f729b9167e05e94f48aef1e543c987971969157e1ae93248ab318146dc4537a91e5244614453586f20fd49aa94348937110464e440b881624a2230c3fd08c111564088b4f188210f4653443988724b94615844319cd10e65978b1708722d3a227caf30fa1105e2af855900f50e9e03b990486ff094c167435da2d218948f6435b81c2415a1a6cfa9219d0cd6671818d1ac10c7e879902a8583402c188908c8523008cbb480d684b303c44af424983064b82034c2b92bd21cd450e402f8e66150a00cc0190f02090c017403b803a006c024804b034224d473e8960805f00bc00c8e810ba6006436d87750baa17c4034803b066901a600082491ada01a400c424980322b7400c802f020e113469787830c6a18dc2e987cf0d660a7c91b41a984522a0a034c0010452278c77e402f803217cc7bf40198032000401782491ada29ec2f8854912862f8a017c0191a7a00640d4802f049201a44d08abd2b7e186456d406980d2174c2ea81a9005e0dfcadf80191ab616c400c802f049219ac2178c0d1c52392430b8c4f0aea1e546eb9265128e23442c3848b0fb638fc24b85491b4d092606481a9803201a42ea85d3005e09640d1824903520dfc229844d0f3e14dc160865d1795096601780690baa174cae4829104b2114a148c35b06ba0dfc73596852d06012c0d382068353012c024801b003a26840d4865c84f709f4016402f8a6a006600c802f00d217542e9879f0582572413d831f210a0a4218fc019069a00bc3cf8a7b0be215244a180692b9217542e982c104f60e9c18f427b8fd212ccc3785a122c900be1a6894300d200641a6802f04f617cc2ea85d30492115420b844f08ad105e1ad837f1cd6105a22ac549241a14c43f482710baa174c2c7849b08ae02f416083a708a9126e1ad837f1cd6012c22a427b8be60064017834d00d217542e9824912b609ec227c0bd05820e9c134427b88ae09ec1bf8417809609a21d3c5a124090d360008417005f032400cc019128600ba0a6c18d139900be00c802f000201a420b85d50ba61e7c1608ee930e100be00c87e700d2000401782712b92114c4f182f30be6068c87c8f4b074d00be00c844f08a1006603485d50ba60d3400c879f14f60b0474f802f0936))) (q (ReplayFast.packedGroup 6 0x5b426b80e5261508c630880c71936317c6af82311a750b7e6ac84bb141a252c42e89412592251c379857b0bd613fc27e84bb0f6e0b7c3ee8d851952295c3cb97f106e20dbc40988611a9204a481a81bf038616dcc6244c18f161e5c65e44bb888232a2107d2c530ba53e413d84bb04ee066c0a8820e84f76174a7c84c104f5120ea9a8b2286a750446678cd10f164fa216ec441193108ae3ca8cb2818f110464d406980d25d3c01fc03f19d200fc66c8353007f01a4ba7806914fe1544115803f1ab102fe15882dd10f24b2490e8944807f08ac53f803f00d202fc24186570dae031a32bca61017e5d2c3f18ca906da04a432b8d230bda5c145278d8e8caf0db42bd818d2eea5d2436582b316d60b1463640c79b16310c0638d22890708ac6a440c78dee031c27b809f24d908ae53f80690aa2120c53f803f00d202fc4c2822b0dae195a4c2c0bf04565d2c4c287ab0d9232624c2cd5519321e7c5f146d7b216113494b4657831a354c6898c330e3a152e27b8bf3086e2af2241ca7f007e01a469c822b8c2202fe2a88d610a8e359c05f8d3b045602f46b18d4b0b6a15cc68a937b1aba1c3424196250dad120e69d854b017e358c6a585b50f5e1d146d08361130a36846b18d150906317c37a86830cad26162a991b1016e18a47ef913b10ee06b4b439106926710dc61a454bae9608aa05fd70504565d2c3f289330e8a152cc9b85530a9a02fa2a5d70504565d2c3f28933286e0b14314854a92730cfcacf49338e8a36841b091b31e7250dc2cf862914be4014b9f8876911b0d1c62e476f98c631a2115c22b1a950d0e40f8d5c845734ec3b78d670ae6358c1a1822a8edf359c51297050f3e1f943b78537089a3d54c1097430aa618ac4af476f8f6628943cf87e5020e1c54a23842f111a1dbc315977a8edf1ecc3b7488d830e21f462f874131011b5e162854a817f034436c86d713ee11bc05f8a828f7f6264ae891a88edf326c6ba8c5e8caf11748a544838e8a34546af8c35058a027c1b08da12e863f721a1cc9b0f6a18cc3f1836d0f222234417890512661efa115c22b0f5e359c64d8d751abe0b1462f422b9c6e330471787b31aea0b146434069aa6a01a4674806915be01a467886150c3633e2034d535007e1f9453f834309061a84034990b1a6e36cc6b3984511d623a44688d591a4608ac32b40698d42120c1a197052e9624e44fc8ad100d206346c58c431a461cd43b782b10e0626146c2406980d238d2568c0691c0927e60348dde92735d2c49c871f1b66359c0c6984509f627e43078c4c9273374c6de8d951caa311a43fc87f05b9120e1a1848312722b44a4f8bf91b9237b47118e15197e64243649845025223a446888931713162456ac7bb07352b461a184831272312c5688c0c8d9710cc1b6879d0d95293e2da8ad51d4652247b849398f3e5c1452789391bda38545f18cbe9273293c5c48cb9199e32bc661873509f21dbcc22844d199a23ac49c95e89713293c530879f0fc60db46d981290f3a38f471a8da50e6a13e43b7844d1c620d5c31987b52d3664ac7154a4f949e2e2464c879f18152e2630d8bea949f34e430d8d2489070d0c5278b8917f237246f68e231c2a32fc38f86c9031a611427d87ad13f2387c2418c4c97f336c46fa8c0e97131e7c5308b891bda385471e8cbe971329843cf8db117122fe43078cc297f31e7c5308e3d1acd2e266e98e3d195d293e5fc83431712293c606cdbb195a37146068dbe97135c143cf8b891a723264605cd4b17c710cc71e4b898f3e1f945c4844d0a6e13d4369982117c6325c6148c9b1caa324a5f1cc0b02523a645f14b8997d62e243078c9a97131e7c6058be30c6618445c44be38f3a15cc1b687b30fc63702512c79f144908ae1159757090a3b5a5c4c4831abd0d0e5f186a11a920d0c2f69705321e2e24607cdc9181e374a1a1cd49056634dc3968a611a46359c0c6974906860db438199151951303e6f08caf0f5e1b22606c7ab0d91302e3088d3a90ff21fc94a43439ace35240c68342981330d4602c61118652fe630d8ad097d7293c6934be398be31643078c5c971337d46ac4b3785661174a624b0986962af63af8b08807f2af4ba7803e966b453c7f681ad222d257ebff895f08191a4605e869095cf3d7c240486ba002473c0de90ba807f00fc4fe469f8d3e21aa541d0ef2e99152e23780d12f0a082c2a5820c93fb364448dcd570c22359201fcabd2e9e00fa322c78b1aa6354448d8644807f00fc55e88d98aa229fa348c4610fa917a61a28bf8807f00fc3484231941a2524482871d0de61e5453a8573025240d42c98231061e089a1b5c77906d617a49fc4691966a33a21a9c61119b500fe3ee8abd007e0d4c46c86911c9e38847028d870c661ed4c328a8313fa251c667836b11a223c4a13979d245e047c1f18f0b07864174c218e4c8d23363c573894711e223443488d5891b3236456dcbe31aa5236621d86f30cd22b6c3c587ab0c8a568c4a48459120a2cdc33288d91aa12cde3d58c5d1406319256dc8d91aa92a5e31983289237252448286658e361a0cc18866504ce12b44cf48d988761ecc3088d631406357a1a9cabd007e0d4c6ac8d8b15ce363c4a388d111e21a466a4922f2f3a509c33e98fb07c6047c0948a9719510d4e16287390d222b6c1a946918876071c379866918ba) (q (ReplayFast.packedGroup 6 0x66c064826b1812061c0e3843d236e46848a7829302d603a45f98d6d1ae633746b88d6f193a24843798413056222225f9d14f0c4a473c5f991cc9813066c34e819b13ee2d9e0cd8665125d2a0644294890b5109ae0cd869d0336163c0e38bf9181207c40fa813303e609ac22a96e916ce4702135cbf9181207d40cd826b2a262202135c19b04d62a02604cbf9180b587c2f98adc97f317cc2ea960924752fcea448bebae522daa5f1c5f31e950ddebc2837696ef49dc0d990fc96d710349818fc9037a42025b3d1b7207a437c7f690a501be01fc4928851109e227c41e909d2ce645e4aed9190964706dc85b4af9835e41b256fd05b072a434a56ed0bb224206cc8e74a5b82c2296a56dd1c306b92b4697c821c910f395c89248858eee1df43c0982090ef030c8d2918b062e40da052c5cf2695002e00c934a800b399450b92b110ee3c640058351110e2214426930d25aa249400280a51f492b0e04f8fda9583447c0d68ffe957f27e42d4877d0f02232a541c1f5110129a6332819a94c30d5c083936a94af19c47f14a4f827604e403796b6945316a44fc87851581284e31b872f11951e5e3cb81b92f890bf63f497632c2a0bf2506cfd1211606dc89748cb8192620241ac8cb10690bfe17582ff0dd9282e8418d8693fb423c3eb44bf805a2aec25f432d8b5a013c55f40cf819e0cb415d8ac28d3f07d40f8869f0b5127e63bb85a893ef032421e49899312465a4f5d0b923d616148ef44bd809e12f413b8bfc938b60540cd49c18d3a066a1f7c3ef251a4bfa34fc7850afe1a7a404c13b2bc660821f7c88910120fba4dec033006a41ba32bc0f10cad26b6bc2815706ed20d6825883502c6414a3b3c9ad1d661d9a4d0c5f700da497c55d437786ee054a42ec85d2291195e29d8656930b055c0cd4767a27e059c0b5907a847f0bb43b3823e8dd71bac8a44153b27a2afc0a981a6928b3254654861519351a5e34b8ff69237435c69548f78086010480848d9925a1a760648450887f1a7421f487982ae21e4104488182ae526c93d487982ae11bcc4d485db16244423f9ced51dd91ebe0b6930a8f2f41840d79072847b08dc11e46f7abe604eca4495df304115e608385788dd7427c0db8fe68d9f27144d0469f810e10940d3467ba21242540d5913c8ccb04ec09c94892ac9195e26f856c8c8b176c8b34579857a1c548bb917b0dd914de88b929d2149141e02f928089ff06c485a44fd96ce5caa241c1b1223d066e0cd848287b34b04034419bae9e066a187c3d91ab1066e0cd830f07b2066c302830e8983523c29b8c90897736846b043298e420ca221ed18f192210ec65343d98bfe352a1c4c1ab20110dbe37888f686a70124027802e868b13bc2ee434389763642187cdb91ab10b760cd8b2284f7345461a8c9b068634ea13ac34718b5066e187806903361194493419b94fe01a40cd830e849f3d2c20d8ff0833715440cd827b0a8e4b1405a8275049d09ee22482bd28aa6224a428ecf2456123c0fa85530d5e16fca6e8e5a8337154432b819b0a8e5d0c162824f849e0b741b0827b06e20d143088d12849f0d846b08c351a2a3684c5a419b8e7218dc3f48449057a1c54a428ecf24561bb40cd819d2c6e44a41e38507049d09ee3f08ca91a46310c6c58dc3087a09ea127c02d29f219ec1279772868b0d141a398b485bb0b746364345980a310a187c0c705bf5d3c24140c7818e27f213ad27d06c21b3c13a978084f7027c731820f813e13dc4f540c7818e29fc241806904f6154410742dd96ee317216cc5492e85083e16e846527c20c3c23293e1017a3024221820f05b2184462e42d98886522c4a488f90fea18446aa8d5314d20b64b2488811a9e09046408d12841f352c62f8d611ac628bc3d9872b068e280c7828d5f0cfa083a13dca7f00d2120c06382dd0aa20b7a107d2c515ba119405e87e904f6083c1f99262861f0b0c93e86cf0e8209d44de86b11be10b7e05e846527c211946ac8d8b1886363c37984430f5e1fcc4a4890505be31b450986651b090b7e22186f30fe6252447c87f514d2592416c88811afa348c1208c8085bb11941bd90792a124c74697829f1be1031e063891b018e3642118c6270f7d031e1188a7f09060b7c2a88a7f00d2120c063861109820b743f88949128e25042328381120a23e447891f11442066c96284651aa6355451486f31d161eac1a283e306a63544c1897c1061e191462e435387021194aec83d9029609dc6f8434594521f04c14867d04f63542063c55108ca0e045108d4b19363584063871d0f66066c9628d63145e280c6af827b0cfa406216fc48311b232a41188353128e23446c78d5914163522118ca7f0906154416f823115b6184403481c708ca0e04510818706dd08c616f869f15b6120c0348345071208c465d43898fd213f21a2cd4b0af2252447c871d0de601a4241823124fa0d143a542df94fe1a7c04c848300d21fa42a8838914fe01a4241869f097615446b384ff057a0b7c6678e210f2e15ec96181871382151c6db42df80d20af453f81c72586061c16f469f890601a453f86578e7260f4232838120f21a7c6f844ff88ae0d846e191a089fb2be41c4c2c3071211a493e8741137a0e049cc84571f5a141c37543718c22354a1b7c6f30f6e32642bc894b10ba34e4220857502524f4481a81bf0386) (ReplayFast.packedGroup 6 0x4e54ab285a90f02087c226803905da0b8c75485f1052242a42658aa70a060d9a0a9c0cf033604640ab85ad009e015c33285a917c61df43c2808d0be60cb40a98fc5058e115c17a823e819f066c002811902ae16b44fc80570792083492381a50fca024c3e885a90f0215f410f898505ea12cc13b409382ae16b402789f92c5658b497080c9019e11bca3495650b5264f404990c90e16284c3c08aeb2151069600283c9248e066c0ab820d00ae09ca08cc0050336046411e862f0626012407881a50bda24c4276895702ae489429d8a630ad2591c47d41a5862608f4317819b0232015c1c88201011a07f419681a5292a0ddcaeb82fb08ad0e460cd866500ae236217dc04913f216b42d489b50bee15f44d0851b2a920bea189c23d0c5e188c0cd8005023219943db80570b1e0c4c3cf85ed126213b40ab83c92b2e16b42d494950afa5bcc0648f03106a1f9450b98810e0e1c543fd870d09823e6427186eb11ee2834532828730a50c4e11e819b023227140ab862f13f216b40d285a9041a52544da85f70afa5bcc292851b0846620213bd6f33101046602b8005033658acb168157019216b42d4877d0f02221411e862f023214ec26590a9013602340478091125a11443fd85ed0a06285208cc23d033600140ab85a9110a27e4b16962b00ae081c10682770c5e17dc064993d02ae2dac08c87fb215215a43978abe84ef4f04139c50b16d508f60cd81570b5222140648057047a120410089ac847b066c00281570b5227e4064888500ae04cc10f80390be21fec226857d0b5a081c067993d157e01b454885212de6483a118c06d034d015e0cd8057010e033e0ab80c90479015e118819b02ae21e450d82070b5a16a402b80492cc65a443be8717019d08f6c9e832c8463066c91188850b51087e6fd8fc4826711445b5403da45600f204ac23d0501002e3cb867a800b04cc0cd80c9000a002c04a81f5110249ec31487790072200204ac00b24aa066c099800502ae1994005821f0462286c06492b913f222042d4804f097202540fd8bfd089a142413984be846349544e0871502ae27e4b12421f801649540cd8157000a002c2d685a90f0a15f491b84bd2dfd0256a2385368017066c002866502660324005993d012a151c08c85d3046104662a381570fca18bc95c8553065a52542e9855112be024c3fd8a14812b002c0cd800501920cfc33281330fca02545b59899089a1fec3fc8107310208c40ab85ad0b52137c26487850ce648da04ac00503360324005993d067e061c0ab86651cca188ca9a81330fca163c0e380872f2660141968107023215fca7d85cd0ba248dc2d787a52e6a13241e3867304ee5a1406e80f5015a087c04a82ff06260fbc209894510ca2b441c8400b8336055c00286650266081c47389c2800b066c0ab800528be57dc28380c902661f9426e8a69151e1b1cc3e92b913f216a47068785089a00e43fd92370be2457428085390dd900160cd815713ee28a40998a6912c22a04c4c80c90fca2dac3fc844d020e53ec36382cd0ff6002c2c781c7327a069c2f89881011a14342a48a83281a59fc000828106ce0012541c53925712a0604380c902ae1374c9e9805065a04642bf940d246e2f641404a69aa6a246a514c8852ba216a24fbc19b02ae081c4e196910cca149c4e549c3833619942404537898214da4e0c5472901261620d844c91cf272c2f69690911300cc01b90b08ecf173ca1d469f8f3e13d400c87d48d3b46fc85e8395230513763cf87d5003237ec921446988d25fac87e4469835e06ec7dc4427a28644340d68fe08827226c42683e9028a2b7a099c98503361a74534841309ba04cc0cd8767084e1a7c3148888884f5454ae48469084e61423b3ca6908261d9c315886b15ba021c0fa81a7067e007457244dd9382137234fc69f10d513764738413044204cc07c819b1386173487784dd03ea0f7a26ec4dd14d22b724e1c133082603e4473822103361d642b0855121de270a26ec4dd0a9217da26ec19b11ce104c3148a830336239c53484130c5216b402781330c46163c0e389f7099e1374514843d239a429486f91c5222e16147b249f78c5216b402780f904422ff487782a91387270c85448e783361a743b3c133082657240cd8a831809104e209819b0d3a066c4fb8b6b0baa5ca449744139502066a135c5f30ba904ce0cd869d0336055c1a7826b11ce104c34f8767026621aa3b3d61f15b91a7e0cd822324aa1a7a209c8e704d60d3c0cd86290ece066c135834f11ce18a4209469f96ce1a7c2094b67857a4f7a473c8e7087a473a473c34f0c5609aa444c4130ecf07d4213c19d2bae0cb2209c5ad009e28a21a7c19b0d3a066c064834e87df450c0dc9098869f0d3cb0485d5069e58245f5434f887a2d9a189d14f2342437c47398ec84d7066c1358313069e0064228800b0faa07c40fc8412869f0c4c0cd826b0cca0d3c2f983ef26961f540f881f90ef2109a1f7d51310d50d3e21e834f0627066c13586650f6e071c5fc801908ae002c3b382cd1112142c0fe85f3209a46ccc4c835d237a4754189829305f20fba444c5f31395104e3bc8a2084d727040cd89f704d60d3e0cd858f038e46dc8d08293180a07c40fa813303e6437c8e090a5207a24947a980e31fd60c4c42887cb2322222caed82cd069d09aea9a819b0d3a)))) (q (q (ReplayFast.packedGroup 6 0x3c4468d910285a30b4416a8e5e876b00ec1da43b9aa560da21a9cf7f002e00643ba835302fa364c1dc8627002d00662e780188773177427787d286a71dd41a987d30cfa00143c186350c760ee4b0a85c3168e041c4ec8b4e87730d4c3c183c3000a385c592431386260ed637286d3060a3904245863507690d4e00b8627003213ac96b43139c82122c3c0877b0c6a1dd415183ad07a906a600281a885fb390431a8e691e0e367c7a841a99c8218d4b00403b9c82122c369863b0546506a00bd4370eea1f54af980051c82122c6f48b3e800b005c92a8004802f00140d48313002e0c4c0d48005007602dcb4382fc862700140d4817d09d600ec132c0190bb906a60d4829108d25ca47a68ef703723a920d4c005007613ac00c831325ae099407b878312ba4dbc1e1809303510c4e18989350c6e18e4002803b0032652436d86e30f0618ec405831b0c0e150cc8081fd040209da00bd6870845001601d800522aa001400b83530efe454452e4353800a0d4c00bc0170846001401d86db0eea202c3ea83af067b024c3328606802f001424187750faa0cf4002803b002e17ca1a9c3f5248d0cf60028d9305fb4bac77b40178da61dd40838a4f075e1ffa002c01700761e0c19e877f05fa00144d98a5c867b005c07d803b2a490bf601d8228802f00ec720878105fa005c1328f73077216a47528ef71d7a161431285971bc9005e36d877510161f443ea8ad305560cf4a4a9701144e005a19ec6350c6e4e84948809900761b8c19e800514fe0ff430484150c0a0d4c538441580761b6c296433d8076181a189c03b016d0bf601d8935016e257206ac585025d02de8fb8051820e470a01dc0510c5a00ec0289687016e189c18940578d420262028c03b0c6a18dc3ba87d10faa2b4c155817b27420f84567403b9efe189c31580b70522188c36d86350c6e1dd440587d10faa2b4c94882ab274215442b1970117ee005c75d80d5020e00ec02b95c3007d00ee3ba87d10c7618d42e187d5007611840288f151892379c1238cb081ab1dd43e887d50556035423080511515035655b8456816f02dc31684b9016e176406a813500425a1c7af85cf0c461b6c17e97051016031c7c48eb085fb03dc05840d5897202dc25f895d2f26041c2e780870bae17643118e410db618d43ba880b018e03dc2e990850a8e2b5c91980d505fa1f4c7bd82a31e2a1904696400fa47222c400742fd83465e4c1dc86db0dc61b943c186d30f9e10a44d9833d05fa4ffc20a9096897f18b405b44b98c4e02da241c3e12bcd02de05b877509065abc52a87d0890718bcb9480b688531b6c6f18e3926b10c4617c8a4c80231e0c31a863b0b86004205bc6230db61e043ba880b0fa21f54155831101e605fc05b8aa10b4e031c9224311885203dc29380b70bed074618881d088d3254464f8ec703663a4205bd705020e02da214c6350c6e1dd43e887d509da0aac07b93a10ab625dc929895c88473b543f98e5d036a3b1a189c3131ded104e0498224817f10dc05f43f780ca017c2b743ef822622521f0c01d00c204d21e4c93d1df10ed66c18e2718710e4636d86d30a9e1d6a1bbc06500c61a321a7cefd1d5606ac0db8ee12e5e39da189cb051db50bfe7ff8483216d0b26229842906f65ddc16442fb8316062466d42f5a8f64052171cac122cd078e7fe84ff2239075e4088f68839b078c0eb81cd203d0b1e73b8efd035a3b82160cc1517a10afe3fd92ba857718d431b86af0b7e3e0a148c3f71cba3bb40de8e9084ef0f841ed42738c96473a132d5eb1ded0926011801b00420afc575423f831a2f2211ec4df02a508c60108138843f24bc5bb8af9210106968ab90ad035644620cdc5270ac9036e06d992501b1054e293892a8267000408a4119a00645ac0d6912281df11a459a40cf9d6a4a0c13240938336024c01c80cf000b00146768092819f173c11181570b5a27e42d4804f1baa1bf201cc0930336055c06480ef0072001407795f310d6066c049800502fe4b840ab80ef07fe0a8caf980f32c562a8c03180cf01922b7401cc03924aa27e2077c093000a18ac47240cf819203cc7b0808729ba5b9c118802912cd024e07780570f7e066c0028057069e033c2e7962d02ae024c2a388790306173455193c10ef24af4100846f01de156ca9a8249276a3d048d981191b1e31b4c7d8988823300141f180570b62066c1a780cf0b9e0324b1681570126151c9e0878910f24a5c0778e810a3a1f9436b82ff0e32060c2e68aa30ef24af422c82492be646cc100846f023232946348d4502520b0208cc7ab2b321f0a077c34f0fca001402b8183033603bc2e785cd0bda58b41ff81570192018c04981190ff61fe42268107158a1b8415d82bf11962aecb4682088233066c002805701de173c1a794890bda58b40ab809316d503be02b834f000a066c067d86d00321f347064093ad2227a202bc00503360464153815713f216b402780cf0c5e03f4a4a84df00f6015c3f285ed01261f443aa8759076a2852049c7e502ae16b426f80fd012614ec854856909961c1c3978a612191024e0ab83c90126083202bc005033604640ab85ad009e03f426f939500ae032409940cf8336001408c81570b5a013c4fc80cf01de054c6ea8ab282a7054c3f28119019e03bc0cd8005054e055c2d6804f13f2015cb1592e10192) (q (ReplayFast.packedGroup 6 0x1477142e1800a0b8212cc00504b118ee00294e48c73001452f4637800a25d2138c00504e118d60028a348bc7001457742cf800a0b3a2ecc0052511170e00298208b0b0014967454f800a5c8a2a5c0050e7d14de002951e8a5f0014bac452d800a5c5228cc0050d75142e002965e864300141904509800a53ea281c0052d0113fe002968c874b00141d244f1800a495a271c0052b991376002955e897f0014aae44b9800a558a238c00508e1120e0029568882b00147d8410f800a043a207c00524c50f5600286ec84c700143c340178c4617dc2a3801707aa098c20a80c687f31bccc7043d5802e17dc2a386230906098e30a852e802f17dc293855b0aae15742a386230972294c00b8093018e1a441ea87f1129223e41318187031a259459a82e319ee34246858d930e3e1bcc21387bd0e8d098e1ea87f112824b2413197e31a6d098e6de84fb07f1005e52981a305a212fc1ea82630fe22cd487e84810716250422983b71ebe364c964921d059a440491390c5084e005c2078bbe897f068ca1b8451125a1994b7e44b99bb6120e06480c688ff06849ff8469811a268a230d6ff0b59110e30a8b3c88831c6c341874688534dfc95f944b08ce0e0439b9753127e5e5c7f187d88847055419644158c2a3354692894f06ca11bc62c43fd8c2a2f0a17ec40905f9070e0e181bf01ca1eba1fdc46f06cb26b41b243f98bd615c490a43efa83a38b21eac78b0f2a38221dac313179108ae9f484f104550e460c58bb286ef2c2c30c8b7e86a7429cbbe434f831a152a19ec09f18e90c4e30f8d4a860b04e409d802900ee128a17dc2fb047f08fc5da42fd9742110c5ea42d59292231c53b42d1831639ea163c2c716f2184c5c342c78c32187c5b942bba896519c5d541cd86f25a4432e83cf1f4e4172005d691039a4b7c42e86cf079e1ef40054291911a30ca143c0052c75098e22880ee84874fa43ca878b16dd0736b4883ef25bd016e0e6824300b643da121c1cf03b2406a0e9caff08be2cba0d8c0052d2906a6002920482c72f1c30d8bc282932f542208bac827f1174597411d8c3e1884693410788b2073205bc72b166d005e0af801681330a1c4b740578ece1a7a029c157275d0146316957e8077146423f403993f22fea01bc16d12d5005e0e9813e8027058c51e401189d62f92002cf7f00220184009805f00a6001400840138022015c00b4005a43200141bb804f009a012c31b8012802f00141bb804f009a012c3c086350c6e090c2f18ebb156a2a945548aad0d0258d472340139d764aa2008c0170022015c74d8013006e00e40088057000a0f5415d803a8027005c00880571d36001400b8011002600dc01c8057000a00eea1180b71add00de94880178022005c02b9154802f00dc00b40398022015c00287810bb653b42708f5f0b5d00de04c86d30eea1ffc04c80050c6e18d43578f0d072201444a181070c76170c3c1811d006e111c16387c7034500de00880570679005e0088057000a1b6c369875b1dfa47cc7c18f770c4a27ca008c011002e015c1da40178022015c31a80370132041c02881490076304417e82d10f06041c01d83c5000a005c01c82288133015c2f940378022015c1ea8149000a390401b86db0f021e0c369877510160d4c3ad8313013243347558f831cee3d1c26c891113e6039c0d881670c1a18243028ee11af63c8c022882925b220ec427969d124a3a2457d8ec28293004402b80050609004602b801107aa06a414892910292098c79f82d4829300140a441a9802236043c181a907863904245863525220d3c6c18e17165506a602b8011000a098c1a78149829202de77e86251eed003e0078824802f18d461c80050c6e2c5458e8b1b0d02524a008c0570db61b4c00880b70eb606a401d917f01ee149c9038016816f1b4c3ba80050f021b943c1854f14ce0f0415283031e2a43347aa8a871e8d00460088057016e34841a94011800a299c1528011020e470c690811c8023015c002854f002106a67c180051c82122c3c186350c6e360c1e281a91989098e07e826287ab015c05b43b581f20fe2131c4eb159100ee3c186350c7600ec1314353800a1b6c369875b17290c16a50945f0d1900460028a67054a1b9436991f7060a004215dc64305a9015e31382bb0aa25c0436d880b00ad0aee00282ba802f0014720848b1bd262e400286350c6e37dc00b403b80760f0216bcfa315fd005e00286350c6e37e2009c2a7294900160098775000a4a443e94005802e0b5c32187cf000a390424586351b062d1a16ad18d05a90b5e1fa80132a2e0d4c00281a916490b5672086351eaa3e0c73b82d71e2906a67aa8eab072e3c52009c353002e3904245878303520ed48d384eb01ee004c16a83c1077e05f4b9842d586a6004c0d48e4109160ed48d380f7002e1b4c00286e50ef61dd43e9961506064b740be9132802706a4720848b076a469c07b801709d61b6c37286350da618dc0c187cf00261d6c16a83fb08c2291c51d8a4115c24d5c33f8e8713a50b561a980170f9e0ed471d82d4876b0d4c1da86e50da606a42938307002e1e0c31a863b0eea1ffc3e985c3077e0ff4b4383d487fb1e0c1df86d30dca0c1c74980d318510ed61a986e50da606a42938307002e1f3c1da43d5885636ac7aa42d58dca1b4c1818e41091618d47a68f311ef6) (ReplayFast.packedGroup 6 0x2eb45e88bb517862e9c21986f5031a1c7c1598b08813b062c18c85752f7e23a447788d11126217c97883e7099204a43ce843306da1d8476c839b0d961624a24839d28ba06fc248828f0f76274404e93208993185c64a43e78c2e335218cc6171a490c16ba58305185a4acc9bf8d0f18ae287c6698bc1086e0c62182d74b256611c42b8830517a22ed45d08e5517890c1627b818b2f6e23ac46398470c2e30ba0e6c721039908c6c6081c3802e070c11883051686005c0e18231060a2bfc30c8b50860b0c145e483051ace18842a88d28860b17b41828bd707ce2f145da8bc12e96188cbba88ef10be23a4468818d0aea2eb4094879d08661b2c76c945d0b1206fc3d587b3092202743d743e783462f0438383e7178a1f945da8ba1031a027c1a7945d0e32047c3508480860b186418243e7885e50f426043058bda348c1f3974b1a9215d40c597bf11d2234444984c9293e32a4094858919d20c146c744c99a920f9cba5879f09f210bc6748e3d19510f9e2f68d2309923522182cad50d9508c600b81c30462374400b81c3046217b4ada83e71a2a2f2411885ed08fe570c3838515025218842a88c45013e207c6e687a506091456ae18c9a87cf070c00b82310c3218541e9c551178508c62f68b5108fe570c5eb8d491ace348c6548c4303162eba0e1c01704620f4c6e883d30bda188c1f38bb517922f445e28bc1031a3954bba8575174223a4477974b11a2217c5d68ed9086604a43ce86cb092216243d587b303850f9e30c8cdb1ac234ec22f83e71ac63a2c4a988a32416500cc8843e799b6117ca1b8c9b08660db4a01861f114a352c44989cf0ecd0f4e5a885ed1a460f9c5eb8d491b16359c6c78ce90aea1e3cc458e5511d2310c46888932e960f4c654451186da04a4b0e43e78f3e2f5c6a48d8b1ace33a42ba988b1caa4b24621974b13ba32a2118c2311ba22d44118c017046217b469183e71a2911fe224842687cf17b415d4337888e55441f742bb8c322f0213dc685148908c600b82310bda0aec22487f9088e1fec5e48c351a76326c13d809f02520c162f68337060a009cba9813907cd0c16bbc97a5060a4a941f3cf95039e3e4a15dd5512456109c1f7827a84630aec00b85ed0462111c3fc84490c322f143f28ba1175a0f9c04f81291cb20c144049386846317b4aa8842707de0924b048230884f554438a82bd290a58dc5448071054214521f7d22b07dd0f9e5e68ba1103e2eb215dc0171ace17b419b85111a920f9c6108c1d084e10bc223844917662e94094809f0f463964b0482ba884f48ac118992918250f9e27b818b2f7e23ac46383e7089211fa1f3c18b2f7e23a446888eb09ee554491583e7084e062cbdf88e911a248ac1f388eb118e13dc07789f1188629dc66545119a922f5ca2a84c989ee062cbdf88eb118e11fec238c42884f1c5415e974b2f76332a1f7c9f128e50f9e0948a4b1af908c6077821f2e863c84ba5823087a71b240948b88876b1c74bfb4337ae525214ba1424997d6087a121c18b031a2eda0e6c2b3126e1db42884017802e54d400b894307ce002c00b93d9039a09245888b0b161a2c3c38d824284930734959880b0e324f645a68249170a185c5af424996922d2c121c6f30d0656cc12141cd901e4dfc22c9437169e2d2c37992f6823351b438d86f33205002e19b801704920ed44a193d9200e002c290852708fe63041f78119183d002e80393d931824dfc0058c0318362f6c5d48bbd182e3e8c63b86f5152d002e9b6805b0cba36347af83cf07a6120446481cd1f4e13b421e800a84930cdc00b93d9076a0f9c0d185f70a42156c293847f07de3e8c08c8d8717ce30045f78bbb0de613ec0c680148233092417180ef084e114422987bd27f61abc08c447fa6fe4db21f7cae70cb90ed600b93d90fce250c1f381a3286e11442fb85570a4e0ed449643e7b182005a1dac6f702761e8403a86b314010cde9598016814b29e448c4017814a005c6b24163823a058c5eb42498902364c077411d823a5bea115d36d066e0cc2052cd99002e188c1da85f70a42151c29380a504562e044bf897b16ca2e1c5ae8b830de61c7412187ab1292251c47c88f10e966384310867d052a1a3c3428b7d283a1994594993107ce3d6a115c017076a17dc29380a50aba148411580930cca12041248bc884571afc2a3822b1ac21afc37993e9129223e4c70867d283a37f2115ce351ba638dc379871f27d2252447c87470cfa1a141f740a58aae157434880a517022e1c379822b129223e4c70867d087f2acc3ec40a58aba155c34886650a8e024c55997030fb202940a7843f09924a9424043b5802e188c2fb8547076a2dcc5c3861b16b90ed606383b51acd0926b9482491ebe044c23f8b6a8493068c6b5808d27520684231810d04910cae8d68d6a8493092419546fd81e24e02124c1ed24fd005e00b85f70a8e110c5a84017802e17dc2a38d910c2a34d2002c00504911bb6002874c819f001406746eb800a232a336c0050cd91b960028ae28dc700143a443ab800a0eaa1bfc00506fd1b6e00297e68b3f00142cf41dd800a077236bc00510611b4e00287728d9f0014b4b46c7800a5ed235dc0051e3d1a8600298628d3f00148c2468d800a620233dc0051f410cc60028330894b00142524255800a0952339c00519c10ba600282e88c87))) (q (ReplayFast.packedGroup 6 0x862380d171006a01142598f3d0e0246ac26c92d9104a213c91c94a70496441c04580d28f7703948c5807f2ce620ec43995608def12cca2f400789663cf437b800681ab424c26784eb09ca137c8d891ab326646bc0b4847b0a66164c25888b9108604b406a87af8716024a3d1c0190bc91e5e259878782e65caa3c1c50d0be11e0625982288eff042caa746a981c21aa43b440c1a46203023bdcf5f212512ce25991b28eeb07c47784773852e40c23b0c0e501c23f7ca3b9036896712cc31391b08eaf01a40638927012512ce25990d9009616c4315808e8967188c09e8757227646cc0ec86272362165c3b0808f0092006c28a8f2113363f7c03481bb096646823b0c7572366189c8d88597011e14544bc475982f204ec05e84b88eaf18ac8d947559f9621823a6c0e115c240da3a5c435165d07660ec81d521b11d2614583cd231507660e381d9039e076c81b9107234a3d7c3a48113079e0234849919d033e106c50c91a107262c923a4cf3d1ebe12fc185473f9e7a05b40b5815f02ca46c48ce90d921260f2e08593710796281c2d0826281ef3cf407b85230c6914beb06935b0a5e51da38cc0771e7a1bde8d980059e42470c99681530e160012376c1012a020e5442246c985562a821cfc39f12b51afe69b85ff1a511aae7e486251ffd1a860498b248d1f024c5a845ab9d0a106cbd342318b9e1a3c4da87770b5608c22bbc6ff0aee1fba347c68f0d561ab42e786a113f22b342a946a18d1e173c3ea8ecb0d371a3c2e785528d1f173c28a468d969e10d4592466f827e2ce422e8b508c2700643eb42df8126188c31485ad00d20b7ca3980c68b6b0b7c1d6456b8b9e04522a9c08f0c5d043e0878e328a9b49a4367454388924a5c23f42f585ea249228ac04b26a511c62b884708a27404c2a144c984e20f0223ad22b288e30e21d6c3ad018d118622684f888871e2c3d595a2887f07d4be14429822a10a21a2c379286e34bc83c834487f718c4342890c87cf05e482e403f812600fc1bc9236875b024c6cd803e87371eb450140d7840e082423a80d685a33a8459c82d11a0d0d960e18eb086bf0ff45e44319ad264722189cb51060b110c5a141c383860c4c6b342dba2ae075487142318ac6158421f41cd8c4e023a0e1c6190c263562048c09117be183c5f641bf8a5e4d6c97d409d82ca5b1a048c6130c2e36ea047c09d2a6a005e0478b43013a005c04885510e0e1f943118093017a570c01f85630ac20de40ab83fb0b5a42a4509869b040e2b3c43883f3246d02460478b43011e027400b85ed0122024ca1b8623007e055c2d683fb06f202f42f68231102e081c0c38d671ac2336c6b1892118bd0246049837901220324232844727da486c9cc8d3b06c234546b18c350976352c2da8ac2816f48ac1d698768123024cba5844728e63edcbd18361012263fca7384bb1f3102462a9854d0d21023e04e9535011e027400b85ed0fca024405b87070aa2070c2b0921502ae0fec3bb81be8387070c2a887e116722d645b88b611b5248540ab83fb0eee15f42d68b1f0eae5bfc159872d15e22e4431886fb27a902de048808f039a2d2c00b85ed011e2cec00b85ed013a023c27b86f50c222d0490a815707f61ddc3c285ad163e2cbc05b8231885e1f94a23922b102e130410382cf0ce619ba0e6c08f16a1070e2a88b5a8123023c04e80c920b1023e04e80170bda1f943118093017a023cba593d92e86652c0348943101e4accc7f850309020cfc0ff8460811f027404980172e9602740488623007e024c05e80170fca023c38385610aa2055c1fd81bf8b5a42a43978a13040e08c404d408f802e17b404e80910c4600fc0478d230126334c68e8c2d031a10dca1b83fb1a3e248462b4091811e027400b85ed1a4618440648d12811f027404980bd002e1f9431181bf007e070c383974b0ac615842a8815707f616b4854872f14261a6c103835f013602443ad808f0dd9070e04e8093002e5d2c0e1809d037e005c2f68623007e024c05e921502ae1d5c2be85ad09be0ab40e68815040d073627b87e5030e5efc47588c7039a1c349c396f30d190ab637a8703187907362878513092e027c61c41c3813a06fc311803f002e1f940e187070ac215441fd81cd02ae16b410390a901361cbc118c091011e0f520e6c093017a055c50990a88387070c04e81bf0c4600fc6a28cd71a92350c0c6921506ca15c422c97b70ad63a2a0e1c09d286e024a0dfc017013a06fc0e18093088e570c2ef8093088e061c4ea97bf048223a44108a3911a223c44ac81cd04620ab412d93e11aee63d46be42ad8126111cbd181872f7e23a446888f1039a23ac3fa89d5048203249388c331aa60ab4381809f05220b6a118c0c91aa907360e6979d284e0f8c08f8a18839b18446c741c38126111c27b945509ea51cc91586ef030e2754bdf824111d628e44639293187106fe04e8d490c22032469c409d802e070c1188943013a2d0c04e85ed1a2a02745e4809d03461f9466d818925664dfc69d8d611a52317c37a871f09e60acc0df974b193604a4219836d17163b4c74687f90b8506fe62f82b31ac212ec61a893310fd02762f6809d1676027457f809d167e06fc5a5988b11de4bc447586f526fe073458f41bfa566185c598409d8bda02745e092b30c2e343a04ec5ed060a13dc959937f013a) (q (ReplayFast.packedGroup 6 0x3cac7ef40d581e2277c32b853b0e1221c205cc0851e4246ca059c77b000e44ec259811f016603947ef80f7017246c4c9986251a7902e6003913b00ea05dc3a640b3816601fc81b81fd220e001c89d81ab01a902ce003913b02ca047c03f903703fa441c0e384b310c6219442188df2a8202cc8d899330c4a20648d985c9235e5aac286852b2a5e3f7a059c07f206e01d40bb8ae080ff001c89d81c7096603840599107025601fc8d99687212602e486c81ff20ce218441b97291fbe5a7429882ca81730804003913b0166441c03f91b32d0e424c07080b9038e12cc09e8101041a065c0c1820b0bca1f3c8da92a7235e5c648d584d90e923c6a105c4cf09c2056c8d742018402163c003913b0166441c03f91b32d0e424c09580e10172071c10590d9041a2494968884b07164c344c282cd2e523e2c7ef420b82ae080609584b314fe54d40e5cff31681065e8d0812b000e44ec07081c70cee4672050c5210be101fe003913b025646c40b686250ed2219446f8863261a218441b80b3220e46cc07081c709663cec79b97291fbe01fc05180a1140a5a7438182af0e5a244c26b912d0b1e29fa095c0b3220e04ac86c8007227646cc7af8110825702cc8838007236604ac8ce9729011504ae003913b02be024c1c591b30166441c070804102565a1c8d897291fbe06ec8d083b722e22a4c44e95012c7e134c8d59719235d054e0a2925d225904ae0599107000e44ec8d98111ae520c2a059c0b9000e061c1038f5f030e001c89d80e1038e424c80280b31086218c83340b3a126001c89d8165030e40140e580072276424c0c3900501c2071c8339093000e44ec0b28187200a04ac05c80b308b2082a059c007030e40140e380832126040c4308855033213ec05981970566218c986872d0a6244ec2598f3b1e6e14cc8d791b3047a3f7c35c95370e0649cc9f240d5838e419a03cc84d00f102ce003913b038e28b441d884d016601e486c40b39ebe001c89d8a2d106e21840c380e1038e424c802906680f3057ca534007800e49548d840078f2e43640e384b30b2e001c88381f303ea40dc03c817902fe424c492884b109e4c3441e80b30e323f7a059c1c7096601fc06f969d0a620e9c28680a324b2024a03cc007220e5d4403c40078f2e43642cb81c70f2e436408480671096210c07d81870b6212cc1179525294245548ce8007212625c4a7b92d12cb246cc8d09933071645c42908ee5296e0e9c39982bf0eb501e60fa91a503e640dc3cb90d90b2e16c403a9093020203ec06a807b201a14548c58339062e275a03ac4b300e201d41178111220e01e489d91b3016608648498033236205bc0a9828300e2071c2598625146608040fe903701c2087443288672c9e58fc8da91ab08fa1484ac586a51dc9080603c91b12276189410080b307c612cc86c859711023532100c219212602cc03c91b102de044488381c703ea07fc100913b21b246cc81b85970c4a038474e88492e522184185821a843304448a8910680f301d403c84b304321792137c38b05e90866088910701665a1c849826f21b2040414181c70f6e0862137c1530966168ca954219a1b20584b5041118222086429391b28223086428681870166071c7ef86f7227624a40b586b9261a218c0884219830e054c059828300e201e40e384b31e7a09bc1dd90370dee44ec0b580e10ace0aac2988fdf12525a7401886a9107620e43128829236646c431b82188557403c49585390c6909be0a984b313bd0866b8c90932356040caa14153a366054c25985f082a746cc059815322761e5c86c81610a4e3f7c018850d235e0f8c141807500f2071c25985212356134423d8219220e0424137859b14da301c42585311162106424c82ab236264cc40c813b0716432a155c07500f254ac2f28e450d5a1f4a137c4d1008e0a0c25992d9109e596c0a091b10b1e54aa10cc0b30f2e43640b08283038e07cc81b80df0e9e14cc1a041538a4e3f7c018850d235e011c059828300ea071c0b580e50a4246ac268894d220e539c849830b13cd02ce10c8079096602cc0a991b28167467410c80f700f212cc0e386f7227602cc99691b2816714c415182ab191a46ac1379171006a01c403c80751546462c02291b5050612cc3a285490e6657fc059876128ee441c81b94a3107622bc45d88292cda1a4c0af816d235e1edc86c8fbb236103de25986512bde1ccc07b426fa36a12cc26c84d5235646bc32895ef08fa1cea10cd19d0dee0864045cfdf22760c2c49481bb0116468210cd19d0dee44ec7ef80e5054645c401a807100f201d4551918b008a0aac8da8283038e1d548d8821909b213548d591af08fa12cc15582a300ea01e42f287cd2e8908660e38283233a01c403c80751546462c02282a322e200d437b913b1fbe039410c92db2276057c1e790d884331bdc89d8fdf01ca0a8c8b8803500e201e403a8aa3231608cc02282ab236a0a0c0e391a50f7640dc10c90d903fa441c494875523621ef413781650ef51ef626c84d5235646bc29d847d0b465a4a137c7bb206e03948c580450966206c4a6886f0a1a09bc4ef926e8eab05b426d86252d8d08660e382ab054645c437b913b1fbe03948da815f043246c4b28884f0e03165c0a2421982be3f7c07282ab236a01c403c80751546462c151828309661c04849830b0eaa) (ReplayFast.packedGroup 6 0x12c40240118092007c02680110c4e1452026c0490c5a1452025c1a1055501260d38993003e067c4b6806100be01ac0498623124e01a200fc2df0092007c311819f015e25b4030805f009e012c031806501265e14ae5862d0b5a36d406393e104ba0d8c4dd8006809302bc0d389a9003e067c027804b2f0a18b431585ad03a22ac200fc1a7015e018402f806300ca007c02489a91b6a0132024c05f0092067c030806b845e5e12026c19f2b950126057805f00ca15b400f806b033e069c4b68061009a012403189af1362262c379871d087619a4113875d130d01ae05781d8803f017c057819f009a0124031801f27c20da419c80c2803f02bc02f80650ada04dc4b685070fd20fdc0d3809308ae14dc2ec806b003e261a09bc0af033e25b4030805f009a007402480630a0e092409b93e12eda0d8c061c007018626ec4ed419f80c2017c0318065057e0c440cf8db508360a7c135424984921752135c96d07c209aa14fc05f00c602bc0cf80650ada0afc16f806112da36d46ee95c10125067e16f862306220afc057896d00c2017c0318065012602f46da819f08360a7c2b494eb018e145431383e10ba90a7e4b68093017a188c027804b1bba0a7c31387ff05950a7e00d896d00be151c058829e86230afc030805f30010afe4b6806100be013c02582bf0622188c316862b0b5a16d411243118a0e0afa185c71f15e90aae4b6801b1e420aaa16fc993034f0b7c030805f2d9102be0d3806100be5b2405742cb8b5a031a057c2cb0c46069c4a180af0fd625b4030805f009e012c03180650c5a15442d680c7132e26c2165c507034f0b2c0d385ff145d069e15f896d003600740d08943015e1fac0d342df8092012c6b541a7818e007400d80c9034d0b2e4a18a58857f01240258207057d0a7e1f08fc4833f018402f801d00360124025806300ca068482a8db4815f294400e80af00360a7c0cf805f00c2089415fc049009619744c942ab87c2120214fc96d012602f4c59805f00c2018c05780651b6a0a7c0258049040d0a7e4b6806100be013c02582df045d02be4b680af2b86024a057d5c3210a0a7c030801d12da04dc02f82250036235c057429f80c200744b6813700be089400d829f09f2515420d80af815e120214fc061009a012c03183ff050b0e041ee4255889210aa035c6dd00be018c03287510ade01ac2b640118c5e017c14282550ffa3774008425d88d6097212ac06100ca0952142c05f00ca29ecc9b97051bba15a20cbc6fb032d0746027804b0cd5007e02680490096007c00381d1132509764d28be10a9509565f485e084372b9c9134219a88a4abc14f8739307a01cc2e88df0841b5114957829f0a2a053c6f8420b86c2370c0034205969a363421d8ce484032fd410441ffa482144a0fed7db27f507e60fc85ac83b301240278ba307ed075e50580b283671c3caea41af821a09520d6c43d03572d3c21e874b087a2c920cbc57509ee4f1a095cbcb023f2f5c088c5ff179103de5898b50817318045a140b386c2001a04dcb451796016c93a8ae72451026625f865c80eb1b4427a4073a58e28aa02ac6ff2609007e4b680750132007c81e806100ca018c02f80551a8201cc81c81b9036640b480f8f6327c236d204cc061003a04dc805805f003e01cc81c903d013240b4922809312d902660dc896c803f25b40269033003e01540399039062240bc119804b202e00749cd900b02ba0404030806500c6017c6a082f3000e0b3400d80b1013240b4c5492450c46071c049838b050a245c03488690b1e3f3a04cc04d2066015403990390096405c00e939b20160574030806500c6017c6a082f3000e0b3404c81ab2082407c20d8db480ab3e4403a805512d901d61f0900a80ab01cc81c805f036e413402a902c80e701d41f0900b0096405c039804d1f7e05848198289276501d6030801d003e018c1c58075205e097404d82f9207a0e4c326409b80c60e2c00f8075205e0974039804d009640cc144901702c2013c82383bb1f2200c404d900b1f7e0e4c427903d05da001c0738a4320621344827971d208501d61c5807481370e2c9d5407580c200744f64073809e411c025859b202d01ae29b8366806f31ecb328b870c2e2d82007d67f00324882003c00f2276001c3c0400f80d6003c8838037236246ccb438110801f00dc8d880070e7e08442598f3d030e01d403581af1252477425f9489234259341dd83b71b2618dc0109171233a01cc26784e709de02c40578035051e46ac8da850d059a003a03cc079106501d601b91b1000e12cc79e80e501c23f7c81b84eb00ea46ca045d371244601fe2d0859e80eb149c297932c80d707640038afe806f076400384b30c4a2f2a003c4b31e7a071c003913b00fe40dc05990d90086057c03591b101723f7c01880e500ea441c04691b30c4a165c07b89df0cae026c292851b0a421cd48d583d509ae0cbc01b912d011623840eb92d881ef01ac8d880b3000e44ec31284b30b5a29fa03ac07f206e001c89d80b91fbe039403a930d00d646c405990d902be071c2598109035a1ae428689df235e0814b2d40b980fe02e481b4075909601ac8d88007227602cc86c815f038e1c02035c007227602cc86c807f206e01d40e38ae102fa060c849919d020258bc428884b1092227c4218861213a01ac2c191712342))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac047424185e623fc86487350cd90706342836e8317652c2a14125967a12bc5a440178c56005a090c0cd02422d440498bd70c2e151c69b412196a235cc049860117ad0056a3391f9030e10bc00a40cd9a92348c24b8575019a0e440908b3901263b64168980d11990486691849709ee15d424783910f360af409088eb11d2208473688d1129650ac0c9858b072e131c0928b9e8243123c15e8d2309ee15d422583912f7e061c09092c3057a125c37d8aff1db24f444698c23024b112438a97ba824319f431e81c703162dec01b82c7288a2e5c4c1867f04622e6a066c44b0722048432080cd119a04946cb8b59032715d476c4125819a230c22581210c8218fcb8740cd9a920e442258401024218fc320812525925dd406684f71a1a2e7c3fb981b129103361c8836d0f3618c43f08575105e112c090812525925dd427b863f0cfa03344118661172e064c5bc9445263224c45ce87b9032d064e2ca8196819b0e44090812525925efc750836d0f3618c43f08575105e5dd41598b1f019a163c3da8da9058a2e5a066d2c92f7e061c1c882410f362de40cb85b10199049690e92c91b2e2d6436286cd03810336bb4815706e60334196412183261b3409092c9024a365c5ac81c18aea617a092c1930d9a1b046358d488243064c15a82b70d820e441b6844b0f3623d442c8891092a192442d942b092612345b88a9d012606342198bf1073a0e640928121052e204c0e0881a83270e441b6844b0f3618f425985750af634446f684f7093222444a0843516e2382c049818d08661b145f8839911520f8c410844f0ece064c70044b389320e4447a8495285612cc5b84435886a15da259d82511561b1224ac89106da365c5ac8433092912661c8921d0d8a2d641c8921d0d8a13dc37d8c6b16e1123e5a883911a46352440f8c428327185c0c98dbd0bd615c436f444b9a92348c1c892e311fa235424b85751db22d421c8ccab1972112c47597bf165a024c1c8444b99721bec24b84f730350ec631785b1032d017612395c300ba350a123c2471a7618643088bc5012603245b14247848e352219bd7d32f1d091e1d8805d848e1124b8d844b048e017419b854280bb091c38a844900ba200a225d74b048d017602e85f0848f091c3a292cd0895091e6a4824707de34ea243cd3b0bfe3522123c3111a7e091c6a4937f0e8a112e1b0800704eb09d46184247b1e6091a19bc093167d091e3788d3d066e35143d5878d0d0a112c53e891d116a191c2438c97048e30c2243c44706f6322a225cd450f561bc461883470ca6109c64b844706f65db435b98f4884f1a143c6871d06df091c1b743379a760cdc1f7cb3f012651aa19bd7050e8a34ec2238995066e0fbc493988728e63edc1b0802703ea023c30885cf2c9a0a447cc8b62874f1e3c3c8878d19690d66a44961f011d0d561d38606853f0b7c03b829e83df093c088c1ef063d02ae30a8b4280bb143402e80ab2e96024c1cf40ab8a1a4c6402ec05d01562d44088974b012504462a381111ae504ae23b944c82232d445eb8547042a08a43f285372e96044422482bd091e0922088c47706b2455a065c0730c0d02ae02e85470fca032c22482bd070249c4215822928aa2664ba5922b2aa252f405584bf0342044c6b58110819701742a387e50a6e032c09584770882112c1aa8b450c1a2bfa1aac2290f3e1f9408781a3034904ae02e85472e9604aa065c5472e96032c095c0930d4e2d12065c7e50a6e11dc22089990452455c0d19119025608544f7405dae96017422482bd24e2109a02ecb3b090e1d1438a87e5012657cc02e879f0f4a58acb16975f248a032c1aa9147198e068c443435588ee11047f887f90f4d032e049962d248a12fca6e80cb08ee016c5e0405d8126121c38a87e500ba12fc065847717820d54a6e924500b50d5625f80f300b6142444a40cb8e821b1c1aa8a230195017624380932be601743a081a305e21202065c74101950bc60bf92452f1e03b451182f080bb024c23b844103460172243c4872e96324a243cd23090e112415e927105770aec68a4487890e2cec2198cd2890f348c243838b0e2a2cec68f809300ae2f0430f8d12890f0e2c38e87ab1676334c049836d2bda2f0223dc3cd10e911ae02494c2889f113c69e8e3f1472369a227c60117e22f7451c8c1280fb19fc03e444186b24cec5eb443d870206a41ee823700bd10ee05e86ce882f0fc412b887487ff05cc9a843f790161b442e78ee9011e64da1f0c0f10d750e9e0498b7486cf1c1c9bc4363aeca01821a0c2cb120102ce25d80b2841b131410c820d0b590cbe37086d901e2105218bc17703a10c46223922a802300442a940178022005a005c0110015023e008808e839b00440e642df80221a42165c0111d950afe0088bfc8557004450e429f8022113a135c011082d09760088aca844f004476641d9802229220e8c0111509069e0089660833f00444d5413780223cba063c01115d1030e0088af2815f00442f1407b80222a3a035c011157101960088ace80c70044563406180222aea02fc011090d013e0088ab2809b0044557404b8022247a024c011155500b60089252803f0044016401d802201ea00dc78b0de61fb44a488f908810046030805f002208bc00f80af00220fdc3898049033e26040d3801d00365e1428a89a90002) (q (ReplayFast.packedGroup 6 0x5dc044808b89d61772044c03501c24732025c0090076453c0e381cf2cce445a018c009007600c4b338fc72a6a1d5a01ac03b0b62004401d914f02da16c400480d3018a266401a98a1239e012c8e484d30b26172446d88b7096211e4a6f404ba79249048fa94d72bba53e201ad4372445002601d914f1eae056401a91cd0c4a00248e485a50096022406298a1244635bc08580bd074a1f52044c03b229e00d48e6862502b234f2025c03b229e00d48e6862502b2012c291852104e62d12025c0092d564722004c03b229e00d48e6816d0c4a05642c780d309a644b446d88dd116e4c3451884b1238a11e400484e50946453c28685230a423fb413989be806b055c01a404781ca09747f640359eae16840ac81770076453c0b2804b09d6179404491b7011609243db80350b464724023859f02d61f248e884d5052e085c98991a1062e03f48778679054246443e58663176105ae3db81770076453c7ab81370362001c8e081db2625059601d914f1eae05ac0b291b7214a055c1e5404b82b2168c8e485a1006a34f406281571ade011c01d914f1eae2f2cc5181db039e470488b84831eea0f3c8e88007236e1354074933c806b3d5c0198035009642920cccf5704e1038631391ce818303a407280e1018246847f6903d0a8e08ca069c0d302b300ec0e691ce81a7034c0ac8a7f02b2034c7af803b0c061824124953516f105660698f5f0a6200ec0ac860b04922bfa0acc03b17961b9c48598a281a714c401d914f02ae034c8e686251796628c0ed81cf0c42470488b8ec126fe35ca069c1570a623d5c2d191c90a6640f4275825881833d5c07480e501c246847f6903d2d22172c28e8529064100ee1b783ff02ae00ea041c53b2391018e002929c80770dbc1ff923d222e018c0fb903d0efe42948e7836f01f600bc01d929d0126149c8e180bd288e17e201dd0a5020647340b48083038e04b44208855033100bec50803b09ca148477285672d5600ba031c0630c52473a044c7cd0c75018e0448063247a05cc0ac81f70182553c85240c1aa26445c081903d0106071c7f6929d0181018e91e911702e63d5c08590a5034e087c21d96a31fda00a481e81e500c65a7429885330631018e7f6903d01be0eec94e8027107620e4031930d236e548ca5c82cd0b76034a10fd23d222e069c7f680810216429494e80ff038e07dc81e80c181be2d145a086030bf603020d3c151207d06660cc8b450bf62d02031c03307c6059c0318829099e1772031d1b705120a4c14b828f021246448d091d122f2018c8e2419f89c21f3c1e8863b090a5b6a084d1b7051e067c8bc404ba2f20eac91140319ebe087a009c0fb0ade1d14b488fed006214ec8e4859b0a7a010c2988f57021207840a08851109e222c45e8a31238a012c8db81a70dc6001c00980e723821dcc1f0875323a1069e298853b2392166c08481e10282213c45e8a31238a214444587452d2207ec8e0801306b6474426a84b108f2636a009cfed0062001c073829315fa1dcc1a880130716474406981a72399012e165804b23a2001c14a8f86846751dc166808501d63d5c7bc82e505ee45e428585cb09d20c341ab832523a21d8c40b9191238a4724119824b29b2553212ecf5701d203848d0903d2d22598c38b851d05ca142c19085ca83bf453c8db816b00664cac31185db0f6e4c820cfd1b71eae0a241498297232246848e896bb094905be26984d7239211f48e2406381fe193c24582a11eae03e40cf91cd09ae018c85298a102de46dc0bf83cd0d9247048e4850909ba445c86f859903be09bc54c406382f2018a0b7c19f239a05bc1f184d701fe00840148237064e122c1508f57214a0974c5095db04c20b3417782e10c7a3fb41a5850d06b60dbe31591ce8697127445988ad1066211cc4f812d207a024c9ad4329862a18b40c087a2862b13ac3168e9685a3139429196712d950b16315808e856b13aca7841a789ce067cb8e8e67054a00ac11c81a7253259d2156c49b1ae10a1e14392b31796637c6ad4287968a024c1bc987f1a7a0fd439341158156063415684f7050e10dc61281151b865cf422e876b0ebe1d943b697e4822b02ac1438437187a309420084c1017a10e421782ad022a11d2143c0ab03f20d3c14387211caa316a143c0ab03f20d3c158809f09ee0ab40c68c67062a104472988a683f313dc0c68abd055a30f41948c24822b0acc39084f7031a1004318834b173211c426040aba1562d2a03ecb3d0156143403e85f700fa2d3c08a8b3d0e3e1bd40fc8b3f276e252446388f913721d1c245867d169a1f9c2b587d9050e62aa0fcc50d25dd045608a865f0d462d0a08ac11518e22d2208acb4f00fb2cf403e811524562d1cbfc805d16660ad40fc944680fb01f459e81f902290ad63f184f30e3e1bd4bfc83fb05622c620fcc7a5168e5fe459f407d80fa045615a8b4c80fb14343a28565056e1fec15a8b3d09e614343a28115011e0c4c9ec8b43167e2d243c7807d168e5e0c30b860f15fe2d040fc880e822b0adc3fd82b5167a02ac2d8871f0dea1d149ec811516862cfc5a4880f26fe17343f0878f032e18cc58f8b470c2e575457f848b08da244c1598b2e856f2cf477a80ab81562d4215ac79f056e1ff41628b4506263ba415a42c58a1a1d143118564856f0c4c38a87452a4e4dfc8558006856b) (ReplayFast.packedGroup 6 0x18ea89822f2a4a05e41be9521065a0c6a02cc02d041200ec049969101d6172c2a3804baa4a4962023c047005e3d7c7a74047805a00ecb318047097e5834b9d83c905e23eca023c03b2cc600b404280eb0412024c023822f2a4a0f9a023c093082e0de431182bf002617342d4832d0efa0dfa016c03b2cc65a4438b80eb008e016404981fb0096018c2e58067082e3d3c2a2853d05d200b443a4067ad22598c38b86d680c700ec023846f00b1012e01d80eb010a011c02c81fb2cc6024c101804b0716071c1e489691df23afc17983af1e6601147a14059897e1fa417d404bae9e035a023c03b1dba12fc10190c32d2207ec87c8093038e598c0758f2d08de172c023910b07e60fc42a2801c808f0e2c1f18045220a0bbc1798874808b057c074829307d2225c44d884910ca05142ac821c807744848d4803b25ea03b40bc81fb0449010e3be85a880774bd48d49001036a00c401d838b07520ebc7af90eb02f203b409e885724c20894311927b002500ee0bc80ed082500d600c87d48027024c009941300d100be07681f71de1004e0498069075a5b94be183d9059100360388eea801337ec2f94005800a0024023914e80130014006903d01c6468406f8fed01ba00d400490df006242944fa9891239e470c31582ef1c9600bc3e582f4801b0034b488527239d003601a800921be00c485289f506de00340e381f3222e4a748e78fc101426282006c36f04510016009903d0096188c01a91cd0012437c01890a502020574002800d239227d4c48862500ce453c8e7884b109e214c07d802f047a210c4718fc105ea3fb403c85c7071610141f28093246a46da006c013207a00d48e6800921be00c485284d302b50016009903d006a473400490df00624294298803b000a47242cc9891001900162988013207a012c3118035239a002486f8031214a04047ab84df13ea624403391cf109e20f4b4e80051fd900ee009804b006a473401890a50012437c2dc85bd00b262447e040138096188c01a91cd1eae020400984cf09a6020c12c4013810200d48e6804b01e2473c312914f001227d431190df006242940ae803300863d5c00998a109ca1484a6f806304b25aac23c881b0a6224248e44013806a4734025808126b603c48e78625229e00244fa862321be00c4852810102ba00cc02180890a6214ec29e91c90b5a00ec25b84b11462197c23c91c509ca148403181ff0952004c40d8705222e21240228066807700d400489f5239a437c01890a5020205740198043117222dc460884311b6214c096812f0b8e019c01d91b707ca206a044c031214a002486f8c792992445c94e81e11f81020601a91cd009603c4312914f001227d486f8031214a04040ae80330086071c033884b109e210c03c92d900c64714c5095570f5e04b2031c4e500c501e601a91cd0012437c01890a5020205742de80590259018e141810902fe0072025c035001227d40258035239a002486f8031214a04040ae805900c6020414180890b8a584c46e8843025e0e2c01d92df02fe2a6201dc1c700f200ea044c0630096016401a91cd0012437c01890a50202473c0448a37058a2062044c009038e01e401d92de80f3002403c90de8103018c0258059006a473400490df00624294080815d0066010c41596e11036206442491cf00ce023c03cd89103c207b407691171ec24702031c04b00b2002486f8031214a040401991b714b600d48e6800921be00c4852815d021262842e28e8f11b5016601a91cd0012437c01890a50202057402c84d709b605bc8e291d104920b2c8db814310a2212c44f884300c61f2c80a85c107d5018eb3a90770a4221aa025c03500c6012c00485ad1681018e01a80310096018c8e797193141018e00490df00623e34852404b806a00244fa403581c200d201dc0311eae12fc2064035806a49548a7403589d600ec0258047222e002486f81c91eae473c0028fed010200d42c792210bb601e4051850d0bf213e4903404ba22e00c48528f5700c62b72022c1c70012437c7ab8c79142214f419881ed238100eeb92803b0b1e002486f8031214a04040ae804502822124430914f0096160c7f6404bae52473a022d14f0012075486f403b8bb600c4022803b0f3e13e49af9221240d0116b92824880770c548e797291fda002486f914f007607548e49719238a5ca47f6914f01ca13ac01890a50012437c7ab82b50bb654ac96b87b7236e01148e884cd262651f48dd8539000e0e2c3e582e1019e0d6a022d1b70062429400490df0086136414b81de8077453c00490df03aa00c485281010b3609b4b3b403180623d5c3ac4035903a212c98687830d7100c68a78f570062188c31291cd09d618da018c199002200244fa91cd21be453c0ea815f179629fc2d691cf2e32471426b8152801300ec0048089006200d49b8801114fd00d601d8249006200ec0088089168900c60bb80092e82022401a80310bae34f2018c04b011200c4004803b229e3d5c06083d10f9e013c3e683f52322474406e819f2446011414591c9214a1354019809c81831edc0258089006200d4004803b229e46dc98991a1018a02f43d092231a7a429406081312c861f2c08191891f8e445a062c177026d0226004803b0112453a01ac0090076453c01a80898c4a473c8e68177056900d60048035239a))) (q (ReplayFast.packedGroup 6 0x3cc11281811ec6003438b962308420f748fc87e92d12021c04a8237249a0cb40b1401fa5960af404492992e36007c01880390bde014413983a08073173c1b24031803e011c3ec83012b5e0af401880fb047603a42124031808e007c3ec801f2e360af4c5f92992b5e0c0411d8425079e00c431785650072157a018c2bd253202240184047803e5c6c15e98bf253202248bd91772b5e0c0415284ed0d66011c07385652ad6131408140e786020af494c98bf003e0044023c4ed054a5c7c16582bf0faa55445074031811e17e200fc047060256bc073801f078e488c142401f8602007c0738047057a0c1c94c80892f86095c1bd87e9099204542fa96c523dd007e0738047057a62fc94c808922ee56bc18087e90cfa042c1098675078e08dc05e97c306f614642848485003e06742648f5f0062045411485f50c96041a08ad7510021042ead782bd317e16fa073c047057a62fc8bb95af06020b3450c83c704261abc7b585bf000e00148df9003217a042c07381bd02ce2d4c6e5410b800a0e4c85e4109971e2e4c6c341038bf2157a023c2bd2b5e0c0411d842b084a011c07d8f60808f56bc15e83010476109421583cf008e4b2c08141078fd202f42848aff1ad602340d04103a3f22dac1958afe8203068ca2d81a881d732242fd8c82819b03346d640e99ec210aa027c5630ac2013a072c021004e108a070c3332c95037e96680aa819f131410c85ac817f1a3400240a78f6e1912034c1dd06c1018e01d8093048e34ec1219944808300ec04993b50fca14340318715100664dc22480a7017e12fc17982f9008201a4b5780f32f3e5f549428225095605cc69d8243203a441487f911b20d2442c88e90c301c6135c06740698082018c38a8803017e01a4224850d0076024c2e98d3b048643e2020c0630e2a200c05f82f905e61f9401d8093097e029c03482cd0a1a4ed406f907d205644e44de912b024e04a402080e3051a0384c47915a81c3125c2488f1c81bf02fc053850d0076024c9da979f250a62b205fc0630e2a200c224803b0126068c97a80a78a1a00ecb0f80a680d3143401d821100d2029eb04813b027201bc483406980d2625a04dc35d133101a6108850d0ba6272a031c50d0076018c108806900c60844c4c8063042246a401d960880d35cfc52789ca80c745a4031803b0126027c28693b52f3e12ac07240638a1a029c8b4403b8076037c05e87fd0e0e621c223990f0a8234746b08ce3187a02fc1a7811526fe362c39187291afe34c496383708077037c05e87fd0e0e1b44c43842f088e643c2a093b50076026c0348c2b19be336c674863126fe018c62940698a82643cc438447017a1ff4368870701be00ec04d80691a7630c46a480bf26fe0452034c541321e621c223842f017a1ff4368870701be00ec04d80e11ace4dfcc46836109760bec03440e19caa310c9bf81f8813730b46698d151a4606349bf988d06c2287c034c1a3220900ee06f809b0c4602f43fe86ef310e10bc223990f0a824ed43f2871d01d201a407080eb185a334c68c8d151a22347c1588631031a15d42cf8921173215f42bf8c5700760942075d3b50a82621c22380df01d203840758cd719be2ffc66d827b19c903ae38e80df0a8203ac69d834f186103ae9da8541321e621c22380df01d2038438e87e501d635742cf853f271d03ae1a7818d18725eb461f40e983460bec89040e598724e3c61840e181be026c3119887088e02f403485cf1262089c01a40dfb21e2cec0749887017a0adc2a087fd0e0e02ac22393b50fca2d1c59f80e516a203ac5a680e101bd03ae38e83752f6611642f481d281cb150405e87fd0e0e4dfc055409b817a1ff4368880b013503861bc80bd0ffa1c1cc878541310e4ed43f283f51a5e50dc1388035136633ac664825f22c2008c01383dd016a29bc67d989901570d8405580068137026c05e87fd0e0e1504072846f01c202e65a280b915fd03961b0820b000e22fc2ff84ba81c3621c223990f0a8208a40d197432351026e05e87fd0e0e621c223990f0fca026c07081570b3e15fc27e820081c303943f293b50a82037c05e87fd0e0e643c27e80e081d302f43fe87071695026ec4384470346026a072c7e5276a150406f899881c32c0c1ae409b817a1ff4383990f0a82621c1bc809b241a08a48d48aff245247547af8353020d026e11480e106ba026a070c0bd04521f9407089cb15fe48a40bb859f0b421b3a070d88707160ebc7af885681bf50dc1388d3281b30364399841481bb122400f40d7817a0a7a069c23106cd032e065839e81a30a446a940cf82c21bb201ed74b007903161278fc481870bec4f740c180f60c72051c07b099502863bb8502813b024c0a440898fd215e2042c6e9065d005e313801681070e9c54640818c4e0b1203cc385004e044c13b40678552030c1b440638fc2083a023c17b0f2500ee03d81d8805b1eac22e8b07314d004e01d8013097e00b47ac8edd03ce1fa411f40139f0200ecb489663008e00b438b80eb00c6004c3118f2d0dae0c6a031c15700b2034401682090076598c023809327c2150417982eb010a03ac03186230442004c033807901022a8c2e682790659020605e97650676018436e826280f300ec0758085012600b410480472cc615049f0805901a2018c31180530025019e3c2862d0b51) (q (ReplayFast.packedGroup 6 0x22840d84153810200ea0a4c44d000905160f681db21a10346068800682870dec62a413f80262c0487c413da9120d64b0f862e825f08a4049947303ea249a096c819164664c2078cadb0901036600085da818f08e41ea408596aa01f45c0407783121442035c0852b7e01ac063927108ca177c03b80d9025a0d043e240d9ab7e02f400b8008810b01ac1bd802301b247e404289a31ad60f3c9b88a18810b03c49d48085085504b6317855e81b303ec922859d143101be3f4935b01e2161406c406b80d6570c1bd806f025e031c3f4867304d601949a889990bde0d7207ec37b13aa10aa035c06b08ca496a035c0bd00d501de1bd80fd025a2722037c0bd00d601bc03b837b017a1fa492d842b23f204f409f80c9025211ec50c843d12e63ae427198bf0d7a45820a0c5f3013504fe1bd807700de04dc09ed25b079e05c450c412f818e04bc03b806f05bd04ee2ac830e81d703ac30294b0825f4e343f484f0818f04bc9c6837b025e0f040c183c50546031a09bc12907b904c614e8299077d04be3f48270825b0a9c4ff412987e20fcc00e4125802e00ea091c20d06c9042e5a6813f163e074c22c83e3168e04948a3812302162d22092c13f163e0ae422c835730f6556c13384a11691045621c811482171c8c3d595a50f8212b449d89050cce099c95e899f021504562298004821704945a040bf88a202fa083c33910ee2c7a082cf5f1395040e0498022816f359c6b9809d8c02008a02ac3810345008e0838015802a2f3402a8bd3004619f43408bcf013a2f5c7578bc7288a0d7a011c02317aa00545e68bc5020636745e04055979601541e98bcb00aa08c45e3809d0c362f5a04ec94300ab040c5e08bc5002a2f340118bd517a201547078bc280ab01545d38bd10e42040c5e08bc5002a2f3424b802317aa1e544c8898d25662f5c9db8d9d0d1625244a389410cfa1a1c3449193118e23e446891f1288a390c5e385730f662c8494789e1250e16dc11a8105071e1174a32405582062f045e28015179a125c0118bd50f2a01545e184f3013a233c5d08aff05aa20b204ec10317822f1400a8bcd00462f547078bd080ab2f2c00a8551179a008c5ea810317822f145e88d9d0cfa541c8c9401597962f240818bc100462f545e293b700aa2e9c00a8103178213dc5e2802317aa1bfc4a092c92f0e061c04e873d0e6e2f0c5e786330322512c5da409d9016005202ad37f002b040c5e084f700462f5437f87dd178a2f5c00a8ba70e5601545da8441056602745d089a724ca145c476409d82062f140118bd500aa2ed400a8ba717821bfc2209577175a2f5c3088bc7056613dc3ca81fd013a2f4453a835f0dbe2f3a04ecd0317ae040c5e0802317aa1bfc34a890f179d01565eb8015174e1cac0818bc109ee008c5ea86ff178a1e5457f85f7013a184402a87f70c2a2f1c0c3894712825fcc5e1889323e2122c05b871108122eb41b58a2108b22bdc5e982310d2e2f445049286816f040c5e0802317aa2f143fb89490fea2bfc37f87dd1742027c1579649122a2f4416c8e70802b040c5e084f700462f5437f8bc5002a02da04ec2fd013902de01182d7178a008c5ea8bd702062f0437f861517861fdc4a389490f2a18445e3805509ee15d43ee8bb5016e4b1c5e740b78c661c8c3d8840b1229008e0818bc1178a2bfc0838bcb0216045445a8023179a4b8c33e893121362f444a180b5802e0102011c0b706222f1457f81071796042c05b812d17a61e3c08a8bc90aea008c477885f11a2040c5e08bad025216242d880b5011e0844915847f085e07145d0412d87ee049e00b93b4820305fc04a40b780464b243d2870d0216041c5e58103178a2bfc5da8bc90aea04045e987670b9e19544ee9597016e2eb2080c0c317922ed40818bc1178a1e3c0808943101e4dfc5e884592f9e2e9a080c10b176a2f145e485750186008c47587f50e1a2bfc3f2810317822f5c3d5922b0d9610bc5d6859f2fba15f45d089cd0f5102d608181011781008e57f810317822f140118bb52eea2f22011c10717962f242a1810317822bfc5d0809f0f4a04544688bc50aea5edc0c39473175a04a40c9848b1e52008c01380b502723e9208ac127022a2f32093c8e9118a2bfc0818bc1178a125c5e48575304a0cf45da847f17410456474887b020e2f2c57f810317822f145e48575304a5edc5da818728e62eb408a894326fe062c5e88ba72ed62e8208acbc9020e2f2c5eb86151786005c57f810317822f145e4857511d25edc0c39825176a1e94386810b12aa64dcc59801317a664ec5e8972d25363a2a085cbc9178e0d9430786c2820f041c4a1811e820f040c08f862325661592028cbd106c20142081c10717ae040c25a8bc8820f040c5e48bcb0bfa1b0a081c103020e2f5c0858bc317aa4f645e7937f101e63045d3894308b22ed45e886f3022a15aca1b9577175904565ea8bd305ae0c2a085c10725662f5a081c1030ab62f42081c103178a5c140838bd727824a5c05e842f175a2f242ba8bcd0c622f4c9bf880f27b21dbc22c8bcf0f5a1c94c608bb4820f2f242a383fc820717b49da410180822bfa027c04f0fb103a6ba5835481cf526c1ed409581264a7a048c6211acd022600c87cd0201014660a8006808f13040024031857a5d54b8d80308073024469d4031857a007cb57975b03ea) (ReplayFast.packedGroup 6 0x1060208b42810b0084105404180820214065404180823bcc0158b4500b6008401587e501d21e7c9bf80d101a6037c085859f07ea4de401a88a10e1a14d2085c021023d034e068802101a61182068c94326fe00841b080d081d32cec35180e902161c0c4f28b4a821701dc08540e981d218cc3818d8719ca1c6c15897e10bfa33cc01140e981d20332085c0e9256617f464a40e980560d9a065c02b164a17c467e40afa8ce011a053c0212f11026e010802b0291016e5a1802b0bf62d12024c7e51272167a010c049004200ac074404980925d2c0159455144a17c4024974b28aa289429380490f3e5d2c057809328aa068c3f2810f1dd2120202ac02b13310126ba580cd2e9601dc3508125005608a401089990b66029a010d74b02565d2c09e802100aa00acba580210ef2012411480cb125a008c93a80210ef200ac11487850fca016c0d8865c80935d2c0108779019600ac114848100425d2c3bc80cb00921c543fe92b30056250c0cd4049889200ac02482f3073e012493a802b0452026cc41844103490126015822902ba026c44c80490881032e3f285c2813711dc024d4c307060e14024403daea60684089832c804300844a1802b25664dfc04d91872a3a066ca85803c813700ac057974b0196008440792b30cca250c049822927fe30ec04d819b0901032eba580af01260084924801928b24acc3cf87e5101e4f640ac84ed215102beba5813c80435d2c085857f015e008409e40af8fca0592010d74b012600ac085857f0042009c01487e501ca05540578665281a61b4b6e96392dd60f740d192a301960c8a085d74b021604ae04286a082175d2c0a9815f025604e401585f1024a08a40859152827304ac0a9815f2e9604e423b802b0be208a438a880302ba11acbb482f91e960e82095c15302be5d2c09541658f3e098a0afc2bd04a904ae3f2815d0a6e04aa0aec02b073d04ae092802b04521104061812a82a71c540d1975329b606842248087152a0c241508a8882a300ac0428c9c829348841dc413d810a2c92093c2291345049601580851e2504860428ca8823f0d846518006821702140118ca908be3242084cd3320f213c206fc2cd0716011a05bc5ff0bfa33cc6c740b58c0218346b340858716021405a802b0126008c05b860d0aa902de049802b016d02d60158f9f010b00ac05a8b4516864acc04240b581be1f941c5879f016a043c04981a300463ba43cf87e5101e056432e8f2d0901037e03b838b019b00ac6b78d63169a024c04e40b5ab7e00ac05a8023019a127c6b640cd805602d403b80cd1ade0a1c21440cd816a008c0668601256634a2066c0b50c16008a05ac0770716024c2368b4d101a515406f40858bfa2cf203bc38b00ee024c0158b45071601dc042974f01262cf4052c5fd1685021603b802b0716024c5a286a707161a3c03bc7b7005601dc4cc407d868e314a03bc06300fa01dc3058083a5662cf203ecaff00ef008c03b98c100c501de305821500c6203c95984591a4a3354219807680c7047c03186011acd018e3068022808300ac5a24039818643f2015c041005617b40318943256605c2015c0850082020c959807d0076587c7748063276a4f6440789430aae1574b1186af021242a4a9a80a50056129c4f58038814b01f4020806300763ba404193c127b254d400697d5276a250c08486af2c3e2c94b1c869c810b18b403e408380fa0104052979f01f64acc4a1856880fb01f405a9297008233d4407407d80823bec02092b300764ed404180630082250c59f808500fa2d5c1d88b8c816b151c9da855b2e0a1c4c03180410fca4f6440781090d5e54d41158aed15fd018e0a98062814b54d4020406380c6024c0d180a501024482052c09305f5011e226804680c76304020c1250082049c09080b50082018c02e8127014a2d1c30a8b3d0aa2151c5a583b51675029605a80a5169902d6020812502c9018e00b81250082018c597809303465604092810280c7005c0b7812700820494052801700c602d438a8803085e04842ba80cd164a18640118b4d0f560db43c487790ee2163430a845902162c7c59e83db02a20aaa05ac1250082049c0908041016a04f467185510c2a335209ec0b500c61e240528125024e1c7466f8ce51922070461540b5816a049402081610d4210c40a440cd81260634ca240b5816a02940928127187e30c4617815f0aa230f205ac6150081018e092813d024a0574031862d024e04940528083002e1ff438a93c1008216c4ba187bf1676065c5a34063824e4f04c47801731561ff438a98b3014a04940938d4900c605b2052d705016a029459d40b5814a2cfc09380a5168e125c37d804109ee1e7c05a88c50a1d02d624b87990aea22d446892e30b0e19f42d887d0814b049404997050082049c05a82bb01990076052801c82d7088c15f80a5831e04da048c71d014a1d1a020cb4302d6005c0208547004602446944041808234520b8cb4b00fb01f459d416f80c62cfa0b6cb2716322da45b7842716d905ae09387e502d65d2cc858d3b1686357461a8d15013e125cba1859f0a7e3fe20b5c0931685059e0b980e682cb024c0b0c6190045056e064815a82bf30e46148c3518560e34c758619184a008c3088615186601ec617415d9a760fbc6a4415b86ca024c82c4121824235f20acc3cf0a9a)))) (q (q (ReplayFast.packedGroup 6 0x42ec826918101c60a3406391ed3156135c6f940c78c5a272a060c32923d902fe7688f8104e218ba05bc98f004502d636a86e9060502be16193e280e7083403940a78faa0b2c3e8400f801e02fa052c00f0281028e00782ac8143003c0d6409f801e0812005c00f0015027600783428137003c22a408b801e3e9a043c00f22f902160078a208107003c229407d801e2e1203bc00f169d01d600785f280d3003c7094067801e3642031c00f1b11017e007845080bb003c2fc405b801e17da02ac3cf26e24172022c0451286181a022c05500b60de40a5907908de11cc022405b811650da02ad43707ea0de41e1817d011501161bc83f507ba258c38580bd0716095c02a89730d321cbc4be87d700b6417432c82e705da11dc0e3925513f6011433d83d501aa017c1034045801e17cc7998ef91e86011475f405b89c255d202cc00f0871015e0078d8c80ab0e0cc1a4053aa6a18b495993d901f65e7cb1190a880a3003c22b4049a05601440d1804907da16ac0dc81bb20123ae47c740499ebe0122028d02b1d0a40747af83888093045c18f403d885e00f2020c00f1ac900f63258eb90ba900ee08b81048073021c20d801e8057003c08a4021801e024c22881ab0009003e007803d005617c401d400f807a003c22380bd26bd003e007802b0072528411484192e9e01044cc813b005600f405e800f09fa0084a5084190076148407d95250a021c4ca2f8acd22aa49543f280cf293616b40d983c30a72031c12f4041807200ac07d952528be5284566915524aa08a401e802106f23324abc83dd046e458423789e3050100e6020804900720434b2680528093014401c804900790146020803903460e8c01e40418056266401c800f005601540208051067e068c010822d01b2176c02b85ff0c1202cc0608dce80af003c010820b1c6a01ec1a4404180562664028803d001e015401d87fb0072068c0108057008201643a080850bfe02ca020c02b00822664010803d0076470c35585f10a42016c09680b71ac5016e01584871331015e015891a80ab00e4a9a81a280a300f405e802b1c1900e601c805100aa00f40078041004224b41de992e80ab008400780390d6200f43f280a10db5014601c805100aa003c053802100561ac41328053a86e00f2028c00f00720084015804100a2014c11680f080a7014401c804100ae1202028c03d075e003c01c802100561f9401d87fb25d25e0428d829b00d2633201cc039000d011e03e8c2a807300f401d80212386017401c800f00820084023833500a230f2023c047008200840158053031a014461b8063188604cc02d4063805600842ff8c3680a700f4023804109020ebc0078021005602cc6ad937f00a604ea02ec02b004230ac0078ce3068e314c66d8cdd26fe17fc67440398056008402080390046085461b80c300a300f4020848101de0edc169404781de010201ec041004200ac0498125045200f402384c1089a019a023c02b0082014401e8047012608a40078021000e086ca3382c080a300840078361015e00f601e8041012601440d1800f00424b3403b81d680a3203c40593ff00e900f602080930346011c0158229024a00f4b048b6b3132106c20e87f900ba450c4cc986d00a1017601580410126181c114812507c606a41ed85a11332014602e9167103223ca01ec02b007a19941aa403d80a200ac02080931c361f94303839f00321d04031854f007901460208093034600ac70d841b0f3e0144041808d0342046c36940518042003c028408380560104049812680cf030c87a406380820084015844d00ba1e7c0498229024a1c3438987fb2412271a02bc79f001e00843f286b12f5e03d4033871326be09043ec80570135011e0a880470042018c40586d1238664da023c0cd00562664010806300ee011a031c0410126018a03bc077001e0084966811e801f250c00740598fca06ba007c041013e024c05e809d0106003c3db870700561f944cc860931ca04ec399815700f61bac10389b700b1027e04e80230c1a028a04ec09f013a010404980a5013e020c01087e51886359c064859f02ae33a46a4857f056210dc1008459029a1afcc0885491a45027604e8d66814b04ec04fc02b02ea003a041c00f0056020c0ba813b010600ac6b3800f1a92206404f865f0985027e01582292942003c3db87070042055cc3e90a90e660b64020802b0452024c05e87e501ca1bacaa782fe8107003c04f80830f6e00ac4cc85ff19b5028e05a800e813f003c04f87b70bfe015204fc00f00561edcc3e800f016a04ec01582292942028c007802b0082008405294810196309c63785f1013e34ec40c8ffc819701040158021126652043d5887d030e17c40728d3b2a9e20640f140a5801e029405a86090a9234a205ac7b700a90296015800f0f6e17fc4cc4083808200ac097400f8106003c4a18d8e80b71d0c171400f8fca0104010800f014a1cc43368ee900b6035c27c8643017a1c1c406869f0901029602d84f9001e02d404180a51c0502d600c80d6801f016c27c802b001e50da041c8070056246c04180a5805626dc53d4083805657ec6b7405b80b6040c020405b80b6250c090405b900e02d40a840418082008458b4041967e016c5a080a500822bfc04180f68083010401080cb00f6152405540cb967a029601580a51689) (q (ReplayFast.packedGroup 6 0x3d7c0118f4b097e2ee2019c04900450096114802301761f9c1cf853b0fce1df40118b7b0c0e169c012810f000201d41e4402580ba3e0200fc229244e008a00cc2152be1002e01998c1004a0e7c012800b318200cc011801f0032106c01b80570c32010202bc09d00090066c60801916a200640128304803300940058463318200cc0118381003e1fa4030806f2faa5e7c08f809502f205cc0b18a1b07ba42a42d6805700b609f400c406f801600cc01198c1004a1fa400f846300c219741eb922307020af4215816315ce041402d8a1b05f2147c047852b0a0a0e1caac85a101b9018625f8f0101b6120202bc09502e6263a01dc459018a488c1344039800a00e4306809c805f05140184025805e042c005846308b26304019802516a200ec0a2803100ae10bc22180768077007c01d98c1001611640128b2516a200cc01182bd0fd2016c38b924d167e1e741bb861914ea01f201dc00b0066008c739802300363142012c02f0016118c0198023003e151c0408025002202fc01d87be804b16740a28025083600c2017c0333182181c0178381057a10ac019822900c2019e00080a480c3008c15e87e9024204b4037805b177100be01982290016008c00f801b1ad6488c08b802e8073028c5a2402f8016630401982290046106c5b58b7a8037106c3f484bf01b1002e019802307020af4216800b04520344030400b8072006c1868381057a10b4019802300ce002c106807908d20682005c067005e0e0415e842d006601ccb33800b0c5d01ce0338033019e008a033c02f070200cc00f97d5012a05cc1ed4039803e00ccc60802f0036008c01c811c80c3049c011403980460e0418680af13465f5404a814f07b5006e00d80390066040a020c6211a5100e601980230082186413f82bd240210bc01c8d5f0232358a020c03300461864020401bb18231b400d8066807300cc3f4813e803700cc13f98c10fd2363c6c2801b027d00be0198381057a10b4952801f00725f54030808d005e20fa030c0330072003400f97d507020af4216975331820f6c074923d020e00dc0399883050100e60198023134600cc1c082bd085a03440114033b296056c00fc445003e00cc01c80559e8a5e3c0bc8a1880731114018801f803e111415e97c324b63dd493880231ad60f3c7af8a18803f0af4222925b2f8600e400f91f924e20184b06802300aa35aa0a8d1cb1fd2471c850903b1d6e4372088c1111fe105360b98094823f060404a4047804605340a88465023e011c003415188de008a0a6c4010055052e2c990e88183016cc4c40158e8a0302007c00f002901160228014829348b400a41458e8a5ef2059c745016501ae0358014809f013c00a406f80de00520a0c745041504fe0df8014827b1a6400a413984d6005209bcd17002904ce3a2994680cb019400a412f92860052096c52d002904ae3ed8014824b1cbc00a41218e16005208fc74506c104561ab8014821f152400a410b8aa20052081c16118bd03f6233808587020212060c0c1002903e6311865a81ef0de409b403f819a00fa030c44500c103563508f1280c705ec06a40159a86018c00a86232a6a107a031c023093e00560318d8b002a18646b0406396964dfc63398c119c60acc4078459002a29ac0314015802a03dca9a8d8a81ef358407b86151a61029e2e780bd014e1a6a07bcb4b002a201c16e8063019a01ec671894f18cd03ce2e7808e81e3254c2038a3e81d303e43ba40e3817a55e4a1b807f0a99034e2e780d30021037e25f842f01be3b7c07740df811a323a06ccf75003d035e31182bf0b9a0b72010c62d04523c24c3e83f50192008206ac2a30765034e08081670129034604681a10226033e0a282da819b032416e40cb810614640284061857a1fa42cf80fd04a60182063c0bd09fe0f341b140ab81562d02024c1c7045201d4063804928962672024c1c704520122063c075038e2d14024c0130092079409f40ab81562d443088b42815754d457f92b30c3a2cf200cc50515b1002605e943707ea0de400c84c900123e02029c80f0b9e014a007c02b01562cbc00785e7017a0114a1b837907ea00d426440ab8aa22cf41188b411286186c5a8409196921a0c048891d07f1024634186f301221e2c478982907c6240cc1882670d061c743ef845908be0f7c57f815716821644201839a813f031c53f809f101e2a7c058984f015615446d440c7813e203c0e5409f901e04ec3ab4057969a31a404f802300ae1bcc06398c11b1e18646b140c780ae33944478d44813f31a4a9a8093018e49ac672809f1b1e07a402b40c78e8a075a060cc61052217ec25d405380a6004205fc32b244d00f6002803d2dd221aa057c0af272e10b2058c0510143026c002405f8142017c0024033887e4f82012d2f5139603cc05880252d220eec56e948105f20b349068007224242ec82691810066038c14680cb018202fc8f681691dce209cc55886d095218f412640bf9396060497a80f3018e02fc11740c1899e128c8f084d70181031e97a89cb01e602c40128add29020be490680072d22448485d904d2302038c14680c723da032c06684cf09ae128c8f040cda17647b4b4883bb1dce0b44c5540cb87160e5408091bc818f0c544e540bf8b1e02fc4e580f30162009456e948105f2483400396910776188cc6d888923c2) (ReplayFast.packedGroup 6 0x4e345088337023e04040a6809b233e0f74140815107ba27f433891f5009e220c13a400f8002004400a8a9b000e003c079945b0b3e02c2007c015000e0004007808d2cc6068408d810d01963f12007c001004609a40008015006e3d7c007401180020044001400f8002008c007801f03de3f12007c0070002008c046966303420314089800e8023004cc6080170026006c231841b0022001c0008023003a01acbc991ad00750076009801b000e106c000859d0079006e00880010046006400d801d021631e4030401d80025e7c0068acc80370004003802302165e4c37e81111ebe29ca00cc0133182005a008c0133182000454d800b004a118c00c80230022012406740198026630400584630002008c006979f0c5a03ec566924501ce070a005c0070002008c0a086190165001e00080190016001c000803723f2006c006979f006200bcaa880551e8a01340a680728037000400a800b006e001cbad801b003a0734011803b003f045c134401d800200540038a9b0dc9002e00580070002007401c80228017000400a8a9b000e004c372800a803b000400a80072e36068a00cc00b006d00560008002800f001c0058012800f00040038015003263040008606803308a40204015802a001c0008003006e106c91e84450202576200ac0070002004c001841b0022599c04495d88027000401b40078002001c02f80130006106c0694013800e06540008023045201d402b91692c12035400c90ba800f0004222803680030004a9a862305ba055c04983790026167c2bf80070b5a004426f816a800f00fc00095350c46033404182dd0126004c2cf857f000e055c1bc85cd0ba205ac00e8201002a431c06380a9003e01b4060401f80e217440e84015800254d431182dd0126004c2cf857f02ae03341bc85cd02d600fc041800705f20052009c093007e0004a9a862305ba0334041800702ae0de402180130786022c12b80d7002b005cc4c4013800254d431182dd02ae010c2e68093007e03340418007004204a47568eff036e3e040298e78800f0b340ab858f06f202f41c581c7076e0ebc03c9817246e001c021817d0b9a04d4014802701fe295cba28f671d8a3c5c7a48f85028e0a3c320885110da0932003c27109720042000c00101921194049834500020114009800131820324049803f088a517c0998007002a49f418d4001800200b404980bd097201d40498379007e00b400f92f503ea07c40234001802600fc3be8f9b14fe055c000402d805a004c01f8067005a2664a9a813a805b54d401f8093017a0fd401a813b14fd007ec54808a8027004c049803f003e020c025846f08e61e1ca2f94a1085e0de407d915524aa5494a1b83c313320bb412d805b0cbe0494261813707ba19c42d6806f1aaa03e40758d67005a01a202dc12112e61ad491b81490635012e3c3804781f6012a00fc0130126119406494a1013e07c4aec80fb0251004e00984650192024c3f480bd003e011c1fa81a90256103c2c04047802601160648044803f004c064803f0126007c022c5db0149007e23284450fd20de40844013807e024c1bc80bd0106011c1fa804502ae184cc0b9237027a01d4c9e8013003d011e04980471f2e01da023c03f01260de4023805b011601d4c4c405b89d64e8a023c03f13320d74041809300b6431c12b8185008e0d7202dc09307e60fc4023c13900b900fe023809306f200fc1e08ced0491011e0498379007e0f04311953505ba033402385cd0252024c1e0802116d617540158053815a016a023d5350c460b740ab809306f200fc1e283c1054616b400884df057d00fe02986232a6a0b7401f80e52a9e004201fc053008e54d4311809306f205f4031803f02620192031c05304e25a1c01086270791011e02995350c460b740ab8079019a024c1bc802b082e011c43a82cf07e61b543748043016a0c2407a8922808f014c02395350c460b740ab807901260de4031803f302e25cc10684bd00225a1c43c80ee80f316b431c85ae808f54d431182dd02ae024c1bc80bd038e0fd4a1a87d32e6e00fcc0b804714ad014e7cb91550126014c03bc0a50c72167a029c09304e250da023c253046e011c1ef4001800216a200fc207003d012603f9666807300e4004400f83da0d32004c07701562d0c00480c902c20122004c04902c20124004800f169a1eac4038b2f167e185459e807b163e19bcc63802d01e20912024c009025e2d42004c0ab00122d0c03e952116a201e40248053014e017a03ec03700a7032403e400980a60324024805f014e0124004805e80a72c7c024802300fa2cbc0d1845b1686030c3009119168a014c23b407d9ba20202024cb4300fa008c30c8049010363045a8407d8192012203cc5ff168901260248b51165e01dc5a68b43012217fc5a2820d062501ce08a804f027a1be2037c14b21ce165c8f24061812e41040f590e28083068c0204057838e041404c91a8809354d4c6080378346000a012c04900bd000e020979f001a2b34012808100ae000c020800d2f3e009401180b701da430400982c7006e03dc10680e080af015c01280230102263a02bc05f0702519c07e80030082003401280ed1eba51fc1ee812301c1000e001808500bd000e020802300063d7492c4049801602c2020c02500460204739402580ea02e4012801f0452))) (q (ReplayFast.packedGroup 2 0x21c06780490149004604187e900a2004c019400f800e003c02883af010600041db8143001a08a40118003010e033a007c0010006000454d8f5f001a08a4011800501be35aa006c015001e5d4400a80070002004454d800d00a2004e04380e2801b005400097530032001c00796e9001a004401b838123f2) (q (ReplayFast.packedGroup 1 0x1c007800100064e3405040038002001c001975d0055000e0008007000a009402c91f9001601aa000c001001a08a4003802300a2020c3f480110006) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39417 : (runProg 6 (evenMask 217) (s39417,get4 s39417 0) p39417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h91 h96 h104 h106 h109 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39417 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3207 u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z745,(R (R Z4370 u32 32) u96 96),Z745,Z745⟩,⟨Z1447,(R Z5033 u109 109),Z1447,Z1447⟩,⟨(R u47 Z2405 47),(R Z5782 u106 106),(R u47 Z2405 47),(R u47 Z2405 47)⟩⟩,⟨⟨(R u1 Z180 1),Z3534,(R (R Z7081 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z966,Z4542,Z966,Z966⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z6042,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),Z3786,(R (R Z7319 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1123,(R Z4740 u78 78),Z1123,Z1123⟩,⟨(R u117 Z1900 117),Z5558,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),Z6350,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4022 u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4879 u78 78) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5644 u32 32) u96 96),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2942 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,Z6932,(R u65 Z28 65)⟩,⟨Z791,(R (R (R Z4430 u32 32) u96 96) u106 106),Z791,Z791⟩,⟨Z1485,Z5055,Z1485,Z1485⟩,⟨(R u47 Z2421 47),Z5813,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨Z249,Z3589,(R Z7133 u46 46),Z249⟩,⟨(R u68 Z1008 68),(R Z4592 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1750,(R (R Z5347 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2703,Z6140,Z2703,Z2703⟩⟩,⟨⟨Z446,Z3830,(R (R (R Z7394 u46 46) u64 64) u128 128),Z446⟩,⟨Z1158,(R Z4775 u78 78),Z1158,Z1158⟩,⟨(R u104 Z1961 104),(R (R Z5596 u32 32) u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2810 53),Z6442,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4096,(R (R Z7651 u64 64) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨Z1315,(R (R Z4908 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2219,(R Z5682 u109 109),Z2219,Z2219⟩,⟨(R u121 Z2974 121),(R Z6744 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3412,(R (R Z7008 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z864,(R (R Z4452 u32 32) u96 96),Z864,Z864⟩,⟨Z1519,(R (R Z5125 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2576,Z5843,Z2576,Z2576⟩⟩,⟨⟨Z303,Z3651,Z7179,Z303⟩,⟨(R u117 Z1062 117),(R Z4628 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1803,(R Z5394 u109 109),Z1803,Z1803⟩,⟨(R u53 Z2725 53),Z6226,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z515,Z3873,(R Z7440 u46 46),Z515⟩,⟨Z1180,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1180,Z1180⟩,⟨Z2022,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2022,Z2022⟩,⟨(R u117 Z2848 117),(R Z6518 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4149 u106 106),(R (R Z7740 u64 64) u128 128),(R Z676 u46 46)⟩,⟨Z1337,(R (R Z4979 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2256,Z5718,Z2256,Z2256⟩,⟨(R Z3074 u64 64),Z6783,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3469,Z7057,(R u68 Z161 68)⟩,⟨Z914,(R Z4482 u109 109),Z914,Z914⟩,⟨Z1573,(R (R Z5240 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2618,Z5978,Z2618,Z2618⟩⟩,⟨⟨(R u4 Z339 4),Z3729,(R Z7261 u46 46),(R u4 Z339 4)⟩,⟨Z1103,Z4678,Z1103,Z1103⟩,⟨(R u68 Z1853 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3976 u78 78),Z7472,(R u4 Z554 4)⟩,⟨(R Z1230 u96 96),(R Z4858 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u104 Z2073 104),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2917 57),(R Z6614 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4262 u32 32) u96 96),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u47 Z718 47)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5003,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2292 u106 106),Z5751,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6838 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3233 u64 64),(R Z6897 u46 46),(R u1 Z14 1)⟩,⟨(R Z754 u111 111),(R Z4381 u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1459,Z5039,Z1459,Z1459⟩,⟨(R u47 Z2409 47),(R Z5787 u106 106),(R u47 Z2409 47),(R u47 Z2409 47)⟩⟩,⟨⟨(R u65 Z207 65),Z3548,(R (R Z7094 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u4 Z978 4),(R Z4554 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1706,(R Z5291 u109 109),Z1706,Z1706⟩,⟨Z2679,(R (R Z6098 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z398 1),Z3794,Z7343,(R u1 Z398 1)⟩,⟨Z1127,(R Z4745 u78 78),Z1127,Z1127⟩,⟨(R u117 Z1913 117),Z5583,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2782 117),Z6370,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z602,Z4066,Z7576,Z602⟩,⟨(R u121 Z1280 121),(R Z4888 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),(R (R Z5648 u32 32) u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2946,Z6716,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,Z6937,(R u65 Z32 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z4436 u32 32) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1497,(R (R Z5075 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2493,(R Z5822 u109 109),Z2493,Z2493⟩⟩,⟨⟨Z257,Z3595,(R Z7141 u46 46),Z257⟩,⟨(R u68 Z1015 68),Z4600,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1763 u106 106),(R (R Z5351 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2707,Z6162,Z2707,Z2707⟩⟩,⟨⟨Z459,Z3837,Z7402,Z459⟩,⟨Z1163,(R (R Z4791 u78 78) u109 109),Z1163,Z1163⟩,⟨(R u104 Z1966 104),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2820 53),Z6454,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z651 u109 109),Z4108,Z7665,(R Z651 u109 109)⟩,⟨Z1320,Z4935,Z1320,Z1320⟩,⟨(R (R Z2238 u111 111) u123 123),Z5693,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 Z2981 121),(R Z6760 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3422,(R (R Z7030 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z885,(R (R Z4457 u32 32) u96 96),Z885,Z885⟩,⟨Z1535,(R Z5148 u106 106),Z1535,Z1535⟩,⟨Z2585,Z5852,Z2585,Z2585⟩⟩,⟨⟨Z316,Z3677,Z7192,Z316⟩,⟨(R u117 Z1069 117),(R Z4638 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1814,Z5405,Z1814,Z1814⟩,⟨(R u53 Z2731 53),Z6236,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z523,Z3877,Z7448,Z523⟩,⟨Z1189,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1189,Z1189⟩,⟨(R u104 Z2059 104),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2881 u64 64),(R (R Z6532 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z706,Z4166,(R (R Z7753 u64 64) u128 128),Z706⟩,⟨(R u91 Z1368 91),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2267,Z5724,Z2267,Z2267⟩,⟨Z3092,(R (R Z6792 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3488,(R Z7064 u46 46),(R u68 Z165 68)⟩,⟨Z924,Z4494,Z924,Z924⟩,⟨Z1593,(R (R Z5244 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2637,Z5990,Z2637,Z2637⟩⟩,⟨⟨(R u4 Z351 4),Z3737,(R (R Z7286 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1108,Z4694,Z1108,Z1108⟩,⟨(R u68 Z1860 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z6302,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R Z1234 u96 96),(R (R Z4862 u78 78) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u104 Z2079 104),(R (R Z5632 u32 32) u96 96),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2922 57),Z6634,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z722,(R Z4273 u106 106),(R (R Z7832 u64 64) u128 128),Z722⟩,⟨(R (R Z1415 u27 27) u32 32),Z5010,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 Z2310 47),(R Z5756 u106 106),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6844 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3263 u111 111) u123 123),Z6907,(R u1 Z18 1)⟩,⟨Z758,Z4394,Z758,Z758⟩,⟨Z1471,Z5044,Z1471,Z1471⟩,⟨(R u47 Z2413 47),(R Z5791 u109 109),(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨(R u65 Z214 65),Z3563,(R Z7114 u46 46),(R u65 Z214 65)⟩,⟨(R u4 Z986 4),(R Z4562 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1723,(R (R Z5327 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2684,Z6110,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z422 65),Z3806,Z7357,(R u65 Z422 65)⟩,⟨Z1135,(R Z4749 u78 78),Z1135,Z1135⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R (R Z5588 u32 32) u96 96) u106 106),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2786 117),(R Z6386 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z614,(R (R Z4071 u32 32) u96 96),(R (R Z7596 u64 64) u128 128),Z614⟩,⟨Z1299,(R Z4893 u78 78),Z1299,Z1299⟩,⟨Z2191,(R (R Z5652 u32 32) u96 96),Z2191,Z2191⟩,⟨(R u57 Z2950 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3373,(R Z6967 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z811,(R (R Z4442 u32 32) u96 96),Z811,Z811⟩,⟨Z1505,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5831 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),Z3633,(R (R Z7151 u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R u53 Z1032 53),Z4608,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,(R Z5373 u106 106),Z1787,Z1787⟩,⟨Z2714,Z6174,Z2714,Z2714⟩⟩,⟨⟨Z466,Z3854,(R (R Z7422 u64 64) u128 128),Z466⟩,⟨Z1169,(R Z4815 u78 78),Z1169,Z1169⟩,⟨Z1977,(R (R Z5604 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2834 117),(R Z6478 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z657,Z4118,(R (R Z7681 u64 64) u128 128),Z657⟩,⟨Z1327,Z4947,Z1327,Z1327⟩,⟨Z2242,Z5700,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z6769,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3428,Z7037,(R u4 Z144 4)⟩,⟨Z894,(R (R Z4464 u32 32) u96 96),Z894,Z894⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5195 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2602,Z5868,Z2602,Z2602⟩⟩,⟨⟨Z327,Z3710,(R (R Z7201 u64 64) u128 128),Z327⟩,⟨Z1087,(R Z4648 u109 109),Z1087,Z1087⟩,⟨(R u4 Z1822 4),Z5416,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6250,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u91 Z531 91),Z3881,Z7453,(R u91 Z531 91)⟩,⟨(R Z1208 u32 32),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u104 Z2064 104),(R (R Z5620 u32 32) u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2895 104),Z6562,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z710,(R (R Z4203 u32 32) u96 96),(R (R Z7768 u64 64) u128 128),Z710⟩,⟨(R u91 Z1375 91),(R (R Z4987 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2275,(R Z5730 u109 109),Z2275,Z2275⟩,⟨(R (R Z3099 u123 123) u128 128),Z6808,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3500,Z7070,(R u68 Z169 68)⟩,⟨(R Z942 u27 27),Z4520,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u91 Z1597 91),Z5253,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,(R Z6013 u46 46),Z2649,Z2649⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3756,Z7295,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1115,Z4708,Z1115,Z1115⟩,⟨Z1871,(R Z5534 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z6318,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4006 u78 78),(R (R Z7511 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u57 Z1245 57),(R (R Z4867 u78 78) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R (R Z5636 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z6673 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z732,(R Z4282 u109 109),Z732,Z732⟩,⟨(R u91 Z1422 91),(R Z5020 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z5765 u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6852 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z6917,(R u65 Z23 65)⟩,⟨(R Z779 u32 32),(R (R Z4422 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1475,Z5050,Z1475,Z1475⟩,⟨(R u47 Z2417 47),Z5801,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨Z228,Z3582,(R (R Z7127 u64 64) u128 128),Z228⟩,⟨(R u68 Z999 68),(R Z4579 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1734,(R (R Z5343 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2697,Z6129,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z430 65),Z3826,(R (R Z7369 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1153,(R (R Z4758 u78 78) u106 106),Z1153,Z1153⟩,⟨(R u104 Z1951 104),(R (R Z5592 u32 32) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2806,Z6412,Z2806,Z2806⟩⟩,⟨⟨Z621,(R Z4082 u106 106),(R (R (R Z7629 u46 46) u64 64) u128 128),Z621⟩,⟨Z1310,(R Z4898 u78 78),Z1310,Z1310⟩,⟨Z2198,Z5674,Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z6736,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3384,(R (R Z6991 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z843 65),(R (R Z4446 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1509,(R (R Z5121 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5837 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z281,Z3644,(R Z7168 u46 46),Z281⟩,⟨(R u117 Z1053 117),Z4618,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1796,(R Z5381 u106 106),Z1796,Z1796⟩,⟨Z2718,Z6206,Z2718,Z2718⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3861,(R Z7430 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1176,(R Z4825 u78 78),Z1176,Z1176⟩,⟨(R u104 Z2009 104),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2844 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z664,(R (R Z4138 u32 32) u96 96),(R (R Z7717 u64 64) u128 128),Z664⟩,⟨Z1333,Z4973,Z1333,Z1333⟩,⟨Z2247,Z5707,Z2247,Z2247⟩,⟨Z3060,(R (R Z6778 u64 64) u128 128),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3451,(R Z7049 u46 46),(R u4 Z157 4)⟩,⟨Z905,(R (R Z4468 u32 32) u96 96),Z905,Z905⟩,⟨Z1553,(R (R Z5236 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2609,Z5962,Z2609,Z2609⟩⟩,⟨⟨Z332,Z3719,(R (R Z7237 u64 64) u128 128),Z332⟩,⟨Z1098,Z4670,Z1098,Z1098⟩,⟨(R u4 Z1834 4),(R (R Z5512 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6266,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z541,Z3885,Z7461,Z541⟩,⟨Z1218,(R Z4848 u78 78),Z1218,Z1218⟩,⟨(R u104 Z2068 104),(R (R Z5624 u32 32) u96 96),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2904 104),(R Z6588 u46 46),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u47 Z714 47),Z4226,Z7801,(R u47 Z714 47)⟩,⟨(R (R u91 Z1389 91) u123 123),Z4996,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2287,Z5738,Z2287,Z2287⟩,⟨(R (R Z3103 u123 123) u128 128),Z6822,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3527,Z7074,(R u68 Z173 68)⟩,⟨(R u91 Z954 91),Z4528,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1659,Z5266,Z1659,Z1659⟩,⟨(R Z2663 u123 123),(R (R Z6028 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u68 Z377 68),Z3778,(R Z7303 u46 46),(R u68 Z377 68)⟩,⟨Z1119,Z4730,Z1119,Z1119⟩,⟨(R u53 Z1881 53),(R Z5551 u109 109),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2758 53),(R Z6336 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4016 u78 78),(R (R Z7530 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4875 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2093 57),(R (R Z5640 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2934 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z737,Z4294,Z737,Z737⟩,⟨(R u91 Z1430 91),Z5028,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5775 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3203,(R (R Z6862 u64 64) u128 128),Z3203,Z3203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3208 u128 128),(R (R Z6883 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z748,(R (R Z4372 u32 32) u96 96),Z748,Z748⟩,⟨Z1448,(R Z5034 u109 109),Z1448,Z1448⟩,⟨(R u47 Z2406 47),(R Z5783 u106 106),(R u47 Z2406 47),(R u47 Z2406 47)⟩⟩,⟨⟨(R u1 Z186 1),Z3540,Z7083,(R u1 Z186 1)⟩,⟨Z970,Z4546,Z970,Z970⟩,⟨(R u65 Z1698 65),Z5284,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z6044,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z3787,Z7338,(R u1 Z392 1)⟩,⟨Z1124,(R Z4742 u78 78),Z1124,Z1124⟩,⟨(R u117 Z1903 117),(R Z5559 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),Z6354,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4042 u78 78),(R (R Z7566 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4880 u78 78) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2138,(R (R Z5645 u32 32) u96 96),Z2138,Z2138⟩,⟨(R u121 Z2943 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,Z6934,(R u65 Z29 65)⟩,⟨Z793,(R (R (R Z4431 u32 32) u96 96) u106 106),Z793,Z793⟩,⟨Z1487,Z5056,Z1487,Z1487⟩,⟨Z2454,Z5815,Z2454,Z2454⟩⟩,⟨⟨Z250,Z3591,Z7135,Z250⟩,⟨(R u68 Z1010 68),Z4594,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1760 u106 106),(R (R Z5348 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2704,(R Z6153 u46 46),Z2704,Z2704⟩⟩,⟨⟨Z447,Z3832,(R (R Z7397 u64 64) u128 128),Z447⟩,⟨Z1160,(R Z4778 u78 78),Z1160,Z1160⟩,⟨(R u104 Z1963 104),(R (R Z5597 u32 32) u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2817 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4098,(R Z7656 u46 46),(R (R Z648 u78 78) u109 109)⟩,⟨Z1316,Z4915,Z1316,Z1316⟩,⟨Z2224,(R Z5683 u109 109),Z2224,Z2224⟩,⟨(R u121 Z2976 121),Z6746,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3413,(R (R Z7015 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z873,(R (R Z4453 u32 32) u96 96),Z873,Z873⟩,⟨Z1520,(R (R Z5126 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2579,Z5844,Z2579,Z2579⟩⟩,⟨⟨Z304,Z3671,(R Z7184 u46 46),Z304⟩,⟨(R u117 Z1064 117),(R Z4630 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1805,(R Z5396 u109 109),Z1805,Z1805⟩,⟨(R u53 Z2726 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3874,(R (R Z7443 u64 64) u128 128),(R Z517 u27 27)⟩,⟨Z1181,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1181,Z1181⟩,⟨(R Z2029 u111 111),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2857,(R Z6520 u46 46),Z2857,Z2857⟩⟩,⟨⟨(R Z677 u46 46),(R Z4150 u106 106),(R Z7744 u46 46),(R Z677 u46 46)⟩,⟨Z1338,(R (R Z4980 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2258,Z5720,Z2258,Z2258⟩,⟨(R Z3075 u64 64),Z6784,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3470,Z7058,(R u68 Z162 68)⟩,⟨Z915,Z4486,Z915,Z915⟩,⟨(R u91 Z1590 91),(R (R Z5241 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,Z5981,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z340 4),Z3732,(R (R Z7264 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1104,Z4683,Z1104,Z1104⟩,⟨(R u68 Z1854 68),(R (R Z5517 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3985 u78 78),(R (R Z7473 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1231,(R (R Z4859 u78 78) u106 106),Z1231,Z1231⟩,⟨(R u104 Z2076 104),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2918 57),Z6622,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z719,(R (R Z4264 u32 32) u96 96),(R (R Z7817 u64 64) u128 128),Z719⟩,⟨Z1394,Z5005,Z1394,Z1394⟩,⟨Z2293,Z5752,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6839,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R Z6900 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z755 u111 111),(R Z4382 u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1464,Z5040,Z1464,Z1464⟩,⟨(R u47 Z2410 47),(R Z5788 u106 106),(R u47 Z2410 47),(R u47 Z2410 47)⟩⟩,⟨⟨(R u65 Z208 65),Z3550,Z7097,(R u65 Z208 65)⟩,⟨(R u4 Z980 4),(R Z4556 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨Z2680,(R (R Z6100 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z415 65),Z3795,(R Z7349 u46 46),(R u65 Z415 65)⟩,⟨Z1128,(R Z4746 u78 78),Z1128,Z1128⟩,⟨(R Z1919 u109 109),Z5585,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2783 117),Z6372,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z603,Z4068,(R (R Z7577 u64 64) u128 128),Z603⟩,⟨Z1288,(R Z4889 u78 78),Z1288,Z1288⟩,⟨(R Z2161 u46 46),(R (R Z5649 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2947 57),Z6717,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3355,(R Z6942 u46 46),(R u65 Z33 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4437 u32 32) u96 96) u109 109),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1498,(R (R Z5102 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u104 Z2495 104),(R Z5823 u109 109),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z264,Z3596,Z7143,Z264⟩,⟨(R u68 Z1016 68),Z4602,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1764 u106 106),Z5362,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2709,(R (R Z6166 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z461,Z3839,(R Z7407 u46 46),Z461⟩,⟨Z1164,(R Z4793 u78 78),Z1164,Z1164⟩,⟨Z1968,(R (R Z5601 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u53 Z2821 53),Z6462,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z653,Z4110,(R (R Z7666 u64 64) u128 128),Z653⟩,⟨Z1322,Z4936,Z1322,Z1322⟩,⟨(R Z2239 u123 123),Z5695,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3000 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3424,(R Z7032 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z887,(R (R Z4458 u32 32) u96 96),Z887,Z887⟩,⟨Z1544,Z5163,Z1544,Z1544⟩,⟨Z2599,Z5858,Z2599,Z2599⟩⟩,⟨⟨Z317,Z3679,Z7193,Z317⟩,⟨Z1070,(R Z4640 u109 109),Z1070,Z1070⟩,⟨Z1815,Z5407,Z1815,Z1815⟩,⟨(R u53 Z2732 53),Z6238,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3878,(R Z7449 u46 46),(R u91 Z525 91)⟩,⟨Z1192,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1192,Z1192⟩,⟨(R u104 Z2060 104),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6544,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z707,Z4186,(R Z7759 u46 46),Z707⟩,⟨(R u91 Z1370 91),(R (R Z4984 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2268,(R Z5725 u109 109),Z2268,Z2268⟩,⟨Z3093,Z6795,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3489,Z7066,(R u68 Z166 68)⟩,⟨(R Z938 u27 27),Z4510,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1594,(R (R Z5245 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2639,Z5994,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z361 68),Z3738,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1110,Z4702,Z1110,Z1110⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5526,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2751 117),Z6306,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7488 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1235,(R (R Z4863 u78 78) u106 106),Z1235,Z1235⟩,⟨(R u104 Z2080 104),(R (R Z5633 u32 32) u96 96),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2926 57),(R Z6638 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4274 u106 106),(R Z7844 u46 46),(R u47 Z723 47)⟩,⟨(R Z1418 u27 27),Z5011,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2320 u46 46),(R Z5757 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3158,Z6846,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,Z6908,(R u65 Z20 65)⟩,⟨Z760,Z4398,Z760,Z760⟩,⟨Z1472,Z5046,Z1472,Z1472⟩,⟨(R u47 Z2414 47),(R Z5794 u109 109),(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨(R u65 Z218 65),Z3566,(R (R Z7117 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u4 Z987 4),(R Z4566 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1724,(R (R Z5340 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2692,Z6114,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z424 65),Z3808,(R Z7358 u46 46),(R u65 Z424 65)⟩,⟨Z1137,(R Z4750 u78 78),Z1137,Z1137⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5589 u32 32) u96 96),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 Z2787 117),Z6394,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z615,(R (R Z4072 u32 32) u96 96),(R Z7601 u46 46),Z615⟩,⟨Z1300,(R Z4894 u78 78),Z1300,Z1300⟩,⟨(R u47 Z2194 47),Z5661,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2951 57),Z6732,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3375,(R (R Z6970 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u1 Z814 1),(R (R Z4443 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1506,(R (R Z5118 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5833 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z277,Z3635,(R (R Z7157 u64 64) u128 128),Z277⟩,⟨(R u53 Z1038 53),Z4610,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1788,(R (R Z5374 u106 106) u109 109),Z1788,Z1788⟩,⟨Z2715,Z6178,Z2715,Z2715⟩⟩,⟨⟨(R Z487 u78 78),Z3858,Z7424,(R Z487 u78 78)⟩,⟨Z1172,(R (R Z4816 u78 78) u106 106),Z1172,Z1172⟩,⟨(R u47 Z1995 47),(R (R Z5605 u32 32) u96 96),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2835 117),(R Z6480 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z658,Z4120,(R (R (R Z7684 u46 46) u64 64) u128 128),Z658⟩,⟨Z1328,Z4951,Z1328,Z1328⟩,⟨Z2243,Z5701,Z2243,Z2243⟩,⟨(R u57 Z3011 57),Z6770,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3430,Z7038,(R u4 Z152 4)⟩,⟨Z895,(R (R Z4465 u32 32) u96 96),Z895,Z895⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5222 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2606,Z5871,Z2606,Z2606⟩⟩,⟨⟨Z328,Z3712,(R (R Z7214 u64 64) u128 128),Z328⟩,⟨Z1088,Z4650,Z1088,Z1088⟩,⟨(R u4 Z1827 4),(R (R Z5509 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6253,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z532,Z3882,(R Z7457 u46 46),Z532⟩,⟨Z1209,(R (R Z4839 u78 78) u106 106),Z1209,Z1209⟩,⟨(R u104 Z2065 104),(R (R Z5621 u32 32) u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2897 104),Z6564,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z711,(R (R Z4204 u32 32) u96 96),(R (R Z7781 u64 64) u128 128),Z711⟩,⟨(R u91 Z1379 91),(R (R Z4988 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,(R Z5731 u109 109),Z2276,Z2276⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z6817 u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3501,Z7071,(R u68 Z170 68)⟩,⟨(R u91 Z945 91),(R Z4522 u109 109),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u91 Z1598 91),Z5256,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2658,(R Z6014 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z371 68),Z3763,Z7296,(R u68 Z371 68)⟩,⟨Z1116,Z4718,Z1116,Z1116⟩,⟨(R u53 Z1874 53),Z5536,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z6322,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4009 u78 78) u106 106),(R Z7518 u46 46),(R u68 Z577 68)⟩,⟨(R u57 Z1253 57),(R (R Z4868 u78 78) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),(R (R Z5637 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),(R Z6674 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z733,Z4286,Z733,Z733⟩,⟨(R u91 Z1423 91),(R Z5021 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z5767 u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6854,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z6923,(R u65 Z24 65)⟩,⟨Z780,(R (R Z4426 u32 32) u96 96),Z780,Z780⟩,⟨Z1476,Z5052,Z1476,Z1476⟩,⟨(R u47 Z2418 47),Z5802,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨Z237,Z3583,Z7128,Z237⟩,⟨(R u68 Z1002 68),(R Z4586 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1735,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1735,Z1735⟩,⟨Z2699,Z6130,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z431 65),Z3827,(R Z7373 u46 46),(R u65 Z431 65)⟩,⟨Z1155,(R Z4763 u78 78),Z1155,Z1155⟩,⟨(R u104 Z1952 104),(R (R Z5593 u32 32) u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2807 53),Z6418,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z637,Z4088,Z7641,Z637⟩,⟨Z1311,(R Z4900 u78 78),Z1311,Z1311⟩,⟨(R u47 Z2207 47),Z5675,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2955 57),Z6738,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3385,(R Z6997 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z845 65),(R (R Z4448 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1510,(R (R Z5122 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5838,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z291,Z3645,(R (R (R Z7169 u46 46) u64 64) u128 128),Z291⟩,⟨(R u117 Z1056 117),(R Z4622 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1797,(R Z5382 u109 109),Z1797,Z1797⟩,⟨(R u53 Z2721 53),Z6214,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3862,(R (R Z7433 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1177,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1177,Z1177⟩,⟨(R u104 Z2010 104),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2845 117),(R (R Z6491 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z666,(R (R Z4140 u32 32) u96 96),(R Z7728 u46 46),Z666⟩,⟨Z1334,Z4976,Z1334,Z1334⟩,⟨Z2248,(R Z5708 u106 106),Z2248,Z2248⟩,⟨Z3062,Z6779,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3454,(R (R Z7052 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z908,Z4470,Z908,Z908⟩,⟨Z1567,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1567,Z1567⟩,⟨Z2610,Z5966,Z2610,Z2610⟩⟩,⟨⟨Z333,Z3725,(R (R Z7247 u64 64) u128 128),Z333⟩,⟨Z1099,Z4672,Z1099,Z1099⟩,⟨(R u4 Z1838 4),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R Z6278 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z546,Z3911,(R Z7464 u46 46),Z546⟩,⟨Z1221,(R Z4850 u78 78),Z1221,Z1221⟩,⟨(R u104 Z2070 104),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2907 u128 128),Z6594,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u47 Z715 47),Z4240,(R (R Z7802 u64 64) u128 128),(R u47 Z715 47)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5000,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2289 u106 106),Z5745,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3105,Z6824,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3530,Z7077,(R u68 Z174 68)⟩,⟨Z956,Z4530,Z956,Z956⟩,⟨(R u1 Z1663 1),Z5267,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u123 123),Z6034,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3780,Z7305,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1120,(R Z4735 u78 78),Z1120,Z1120⟩,⟨(R u53 Z1885 53),Z5552,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z6342,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4017 u78 78) u109 109),(R (R Z7538 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u121 Z1268 121),(R (R Z4876 u78 78) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R (R Z5641 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),(R Z6694 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,Z4303,Z739,Z739⟩,⟨Z1435,(R Z5029 u109 109),Z1435,Z1435⟩,⟨(R u47 Z2402 47),(R Z5776 u106 106),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3204,(R (R Z6868 u64 64) u128 128),Z3204,Z3204⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3209,Z6885,(R u1 Z12 1)⟩,⟨Z752,Z4373,Z752,Z752⟩,⟨Z1450,(R Z5035 u109 109),Z1450,Z1450⟩,⟨(R u47 Z2407 47),(R Z5785 u106 106),(R u47 Z2407 47),(R u47 Z2407 47)⟩⟩,⟨⟨(R u65 Z202 65),Z3546,Z7086,(R u65 Z202 65)⟩,⟨(R u4 Z973 4),Z4550,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1700 65),(R Z5288 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,Z6054,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z395 1),Z3789,(R Z7339 u46 46),(R u1 Z395 1)⟩,⟨Z1125,(R (R Z4743 u78 78) u109 109),Z1125,Z1125⟩,⟨(R u117 Z1907 117),(R Z5560 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),Z6358,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z595,(R Z4046 u78 78),Z7567,Z595⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4881 u78 78) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2151,(R (R Z5646 u32 32) u96 96),Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z6935,(R u65 Z30 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1495,(R (R Z5060 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u47 Z2461 47),Z5816,(R u47 Z2461 47),(R u47 Z2461 47)⟩⟩,⟨⟨Z251,Z3593,(R (R Z7136 u64 64) u128 128),Z251⟩,⟨(R u68 Z1012 68),Z4596,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1761,(R (R Z5349 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2705,(R Z6154 u46 46),Z2705,Z2705⟩⟩,⟨⟨Z452,Z3833,Z7400,Z452⟩,⟨Z1161,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1161,Z1161⟩,⟨(R u104 Z1964 104),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2818 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4100,(R (R Z7659 u64 64) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨Z1317,Z4920,Z1317,Z1317⟩,⟨Z2230,(R Z5686 u109 109),Z2230,Z2230⟩,⟨(R u121 Z2977 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3417,(R Z7018 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z879,(R (R Z4454 u32 32) u96 96),Z879,Z879⟩,⟨Z1531,(R Z5140 u109 109),Z1531,Z1531⟩,⟨Z2581,Z5847,Z2581,Z2581⟩⟩,⟨⟨Z310,Z3674,(R (R Z7187 u64 64) u128 128),Z310⟩,⟨(R u117 Z1065 117),(R Z4634 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1808,Z5403,Z1808,Z1808⟩,⟨(R u53 Z2728 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3875,Z7444,(R Z518 u27 27)⟩,⟨Z1182,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1182,Z1182⟩,⟨(R u104 Z2057 104),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2859,Z6526,Z2859,Z2859⟩⟩,⟨⟨(R Z678 u46 46),Z4154,(R (R Z7747 u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1339,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1339,Z1339⟩,⟨Z2264,Z5722,Z2264,Z2264⟩,⟨Z3076,(R Z6789 u46 46),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3471,Z7059,(R u68 Z163 68)⟩,⟨Z916,Z4490,Z916,Z916⟩,⟨(R u91 Z1591 91),(R (R Z5242 u32 32) u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2634,Z5982,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z345 4),Z3733,(R (R Z7271 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1105,Z4690,Z1105,Z1105⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5518 u32 32) u96 96),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2748 117),Z6294,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3993 u78 78),(R Z7479 u46 46),(R u4 Z557 4)⟩,⟨(R Z1232 u96 96),(R (R (R Z4860 u78 78) u106 106) u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u104 Z2077 104),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z2920 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u47 Z720 47),Z4266,(R (R Z7826 u64 64) u128 128),(R u47 Z720 47)⟩,⟨Z1409,Z5007,Z1409,Z1409⟩,⟨(R Z2294 u106 106),(R Z5754 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6840,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3259 u123 123) u128 128),Z6901,(R u1 Z16 1)⟩,⟨(R Z756 u111 111),Z4386,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1469,Z5041,Z1469,Z1469⟩,⟨(R u47 Z2411 47),(R Z5789 u109 109),(R u47 Z2411 47),(R u47 Z2411 47)⟩⟩,⟨⟨(R u65 Z212 65),Z3555,(R (R Z7106 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u4 Z982 4),(R (R Z4557 u106 106) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1718,Z5305,Z1718,Z1718⟩,⟨Z2681,Z6105,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z418 65),Z3801,(R (R Z7352 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1129,(R Z4747 u78 78),Z1129,Z1129⟩,⟨Z1924,Z5586,Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z6374,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z609,(R (R Z4069 u32 32) u96 96),Z7586,Z609⟩,⟨Z1290,(R Z4890 u78 78),Z1290,Z1290⟩,⟨(R Z2162 u46 46),(R (R Z5650 u32 32) u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2948 57),Z6719,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R (R Z6945 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z809 u96 96),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1499,(R (R Z5115 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u104 Z2498 104),(R Z5827 u109 109),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z270,Z3613,(R (R Z7144 u64 64) u128 128),Z270⟩,⟨Z1023,Z4604,Z1023,Z1023⟩,⟨Z1765,Z5364,Z1765,Z1765⟩,⟨Z2710,(R (R Z6168 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z462,Z3840,(R (R Z7410 u64 64) u128 128),Z462⟩,⟨Z1165,(R Z4798 u78 78),Z1165,Z1165⟩,⟨Z1970,(R (R Z5602 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u53 Z2822 53),Z6466,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z654,Z4112,Z7671,Z654⟩,⟨Z1325,(R (R Z4939 u32 32) u96 96),Z1325,Z1325⟩,⟨(R (R Z2240 u111 111) u123 123),Z5697,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3001 57),Z6764,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3425,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z890,(R (R Z4461 u32 32) u96 96),Z890,Z890⟩,⟨(R (R Z1547 u78 78) u96 96),Z5164,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2600,Z5859,Z2600,Z2600⟩⟩,⟨⟨Z321,Z3707,Z7197,Z321⟩,⟨Z1076,(R Z4642 u109 109),Z1076,Z1076⟩,⟨Z1816,Z5411,Z1816,Z1816⟩,⟨(R u53 Z2735 53),Z6242,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z526,Z3879,Z7451,Z526⟩,⟨Z1195,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1195,Z1195⟩,⟨(R u104 Z2061 104),(R (R Z5618 u32 32) u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 Z2891 104),(R Z6554 u46 46),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z708,(R (R Z4201 u32 32) u96 96),(R (R Z7762 u64 64) u128 128),Z708⟩,⟨(R u91 Z1372 91),(R (R Z4985 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2273,(R Z5726 u109 109),Z2273,Z2273⟩,⟨Z3094,Z6797,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3495,(R (R Z7067 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z940,(R Z4514 u106 106),Z940,Z940⟩,⟨Z1595,(R (R Z5246 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2645,Z6000,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z365 68),Z3739,(R (R Z7292 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1113,Z4704,Z1113,Z1113⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5530,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2752 117),Z6310,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7501,(R u4 Z564 4)⟩,⟨(R u57 Z1242 57),(R (R Z4864 u78 78) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2081 104),(R (R Z5634 u32 32) u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2927 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4275 u106 106),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u47 Z724 47)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5012 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2388,(R Z5760 u106 106),Z2388,Z2388⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R Z6913 u46 46),(R u65 Z21 65)⟩,⟨Z762,Z4400,Z762,Z762⟩,⟨Z1473,Z5048,Z1473,Z1473⟩,⟨(R u47 Z2415 47),(R Z5795 u109 109),(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨(R u65 Z219 65),Z3569,Z7118,(R u65 Z219 65)⟩,⟨(R u4 Z989 4),(R Z4570 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1726,(R (R Z5341 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2693,Z6122,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z427 65),Z3809,Z7360,(R u65 Z427 65)⟩,⟨Z1138,(R Z4752 u78 78),Z1138,Z1138⟩,⟨(R Z1949 u46 46),(R (R (R Z5590 u32 32) u96 96) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2788 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z619,Z4078,(R (R Z7604 u64 64) u128 128),Z619⟩,⟨Z1302,(R Z4895 u78 78),Z1302,Z1302⟩,⟨(R u47 Z2195 47),Z5662,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z2952 57),Z6733,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3376,(R Z6978 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u1 Z819 1),(R (R Z4444 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1507,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5834 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3641,(R Z7163 u46 46),(R Z279 u78 78)⟩,⟨(R u53 Z1041 53),Z4612,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1789,(R Z5376 u106 106),Z1789,Z1789⟩,⟨Z2716,Z6182,Z2716,Z2716⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3859,Z7426,(R (R Z488 u78 78) u106 106)⟩,⟨Z1173,(R Z4820 u78 78),Z1173,Z1173⟩,⟨(R u104 Z2004 104),(R (R Z5606 u32 32) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2836 117),Z6486,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z660,Z4126,(R (R Z7687 u64 64) u128 128),Z660⟩,⟨Z1330,(R (R Z4966 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2245,Z5703,Z2245,Z2245⟩,⟨(R u57 Z3013 57),(R Z6775 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3441,Z7042,(R u4 Z153 4)⟩,⟨Z899,(R (R Z4466 u32 32) u96 96),Z899,Z899⟩,⟨(R Z1551 u78 78),(R Z5225 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2607,Z5954,Z2607,Z2607⟩⟩,⟨⟨Z329,Z3713,(R (R Z7226 u64 64) u128 128),Z329⟩,⟨Z1090,Z4652,Z1090,Z1090⟩,⟨(R u4 Z1828 4),(R (R Z5510 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z6254,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3883,Z7459,(R u91 Z535 91)⟩,⟨Z1211,(R (R Z4841 u78 78) u109 109),Z1211,Z1211⟩,⟨(R u104 Z2066 104),(R (R Z5622 u32 32) u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2898,(R (R Z6566 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u47 Z712 47),(R Z4214 u106 106),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u47 Z712 47)⟩,⟨(R u91 Z1381 91),(R (R Z4989 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2278,Z5735,Z2278,Z2278⟩,⟨(R (R Z3101 u123 123) u128 128),Z6819,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3503,Z7072,(R u68 Z171 68)⟩,⟨(R u91 Z948 91),(R Z4524 u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1599,(R Z5258 u106 106),Z1599,Z1599⟩,⟨(R Z2660 u123 123),Z6022,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u68 Z372 68),Z3775,Z7297,(R u68 Z372 68)⟩,⟨Z1117,Z4719,Z1117,Z1117⟩,⟨(R u53 Z1877 53),Z5540,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2756 53),Z6330,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4010 u78 78) u106 106),Z7520,(R u68 Z580 68)⟩,⟨(R u57 Z1254 57),(R Z4869 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),(R (R Z5638 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2932 121),Z6682,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z734,Z4290,Z734,Z734⟩,⟨(R u91 Z1424 91),Z5022,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5773 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3183 u46 46),(R (R Z6855 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R Z6928 u46 46),(R u65 Z25 65)⟩,⟨(R Z783 u32 32),(R (R Z4428 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1479,Z5053,Z1479,Z1479⟩,⟨(R u47 Z2419 47),Z5809,(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨Z243,Z3585,Z7129,Z243⟩,⟨(R u68 Z1004 68),(R Z4587 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1738,(R (R Z5345 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2700,Z6134,Z2700,Z2700⟩⟩,⟨⟨Z436,Z3828,(R Z7388 u46 46),Z436⟩,⟨Z1156,(R Z4765 u78 78),Z1156,Z1156⟩,⟨(R u104 Z1954 104),(R (R Z5594 u32 32) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2808 53),Z6430,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z639,(R Z4090 u109 109),(R (R Z7642 u64 64) u128 128),Z639⟩,⟨Z1313,(R Z4902 u78 78),Z1313,Z1313⟩,⟨Z2213,Z5678,Z2213,Z2213⟩,⟨(R u57 Z2956 57),Z6739,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3386,(R (R Z7000 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z849 65),(R (R Z4449 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1517,(R (R Z5123 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2560,Z5839,Z2560,Z2560⟩⟩,⟨⟨Z301,Z3647,(R (R Z7172 u64 64) u128 128),Z301⟩,⟨(R u117 Z1058 117),(R Z4624 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1799,Z5387,Z1799,Z1799⟩,⟨(R u53 Z2722 53),(R Z6218 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z493,Z3866,Z7434,Z493⟩,⟨Z1178,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1178,Z1178⟩,⟨(R u104 Z2013 104),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2846 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z669,Z4142,(R (R (R Z7729 u46 46) u64 64) u128 128),Z669⟩,⟨Z1335,Z4977,Z1335,Z1335⟩,⟨Z2253,(R Z5716 u106 106),Z2253,Z2253⟩,⟨Z3072,Z6781,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3456,Z7053,(R u68 Z159 68)⟩,⟨Z911,(R Z4474 u106 106),Z911,Z911⟩,⟨Z1568,(R (R Z5238 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2611,Z5970,Z2611,Z2611⟩⟩,⟨⟨Z334,Z3726,(R Z7253 u46 46),Z334⟩,⟨Z1100,Z4674,Z1100,Z1100⟩,⟨(R u68 Z1848 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),(R Z6280 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z3923 u32 32) u96 96),Z7466,(R u4 Z548 4)⟩,⟨Z1224,(R (R Z4851 u78 78) u109 109),Z1224,Z1224⟩,⟨(R u104 Z2071 104),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2914 57),Z6602,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z716,Z4257,Z7810,Z716⟩,⟨(R (R u91 Z1391 91) u123 123),Z5001,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2290 u106 106),Z5746,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6825 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨Z175,Z3531,(R Z7078 u46 46),Z175⟩,⟨(R u91 Z958 91),Z4534,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1689 65),(R Z5277 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6038,Z2666,Z2666⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3782,(R (R Z7306 u64 64) u128 128),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1121,(R Z4737 u78 78),Z1121,Z1121⟩,⟨(R u53 Z1888 53),Z5553,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4018 u78 78) u109 109),(R (R Z7545 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u121 Z1270 121),(R (R Z4877 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R (R Z5642 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z742,Z4306,Z742,Z742⟩,⟨Z1436,(R Z5030 u109 109),Z1436,Z1436⟩,⟨(R u47 Z2403 47),(R Z5779 u106 106),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3205 u128 128),(R Z6874 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3211,Z6886,(R u1 Z13 1)⟩,⟨(R Z753 u111 111),Z4374,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1453,Z5036,Z1453,Z1453⟩,⟨(R u47 Z2408 47),(R Z5786 u106 106),(R u47 Z2408 47),(R u47 Z2408 47)⟩⟩,⟨⟨(R u65 Z206 65),Z3547,Z7087,(R u65 Z206 65)⟩,⟨(R u4 Z976 4),Z4552,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1703 65),(R Z5289 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2678,Z6094,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z396 1),Z3791,(R (R Z7342 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1126,(R Z4744 u78 78),Z1126,Z1126⟩,⟨(R u117 Z1909 117),(R Z5565 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2781 117),Z6362,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z599,Z4056,(R Z7574 u46 46),Z599⟩,⟨(R u121 Z1279 121),(R (R Z4882 u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2157 u46 46),(R (R Z5647 u32 32) u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6713,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z6936,(R u65 Z31 65)⟩,⟨(R Z806 u78 78),(R (R Z4434 u32 32) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1496,(R Z5065 u109 109),Z1496,Z1496⟩,⟨(R u104 Z2491 104),(R Z5821 u109 109),(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z254,Z3594,Z7137,Z254⟩,⟨(R u68 Z1013 68),Z4598,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1762 u106 106),(R (R Z5350 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2706,(R Z6156 u46 46),Z2706,Z2706⟩⟩,⟨⟨Z453,Z3835,Z7401,Z453⟩,⟨Z1162,(R (R Z4789 u78 78) u106 106),Z1162,Z1162⟩,⟨(R u104 Z1965 104),(R (R Z5599 u32 32) u96 96),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2819 53),Z6450,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4102,Z7660,(R (R Z650 u78 78) u109 109)⟩,⟨Z1319,(R (R Z4924 u32 32) u96 96),Z1319,Z1319⟩,⟨(R (R Z2236 u111 111) u123 123),Z5692,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u121 Z2979 121),Z6749,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3420,(R (R Z7021 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z882,(R (R Z4456 u32 32) u96 96),Z882,Z882⟩,⟨Z1533,Z5147,Z1533,Z1533⟩,⟨Z2582,Z5849,Z2582,Z2582⟩⟩,⟨⟨Z315,Z3675,Z7191,Z315⟩,⟨(R u117 Z1067 117),(R Z4636 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1813,Z5404,Z1813,Z1813⟩,⟨(R u53 Z2729 53),Z6234,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z519 u27 27),Z3876,Z7445,(R Z519 u27 27)⟩,⟨Z1186,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1186,Z1186⟩,⟨(R u104 Z2058 104),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z6530 u64 64) u128 128),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z705,(R Z4158 u109 109),(R Z7750 u46 46),Z705⟩,⟨Z1340,(R (R Z4982 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2266,Z5723,Z2266,Z2266⟩,⟨(R Z3078 u64 64),Z6791,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3472,Z7060,(R u68 Z164 68)⟩,⟨Z917,Z4492,Z917,Z917⟩,⟨(R u91 Z1592 91),(R (R Z5243 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2635,Z5986,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z346 4),Z3735,(R (R Z7277 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1107,Z4692,Z1107,Z1107⟩,⟨(R u68 Z1859 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z6298,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3994 u78 78),(R (R Z7482 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R Z1233 u96 96),(R (R Z4861 u78 78) u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u104 Z2078 104),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2921 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u47 Z721 47),Z4270,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u47 Z721 47)⟩,⟨Z1410,Z5009,Z1410,Z1410⟩,⟨(R u47 Z2306 47),(R Z5755 u106 106),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6843,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3260 u111 111) u123 123) u128 128),Z6902,(R u1 Z17 1)⟩,⟨(R Z757 u111 111),(R Z4390 u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1470,Z5042,Z1470,Z1470⟩,⟨(R u47 Z2412 47),(R Z5790 u109 109),(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨(R u65 Z213 65),Z3560,Z7108,(R u65 Z213 65)⟩,⟨(R u4 Z984 4),(R (R Z4558 u106 106) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1720,Z5306,Z1720,Z1720⟩,⟨Z2683,Z6106,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z421 65),Z3803,Z7353,(R u65 Z421 65)⟩,⟨Z1134,(R Z4748 u78 78),Z1134,Z1134⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5587 u32 32) u96 96),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 Z2785 117),Z6382,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z612,(R (R Z4070 u32 32) u96 96),(R (R Z7587 u64 64) u128 128),Z612⟩,⟨Z1296,(R Z4891 u78 78),Z1296,Z1296⟩,⟨Z2189,(R (R Z5651 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u57 Z2949 57),(R Z6727 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R (R Z6958 u64 64) u128 128),Z35⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4440 u32 32) u96 96) u109 109),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1500,(R (R Z5116 u32 32) u96 96),Z1500,Z1500⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5829 u109 109),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R Z275 u78 78),Z3620,(R Z7148 u46 46),(R Z275 u78 78)⟩,⟨(R u53 Z1027 53),Z4606,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1782,Z5372,Z1782,Z1782⟩,⟨Z2713,Z6170,Z2713,Z2713⟩⟩,⟨⟨Z464,Z3841,Z7413,Z464⟩,⟨Z1167,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1167,Z1167⟩,⟨Z1975,(R (R Z5603 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u117 Z2833 117),Z6474,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z655,Z4116,(R (R Z7672 u64 64) u128 128),Z655⟩,⟨Z1326,Z4946,Z1326,Z1326⟩,⟨(R (R Z2241 u111 111) u123 123),Z5699,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z3002 57),Z6767,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3427,(R (R Z7036 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z891,(R (R Z4462 u32 32) u96 96),Z891,Z891⟩,⟨(R Z1548 u96 96),Z5177,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2601,Z5865,Z2601,Z2601⟩⟩,⟨⟨Z322,Z3708,(R Z7198 u46 46),Z322⟩,⟨Z1082,(R Z4646 u109 109),Z1082,Z1082⟩,⟨Z1818,Z5414,Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z6246,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3880,(R (R Z7452 u64 64) u128 128),(R u91 Z529 91)⟩,⟨(R Z1203 u32 32),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u104 Z2062 104),(R (R Z5619 u32 32) u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2892,(R Z6556 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4202 u32 32) u96 96),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u47 Z709 47)⟩,⟨(R u91 Z1373 91),(R (R Z4986 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2274,(R Z5728 u109 109),Z2274,Z2274⟩,⟨Z3098,(R (R Z6805 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3498,Z7068,(R u68 Z168 68)⟩,⟨(R Z941 u27 27),Z4518,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u91 Z1596 91),(R Z5250 u109 109),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z6002,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z366 68),Z3741,Z7293,(R u68 Z366 68)⟩,⟨Z1114,Z4706,Z1114,Z1114⟩,⟨(R u68 Z1864 68),Z5533,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z6314,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z566 4),(R Z4002 u78 78),Z7510,(R u4 Z566 4)⟩,⟨(R u57 Z1244 57),(R (R Z4865 u78 78) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2082 104),(R (R Z5635 u32 32) u96 96),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u57 Z2928 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u47 Z725 47),Z4278,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u47 Z725 47)⟩,⟨(R Z1420 u32 32),(R Z5018 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z5764 u106 106) u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3180 u64 64),Z6848,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R (R Z6916 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z767,(R (R Z4421 u32 32) u96 96),Z767,Z767⟩,⟨Z1474,Z5049,Z1474,Z1474⟩,⟨(R u47 Z2416 47),Z5799,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨Z225,Z3581,Z7123,Z225⟩,⟨(R u4 Z990 4),(R Z4578 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1729,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1729,Z1729⟩,⟨Z2694,Z6126,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z428 65),Z3823,(R (R Z7361 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1146,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1146,Z1146⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5591 u32 32) u96 96),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 Z2789 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z620,Z4080,(R Z7628 u46 46),Z620⟩,⟨Z1305,(R Z4897 u78 78),Z1305,Z1305⟩,⟨(R u47 Z2196 47),(R Z5671 u106 106),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2953 57),Z6734,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3382,(R (R Z6981 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z840 65),(R (R Z4445 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1508,(R (R Z5120 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5836 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3642,(R (R Z7166 u64 64) u128 128),(R Z280 u78 78)⟩,⟨(R u53 Z1043 53),Z4614,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1790,(R Z5379 u106 106),Z1790,Z1790⟩,⟨Z2717,Z6186,Z2717,Z2717⟩⟩,⟨⟨(R Z490 u106 106),Z3860,Z7427,(R Z490 u106 106)⟩,⟨Z1175,(R Z4822 u78 78),Z1175,Z1175⟩,⟨(R u104 Z2007 104),(R (R Z5607 u32 32) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2843 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z663,(R (R Z4137 u32 32) u96 96),(R (R Z7696 u64 64) u128 128),Z663⟩,⟨Z1331,(R Z4969 u106 106),Z1331,Z1331⟩,⟨Z2246,Z5704,Z2246,Z2246⟩,⟨Z3052,Z6777,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3446,Z7048,(R u4 Z154 4)⟩,⟨Z901,(R (R Z4467 u32 32) u96 96),Z901,Z901⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5235 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2608,Z5958,Z2608,Z2608⟩⟩,⟨⟨Z330,Z3716,(R Z7234 u46 46),Z330⟩,⟨Z1093,Z4666,Z1093,Z1093⟩,⟨(R u4 Z1833 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6258,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u91 Z538 91),Z3884,(R (R Z7460 u64 64) u128 128),(R u91 Z538 91)⟩,⟨Z1212,(R Z4845 u78 78),Z1212,Z1212⟩,⟨(R u104 Z2067 104),(R (R Z5623 u32 32) u96 96),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u104 Z2901 104),(R (R Z6568 u64 64) u128 128),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z713,Z4220,(R (R Z7796 u64 64) u128 128),Z713⟩,⟨(R u91 Z1384 91),(R (R Z4990 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2285,Z5737,Z2285,Z2285⟩,⟨(R Z3102 u123 123),Z6821,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3505,Z7073,(R u68 Z172 68)⟩,⟨(R u91 Z952 91),Z4526,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1603 u96 96),Z5263,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2661 u123 123),(R (R Z6026 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3776,Z7298,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1118,Z4726,Z1118,Z1118⟩,⟨(R u53 Z1879 53),Z5541,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),(R Z6334 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4011 u78 78) u106 106),(R (R Z7521 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R Z1256 u27 27),(R Z4874 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 Z2091 57),(R (R Z5639 u32 32) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2933 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z736,Z4291,Z736,Z736⟩,⟨(R u91 Z1429 91),Z5023,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5774 u106 106),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6859 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R (R Z6931 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z784 u32 32),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1481,Z5054,Z1481,Z1481⟩,⟨(R u47 Z2420 47),Z5810,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨Z248,Z3586,Z7132,Z248⟩,⟨(R u68 Z1006 68),(R Z4590 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1744,(R (R Z5346 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2701,Z6138,Z2701,Z2701⟩⟩,⟨⟨Z440,Z3829,(R (R Z7391 u64 64) u128 128),Z440⟩,⟨Z1157,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1157,Z1157⟩,⟨Z1959,(R (R Z5595 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u53 Z2809 53),(R Z6434 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4092 u109 109),(R Z7648 u46 46),(R Z646 u78 78)⟩,⟨Z1314,(R Z4903 u78 78),Z1314,Z1314⟩,⟨Z2217,Z5679,Z2217,Z2217⟩,⟨(R u121 Z2973 121),Z6740,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3390,(R Z7005 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z859,(R (R Z4450 u32 32) u96 96),Z859,Z859⟩,⟨Z1518,(R (R Z5124 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2573,Z5842,Z2573,Z2573⟩⟩,⟨⟨Z302,Z3649,Z7173,Z302⟩,⟨(R u117 Z1059 117),(R Z4626 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1802,Z5389,Z1802,Z1802⟩,⟨(R u53 Z2724 53),(R Z6220 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3868,Z7439,(R Z514 u27 27)⟩,⟨Z1179,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1179,Z1179⟩,⟨Z2016,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2016,Z2016⟩,⟨(R u117 Z2847 117),Z6494,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z675 u46 46),Z4146,(R (R Z7732 u64 64) u128 128),(R Z675 u46 46)⟩,⟨Z1336,Z4978,Z1336,Z1336⟩,⟨Z2254,(R Z5717 u109 109),Z2254,Z2254⟩,⟨(R Z3073 u64 64),Z6782,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3458,Z7056,(R u68 Z160 68)⟩,⟨Z913,Z4478,Z913,Z913⟩,⟨Z1569,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1569,Z1569⟩,⟨Z2613,Z5974,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z335 4),Z3727,(R (R Z7256 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1101,Z4676,Z1101,Z1101⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5515 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2744 117),Z6286,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3974 u78 78),(R (R Z7467 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R Z1229 u96 96),(R Z4857 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u104 Z2072 104),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2916 57),Z6610,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z717,(R (R Z4261 u32 32) u96 96),(R Z7813 u46 46),Z717⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5002 u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2291 u106 106),Z5749,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6828 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3533,Z7080,(R u1 Z176 1)⟩,⟨(R u91 Z961 91),Z4538,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1692 65),Z5281,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z6040,Z2667,Z2667⟩⟩,⟨⟨Z387,Z3784,(R Z7316 u46 46),Z387⟩,⟨Z1122,(R (R (R Z4738 u32 32) u78 78) u96 96),Z1122,Z1122⟩,⟨(R u53 Z1891 53),Z5557,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4019 u78 78) u109 109),(R Z7562 u46 46),(R u68 Z589 68)⟩,⟨(R u121 Z1271 121),(R (R Z4878 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R (R Z5643 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z743,(R (R Z4369 u32 32) u96 96),Z743,Z743⟩,⟨(R Z1446 u96 96),(R Z5031 u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2404 47),(R Z5780 u106 106),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3206 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39417 ok39417)
