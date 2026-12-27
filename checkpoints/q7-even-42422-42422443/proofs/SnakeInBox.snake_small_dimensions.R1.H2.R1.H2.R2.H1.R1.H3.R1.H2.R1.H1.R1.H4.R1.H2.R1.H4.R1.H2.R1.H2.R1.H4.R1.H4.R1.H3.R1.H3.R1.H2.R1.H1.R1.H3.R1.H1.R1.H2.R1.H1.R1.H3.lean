import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27475 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 119855827910746) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 97318524526761) (lf 119853210615862) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881991) (lf 124805710970918) (lf 122610110881991) (lf 122610110881991)) (lf 9445854496202495295672)) (node (node (lf 12013756563) (lf 117658348159062) (lf 12013756563) (lf 12013756563)) (node (lf 136901614280857) (lf 113263388508236) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364451407) (lf 855785090914435128) (lf 69825364451407) (lf 69825364451407)) (lf 3309863)) (node (node (lf 1319053) (lf 126455514972206) (lf 1319053) (lf 1319053)) (node (lf 8338874188302428700867) (lf 139654620758136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 720660612706942996) (lf 1958125) (lf 1958125)) (lf 3342697)) (node (node (lf 11879653543) (lf 954862083760619572) (lf 11879653543) (lf 11879653543)) (node (lf 1071978770998051014) (lf 9298276019115222040654) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023635) (lf 140750643134532) (lf 2023635) (lf 2023635)) (lf 1105974))) (node (node (node (lf 1351813) (lf 126452897808486) (lf 1351813) (lf 1351813)) (node (lf 1482805) (lf 1135043453861691446) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 124807187382332) (lf 66526963769429) (lf 66526963769429)) (lf 17249050813)) (node (node (lf 152837887811602) (lf 136350046027876) (lf 152837887811602) (lf 152837887811602)) (node (lf 103916399648923) (lf 126457662455886) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510338137) (lf 1022439174492110918) (lf 6510338137) (lf 6510338137)) (lf 3277113)) (node (node (lf 122606218076311) (lf 954858784957300782) (lf 122606218076311) (lf 122606218076311)) (node (lf 127007083520195) (lf 9371909871923351961676) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584194637) (lf 140748227002390) (lf 7584194637) (lf 7584194637)) (lf 3539315)) (node (node (lf 12550774955) (lf 98963563511860) (lf 12550774955) (lf 12550774955)) (node (lf 6107619411) (lf 981902374027870294) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 1153043564893814872) (lf 8389566517) (lf 8389566517)) (lf 13825515598))) (node (node (node (lf 9597722763) (lf 136350046027830) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995749) (lf 8043699252721969889338) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 1022435872735952918) (lf 1794139) (lf 1794139)) (lf 140204310257855)) (node (node (lf 7969822190145161576596) (lf 116559775957036) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139100906021045) (lf 14362116182) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798886) (lf 87970997698582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125)) (node (node (lf 11208532131) (lf 98963563135028) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 9150621000632472748108) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 140748629737510) (lf 7584210991) (lf 7584210991)) (lf 3359103)) (node (node (lf 103915728511141) (lf 14630469686) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734814781461) (lf 1135026961187078234) (lf 46734814781461) (lf 46734814781461)) (lf 8523800663) (lf 16912539772))) (node (node (node (lf 783713206178758790) (lf 17046945918) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34638441930775) (lf 963872582355566650) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794253) (lf 17181728928) (lf 1794253) (lf 1794253)) (lf 3514795)) (node (node (lf 102815008776331) (lf 1144008871808598060) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866543) (lf 16643981408) (lf 140200551866543) (lf 140200551866543)) (node (lf 136355080093896) (lf 882806691430170680) (lf 136355080093896) (lf 136355080093896)) (lf 3318163)) (node (node (lf 810742502000967812) (lf 139650057355316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14698504331) (lf 9298140911126400680014) (lf 14698504331) (lf 14698504331)) (node (lf 974965) (lf 1044931881579905060) (lf 974965) (lf 974965)) (lf 94567060602924)) (node (node (lf 11142328850567594852390) (lf 963883575726948406) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9002984002601856041108) (lf 138546787516512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141303956299993) (lf 1117005966212005966)))) (node (node (node (node (lf 1204359) (lf 1117012563281772634) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 1117012562409111606) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 124807187365948) (lf 119311441649815) (lf 119311441649815)) (lf 1007675)) (node (node (lf 151736094466066) (lf 1144031963700510806) (lf 151736094466066) (lf 151736094466066)) (node (lf 1116994424494424216) (lf 13690994764) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610245099679) (lf 1044959920468590648) (lf 122610245099679) (lf 122610245099679)) (lf 3522861)) (node (node (lf 1548429) (lf 139649654702126) (lf 1548429) (lf 1548429)) (node (lf 1459221259950268482) (lf 927853679867445324) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1958115) (lf 828750302298963988) (lf 1958115) (lf 1958115)) (lf 3506539)) (node (node (lf 12416524453) (lf 963869282746941492) (lf 12416524453) (lf 12416524453)) (node (lf 1071978770998018190) (lf 963886876006727764) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2056371) (lf 1153025970560024632) (lf 2056371) (lf 2056371)) (lf 8926298166))) (node (node (node (lf 1368199) (lf 1144052852877934716) (lf 1368199) (lf 1368199)) (node (lf 29140480991253) (lf 113262180548666) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043093) (lf 17181925518) (lf 136903762043093) (lf 136903762043093)) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 139648580960368) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150620029082) (lf 139651802185806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 811075) (lf 1044959922616074328) (lf 811075) (lf 811075)) (lf 3391803)) (node (node (lf 105014031999119) (lf 981880383795314734) (lf 105014031999119) (lf 105014031999119)) (node (lf 127007486173379) (lf 981896876469731404) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693613) (lf 140749300744214) (lf 7315693613) (lf 7315693613)) (lf 3449251)) (node (node (lf 11745452171) (lf 9150620987438333214772) (lf 11745452171) (lf 11745452171)) (node (lf 14698586323) (lf 117654455844950) (lf 14698586323) (lf 14698586323)) (lf 16980582645) (lf 14362386518))) (node (node (node (lf 13624270987) (lf 102265185501242) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 9298077849736501100602) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844703002698) (lf 124805576917028) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 9445881521099733975230)) (node (node (lf 1270046982567772170) (lf 11543543852) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685058221) (lf 138552827412566) (lf 12685058221) (lf 12685058221)) (node (lf 9076870068535266394310) (lf 91270203670566) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473749)) (node (node (lf 12013887651) (lf 837768494254080052) (lf 12013887651) (lf 12013887651)) (node (lf 6107537483) (lf 7896161339924160348238) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 118759068270680) (lf 8523735119) (lf 8523735119)) (lf 3473791)) (node (node (lf 130304812916909) (lf 917558) (lf 130304812916909) (lf 130304812916909)) (node (lf 12544308434414017740820) (lf 1144034160576069722) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7986667575) (lf 112159112331340))) (node (node (node (lf 1204243) (lf 1035940075085283404) (lf 1204243) (lf 1204243)) (node (lf 34638307680279) (lf 981886980865081402) (lf 34638307680279) (lf 34638307680279)) (node (lf 2072789) (lf 1022420480512458788) (lf 2072789) (lf 2072789)) (lf 3277077)) (node (node (lf 10805797013) (lf 810743596881182766) (lf 10805797013) (lf 10805797013)) (node (lf 139650796044462) (lf 917604) (lf 139650796044462) (lf 139650796044462)) (node (lf 136355079848104) (lf 140751985016920) (lf 136355079848104) (lf 136355079848104)) (lf 3514795)) (node (node (lf 56628540137507) (lf 918833286473154612) (lf 56628540137507) (lf 56628540137507)) (node (lf 13758980293) (lf 113257214640206) (lf 13758980293) (lf 13758980293)) (node (lf 974931) (lf 140749300875302) (lf 974931) (lf 974931)) (lf 918829990421299246)) (node (node (lf 97318524477583) (lf 113257214492726) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775721031) (lf 139646433362020) (lf 52232775721031) (lf 52232775721031)) (lf 141303956283609) (lf 116557158842452)))) (node (node (node (node (lf 1335435) (lf 126452897726560) (lf 1335435) (lf 1335435)) (node (lf 3557187603) (lf 7516979254) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571222) (lf 118756651851864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056379)) (node (node (lf 14295408787) (lf 1144034162723766362) (lf 14295408787) (lf 14295408787)) (node (lf 34638710399003) (lf 136353133035596) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699579599) (lf 1022439173821022268) (lf 140202699579599) (lf 140202699579599)) (lf 3457327)) (node (node (lf 122606352326811) (lf 7822347324439237607470) (lf 122606352326811) (lf 122606352326811)) (node (lf 954873085387358340) (lf 9150512914241415659596) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859755) (lf 846773496901500948) (lf 1859755) (lf 1859755)) (lf 3441009)) (node (node (lf 15637881001) (lf 981883682330198068) (lf 15637881001) (lf 15637881001)) (node (lf 7584096335) (lf 981901274516242516) (lf 7584096335) (lf 7584096335)) (node (lf 9224480056518695862450) (lf 1153030369009254462) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12483354682))) (node (node (node (lf 1646727) (lf 981880386882322478) (lf 1646727) (lf 1646727)) (node (lf 33538661720085) (lf 12483035194) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762026697) (lf 1022420479438716948) (lf 136903762026697) (lf 136903762026697)) (lf 14093884496544902398014)) (node (node (lf 10805780631) (lf 783720899605282860) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 14227898452) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 140754334498910) (lf 57731139018789) (lf 57731139018789)) (lf 3309885)) (node (node (lf 8191075032088930599054) (lf 1035923578652721198) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 1035940071327137868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484301) (lf 1153049058022850582) (lf 16980484301) (lf 16980484301)) (lf 3219847)) (node (node (lf 1417261) (lf 12482723894) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1144031961552781398) (lf 14430134467) (lf 14430134467)) (lf 16980549813) (lf 1089636))) (node (node (node (lf 11610988683) (lf 14362591318) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 927843784531230778) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070931) (lf 103364831240252) (lf 14967070931) (lf 14967070931)) (lf 141304291885304)) (node (node (lf 14698143899) (lf 139649520484396) (lf 14698143899) (lf 14698143899)) (node (lf 1135011022429913260) (lf 126458467762266) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1908841) (lf 127554087387240) (lf 1908841) (lf 1908841)) (lf 3490135)) (node (node (lf 1315079681447600162) (lf 117659824472116) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 13893214411) (lf 9150539936938691559502) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 140749837697080) (lf 16040911055) (lf 16040911055)) (lf 1294471)) (node (node (lf 8707709976289488486564) (lf 927853678659469366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916741) (lf 9372081016405773746266) (lf 14295916741) (lf 14295916741)) (lf 17114783975) (lf 1135019265209892940))) (node (node (node (lf 1812127763) (lf 113260301680718) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 102262098362426) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690034775) (lf 1022420480646676518) (lf 53332690034775) (lf 53332690034775)) (lf 3211543)) (node (node (lf 10403094669) (lf 102266258800686) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 15435956326) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 17181180046) (lf 892971) (lf 892971)) (lf 3457381)) (node (node (lf 127004935774371) (lf 9150503893848021368884) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062962225558880396) (lf 113257214672974) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 1153040263003439142) (lf 679987) (lf 679987)) (lf 918833288956182580)) (node (node (lf 131403519221903) (lf 1117009263874179126) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 1135043453861691504) (lf 52232641372183) (lf 52232641372183)) (lf 141303956185273) (lf 117656670437462)))) (node (node (node (node (lf 1597603) (lf 138547391594592) (lf 1597603) (lf 1597603)) (node (lf 12148170899) (lf 1117019159478976566) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 17181728908) (lf 1777753) (lf 1777753)) (lf 1711436586065756220)) (node (node (lf 14295670933) (lf 136350046027872) (lf 14295670933) (lf 14295670933)) (node (lf 94905178124557991190806554) (lf 117661569302606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144036915530088654) (lf 1022425980218163268) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3424567)) (node (node (lf 105014166282383) (lf 8486430111093989425198) (lf 105014166282383) (lf 105014166282383)) (node (lf 56630687948871) (lf 963882477154910284) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023323630321834) (lf 1153024868632461332) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391859)) (node (node (lf 3959791659) (lf 98963563479092) (lf 3959791659) (lf 3959791659)) (node (lf 925793) (lf 9298194957620464107604) (lf 925793) (lf 925793)) (node (lf 8121131093) (lf 1153043563148984382) (lf 8121131093) (lf 8121131093)) (lf 102263507681338))) (node (node (node (lf 1384601) (lf 112160789856310) (lf 1384601) (lf 1384601)) (node (lf 93091568025196665124454420) (lf 136351925076026) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117012018962530456) (lf 1022408384944848918) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 141304358953151)) (node (node (lf 14563877013) (lf 94564442882092) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810925) (lf 138552693194836) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 11812323468) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342661)) (node (node (lf 8191210140077751713934) (lf 12080037940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512069) (lf 1035940071327170636) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 96768030408740) (lf 1957999) (lf 1957999)) (lf 3441021)) (node (node (lf 97318390292645) (lf 13690830902) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 1144031961552912470) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147495) (lf 1089648))) (node (node (node (lf 96217938911371) (lf 15436333158) (lf 96217938911371) (lf 96217938911371)) (node (lf 34638441930803) (lf 9371900854828492554298) (lf 34638441930803) (lf 34638441930803)) (node (lf 14698586317) (lf 124807858618438) (lf 14698586317) (lf 14698586317)) (lf 17249042680)) (node (node (lf 14698111115) (lf 9371873825534146887724) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 139652607492186) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642341) (lf 103365905317948) (lf 66528037642341) (lf 66528037642341)) (lf 3440987)) (node (node (lf 99517413531813) (lf 126455917625396) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893198019) (lf 963883577471844430) (lf 13893198019) (lf 13893198019)) (node (lf 16040714415) (lf 140752387833950) (lf 16040714415) (lf 16040714415)) (lf 10604290144)) (node (node (lf 8707709976289488437388) (lf 112156897542198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564368533) (lf 139646433263712) (lf 14564368533) (lf 14564368533)) (lf 66527500640313) (lf 113258623926350))) (node (node (node (lf 14161191059) (lf 963886879093735508) (lf 14161191059) (lf 14161191059)) (node (lf 171527639580724) (lf 1144016568390025274) (lf 171527639580724) (lf 171527639580724)) (node (lf 69825498701911) (lf 140752723427366) (lf 69825498701911) (lf 69825498701911)) (lf 3277083)) (node (node (lf 1548443) (lf 117659421818926) (lf 1548443) (lf 1548443)) (node (lf 14161584323) (lf 16643981424) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 140750777073734) (lf 811083) (lf 811083)) (lf 3424615)) (node (node (lf 1035920284480454790) (lf 8486430114392524308532) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122609439695047) (lf 9298194954321929224270) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007267) (lf 855787295105073212) (lf 2007267) (lf 2007267)) (lf 1035926879402246196)) (node (node (lf 8781442908838841073806) (lf 1035945568885194806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038389123694614) (lf 124804503011348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445854497302812360888) (lf 117656804786262))))) (node (node (node (node (node (lf 1204357) (lf 119855693725786) (lf 1204357) (lf 1204357)) (node (lf 11879694508) (lf 119853479051318) (lf 11879694508) (lf 11879694508)) (node (lf 135804653084887) (lf 15235154060) (lf 135804653084887) (lf 135804653084887)) (lf 1024123)) (node (node (lf 14161240211) (lf 117658348191830) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 116561923440716) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364418639) (lf 1022421581366280248) (lf 69825364418639) (lf 69825364418639)) (lf 3375405)) (node (node (lf 1548449) (lf 11677859886) (lf 1548449) (lf 1548449)) (node (lf 1613893) (lf 139654889193596) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 738678309751390228) (lf 1941731) (lf 1941731)) (lf 3359083)) (node (node (lf 12416524455) (lf 954862084565925940) (lf 12416524455) (lf 12416524455)) (node (lf 999912930287337614) (lf 8043744303011894837332) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023603) (lf 999917876343980120) (lf 2023603) (lf 2023603)) (lf 112159112134710))) (node (node (node (lf 1613957) (lf 138547391594608) (lf 1613957) (lf 1613957)) (node (lf 31339638579237) (lf 1144050653250650166) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054346977364) (lf 124807321600062) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 16980549821)) (node (node (lf 118208171548823) (lf 1117019162029260902) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911276699) (lf 13825343566) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818520) (lf 140752723689542) (lf 193520556818520) (lf 193520556818520)) (lf 3309881)) (node (node (lf 105014032031887) (lf 963865985285799982) (lf 105014032031887) (lf 105014032031887)) (node (lf 127007486189767) (lf 981896875395989580) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584194605) (lf 6936714444521079078934) (lf 7584194605) (lf 7584194605)) (lf 3375481)) (node (node (lf 11611234443) (lf 1116991671688265780) (lf 11611234443) (lf 11611234443)) (node (lf 6107586627) (lf 9150566962934502342742) (lf 6107586627) (lf 6107586627)) (node (lf 7852564565) (lf 1153049062452035672) (lf 7852564565) (lf 7852564565)) (lf 13825531982))) (node (node (node (lf 13624254603) (lf 138549069316150) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 918836585008037946) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905947) (lf 1022439171270885398) (lf 52232909905947) (lf 52232909905947)) (lf 140203773386943)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 126458199326806) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563297027211302) (lf 96767090720790) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490127)) (node (node (lf 12013838499) (lf 102266661453876) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 9298194953222417596492) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 101166882226232) (lf 8523735143) (lf 8523735143)) (lf 3383707)) (node (node (lf 97318390243469) (lf 786486) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1144034160576036954) (lf 48933972254741) (lf 48933972254741)) (lf 8523800631) (lf 17046741118))) (node (node (node (lf 927828394254614662) (lf 927853684028194892) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 65425170178103) (lf 9298122885732774887482) (lf 65425170178103) (lf 65425170178103)) (node (lf 2072795) (lf 17181925536) (lf 2072795) (lf 2072795)) (lf 3383707)) (node (node (lf 120407194820747) (lf 94565517000748) (lf 120407194820747) (lf 120407194820747)) (node (lf 140200551866527) (lf 16912449632) (lf 140200551866527) (lf 140200551866527)) (node (lf 136355080093864) (lf 140749837533240) (lf 136355080093864) (lf 136355080093864)) (lf 3375457)) (node (node (lf 810742502202318980) (lf 7600977391653600460852) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8043708269824413548682) (lf 9371927887421373104206) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958547) (lf 140749300858916) (lf 958547) (lf 958547)) (lf 1144008872278605868)) (node (node (lf 105015240155307) (lf 113256140750902) (lf 105015240155307) (lf 105015240155307)) (node (lf 1761367) (lf 139646433362016) (lf 1761367) (lf 1761367)) (lf 141303956299961) (lf 1135020364721520718)))) (node (node (node (node (lf 1335431) (lf 1135026961791287386) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 1135026961187029046) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 124807321583678) (lf 135804250415255) (lf 135804250415255)) (lf 2072827)) (node (node (lf 151738241949714) (lf 119857371414618) (lf 151738241949714) (lf 151738241949714)) (node (lf 136351858360472) (lf 13691027532) (lf 136351858360472) (lf 136351858360472)) (node (lf 140202699612367) (lf 140749837197368) (lf 140202699612367) (lf 140202699612367)) (lf 3359023)) (node (node (lf 846764701211852940) (lf 7600977388355065577518) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 117111478853827) (lf 927853680135880780) (lf 117111478853827) (lf 117111478853827)) (node (lf 1958091) (lf 846764700808478740) (lf 1958091) (lf 1958091)) (lf 3285391)) (node (node (lf 15637749925) (lf 963869283820683316) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092016033906830) (lf 9298122900026426048596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859795) (lf 1153043562746331192) (lf 1859795) (lf 1859795)) (lf 8926396470))) (node (node (node (lf 1630343) (lf 11544018988) (lf 1630343) (lf 1630343)) (node (lf 33538930286629) (lf 116560715481146) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441764505) (lf 124805308383252) (lf 119311441764505) (lf 119311441764505)) (lf 69826975227999)) (node (node (lf 963853893275631750) (lf 1135043456143425656) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150619963546) (lf 117661971955796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892579) (lf 140751984681048) (lf 1892579) (lf 1892579)) (lf 3440955)) (node (node (lf 122606218043535) (lf 9150566940944269787182) (lf 122606218043535) (lf 122606218043535)) (node (lf 127008023044291) (lf 9150566957436944203852) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 6936804516513626652694) (lf 8389501005) (lf 8389501005)) (lf 3473785)) (node (node (lf 12550758563) (lf 1116991671688364084) (lf 12550758563) (lf 12550758563)) (node (lf 14295916739) (lf 117655261151318) (lf 14295916739) (lf 14295916739)) (lf 16712114389) (lf 14630821978))) (node (node (node (lf 11476885643) (lf 13691502668) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025301) (lf 9371864826031473524794) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002650) (lf 124805711134758) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 9445881521099197104318)) (node (node (lf 10671579283) (lf 126455380754476) (lf 10671579283) (lf 10671579283)) (node (lf 139100905971885) (lf 139652339056726) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266394278) (lf 11812470924) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133)) (node (node (lf 8338730055520019054755) (lf 112162266251316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107553867) (lf 954876377143345230) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 122057603154014) (lf 8523735087) (lf 8523735087)) (lf 3506559)) (node (node (lf 130304007577741) (lf 16643981366) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486509076) (lf 1135026961187209306) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17114800375) (lf 112159112429644))) (node (node (node (lf 1543675923) (lf 1117004868378099788) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 9150566947541339553850) (lf 30239992635415) (lf 30239992635415)) (node (lf 2072781) (lf 1022425978070679588) (lf 2072781) (lf 2072781)) (lf 3293461)) (node (node (lf 10805797005) (lf 810743597954924590) (lf 10805797005) (lf 10805797005)) (node (lf 139650796044446) (lf 16643981412) (lf 139650796044446) (lf 139650796044446)) (node (lf 909421) (lf 140752387670110) (lf 909421) (lf 909421)) (lf 3375461)) (node (node (lf 56628540203047) (lf 918833286741590068) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980237) (lf 1117005965339394126) (lf 13758980237) (lf 13758980237)) (node (lf 974899) (lf 6936804525309719674918) (lf 974899) (lf 974899)) (lf 98965106638900)) (node (node (lf 131403519221927) (lf 1117005965339246646) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232775720983) (lf 1144052852273938532) (lf 52232775720983) (lf 52232775720983)) (lf 141303956283577) (lf 116557158940756)))) (node (node (node (node (lf 1597579) (lf 8926396512) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 136347495694390) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 124809066414168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072701)) (node (node (lf 117110136283283) (lf 10604019808) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064422427) (lf 138552156323916) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976598687) (lf 1044959920737026108) (lf 122609976598687) (lf 122609976598687)) (lf 3375413)) (node (node (lf 88521357582479) (lf 8043708253324154880046) (lf 88521357582479) (lf 88521357582479)) (node (lf 954875284410613892) (lf 9298086866831360507980) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056395) (lf 140749300727828) (lf 2056395) (lf 2056395)) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 9150566944242804670516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 925775) (lf 116555749523540) (lf 925775) (lf 925775)) (node (lf 2007157) (lf 8191327250706466537534) (lf 2007157) (lf 2007157)) (lf 918836587491065914))) (node (node (node (lf 1253509) (lf 95668115734574) (lf 1253509) (lf 1253509)) (node (lf 93091568025198314593337380) (lf 12483067962) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136903762026649) (lf 1044959918052671508) (lf 136903762026649) (lf 136903762026649)) (lf 14093884496544365527102)) (node (node (lf 12416393367) (lf 98967589650476) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 126458065109076) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280644) (lf 140753059471464) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309887)) (node (node (lf 8191210140627843104918) (lf 95665028595758) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466154191170060422) (lf 1117004865827766348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484269) (lf 1153022670011826202) (lf 16980484269) (lf 16980484269)) (lf 3375485)) (node (node (lf 11068532865973856059428) (lf 102261024309302) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430134419) (lf 1144031961552814166) (lf 14430134419) (lf 14430134419)) (lf 16443416757) (lf 1106020))) (node (node (node (lf 13758472331) (lf 14631026778) (lf 13758472331) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 927843785336537146) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070875) (lf 124807187529788) (lf 14967070875) (lf 14967070875)) (lf 141304291885304)) (node (node (lf 12550627475) (lf 918828888695078956) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 14630649946) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 17181180044) (lf 62129454243941) (lf 62129454243941)) (lf 3211609)) (node (node (lf 1315106069726666786) (lf 119858847760436) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 13758980291) (lf 9298113889528636407886) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 140750106132540) (lf 16040911023) (lf 16040911023)) (lf 112160790323276)) (node (node (lf 8707655931444491223180) (lf 963882476215304246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916693) (lf 126450683117664) (lf 14295916693) (lf 14295916693)) (lf 17114783959) (lf 1135019265344110668))) (node (node (node (lf 3422740499) (lf 1035941174596911182) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730988573316399126) (lf 1135009369001033786) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690034767) (lf 1022421580158320678) (lf 53332690034767) (lf 53332690034767)) (lf 3277079)) (node (node (lf 1269909) (lf 112161863598126) (lf 1269909) (lf 1269909)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 909411) (lf 140748629590054) (lf 909411) (lf 909411)) (lf 3506533)) (node (node (lf 127005338427555) (lf 9298077846437966217268) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 1135020364117344334) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 846777896827060280) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 918833289090400308)) (node (node (lf 105015105872015) (lf 981902372551442486) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151174) (lf 1144050653250650224) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141303956054201) (lf 117656804655190)))) (node (node (node (node (lf 7158066364012550996100) (lf 138547525812320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824099) (lf 136347495825462) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 17181925516) (lf 53332287348821) (lf 53332287348821)) (lf 1711436586065690684)) (node (node (lf 7822230218758660702340) (lf 139648580960352) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105016045559987) (lf 119860592590926) (lf 105016045559987) (lf 105016045559987)) (node (lf 1004422578034032798) (lf 1044959921273897028) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473719)) (node (node (lf 122606352326799) (lf 927837188266770478) (lf 122606352326799) (lf 122606352326799)) (node (lf 1468220762757849154) (lf 963882477960216652) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1941613) (lf 1153025968144105492) (lf 1941613) (lf 1941613)) (lf 3424627)) (node (node (lf 3959808043) (lf 1135006070466150452) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 1117009263874408532) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 1153049060707205182) (lf 8121131061) (lf 8121131061)) (lf 1144016568994218042))) (node (node (node (lf 1646745) (lf 113260301500470) (lf 1646745) (lf 1646745)) (node (lf 103916265447603) (lf 138550948364346) (lf 103916265447603) (lf 103916265447603)) (node (lf 9150562459341049888920) (lf 1022420479572934678) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 141304358887647)) (node (node (lf 12416458905) (lf 102266124582956) (lf 12416458905) (lf 12416458905)) (node (lf 1423205656064065580) (lf 139652204838996) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1892455) (lf 17181032588) (lf 1892455) (lf 1892455)) (lf 3260743)) (node (node (lf 10805829785) (lf 954862082686631988) (lf 10805829785) (lf 10805829785)) (node (lf 14564270279) (lf 1117004865827799116) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 828752502127525924) (lf 7584211047) (lf 7584211047)) (lf 3473789)) (node (node (lf 103915728511147) (lf 13825065014) (lf 103915728511147) (lf 103915728511147)) (node (lf 1744981) (lf 9298276023513268551766) (lf 1744981) (lf 1744981)) (lf 8121147479) (lf 1106032))) (node (node (node (lf 113810124955787) (lf 1294448) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 8043744288718243676218) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980336853) (lf 124809066578008) (lf 16980336853) (lf 16980336853)) (lf 3195139)) (node (node (lf 14698373275) (lf 954857686519414828) (lf 14698373275) (lf 14698373275)) (node (lf 69823216672815) (lf 819296) (lf 69823216672815) (lf 69823216672815)) (node (lf 1621357445551800420) (lf 108863463456838) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3473755)) (node (node (lf 6641602578041397330052) (lf 12080513076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698537163) (lf 9150548944137946316878) (lf 14698537163) (lf 14698537163)) (node (lf 1144045712428351662) (lf 140753058922600) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 10604290160)) (node (node (lf 1433647) (lf 1117004865827602486) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 1117019159478976608) (lf 119311307415701) (lf 119311307415701)) (lf 13872496543863466164312) (lf 113258623959118))) (node (node (node (lf 10403111059) (lf 116558836662356) (lf 10403111059) (lf 10403111059)) (node (lf 1405189058262908980) (lf 1135009369001164858) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 69825498701903) (lf 124807187660860) (lf 69825498701903) (lf 69825498701903)) (lf 3260709)) (node (node (lf 10805747853) (lf 119858445107246) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 16912449648) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 140752387686494) (lf 811051) (lf 811051)) (lf 3457383)) (node (node (lf 1035923583082487942) (lf 927840486801653812) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 122609439694991) (lf 1117005965339525198) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007251) (lf 1044938479454978108) (lf 2007251) (lf 2007251)) (lf 1135006071070359604)) (node (node (lf 8781505959783715651726) (lf 117655261069366) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110882003) (lf 124804637229078) (lf 122610110882003) (lf 122610110882003)) (lf 9445854497302812229816) (lf 1117010364258517078))))) (node (node (node (node (node (lf 1335429) (lf 119855693824090) (lf 1335429) (lf 1335429)) (node (lf 11879694504) (lf 1035947767908483126) (lf 11879694504) (lf 11879694504)) (node (lf 122610110881943) (lf 124806918930488) (lf 122610110881943) (lf 122610110881943)) (lf 1040507)) (node (node (lf 7748434236364146507923) (lf 117658348290134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858458792) (lf 117661435084876) (lf 136351858458792) (lf 136351858458792)) (node (lf 122610245099727) (lf 882806688678707256) (lf 122610245099727) (lf 122610245099727)) (lf 3440941)) (node (node (lf 1220749) (lf 136351119769646) (lf 1220749) (lf 1220749)) (node (lf 55531042021443) (lf 7822347340931912024140) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941707) (lf 747685509006147604) (lf 1941707) (lf 1941707)) (lf 3391851)) (node (node (lf 15637749927) (lf 9371900851529957670964) (lf 15637749927) (lf 15637749927)) (node (lf 1071970524325265550) (lf 963886875201421396) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056419) (lf 140753059053672) (lf 2056419) (lf 2056419)) (lf 117656670355510))) (node (node (node (lf 1171591) (lf 138547525812336) (lf 1171591) (lf 1171591)) (node (lf 31339638579221) (lf 1144052852273938486) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248486510676) (lf 124807858470982) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 16980484285)) (node (node (lf 118208171532435) (lf 136350046027888) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911211163) (lf 136353267253326) (lf 105015911211163) (lf 105015911211163)) (node (lf 827491) (lf 999917871176597592) (lf 827491) (lf 827491)) (lf 3326265)) (node (node (lf 122606218076303) (lf 9298122879135705120814) (lf 122606218076303) (lf 122606218076303)) (node (lf 127008023060679) (lf 981896875664425036) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 1153012774138593302) (lf 8389501029) (lf 8389501029)) (lf 3408249)) (node (node (lf 11745452195) (lf 1144013269855141940) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 9298140915524447191126) (lf 6107586579) (lf 6107586579)) (node (lf 7852564533) (lf 1153049062854688862) (lf 7852564533) (lf 7852564533)) (lf 14228168788))) (node (node (node (lf 10403045515) (lf 12483543098) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447589) (lf 918836586081779770) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909840411) (lf 1044959918186889238) (lf 52232909840411) (lf 52232909840411)) (lf 9445881521099734106334)) (node (node (lf 50031738707987) (lf 119858310889516) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100906021037) (lf 14362214486) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777063) (lf 855768600991481882) (lf 131407277777063) (lf 131407277777063)) (lf 3375445)) (node (node (lf 11476983971) (lf 7527109350565335220276) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 9371981929517390020684) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 103365905481788) (lf 7449927759) (lf 7449927759)) (lf 3408255)) (node (node (lf 130304007577765) (lf 819254) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486623812) (lf 1035947767908565082) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986798679) (lf 17046757502))) (node (node (node (lf 927837190347636870) (lf 112160790020172) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339772698647) (lf 981886979791339578) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980287693) (lf 1022408385884373028) (lf 16980287693) (lf 16980287693)) (lf 3178773)) (node (node (lf 120409073901723) (lf 98967723868206) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551768223) (lf 17046683744) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108541313192) (lf 855787292689154108) (lf 128108541313192) (lf 128108541313192)) (lf 3408225)) (node (node (lf 1368103) (lf 7822338320538517733428) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 113256409333838) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 6936804524210208047140) (lf 958515) (lf 958515)) (lf 1144008872412823596)) (node (node (lf 97318524510351) (lf 113256409186358) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106587207) (lf 1135043453861691488) (lf 48934106587207) (lf 48934106587207)) (lf 136905775456473) (lf 1135020364855738446)))) (node (node (node (node (lf 1597575) (lf 8926298208) (lf 1597575) (lf 1597575)) (node (lf 3959857203) (lf 6711672886) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 124807724236868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089211)) (node (node (lf 151738242203669) (lf 1035947771666677850) (lf 151738242203669) (lf 151738242203669)) (node (lf 1116994424494424216) (lf 126457528238156) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610245034143) (lf 1022421581634715708) (lf 122610245034143) (lf 122610245034143)) (lf 3408175)) (node (node (lf 88521357615247) (lf 918829987938271278) (lf 88521357615247) (lf 88521357615247)) (node (lf 7822338331541218279556) (lf 8486430127586663841868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958059) (lf 140748226986004) (lf 1958059) (lf 1958059)) (lf 3375473)) (node (node (lf 12416589993) (lf 9371909858729212428340) (lf 12416589993) (lf 12416589993)) (node (lf 6510207053) (lf 9371909876321398472788) (lf 6510207053) (lf 6510207053)) (node (lf 1859763) (lf 1153049060304551992) (lf 1859763) (lf 1859763)) (lf 138547391594550))) (node (node (node (lf 1253511) (lf 11678236718) (lf 1253511) (lf 1253511)) (node (lf 33538930286613) (lf 117660227125306) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043081) (lf 1022407285298987028) (lf 136903762043081) (lf 136903762043081)) (lf 14093884496544902529118)) (node (node (lf 963857191877664902) (lf 1144050655398183032) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9224218816401005428890) (lf 119860995244116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859779) (lf 140752723837016) (lf 1859779) (lf 1859779)) (lf 3473723)) (node (node (lf 122608365592719) (lf 9298140893534214635566) (lf 122608365592719) (lf 122608365592719)) (node (lf 127008023109831) (lf 9371927886321861476428) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389500973) (lf 1153025968278323222) (lf 8389500973) (lf 8389500973)) (lf 3506553)) (node (node (lf 12550758539) (lf 1135006070466281524) (lf 12550758539) (lf 12550758539)) (node (lf 14295916691) (lf 1117010363385905238) (lf 14295916691) (lf 14295916691)) (lf 16712114357) (lf 1089632))) (node (node (node (lf 13624369291) (lf 13825720398) (lf 13624369291) (lf 13624369291)) (node (lf 6936804533563976614036) (lf 8043708259921224646714) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844702937114) (lf 15235154080) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 9408965512754617893054)) (node (node (lf 10671579275) (lf 11543642156) (lf 10671579275) (lf 10671579275)) (node (lf 16980091061) (lf 14630518874) (lf 16980091061) (lf 16980091061)) (node (lf 9076843046387410583718) (lf 101165808320568) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408215)) (node (node (lf 1351717) (lf 113261777895476) (lf 1351717) (lf 1351717)) (node (lf 6107521091) (lf 8486457150283939741774) (lf 6107521091) (lf 6107521091)) (node (lf 7449731119) (lf 17181311136) (lf 7449731119) (lf 7449731119)) (lf 3539327)) (node (node (lf 130303739076749) (lf 16912449590) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564368595) (lf 1144034160576168026) (lf 14564368595) (lf 14564368595)) (lf 16712130791) (lf 112159246647372))) (node (node (node (lf 1812111379) (lf 954876381304094798) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 9298140900131284402234) (lf 34638307581975) (lf 34638307581975)) (node (lf 138553096569036) (lf 1044959919126413348) (lf 138553096569036) (lf 138553096569036)) (lf 3326229)) (node (node (lf 12684894363) (lf 11677384750) (lf 12684894363) (lf 12684894363)) (node (lf 1144019321196232862) (lf 16912449636) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 893027) (lf 140753058758760) (lf 893027) (lf 893027)) (lf 3391845)) (node (node (lf 1324114368627269666) (lf 8486421107193269551156) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 13758931085) (lf 1135020364117311566) (lf 13758931085) (lf 13758931085)) (node (lf 811091) (lf 8191210143922015158310) (lf 811091) (lf 811091)) (lf 12080685108)) (node (node (lf 105015240155279) (lf 963886874261880886) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 1135033558256975974) (lf 48934106488855) (lf 48934106488855)) (lf 136905641238745) (lf 116557293158484)))) (node (node (node (node (lf 1335443) (lf 9060614240) (lf 1335443) (lf 1335443)) (node (lf 12550840499) (lf 138546787385398) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 124809469067358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1711436586065756268)) (node (node (lf 12147957909) (lf 126454441230432) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665770) (lf 139651667968076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699579551) (lf 140750239850558) (lf 140202699579551) (lf 140202699579551)) (lf 3424565)) (node (node (lf 105014166282391) (lf 927837187193028654) (lf 105014166282391) (lf 105014166282391)) (node (lf 954875284611965060) (lf 9371873843126332932172) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2056363) (lf 6936804515414115024916) (lf 2056363) (lf 2056363)) (lf 3482023)) (node (node (lf 1400875) (lf 9371927873127721943092) (lf 1400875) (lf 1400875)) (node (lf 7584096333) (lf 1117009263874277460) (lf 7584096333) (lf 7584096333)) (node (lf 8389599349) (lf 1153040264614051902) (lf 8389599349) (lf 8389599349)) (lf 963872583764852794))) (node (node (node (lf 1384581) (lf 12080889908) (lf 1384581) (lf 1384581)) (node (lf 93091568025198314593337364) (lf 126456320278586) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117012018962530504) (lf 140752723279892) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 115457101795695841518534718)) (node (node (lf 14563877015) (lf 11543167020) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 14227996756) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 140754334580840) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 1135002771931267118) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466157489772093574) (lf 1135019264605683788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906480301) (lf 1153025968546758682) (lf 15906480301) (lf 15906480301)) (lf 3391869)) (node (node (lf 1351139265865949226) (lf 102261292744758) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14698569923) (lf 1117010363386036310) (lf 14698569923) (lf 14698569923)) (lf 2023543) (lf 15436128358))) (node (node (node (lf 13758734477) (lf 1294432) (lf 13758734477) (lf 13758734477)) (node (lf 9002857884217955877012) (lf 954865382027067450) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569883) (lf 124807321747518) (lf 14698569883) (lf 14698569883)) (lf 17249059068)) (node (node (lf 14698111123) (lf 918828889500385324) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148527) (lf 136354072559706) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755045) (lf 96768164462630) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 99517145063587) (lf 12080382004) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698520779) (lf 8043744299713359953998) (lf 14698520779) (lf 14698520779)) (node (lf 17114718415) (lf 140750777221190) (lf 17114718415) (lf 17114718415)) (lf 113260301951054)) (node (node (lf 8707709976289488486540) (lf 981896874993221686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564368581) (lf 7517012064) (lf 14564368581) (lf 14564368581)) (lf 16577781975) (lf 963883578881130574))) (node (node (node (lf 10134659219) (lf 113260301779022) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1144016568389992506) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 1022424878693253158) (lf 69825498701915) (lf 69825498701915)) (lf 3293463)) (node (node (lf 12684845197) (lf 113261375242286) (lf 12684845197) (lf 12684845197)) (node (lf 13356277955) (lf 138553901154406) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 17181311118) (lf 909387) (lf 909387)) (lf 3359079)) (node (node (lf 783718705347707014) (lf 9371864822732938641460) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6375989319) (lf 1144027563506303054) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 1044936280431722552) (lf 2023669) (lf 2023669)) (lf 98964972798004)) (node (node (lf 7010555477762724118670) (lf 117654187327542) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511432038939215151126) (lf 1144052852273938544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136904835801273) (lf 117656804687958)))) (node (node (node (node (lf 1155205) (lf 8926396516) (lf 1155205) (lf 1155205)) (node (lf 12550824083) (lf 138546787516470) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 124804905680922) (lf 66526426882133) (lf 66526426882133)) (lf 14020088513050675347516)) (node (node (lf 1237015) (lf 126454441230436) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 13825212494) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144036915530088606) (lf 140752723673156) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3522871)) (node (node (lf 122608365609119) (lf 9298086850338686091310) (lf 122608365609119) (lf 122608365609119)) (node (lf 1468229558850871362) (lf 9150548943038434689100) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 7584194661) (lf 1153049057888632852) (lf 7584194661) (lf 7584194661)) (lf 3473779)) (node (node (lf 11745468587) (lf 1144013269855109172) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 981902372954128470) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 1153040265150922822) (lf 8389566565) (lf 8389566565)) (lf 13691297868))) (node (node (node (lf 1646761) (lf 119857371365430) (lf 1646761) (lf 1646761)) (node (lf 101716973740197) (lf 139650460008506) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117012018962432152) (lf 1022421579084578838) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 141304358887615)) (node (node (lf 14563942553) (lf 112161729380396) (lf 14563942553) (lf 14563942553)) (node (lf 103916399665325) (lf 119861129461846) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273252903) (lf 87970863480852) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 10805821592) (lf 981883680853508148) (lf 10805821592) (lf 10805821592)) (node (lf 15638012103) (lf 1135019264605716556) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 846766900637040676) (lf 8523751535) (lf 8523751535)) (lf 3506557)) (node (node (lf 97318390292621) (lf 14227767350) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369477) (lf 119853479100506) (lf 48933972369477) (lf 48933972369477)) (lf 8121147447) (lf 16644087928))) (node (node (node (lf 113811198697611) (lf 16644292728) (lf 113811198697611) (lf 113811198697611)) (node (lf 31339772796951) (lf 963872581281824826) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794261) (lf 124809469231198) (lf 1794261) (lf 1794261)) (lf 3260675)) (node (node (lf 102815008776339) (lf 981879284283686956) (lf 102815008776339) (lf 102815008776339)) (node (lf 1432179320012849198) (lf 15435874400) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 136904835915977) (lf 118759068106840) (lf 136904835915977) (lf 136904835915977)) (lf 3490139)) (node (node (lf 774711505958748292) (lf 136351522422836) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893197963) (lf 9371909873022863589454) (lf 13893197963) (lf 13893197963)) (node (lf 7584211049) (lf 6936723459416915230756) (lf 7584211049) (lf 7584211049)) (lf 11543814188)) (node (node (lf 11142328850567594852390) (lf 1144026463994478646) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704738771093) (lf 1135033558256894048) (lf 134704738771093) (lf 134704738771093)) (lf 13872496543863466164280) (lf 113258624057422))) (node (node (node (lf 12013723795) (lf 1135023664934125652) (lf 12013723795) (lf 12013723795)) (node (lf 171531867463732) (lf 1144016568390123578) (lf 171531867463732) (lf 171531867463732)) (node (lf 52232909938767) (lf 17181728944) (lf 52232909938767) (lf 52232909938767)) (lf 3309861)) (node (node (lf 1319061) (lf 11677728814) (lf 1319061) (lf 1319061)) (node (lf 14161600707) (lf 17046683760) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 140753058775144) (lf 614443) (lf 614443)) (lf 3506535)) (node (node (lf 1035923583015338118) (lf 8043735278220454035508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609439662223) (lf 1135020364117442638) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007219) (lf 140750106263612) (lf 2007219) (lf 2007219)) (lf 1144013270459334708)) (node (node (lf 8781505959783715618958) (lf 1117010363385823286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748167) (lf 15235022988) (lf 119311441748167) (lf 119311441748167)) (lf 9187586568371679461560) (lf 1135024762768031830))))) (node (node (node (node (node (lf 1597573) (lf 119855828041818) (lf 1597573) (lf 1597573)) (node (lf 11879678120) (lf 119854284357686) (lf 11879678120) (lf 11879678120)) (node (lf 135804250415303) (lf 103363489062972) (lf 135804250415303) (lf 135804250415303)) (lf 1007707)) (node (node (lf 1220629) (lf 1117010365936238678) (lf 1220629) (lf 1220629)) (node (lf 136351858458776) (lf 119860458373196) (lf 136351858458776) (lf 136351858458776)) (node (lf 140202699612375) (lf 972878681226281016) (lf 140202699612375) (lf 140202699612375)) (lf 3457325)) (node (node (lf 1548437) (lf 138550143057966) (lf 1548437) (lf 1548437)) (node (lf 55531042086981) (lf 8043708269816829296716) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941675) (lf 96767761874964) (lf 1941675) (lf 1941675)) (lf 3457387)) (node (node (lf 11879653541) (lf 8043744285419708792884) (lf 11879653541) (lf 11879653541)) (node (lf 1071978770998050958) (lf 8486466160781729382484) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056403) (lf 7010609525898806263864) (lf 2056403) (lf 2056403)) (lf 8926265398))) (node (node (node (lf 1237127) (lf 1135043454465704056) (lf 1237127) (lf 1237127)) (node (lf 33538661834789) (lf 112162668904506) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441764553) (lf 124809469083742) (lf 119311441764553) (lf 119311441764553)) (lf 9445872513900345131196)) (node (node (lf 711652314142883974) (lf 138549069316208) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227824150620029098) (lf 138552290541646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843875) (lf 1022439175700070488) (lf 843875) (lf 843875)) (lf 3359035)) (node (node (lf 122608365592731) (lf 981880382721572910) (lf 122608365592731) (lf 122608365592731)) (node (lf 118211393151171) (lf 8486484170782192386124) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693645) (lf 846773497035718678) (lf 7315693645) (lf 7315693645)) (lf 3424633)) (node (node (lf 12550791339) (lf 1035926877858742324) (lf 12550791339) (lf 12550791339)) (node (lf 14430150867) (lf 9371927891819419615318) (lf 14430150867) (lf 14430150867)) (lf 7852433461) (lf 14228185172))) (node (node (node (lf 11476787339) (lf 981886983952089146) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 9150503897146556252218) (lf 101716973625493) (lf 101716973625493)) (node (lf 50033349713947) (lf 124805308432410) (lf 50033349713947) (lf 50033349713947)) (lf 9445881521099734106302)) (node (node (lf 50031738707979) (lf 11543511084) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 136353804124246) (lf 16980091067) (lf 16980091067)) (node (lf 131407143297191) (lf 90170692042788) (lf 131407143297191) (lf 131407143297191)) (lf 3424597)) (node (node (lf 12013854883) (lf 8043618184630142189620) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 1144026463994773580) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 104465417109566) (lf 7449927727) (lf 7449927727)) (lf 3441023)) (node (node (lf 103915728511117) (lf 15435874358) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308436063486623764) (lf 1117012562409193562) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 7986798647) (lf 963882479503720524))) (node (node (node (lf 927837191354310790) (lf 112160790052940) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34638307680295) (lf 981886980059775034) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745101) (lf 1022418281489170468) (lf 1745101) (lf 1745101)) (lf 3195157)) (node (node (lf 8043618172539877081226) (lf 7600869301964008489006) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844126878) (lf 15435874404) (lf 105015844126878) (lf 105015844126878)) (node (lf 1117020816129196200) (lf 140750105968700) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3490145)) (node (node (lf 30239724199971) (lf 7896125296833490157620) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495254455082893380) (lf 1035941170838765646) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 974947) (lf 846773498109460518) (lf 974947) (lf 974947)) (lf 11678031918)) (node (node (lf 105015240155303) (lf 1035941170838618166) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106587159) (lf 1144040757645852772) (lf 48934106587159) (lf 48934106587159)) (lf 136905775325369) (lf 963886877550231636)))) (node (node (node (node (lf 1204363) (lf 126452763508832) (lf 1204363) (lf 1204363)) (node (lf 3557187619) (lf 126450683084854) (lf 3557187619) (lf 3557187619)) (node (lf 8191327264458147414166) (lf 124807858454598) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056411)) (node (node (lf 12147925139) (lf 119857371545690) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 13691125836) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 1022425979681292348) (lf 140202699612319) (lf 140202699612319)) (lf 3440943)) (node (node (lf 105014166282395) (lf 9371864819434403758126) (lf 105014166282395) (lf 105014166282395)) (node (lf 918844288368394372) (lf 927853680941187148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859787) (lf 6936723450620822208532) (lf 1859787) (lf 1859787)) (lf 3408241)) (node (node (lf 15637815465) (lf 981883681256456244) (lf 15637815465) (lf 15637815465)) (node (lf 7583948877) (lf 981901273442500692) (lf 7583948877) (lf 7583948877)) (node (lf 1728691) (lf 1153049060572987452) (lf 1728691) (lf 1728691)) (lf 12483338298))) (node (node (node (lf 1384583) (lf 918829992099020846) (lf 1384583) (lf 1384583)) (node (lf 31339638464533) (lf 119859250413626) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 1022418280415428628) (lf 136903762043033) (lf 136903762043033)) (lf 14093884496544902529086)) (node (node (lf 10268893333) (lf 95669054717996) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 14227865684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859747) (lf 140752723886174) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 7010483411371519295630) (lf 95664223289390) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7896134315035445444742) (lf 112156897706060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315497005) (lf 1153040261929697302) (lf 7315497005) (lf 7315497005)) (lf 3187075)) (node (node (lf 6862972516324592599178) (lf 1144013269855240244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698602707) (lf 1135024762163822678) (lf 14698602707) (lf 14698602707)) (lf 16980549845) (lf 1106016))) (node (node (node (lf 7453250302387237781643) (lf 14228373588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 927843784262795322) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388194831515674) (lf 124806919094328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304359002361)) (node (node (lf 12550660251) (lf 138550008840236) (lf 12550660251) (lf 12550660251)) (node (lf 16980091053) (lf 14630551642) (lf 16980091053) (lf 16980091053)) (node (lf 9076870067985174806694) (lf 107762878087236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599)) (node (node (lf 55528894341157) (lf 116560312827956) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521035) (lf 954876378217087054) (lf 6107521035) (lf 6107521035)) (node (lf 17114718439) (lf 846777895753318456) (lf 17114718439) (lf 17114718439)) (lf 1294469)) (node (node (lf 6936768500368374268044) (lf 17046683702) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307530389) (lf 9298276025712291807322) (lf 119311307530389) (lf 119311307530389)) (lf 16712130775) (lf 1117004866700378188))) (node (node (node (lf 3422724115) (lf 113260301647950) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 9371927876426256826426) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826911) (lf 140752723410980) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 1319067) (lf 954858784151748654) (lf 1319067) (lf 1319067)) (node (lf 139650795946142) (lf 17046683748) (lf 139650795946142) (lf 139650795946142)) (node (lf 893003) (lf 11812470926) (lf 893003) (lf 893003)) (lf 3424613)) (node (node (lf 96218610196643) (lf 918833287546896436) (lf 96218610196643) (lf 96218610196643)) (node (lf 15906480269) (lf 1144027563506270286) (lf 15906480269) (lf 15906480269)) (node (lf 811059) (lf 1153030367398641702) (lf 811059) (lf 811059)) (lf 12080701492)) (node (node (lf 131404458762415) (lf 116555749425206) (lf 131404458762415) (lf 131404458762415)) (node (lf 47834326425623) (lf 9298276032309361573990) (lf 47834326425623) (lf 47834326425623)) (lf 141303956185305) (lf 981902375437156438)))) (node (node (node (node (lf 1597587) (lf 136348368306272) (lf 1597587) (lf 1597587)) (node (lf 12148170915) (lf 139646433230902) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 127558583681128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347516)) (node (node (lf 14295441557) (lf 10604118112) (lf 14295441557) (lf 14295441557)) (node (lf 94905178115550791936065562) (lf 116562057658446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699514015) (lf 140754334236734) (lf 140202699514015) (lf 140202699514015)) (lf 3408183)) (node (node (lf 122606352326807) (lf 927837187461464110) (lf 122606352326807) (lf 122606352326807)) (node (lf 1630279) (lf 954875277631717452) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 7010609506107596963860) (lf 1663147) (lf 1663147)) (lf 3359091)) (node (node (lf 3154485291) (lf 1035926877187604532) (lf 3154485291) (lf 3154485291)) (node (lf 925773) (lf 1135023662652194900) (lf 925773) (lf 925773)) (node (lf 8121131109) (lf 8560289153779092930622) (lf 8121131109) (lf 8121131109)) (lf 102263507648570))) (node (node (node (lf 1646725) (lf 1294390) (lf 1646725) (lf 1646725)) (node (lf 93091568007182266614972436) (lf 12483166266) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 977398781112287384) (lf 124805308399638) (lf 977398781112287384) (lf 977398781112287384)) (lf 141304358953183)) (node (node (lf 12416393365) (lf 918828887084285996) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 136353669906516) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678058756990325784612) (lf 10738581644) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 9150620984139798331438) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486466157489704943750) (lf 1144026463994642508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554371571884) (lf 1153049058291286042) (lf 138554371571884) (lf 138554371571884)) (lf 3416479)) (node (node (lf 11068532865973856059428) (lf 102262098051126) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14698569875) (lf 1135024762163953750) (lf 14698569875) (lf 14698569875)) (lf 8523817079) (lf 15436144742))) (node (node (node (lf 918828891447050372) (lf 1294436) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 954865383100809274) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956382669815962) (lf 124807724400708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249059064)) (node (node (lf 12550627467) (lf 927836087681400876) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 138553095848026) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642343) (lf 101166882062392) (lf 66528037642343) (lf 66528037642343)) (lf 3391835)) (node (node (lf 99517413499043) (lf 12080414772) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980235) (lf 963883576398102606) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 140751985180760) (lf 17114718383) (lf 17114718383)) (lf 119857371717722)) (node (node (lf 8707709974640019669132) (lf 112156629106742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443449557) (lf 138546787418208) (lf 16443449557) (lf 16443449557)) (lf 2039929) (lf 981897977390645326))) (node (node (node (lf 12013707411) (lf 1135020366399242318) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 102262098395194) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690001999) (lf 1044959919260631078) (lf 53332690001999) (lf 53332690001999)) (lf 3326231)) (node (node (lf 1269901) (lf 116559910174766) (lf 1269901) (lf 1269901)) (node (lf 13624713411) (lf 139653412798566) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 999903580411117630) (lf 909355) (lf 909355)) (lf 3408231)) (node (node (lf 8486285992611741450374) (lf 927840485727911988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920488879339946054) (lf 9150621001731984375886) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056437) (lf 140749837828152) (lf 2056437) (lf 2056437)) (lf 98965107015732)) (node (node (lf 8781505959783715651750) (lf 117654455762998) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511405016791359471638) (lf 15234875532) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 9445854497302812360920) (lf 117656670568534)))) (node (node (node (node (lf 1220741) (lf 136348368306276) (lf 1220741) (lf 1220741)) (node (lf 837768498751226002) (lf 139646433361974) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769431) (lf 15235022990) (lf 66526963769431) (lf 66526963769431)) (lf 141304224719037)) (node (node (lf 152835740327954) (lf 10604118116) (lf 152835740327954) (lf 152835740327954)) (node (lf 105016045559963) (lf 13825245262) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530023070) (lf 1022435875957178438) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3178809)) (node (node (lf 87421577519247) (lf 7896161322331974303790) (lf 87421577519247) (lf 87421577519247)) (node (lf 113812943986883) (lf 9298122895628379537484) (lf 113812943986883) (lf 113812943986883)) (node (lf 8389533805) (lf 96767761891350) (lf 8389533805) (lf 8389533805)) (lf 3506547)) (node (node (lf 11611234467) (lf 1035926877187637300) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 981902373222563926) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 1153049061244076102) (lf 8389566549) (lf 8389566549)) (lf 13691314252))) (node (node (node (lf 900812294652477572) (lf 10603986998) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 101716973740181) (lf 7600977394952135344186) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117012018828214424) (lf 1022425977131155478) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 141304358756543)) (node (node (lf 14564139161) (lf 113261241024556) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 14362083414) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 96766956503060) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457357)) (node (node (lf 2617548835) (lf 98962489393204) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1144026463994675276) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 140748495519780) (lf 7584211023) (lf 7584211023)) (lf 3539325)) (node (node (lf 95119232770189) (lf 14362001462) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 119854284406874) (lf 48933972369429) (lf 48933972369429)) (lf 8523800679) (lf 16912523388))) (node (node (node (lf 113811198828687) (lf 16912728188) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638441930791) (lf 963872581550260282) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980336845) (lf 127558583844968) (lf 16980336845) (lf 16980336845)) (lf 3416479)) (node (node (lf 120407194820755) (lf 1035922479141093420) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911243935) (lf 917600) (lf 105015911243935) (lf 105015911243935)) (node (lf 136904835915945) (lf 17181311116) (lf 136904835915945) (lf 136904835915945)) (lf 3539291)) (node (node (lf 810740302977712260) (lf 138550545711156) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698504387) (lf 981897974907617358) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792662171752) (lf 846773497975242788) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 94566926385196)) (node (node (lf 1360147564766552106) (lf 954876376337989686) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 14295802005) (lf 136347495825504) (lf 14295802005) (lf 14295802005)) (lf 13872496543863466033208) (lf 113258758275150))) (node (node (node (lf 14161207443) (lf 981902377114878038) (lf 14161207443) (lf 14161207443)) (node (lf 136901614280873) (lf 9298276008120105762874) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825364451415) (lf 1022420481854636088) (lf 69825364451415) (lf 69825364451415)) (lf 3162407)) (node (node (lf 12684894349) (lf 11677761582) (lf 12684894349) (lf 12684894349)) (node (lf 14161633475) (lf 138555109113976) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133264657432618) (lf 720658413683654676) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539303)) (node (node (lf 11342766245) (lf 954862083492184116) (lf 11342766245) (lf 11342766245)) (node (lf 131406606491791) (lf 1144027563506401358) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 140750240481342) (lf 2023651) (lf 2023651)) (lf 1089590)) (node (node (lf 8781505959233624260750) (lf 1135024762163740726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 124805576753188) (lf 119311441748119) (lf 119311441748119)) (lf 9445854497302006923448) (lf 119855693693018))))))
set_option maxRecDepth 524288 in
private def p27475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa2155c61105550ab630882ac9b73180c6dc46278c16189a761c6031d852f463018bd0801700840054e35805238d26f6c0231bd936a60118da89da701840238ed180921462767cd691aee09946944ecd866612b417e85909d8f16440428ec69d9714440d681ab0b223b261d883b300353b1e288850f009e387a6b3cd671ae609946934ec58a861302761c6070c1229b2760c5290367053c0d94bd18c0e18145e84ebf8b9e16ac21485fa8c030e9c1f045ff8bfe15d43004ebd86ba016c0274ebb816a02cc2fd4eb9817e0a0a75bc351070d103e217840e801700bc005815e9d6b16ac21885f68c3b180c30e4e6b894e151c2e38eb48e6b39ac39a4eb582d61302317c6030c5d3ace34781dc8d2712943758693096a08cc26882750bf135962ce85250c2f180c30b4d5d8b961b7a691cd651a4609946ae46878e2a1a1a758c34b1b553abe15f8ead803e00842d68dc08c33180c30c4db5833636d26fbc1bb0a3118be30b8df70c5d1a9e23f862c8c3b18743534eab843e1642754c60903360b5414a4ea7803e008410a82bf04a93a9634886ac9d4707940f682ae901711744054ea188521032378c7150de110e623a84389d3f183430881ed05d93a762a184be9d371bbc39487389d3302cc01f466f8e5e19ba74bc0bb007d1c6639b87190ae522ce74b88bb056a22ca74bc2b70572250a74ac08b0da71b4c333c7310ccd2d7603580a096af2d5c238847308ea2d725abcb5716de11f45d84b5788fe12045ab4e9396be120c5ce4b63974e11dc5b14b5588f211ec5aa4e91816a029a34cc7290d313a3e2d2871b8e521c6c2b94e879d0e28ea746c6fb0d593a2e1b8846c9d1302f401f4e8785ae2732742c475173d3a0e05f803e91932bb429688c89d0336ac2cf84ef0c2939fe0678daf858636ba71bc21d043638a236fc60d0aae38da357c6af0d6e1b7a73ec60d0ba2153c3234e7b8c120b5c36b4e5b9cb6191a367c7290d9d1b0e37486c29cf31adc3574e778d361bee38a86fa9c03106c6d047418c120b5c700462f8e821a9c302862f0ad60a5273ac6e5094539ce6e487329ce30e8423884489cdf00f41034e6d8b1a1462735c7370dc939a62df85430c59399e18c84be9ccb138c731c18d051939861a0803e8d471b843514e5f87420fd272ec61105c2192a72dc583054d396629e862c8e0f1c1c27f4e578ba61912715c6110b1e086c10e8e2b08ad197e32f87349c27181c1a4852b1c2539560d385189ca718440d382e10aae19342c182ae9ca3017c1c34e4f8c22069c1708557054e160c32646e783420b0c02a81d48dab1d0c36a46338c0a18ca36bc5c30c61198e30187410e8a198c32f87330dae393a330c6610dcd393e226844b09de158c30a4e4d8586080a71cc41b07e910e62968e390c5910d621a803b0871392e1d583ad0035392630882e30c99105630880e51c3905be0b781fe881f10542c0840e9c8f152c30285c305b618ba722c35d06b2006a721c6050c2a39067048e3f8c0a16fc2a1862e8987129c2614e3d8956154419685d5099d38ee1a88e169c73382430d4e3785c2191a71ac4ab095e05da381c6630e0613fa719c4ff0e661d0c38146dd8cc21b72718c52b1b7b12043028e310c2a1ccc33186d50e8236f2718c4810696152430285610ac618b46e284489c5f1cdc36b4e2d86c238ae1af801a9c530d5c1a9801a9c4f18b46e2cdc50dad38962c8804d05fe020c00d4e23858a14cc0e84e2189a6130270fc4ad095e006a70ec3af0912115a70dc5c1090618b235fc7150d7d38662af870d8e6a1cdc387468b8a46381c2af868b0e861c3270bc5351bcd38561a486051c271d1432f86d70e82198c39986150ac61122708c53d1c1f18143174dfb8c2237ea706c05f034e0b7c0fd4e0b834e07ea704cdf70e811a3e34786f98e521be2703c19703b90a1e14384fe9c0b13fc36d87150e0d380e02a81d69c03084c14a4dff8336084c14c4dfd873a0fca316c6050c5937ee06782ae9bf31b546fbc7430e651a4638a8690898b0bd419841eb805213140f5817684af00840bf814102bd09361e1808c80f309342be825680ef01e403b85909beb08541534df38b06163c2064df187f6100c2c844c78956131c28c4def828205726f6c4ad061d37ae0c0817f03a137a61bc82fb065d379e30881a10a3137962a883510a31378e0148183007d3786173855705d5377e0ce853506aa14626eec1c7040d376e255860d0ba216426ecc28b050616b412a4dd7851600ec2734dd382fe374a6eac0bb0279374e014814102f1187633187330c3937460d081d701ee0ab26e7cdcf0c3a1ccc33186a70e2e0a5427d85729b9f13b42788573052a1c6c39486aa9b9b0e7420d83f29b9715641c54dad875e183c6d6845706be0cc26e4c7430d4d371e30282130b860a646db862e9b8b197c3a243b7876e115a6e1c327003536ce25285a50a5236ca6e0c21504a936fe09981ed026136f63028549069618b42b484489b77183c1d7848506b6115a6dcc5a10a5a0ae430b4db78e8a1aa639b86a89b6b083414a4db3829e12e26d8c6050daa1b5c331865f0e661d1430a84eb0c5936be0d082aa9b5b0d6c1d784568e0b13fc3a282878e6e1c12142c28700720a126d5c607073e11226d4c2f5067216ac1884da78e861d021dbc3b5076e006a271c039040d1386270803d09c5) (q (ReplayFast.packedGroup 6 0x2a27efc56909ea11227d4c1a71f523bfa7eec1a105860a9a7edc74b0e7a18cc31884eb0ac218527ecca53071a29127ebc5330c4d3d0e20c8f429fab170c4e44fd38aa2175419684c89fa3053c2d284b49f9f082c38d4fcd894a1c6a7e5c2b50e393f262cf86189eef16c431347319eee1cc43134fc788d22ad27e2c5b90e353f0e0ce81d49f8306740fd4fbf833a14627dec14f0465235629588d491c7149429688e29f770e7c2254fb98aae0b843264fb7860e12e27dac2bf1be93ece4b7838d12f53e3615f8f8c9f6308547658df49ee702647b94faf8ac63b927d6c54f099d3eae0d386df1eea160c7d4c0f9055d3e9e30a8e090c613e9676582ac9f4717542c84f5186a215447a84fa189f211227cfc2af01f20a9a7cec5cb0c913e6e020801a9f3314b430a4f978b9a133a7cac5a10b3e260a7c9c5d5099d2fce2e185bd17e53e4620e83f491ab14b446a4e779cee09ba7c7c4a70b8e1c6a7c6c2150551198e33186309c0f15347034f8b8b6602641f04f8989a2132a7c3c65d0e653e1601e8039087d3e0e2de8f069c730e7471c4f818b2a3b927bfc51703a93df605a80ac9ef70d4424d4f79830605ea398c5010a0e1cc27bbc5750afa191c28682a69eeb155c0d387309c4b18f431c8e251bcd3dce2d982509ee302ec1454f6f842a0942787c2c31e1d3db62cf8ee51bf2373a7b5c5590a313da61ce83c49ecf06841534f65842a16427b1c59f0836186439ac7350945089636386ef0e360f1c11285de9ec316dc2ca8db09ebf1d1432f86149ebb14942ce86149eb706846fa4f5983563d5e0d68e4a9eab055c0e84f53873e3d127a8c32d07013d3e2cf85c108363d267a484a29e9b17442a786449b6336c422484ef09ea1854704862c9e97169c38d4f458b3e3bd46d884490e8a3d127a4c6e50dc6197c6d3861509d618b27a3cda708923d1627a862c9e8713442fb4f4189a20c5c2644f3f8dba112a79ec4d10832176a79dce090c2d3ce62a984c89e6f1b2c39e4f358a9e174419d834309913cce2a785d1099e1324798c18509d13cbe05384129e5b06140ba4f2b9c5e1122794c59f1dc93c9e6d683849e4b1cdc2ed8f238d761c8a790c7190e89089e11384b49e3f069c0ff4e9d860e3a7278ec04500c13c6e2d48ed3068617ea78cc075014d3c5e32f87249e2b02fc21f4f1383221392788c59709aa1772787c1a105593c3620d8e759dea39d2785c6ef0db13c2615f82ac9e0f16542108ef50e4a177a782c4e31e0706341414f0187e61b3c36c4eff834e0a9a77ec4d51d03149c7404e9d9d3a373a77dc7451c5e373a696cd2d07da365277ccdf90c2d3bde29686169deb38bc32f87429de70c1c20d839d0b460f12778c04500c53bbe2ab8eed8b961912775c3490e153ba62598ee7878a1b2c3794ee58a561852771c5951db314ac76c8ee19bf2185276fc5310c4d3b762aa8e569b43107c6d04edb880210f276cc3a11daf0d242244ed38b5217e2762c18f09c93a8e1a584489d3b0f1436386d89d2f166421085da9d030c1c2594e71883e176a733c18f09cd396e2e58e158aaa1912703c1970e0d0e0e28583829c070bd41994287850e1bda6ffc6dd0891374620e85da9b9f0d246d546938b4a1a4a6e3c6111ba136d63018dce9b5b009476944398c0610e23a1c6031d010ede30783b68e6f171473347318c1a396a397c51f1c291ca60158dac8e4f0b5c6e34721894e3b1238fc6111d451c763048db48e2b129c74e4713831a3a5a385c6071ce11bd62a08e06834b14d4701416f834a05ba376c2d51bfd1b5e30286d68967129425944bf894e12fa318c6050c61130625384c08dd31cdc376465d8e86197235dc7430de9000638580008cf71c2c33d46b78e161aea34ec6b70d391a2635b86888da31ba436846cb8dd21b2a360c6e90d811c1e38a87068e031c5438946ef8e521c9a34ac7290d291b1e39486c68d731ca437746b58d6a1ae2370c6b50e011af635a86bc8d671b8435946b18dc21ac2340c6e10d0119f6370867c8cb71cc432d467f8e5e19fa2b9c7210ae51c5e38f85728e131c742b9465d8e2e15ca27fc70909fd000632e80008cb7196c0004ed5860e149c1b34e218a76129c71042958c120a5214cc60905310a5e30482968c2b180c30a461b8c06186a31ac6050c691136303844c8893181c224444b8c0e112a227c607089d12d625284b4896f129425b44b9894a12e2748c0271d211b9e29a86e69b5f18446d74e7f8c2239fa72ec5571cb9395e3068e5683d706040f544c580561312711c1a11c4538362ac8e0c9c37152470d4e1d8c1e38726fac6111be937a60158de89bdf05fc6f74175805205d20bbc02902ed05e6014817882fb00a40be433380560cca19bc02b066d0cc60158330865f00ac197433580560cd2324c60d0c91191e30686468c97183432546458c1a1912326c60d0c9905ee014817a82bb00840ae42af8c220aba22bc60f08ad052e257814a860312b41804065804a0192267c4ab099d02a601380a88157009c05540ad804e02b2033c02500cd0186012806080c700940314057803a015a04dc01f0135029e01380a6899b12ac26644cb8956132a264c4ab0991056e010815a82c700840b1415f8042057a0b0c02102c10c3e011830e861b008c186431380460c4a188c02306210c560118314854f184415342a98c22) (ReplayFast.packedGroup 6 0x57a211c08b0da6108a03dc07b1d2143c63108652a1df0cdc0098064a1db02f409e50eb80220182874c37d1de1439e1d384290b560f82023c04703ca01920bbc1e902ee43960088064a1c72b6c2698adc9bd714446f54c47804a07fc1024c2f90c2211416b8836981328c44bcc2d713850aee6168c6718fe08c4617424d988e14cc167857912f2189c87182210b1a06c4309846b08d2040407e82510be630242568313181a2fe460982bb0499438e28881011bd7075c61881d4988f0b3c2998e9318ba30ac623810b00da438c6248c530462144425584af03620224334867b0d6237ac62550e3838631324bcd0e312f23a4e0828bfc92f30b3c8718c53185631744bc8221046208b46248e93189d317607b8bfc92f3438c255897909c2317a4bcd0e3059e042c028853308d612b423483130a2240342c5858d21ca25e40428e1f006200b421f4979886a1424287858d095612bc2bc80b50876101421f8c5918ba00f41458179070209446258375097a25e2872cc2b18b6435a871c5330af20b3c288858d020203f40eb81d5030e30c47b88250a1c301ac04f4b4189ae2b9a4d1c4d31681267e255899f1346135c4d046b18462401a15dc66b0d620aea6f5cdeb02f1437e0208060a01b008400e81d6986312bc81249ab823607fa4d4c9ab135124ee132893a985b4034618822b18594036116822f18d10f7e142900d05150db61ef836d062543760f68204a1b70104032507da0fa157a866c33b21990a3601d803d051943662698af2a1af12ac55b8ab109aa2aca4d5c4d3135543564a78957060e252a749c4af1d25434e26a84d717a92e1e2588c56970b12ac5c384d51709434627e844e9dd312bc0c5815e9bdb149c1838ee8995b32741e18cac98b7315c1e18c5a889711c41d0844a88cb12b418884651bd9433e25683d50621433625584ad08020cca071c4ab006200bc27240df81c6037c70f4e938312057a653c62916ae3a4a650cc4f189208bc6154c439942329c1f68c42a197064414150c98956431e01d803909c9035606c80d50035431629e85b71c1d430e23f847514b9299652d847914c943060a3821ea06702d4819443b816a102419d843aa17f0d6c1c350bd830605e285dc075015e02aa0adc14102b513360c0818f0999405e1d09016a173086c0d582a6a16f133c79684c892170e541c8890aa16b14d40eb44b38b2e12ca2f5c5e30bd61642859c027004a04e2858c0e51c5642b2857c1ad055942b607281ad055d38ae2c78e2a835b145c0d581ad076d3d161cf84811e8942ae2e18e0e9fc716a47f150a986da0f82853c4211ce942961608f76a1471c8c2ef50a18b820e846d8509f9e7618b284ec3a121351cde2538736a137185484ccdf91d45425e2aa84971c9142562dd841f2127185478b85daa1230cb47e9908d082e133c7488185002a05d2847c4870c993c9629f84a709ae3c9235dc6bb0e6538ae22b83611c55423619685d508191a9e2e086a6a11710540728517055d422626c85da9bcb12ac6f250879cf21d347075085a0d612d2841c5db1e4612fa840ce0f09ee0a521dfc6950dde1c6c11a83bf0bbd41fe2ee907d8dde1c4283dc7070e111bce37886da8d831b0437950798416197283bc341061d41d675190738dba1cf430d507183320a527abc58f20a63d5c156506f8b06093a82fd05f0e911ba6374870ea0db136425a906b0bb912ce26c84b2a0d71ba439250699b4e383a833c53d08ea1cbc31650658432023c128506383b207540ab81a30035418626984b2a0bf1c042af505d8b0217f282dc5a1056a185a7d8c6111f6141662cf86148dff39ac0b5869d8dfe1a7413945e58bda17942c85057815601fe03f807d0b2141561a8855920893e5e280850b06e10dbe2728f9709d10dae1b7836b0a31414e10d81ab05593e4e351866a8d7b12f40b6466f8cde027a273c435087e00e47c984e68cef091c04d43898d7a19da1c1c383071141462a7864ca09f139c826c0390879412e01c8204a0930cf419a4eb78aaa3ada823c55705ca192a822c5351f7d410e05e843c9c33147c70c5041807a08120e8c5050a2e074278cc0af1e3140fe0c883430bea13a281ec6fb0e1140ee0408590a07301ac045503180d640c281bc14302bd40d60bf8174a0671024055503196ba40be3388667011540b617a831080c70104031502b8ace15bc814ce0f204f36dc14a500b86b6123422b4dc39d92402c20680a51b8540960c3815e9c33386430a4ff99c8a3fe2811c5b30132094412a90218312057280fc11d1ba939860118e60a03b22cc4af901b919e0acc51d50198082015a7b0c47f1ec1405e2dd841f08e20fca80ac5b31c960f82809c47908fe2ef2808c4eb1c1d360e2388d82a01f1974391500d816e095274fc1ed1d3e36b2805cec90821380e19c8e02a0131bbc3a35007827e0542802c1c302b93a16619823118d92ece5d98e85175139b630881a70ab239b41565001834240047f1500383420aaa800c57d05593ffe1ce8fce9ffb02c40564ffb8112199c3384ff98aa214627fbc5b105820854313850705593fd62318ad29fe7082c7c74fab85c23eaa7f8c1a71f693fbe17081a70dbe160c1574fed8b26186277bc59f1ded3fae15482ab0b0614343234fe98a4e3eda7f3c1a7055d3f961a483669eeb0b847ba4fe38a660b143134fe180f6))) (q (q (ReplayFast.packedGroup 6 0x11cc75851ef8aae47b6172864c9d3b0e7c74e51058632441278ac28d1e2941f62a0907ca3d7053403c51e986320fca8f3c39d1f214796253854506961c1a7e2c4a71f890bbe06782eea3c7033c7c64e2d9c5a478628785908967084c2cf84b2a3bf173c2d682151d963c22716c2171c5947762cf860323b70e748d944b3873a12ca82ec57b20b93c2610a8f08a3b315641c351d7834e475616f82aaa3a708548b451d18b9a13228e7c57d0b0617f28e6c47d1d6136d62a68706896717246da43bd8bb60ef425951cb805200ac26751c98a2e074a8cdc53b2335471e2de820b077d47160b586f49c07380c1c044c18a76135c2dc84c09ff73fec04f51c389ae16e42ee51b3894e46ca755c01700323aaa8e0c35b1ca11ba62d185210dd23a022aec5a3094a0d2429086f10e0e157474051bf810e0f1a8dec0010ce51b063608fe4a2e312948b846cb878a1b2c38b51bb875e16426e8c5991ba1460e2cc9182a35f16648d751b9860e12ca8dbc559070137462dd8dd0a36b00ec01c84e88d671acc33a51b38b8a1c6a347c1dd0d1e130283ec51d09b241f48a751b18d221c040ee855f1f1305947c451af894e16e48b7515b842e456a8d6c54f0ba2132a1dfc599077d0c3619f830ca2b7067c8ad51ab8a0a145c0eb51a982ca132a7c8c5bb1f212cf6290851d1679469e00b80e6a34b020c07351a385be3fc27e7c5bd1f9d46862978706a33f055c0eb519d85ee0d8a7adc2bd1eb53c8e0b58f22a337135c2af519985c2069c1555197835a38ac1565195855e143428b864d2327160422b4fe785c23f9a8c7c39f231d464635f8ed4a0db1474836518f8692113a374c6e90abd463632e86eaa31706341455189867e0c428c3c5410abd46162e684caa2cf0b7c8b351838b7610742ef51818172026a8bfc02b0656006a8bec50b08ad45ee6f781f7030e081a793c50d0a22145c7935179831e081a8bbc39f089d0bfe17f83b89d2337cc7488416a2eb033c1555173819e0aa2791c5b90a76135c2608f230bb9321e64391718e4a45be303839f0e3145b61458252a2d706b471582ae9ca315647285169834e0b7c1574f2b8d4e0e8423f8f2b0e891a6e0cd821302d609bc0ee86910d3541be2ba906e9eab067c7aa5167834e37d2857c0e5215d459627b8e0e93e316dc2e189f0a2c714942ce84b49c5b163c10c8e2d08ad45860108035003e00cc6ec8078a2bf006c015913ea2bb006417e913ea2b7055c0a5515985de0ba48abc0cf22ab0854787515382d63acc8a1505f8a7a147486284d920bd454626a8e6a867b0cf4197514f8b4a136489150258a6a42d481281d4a29711bc322507fa0fe157a344c2b9032e36e476086890e7d3cee79d8e0e9cef171c0b58e772285451e82d8e731f95450e2698e6aa0e308341599070a24709dc2de85dca20b129c88244e78686139a7fcc4ab1ff1370e2498dc29f4b18447d247058c0a1c12289c513228d3d7e28f8f5e847f147c8a140b7816e08fa623c02f188d41d623990749d9718447654ecd80563b32843c5c3210d3da62cf8f68a18716dc8914a65a1862992827c343209d1bfe2e386fea05713cc8154f0d88e23c3274ec5a31d391a2e2a0868aa293084c8a5513f8a9e4522855c53d21553c462dc8f109d2b174489f409381263a52125c189049543ce0c590f2a1f3174c87c44b38a3a12ca6f5c5031bd543a609290e88cef02dc33b47378a8a1cda800c2c5200140160c3900491ab147c46a48e38a3e238a390c5bf0e411c562df87148ddb18243764ddd831a3772816c3392059433e19f90cea0a3174482844c5867213126f7c0211bdd45362ac805f03fd421e16b90870e81452e0cc82d7052945262e890b68e0b129c3828e3ea28f020c02680e69ebf3d7c8555133843244ca8a2ce291c6e034c15651439e7642aa7bbce790e7e186209dc13b007d0b2e1658f76a28311346e2863489e313ac2789028a27f12548284e83831a3a0a89ec1870386081a08fc11f227a156478e513d823e3bc2768c0150155011e03280471da144ee0928ef0a27315641c251378a1a145c1c54f339e66138289ac5cf082d012e026804b0a3144ce10b801aa26300640ae5035828240d27b2c6111ec944be2ab82e50c8d44b610b82191c8944ae7878de703fb035c0698e1e83eb07f428681f483bf15040ef51298aaa155c2a78918a24f1d3431950ad895a0c42830c51d20c13c962e2841d1e4911462c784512159449628f905aa247165484f51218346013a393c19b0e4d447e2478648a05f01ac817511d807204f234fc66f0d3d40ee19791030665020e041903aa23706fc28c4d799af209846b951198bd2178403f41d9867600fa0e7c1cf0a0e076280ac343087d3a5600780090006005480a44259d2a109288bc0bf0515445619e8332a2270d0c21e5111867e10da887c5d3092243f2351c6a30ce940be81790e099b335140808cd8a21b044409e40a980fe02a2885c0b50155442619d832e9fc315543254f938286087a124c249047a1642090c1211fc102367c9808ca20f0bdc18751058e321bdc261424b847a057a11fc09b047e092c2c851038aa2132a7f0c4051fc1056e0bf815aa203048c78e50ff8392080a7f0c0b51fc143f62aa864ca1f70b940ba50f989223ee276ec4911db943de17c8312a1eb07940f88518a1e70d0427446d38032) (ReplayFast.packedGroup 6 0x1ea2a6c19b0a99325686882988c93066415b924f1ce60a52134c2690c92321e22092628c93192413489c3190e2b9469a8c949f230b046fa8507214932566438ae5159a192413489c30b7a166464a8adb094a3d168b78745218a2b7a643cc870c9209a4398c2c70e6134d616d885511fa069c1639174990f2b342eb8c870cad325616382091a69321e3248269192a321c1638d34990f2afc20e85d7077610d44e185bd0b32082410a8955050a09dc64391829a6b0aa40678854992b2b7c324826913861ebc3d685990ba649cc4aa827710aa3a548f68add1e4623f21a3c3472341192669a8a311386192457282d7042616f42cc8f2515be431464a921e9e4b175c32b4efd9cf61d1c38d84f3244d365e2cc8efc80f71754196908d00f6105a69acd35159935b627b82989a6b118c1344649938628c4109864908de414456e88551a6a2afc8f6924111fa2b3456f816b235e492269ac64908de414456e84a71386084c30490d323f919264e188550c922b3469a848f245e3a5447e8add15be0b540b584d71b2e35b46cac18502f5192e0b584c08c930e7c42a89c30426365473e8add235e1b347a286490c96174c2aa8f249e8b270c2de8495092e2afc8f48a9c9b2b21544e182130c122b7c6ca905115ba129c8d784d70dee47f47358abf23da23f26cac9c30426182431b8495092e18ec55f91b3153934d630485d7077610d47c88abe84d31ebc3d68d3504d211bc6ca90b110a93656134846f1a6a2b8c83c8ae5138616f45668f45153a21546ca82db11fa069c02f80cf0556040c09a4d95a0f22b945668855073e2b8c69a85d70ca6270c2de8599192a40440678f8d04162552134cd3515c641e457285d70ca6180c4e185bd0f5e1eb42cc83bb1ea62b3442a80e5211611448058435157e365454e839d083a494470d8cab07ea1d1c134871aa11703942448e2b2115362613b8d889a6b2b8c83c8ae50bae194c4e185bd0b3228c410982d7192a365469a8acd073e404269acae310aa325430180d108c236ec70e8d3515122a741a2852b1dca152479d873b05261c1a808c6030e321c6c3a28739202141e657189c30b32175c93b8abf073a494c518924b08de48dc82888550b062b7425386031fba47dc46389551b7241e4399524ba4f62b3493b8abf083a0e742eb83bb086a2b8c4e185bd0b323bd436687251cbe0fcc42a924b0ba22b7418c8a9d092e49e46c9527ba4a628c43d687af10aa123c85852518d9a197c2cc9250a4a749dc55f839d15c6180c4e185990426494c237905115ba3e3c39c8f5d15b5494e9298acd1386084c93b8abf073a2b8c30185992496174456e8f8f0db21ce43a1524b8bae49dc42a9237092e492a8d9d1cd23661b62929c9c3042649dc55f839d0bae0eec21a8ae30c0616647c8846f20a22b747c792529f23270c109841d073a16f42cc8855091e32946c987170cba1b443918f9124f309842ef52778bae174c91b849510a949d62db8e58a4e716c41608fb089ff14a427f52278c0e18b43a392270e8947f62cc839d23f949c6255926f89c232ca814c2d90a96066c814526d8e361b6422443bd89b212942db86050b321d243a386f10dde0ef438d526b80be1564728851703f549a66e486eaa4cf148493052658b620b34313526388c62b32930c46b151146ce1ce85991e8246cc56e454d8a9a0d1c3814db5869636d292fc6470c92155424d525d8a1a0752808d0110c2936562eb83bb086a194c55f841d1b29496e26a87209e7b3f4c79e908ca4b311fc44052579e821b6292acee11d612f4e26c8bd2a497175c9258f249e8316ec20e839d0d9e1bbc1f98f411ba1494e39c92519dca1184544524f856e3bda38ec2b50e39416e1068f8720b53c962cc8adf157e2b747928a9ca49b1474383524b8cb239f20bbc18102ed238e4718614a4931bdc260497792ee25a2923c0db1e1d44160b58547220937862e9912f1bc149160a18590a48349047db52439bc2484c920c0d1247d0f2e29383caa437486c909829f247f142c91a497793320e3c4bb523d8ba616426f0d21b1bc2484a120c2410b2148ee32c8644a47303e422b52378cb2192291ac3af090e115a919c0db1b7548c6010801f04a948be2ab8fb6a11f122c87e4fb78ba6423a1e5c275060e166435c86c71f6e3a040a685d900f2021c1e54705865a17542a890b6826f150c38240ed81da04da713ce271b9d48b636e8dcea45703948b4522989023ac2913c71b1c5e3e82911c6052445489623f8f52a103152c7075069a0d21cca355c6ab2101488e81585730e3639e4840c7472101488671f91af0e8940ae27d902aa43f45bc3a24f77826e04cc02280648e3b3ddc38e486f9136222c240886e9cab18342ab8e54a43b036c7c6521b8ba6121c3244ddf8c1a155c6ef52198916385290bc3bf0e714856067849aa427121c72b5195891e0b8c0729194a42318fc157520f8ba612547245201842a0afc900520d86a20dc28a2c2c9042a068489581a502ae4512905c12f0c7e04c27fdc06b1ff548261729207892e43f28f4c41d23d148168bf90b69ecf0b147b35203833a0692900c2e11dfd41e62de9078a3ff153c26451fd8b76403c6e84fbf8a6609347df51fb867e0c528ded1bd014147b62e9855723d947e624b9050a3db12548f651f785c6478a8fac5d3081947ce1718e7ea3e3)) (q (ReplayFast.packedGroup 6 0x1d24304846308d22ab413888c115062abc23a839b0ada0e840cc852f069208dc427901115561c1c54b84190926150c8468ab284e32ab45418423155d059e2eb86290116059c0b4c5330cae49920b3c16701161d1471781690ac616642cd846b12ca118c4be842312fd05a613884410bae0a140b387470dde1a643a282d70c5216f41098609051e05a47e6922122de09dc89184a5190209bc8c184d115822b9c1748165207905a6377816884e3059c3a386ef0b7a09c4556895304ee177c2108acc84e3118c0454169929e2ac48a78ab482cf11a4045c1670116165410985bd05ae1d1432f816924a605b67ae8ab082d31d1432f81691eba2b3a0b4c4610b2a1d1432f8ee51eba2a2a0b3c08b0b2a0b5c2de821302ce3bec92584671515059e045924b08ba2b3a063c65f1eb9022e063808b079616f4109860915922ae41d0847f0b323bf20a9c2f5061d031e57183cb01162b243a28e2f1dd6119c549408b8116199c04583cb17322ae2045cae30776022c1e583a7018e2bb423a87470e96198437787490de205b42cb8152818f1d141e583bb011602642eb86290ca611d41f182130b7a0b5c3a386991c5e0a3c138816908ce0ba44838a931a361c9c76b806b018e0e8c0b341698e8e1a6416b82130b7a09bc0b282710e8a0f2c23a83e30d5238bc377846715260b2c76b80c7018a158c1d180a10bba19c4268865b207a05a457a408b8bae18a432983cb08ea0f8c16b8285068e257c314828f05d61d1435487470dde1a6434a82d70b7a084c30482770b3641c46c58c8b0e36049c1d183a51a66031c04543cb95ae0f2c22e866784d22e5a1e5c3cb15ae117427bc5d70c52194c56484f7157112de08e89aa87972bb456b860904261d1c2cb85bd094a1c6c1cd87490d7e11741e5848901a2118422b834515723b5454943cb8bae18a4329816d05ae0a3c175834708c2165c3a386ef0b7a2ae421085df07962a4a1a3c5d7050a36244af42378a920d1a0a9c09904ea47ac8088fcf083212dc1818f8a811716f413b827104de028433a86710cce022c11b816702a540462de85db1f9e177a6b6d01107363e9c30a846f0e66115c6d38dc91ad93f3e2ec84a29adb383c0618d6c9f7f11d47d34efb8a56110e7d38ee52022110c3998da71b923f3a5ccc5bd0b321d025c5c6090a96066c383474d872a1d342358b2496bb124c84649638b36448a0b3c5bd04de09c40b391bc90fb18240cc85230e0d1d3616b905e8e83084c3048475073e3bf2355c59721111a061c88395161519f61ca89628cd7182c7df44f7990e10842cc85bd0bae084c30483e308f20e7421a92491cf50ef677d863485970a6427b84fd228108ce29982ca82db0ac40b6867d077a08cc340895e877b0ac43a0867d02da0ef42eb81992292421c73c85390a8615243a68e7b08de11e423a8b5d10fa2b5a119c2b105ae084c2de86ab0dde1a6434a9029077a09dc2cd8235046609c413781530cd640e20a9c13f02a521f61ad887d075248e243ecb99171621f45b0c32d21a12d7623a8b5308ba2d823a0c2b102da19f457146818592233a33ec5bd0b2a13c2211c4751dad05b60b6859b077a0b341f3c469129d05b623482b105ae084c2de86ab0dde1a6434a9029084609dc11a823307ce177c138826f027e107c3a08b5d0cea054e340867d02da3c440a9474185620ef40cc90870a7a2ad2211c2cd077a253a1f3c2b10b7a0b5c10992230d561bbc34c8695077a09dc11a85df04e201ac1f38422877b40ac15885990e820b5c1098afb077a2bb2815c2cd0b320ac416b85bd0426488c815839f08c6254a882c32d082d3f364a98957073e3f324bdc54912f542060cc90808e8316f4278c21305ae13c430b874124ed420629e9086a07b17542a984ca864b1754192840c838b06e40e285189f9f459414c4f45894e40f473546cb894a0c1c36547278a961c9a643c9c304d309a47a29105190e2b341cf8ae50c0a464c9308f450b7a09a42cc8adb10aa129416f88fd21021d1c7e78955019e3fda643cc87232548fe91f9212a32749448c98ae4a4c33d1413491051e49464e7a28269220b0b8c42a4f459e8a09a442a82e511fa2b6c8828adf0a8228c40cd9193159a0e7c93382130c1216f42cc84a520f60d24930519388c6441642a92791e8a16f4134859905ca23f48828acd15b62b8c1cf8a31042618242de85992365441651882130c12490c24780d1157e3d348c9839d15ba441454e52798bae19627a2ca3124f22b9456d84a5042616f413482d30b32118c7a28acca4f32b94928c2690b324944571527789e23cea929c39f20211d0639984f71b921d02928c2d320f22b7a345c4d702d61a2a927c19b20d13efe2ac8fbe9f4712ac7d1524b9c123d7244ac4d71129464e245835b23264862834c61d0529404680884ed09e641a430a52498e8e32ac38d423f8a7a08fa8d4c54f0ba246a2920c695046548be1098648a43f45fc26751fd8556143490751e99f42471e28f8614a36712947c38f5ca35f0c9c180508185b642027d1c3af1f4540ae13b82d7042616dc30486ab2056471a1dec3bd218946860cc9086973b0e7c1ce8b9c80f70ebc242807b1b753e8639c87330e361b547d050d39dca382470d50d18baa12241d78417081a1324852c0a320293a363768e8d1cd541e629e8f5e9a6b0ebc2428dbb01a2) (ReplayFast.packedGroup 6 0x112439c834d0d8e0f141e3806d0cce0c22469d0390aea421c577854f0b2643147a0873911a5431656090a1890e4222469cf291f32234a848c5512121234e2be924708c2234a849c327082d42262be857b057e036c156851708ad417e82f8a32a10f321c57385932072108435d8ae8a0d7031451a505f818a271235dc5b90a3e135c84944c18a3e130435d8614a07b1524240862ca07316c4576502b8b5617ea814cdcf0de62e62808c59f084216dc7a4500f8aaa0e027fbc38106760cca7f4c5cf0bf93f6e07e83e09dc314ac2b485611dc23b5a7e8ce131fb618c436e85690845012e02591a49f9f01140734fcd8a7a3caa7b5c5cb0c9e3852792c4971cb50d3e23c85c11cb100061a6834f00013c5e068900a9e0f11fc76c4efd8b6e18b20a4c149043d3bee23a8f529dab082c2d387189d5311d47134e8181a236ea736c6331dea1d12735c0bd007e0cec1c14dd1874e10a42084dcb86aa48d2699c5cb0c99258e1618c8a8cf3033c8b444f7972e0c1c3604287850e39aa064c833147a03240678860819303245818833147a16f4234846b15762b942cc84211e4a118c56c839f0c0e3fdc4b0820b09ed0f2e6dc88d08193258c1e58a95071a2b92000c0010cf20322645c1a7019e47521e5c3cb08c22b621e5c3cb11a216545728f990e661b544b191f11b2d0f2e4b18373106628f42de81a108c22b642338ae5157611cc78383cb1a663c22640cdb90572053c920873885df3f741778f0e92c72aa42ca8833147a16f44b18a951dca1cec39c86f10dde2bf46408c8b04ea372c55d91b915dd322e57e85950bba470c2688af71fa6322c5654c818b2a16f41e585dd0bbe470c2688af719023742712caf71ba33f4c5654dcb857e02642d98f6e92c72aa42ca8dcb074a258a6e5c6150a3e2bf24b1c595106628f42de873b0e721bc437d86ef12c617744b08275057e372c2838f0915de458c0a680f300f1372e4198a3d12c6258415f83510c221f143e18dcb034e156473681fd0a31372e4198a3d0c2224247358af71bca06ac3828acb1ba2365e2338aba9b17069c7b54d89874211f47514d6da2c63a6c7ae4d3395b2030c5728aa908e60d2c22686dd0e7a3d745774d1b86921c1a645c5950bbe320620f8ae497d70ad44b048339066022c2338ae515fa0e5454a4be788ea42825ccc5a31fd12e5e2d18e80967b147c59e4b75891a47025b0c5291fa1092e0a1824a9357184471242258b360892419c0c501162aea329c049233914be16a882c879709dc4b042698ba247fa062c3cb073a0e7c0628abd04d2118454284a9872a2b121e5c3cb12fe184c06283bb0bae10d42548659195512a62cc83cb0b7a182410991b30e361ce425443cb92fe16642de82130c1226ac134852f15f60f2c576452f906611ac231852f094a129c5458acf15ce11c4775854f0ba2495a297c5bd0426194c238852e935703145628ac904d20e542358a8492ff10846434965873e0e745d34833818a166404585bd042618245658afd073a10741e58aee8e9b19c4546838d154119c63388f5c8e4f0b5441946b5806a008400f8033051601e2062c0c50d6a0a3c92185d708c61962372c4d51b2e41ac74b407b8aa201ea338c4d50ce11b6602f8dca8d6b022c430808b15fa03141d780d1201609a41c88aa88d5339cc32d46719e2e3a5a1b2c46b150d0316062836515a6175c13486710cb23b7433ac391153519c6062836508d619b61ca8a868ca718242cc8ad308420f2c567452f8b7a1664210821322de1b94392901086cb16642de839f0c12084c1b291b30c26175c25487391f423e3c23782690cb211cc76e8f4d154112a630a844f8a3e2ba21b2c2690b7a16641cf85d7042618242278afb10be196424a91ed1e9a241c1b28af4889f16f4109860908d6113c2528ae9072a2a2a227c421073e16648b7871b0e4a1b6474b91f109a2113c5748a9f09ae3f4c573444f8b321b2c26c8a8e888709dc472436589ae3d12062c08b15b2110c2cc83bb011616f41098609073e09a4210852f08da0d9432984ed09f212a458190590e721ccc36386ef0daa0f1c1e285df089e0c2413b80c50ccf1ad433680888ca7182410985bd01161084297839f0b321974399865320b2147c5f44653811616f410986528cb7084c75446538b322fd45f591710d5514be1cf8599094a46cc8b78bf50e4a1aaa27bcaef0d962a52221c08b15b209a404585bd04261824235859908863a5c392916f094a2fa41ca8b3e88870e7c21084d108862fa459f84d7071a2f9c7e98b748887166426c86cb168d0f2e252900f0d550e9657784d915f90e8e0cd829482cf1754882408b82ce0b5c0458e7b218a0d1e56f847515a50bae5578475155909c654d84751539059e23182d70b7a022c862821302ce1664175827124a62b4a138c2eb011609c2175c2eb02ce166416b85bd0116383c2a484eb218a084c6b6835b15450bae16b85bd0116383c2a48aa71c7e2bd40b383bb0a72175c27b807b96c201ea138ce7b046f2b8c23a8ad682cf0b5c04590c502ce16f4707854909d639ec109823715a611d413882cb88ce2aba138c47515c6110c544423788ba2ae454b835b1ad9059e2ca8afa8117059c2cc856301161d14717846b08c611a413841678116059c1348b9908c61d345694167811611ac0b387470e9619843a28e2f0dde)))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c26a85db083221e48a88aab23da23da43cc9ed23da125447791f5062e36923a1c9f100da15347ae873b143614943018237094a16b42d9857b069b2aac55991ed069a23dc44c8a968a9b37142d98a2b00f627c43a1806d0a4a12942d98879152e2ab42308a831f021534399491fa2fa193243cca1b046e16cc2ba88f7114a2ab23a1c743046e16b42d885b30aea2f3c5c84743972a1d0c4f8807b00da136429282370b5a16c42d985930aea425448f920910f1247e4f8807b172a01b426c85250722164c84a82370e8616cc5a491ed10d921e648f88788e8716cc3a18aae923f196476e474393e201b47ae85930b6616c4036807b1b8a27c4582874309b208dc2d685750e721bbc6da8b811222247c490c55524751d0e1c885250c0612945c78a550e862482582c4610b662c141c78391162d2c162d98b051ce20e545a54e71846e16b42d88575179d2c1611b85ad0b6216cc2ba8461160a2f3e32c92188e8722643a149e59ce635922a2cf4d13c90a962dd83190a8a2f3a0d6c2a50359371611b91f71435247e48f8491122136d62dd8e709b4b151c25f454d8c121532338c5b90ce136060848370976b2ed45cb423780f608dc6b1c0c9139d2fc66c084b11ac52f9606289b896d716cc5418b6b00f626e40628a2697b716c45494b6b8b622dac5494b8189b2150470c4b6b846e2a540368b8117b62f94828846f1eba1ccc36a8b6b1f752fbe2bd8575092242425edcbdb17cb0b8c42543f787ee134418b826897b748745434b818b662a0a5b5c0c31f1908de5ed8b6b0af63c5c11b4b6b97022dac03d85b700da16c4643897f08f62a9c29290590e721bbc3558aa2975b0b645d64bdb846e2dac237807b106e022c844884494db1cec39c86fb0dde496c12f8f10846f08dc5ed8852941729b40458a0a846f2f6c03d8237011627025efc3071e523cdc7b44bcf89aa420a11bcb8116d601ec5e78a2f234608dc47d8bdb80f62e045b58bcf88ea321a5ddd1b9176b3a6c794423797022dac03d806d0b62321c23a8bb5136a08da5dac7331b4e391c4e04bad85b626c25cdcda71c8d2e064f88b810b6623dc03685b32496391c4de4b8180f616cc5c0808b13792e062d98a2b2346213a5b5cb8100f62dac03685b31eba1ccc6d3927515692e562d98aae970301ec5b59011190d2dee36a8f4696d716c403d85b3157201b44bf8a1315f52cce8f88a7f9b8a40f2510c5b110bd286e2d9884e942716dc93a90090d5527c62d985b115710d36249834c936b149482c44f1856e13c2455c0db08ad229624791ee9133066c6da48879eba1ce4363839f060e3db425083c48d833be475846a5890a4222350c39d0d410f261cf830707911a8620d83c486cf0d2429383071b9e1b6c35f836684cf0c1c3608b98823f19ec350407b8b6616b455b82670b5a2b5423088ab136a1a942d6889908f201ec5da8b7b1d02229203dc11f00da149444c90590e761bc435285ad136a11e4455846f00f60e54588407b80da16b42bd835b08ae0344443886b00f62e5c451c4d31145226645589b508de16b42bd8b6b06b6115c068889891571a944da847b0b5a2f7c1c784610b5a2cca08fc9b50b5a16c45f2806d0b5a16c45f88267179e11bc352857b08f211ec4558bbb1702402c03d8f3d06b603945f78a7f023e1d2471f82d71441047e2bd85750df61c5418b8381082e047c1c149b58b6226d42d68afe93cb13846d249b580da26d428e90590d4a26d429e87331b4e18b42e185ad139501ee2d685b300f5099e35285ad0b6627941338b9b17be3bec2e18a1a84cf1a942d689e500da149430285b30b2615ec4f8846f08ea120423f889916d62e545d6839f069a3d745ed873b0b7e390c37d91b31c42099c50949f1a0721a942d689e500da16cc7ae87331b4e27c472c503993ca1a942d68f531e83170c4e547418b861d0279ec4d109a63f4c5f74e158b82489252fc53d0c65077e0cb81de8d4b1a942d6885c94a3196436f49f788c228224f2c5ad0b622bfa4dac5ad15f1227e1098f8e8d4b16b43528b008e871cec7ae46a580da16b42d885b30b2615d432c912f0d4a1b843a18b7b17362fc45ef888388e60e7c438c52521351d0e2ba86e100da16b42d885b30b26147455b8aff15c22a94333c39f0ccd1b8624b8e148d4b196457f8af91eba1cec37d8ad5091e3d344e58af322862412333c4732135136e19490b680db16b40368aea889f170c278406d8b662ac481c85ad0b6615f4843806d0b6e321c77d8ae90a3e416439c87330dde369c1a78e59072211bc438844f159e48ac333807b0e85113e47f903900da152c2db84db1c1e1d1432f844f20b1136e036854b190e108481c85b7210e12ec110859305a60b6416d88830c5a1d1c3a286ef0cbe3a5c2ef90590a3e136c13c86e10d49220e03685b72072321c77d846f136a1c9432f90590a3e227c5678883146526d6643806d08f211ec23785b720723bec8438871136a2b3c441c7b30f6242c2438c8711106164c2bd8f3c91a70d6c22b406d80da321a464c51f20b11d0e52880c513c9199e52f80c513ed0d367e98b5d214a059a036d05f207201b439990591f920ac4794908715de146c2ba854f239616c42be916115164514464406d80da11bc57790870b5a16c4184c6591e9901b636a88d3084240e41108593159e0e7c3a18fbb1b9e) (ReplayFast.packedGroup 6 0x11422a1c0e51b76150c3fb87f90562465a241c48308f211ec2ad8e47124636ec48d455b93f636ec4f444839266391c508445181ca183c228854316d2120c5d58fed1f45150e072900b0752236a228cd6508f211ec7e4845116b22e241d4900a88a336ec5b841ad81ca11bc3f581ad08ae0d542a184510fbe11ec40a45438fd612ee3ee847b102511468cb916b05620b4c71f87450cbe186430d85a10a56235415e896e835b1fac25d858f075e0ea4915855b08a2150c0d6859f169e120c5c445438ff2120c3ef44518fee120c3ee41ad88de03942c7876105620ebc2c587eb0a8616fc3078451035a0b4c79d851b0a5614641aa8b0f09062c6a3b0c2ad055206841698e430a5a1d843af91968fd70394237900b0b1e0ea45b1847916d60b4c71f87450cbe236c15882ad03421fac2cf88e28fd71fb43f5919691b7186430d8f950b3e14b48aa88da96d7039480590b3102611425b1c0e520160ea42c78dbb0fee1fe45c490af08a2167c15882d31c8218625a5c8ab14fa29c423c847b14c221247408a52915722ac42d82e3146d2d0e0688e1c8c47465c7158623144122ae5a18a371156036c53d48ab9156225c23b8884915721d423790fd06b616044554b4388de28dc48fc0e5232a160c2c7891e8f4f43d46d647a58f4a1e9c01f41d980560762582c5a30d9529ee91a850b1f6d06ce3a486870a52066415981b28d3b1a7426141dd8a8e077252ac6d50ada3a8a528c35123b1292610685a120d1288630791e108ad2876036860f075e121c2e98e2d246927c61cf8f4a93db12ac2ea832d0aa2059c2c884cf00fe4302421c35d00b60e2a3a6c4a52499187625285251c66359214bc61d052d1d0e22387068e6b2e6c399462f8c5e1cd42b290268e6b383c2b0862e8deb0b5c85546e5859a093a352c51f0c2d13fe2528609033213fa19ec4cf09960bec19e41dd85aa196c0b58ea503b919c628f91468b6701b481a81750306093a2d8c18b02b906ae10d81ab055d0f7e0c183de8b5b01b412a825103123dc22a6c5c1213d0fce1d083c588fe17046d843898a6a37921a6c60f23750c760368021003e094a182c0cf1e1108de5ab8b62818f01b401a8021003e00cc8b6407ba0d6271a037c5410a3e185439d86910dea3e2470c406d8b2601b403d85b3069a16ec1ce841d046e181c0638f5d23661ce439986c70d9e1bbc36a83c5078e177c2ed91cd060a01bc26a82a508e2321a152c3f31cbe0c7412e8389013d031e0638a20846f0a942a6807b069a16cc20e80c700da16c411b84610b5a2dac5ef88428b5b01ec1a685b3083a0e7403685b10b2616b45ed8ded09aa2bd22d6c41d0b7614945ef86150e721bbc2ed84d5151908de23085ad00f60d3406280c700da16c411b8743190d08de11b848b0b6601ec2dd834d00da16c46439089146a19c43728a488b5b01ec1a685b3083a08dc03685b10af611845b58bdf154e122c1ad845701b623ba2a6c0c710a50fde2dd85df0bb609741fb42a580da01ec1a685b3083a16b42c98bdf054a031c2a645ad8b2601b403d834d0b66107415285b115f60e3c4f685b116d62d0a063c0c700f60d342d9823700da15d42d686a5212e321c39a847113e11a962d680c70b660d3403d806d190e1cd42388477153516b603d834d190e031c03d85b3069a107411b806d0b5a16c42c985750cb21b844908b7d0d4a2f2c3a684730a9e495a490c391154d1d365be91f117951cd620e873513691b7e33084a28d4b2fb41528b7c818f08dc352854f069a16cc1ce807b0b76107403685b10b26118450d85db1bda1c940638a928d4b08dc24785ad0b6215d491d45b3869a08dc03d806d0b5a16c42ba8921190e28743388a55018a16cc5288309146916ce2d98921046e1a946e584870dbe076c2d685b10aea48dc06d82e68d4b248411b85b300f60d346438a55018a1b7c0ed86a517de2dac3a6838d14511d3649090a1046d1a96036807b069a28746438a55018a16f43388a350d4a1d322d9c85300f601b41a68c87143a26d439986d5046e16b42d8857523e2429c23785b294ab20dc036807b069a287449082370b5a16c46438671138e0c2624a83088d4b1a944904a51892a294250ec921046e16b42d885751442125450e8a5185c648da50ec34d00f616c44774a1b89b2135457849ed88c22b5a490c851046e47dc1a6887700f5220e50e89c890ef286c51646df93da21dc1a6823700f615d4441892313f61b7c0628a60910701ec1a68c871206220c06289c8910708dc76e834d00f601b42d885930aea1b7c6f0892114a6220c5344a1d818a28da50dc0c5137d27c64e080c5145d27b62d685b10cb1248650e80c514f521de1a6823700f616b42d8857510ee241c52888ef947603144e6487780f60d3443b8391190d21de43b807b00da13641a682370b5a16c42ba8c87136a19c439c91290dde3a5c2de89c10cb2486490989e090ef16c42d6865900f60d34643806d069a01ec11b85750ce20e44894914b214d21ce51a819b120115362a6846110a51d0e43b867110e516ce490884c8a9b2dac434434d9b8a16cc51589f100da01ec2a68f5d0e76286c2928603046e12942d685b30af61d0c2dc85bb06991d0e4f8806d00f62e542a68f5d0e7a19843a1847110f3107c251474393e201b403d8f5d0e721bbc39d86fb143608dc2d985930af6)) (q (ReplayFast.packedGroup 6 0x21413680f50cde314c332877c8197009425684af0046010400d858b0b1a436c0308c350196021261ac5090a1e12ac09580a51c0530b62578bfd200a3132606c58b0b1a044c0868084972b00942c5858d027a2e540898084935312ac4d4899e97eb12b463c4b95819604f2437c37308f621ba070c37308f6329a065c0cb01c10c3e256830e972312ac7624b89982630542508ca696ab2d5465343e998862e241f483eb187d2e2664f83f118812dae19d8bce969f15fc2c580270056104a456c0251f3520a60c081e91c691e6e0f691008efb08c404446e5981a040462b45b1822604f2232c1030c4d0e962c6857903820944618431d89561382070c0cd1c3d02be288850318e9029e26a84d315f1002643080a716062bbc29280af12c2002451e8afd224a1c343be400980120b4c288858d1bf502be4e7800905a61194288858d063a02bc16a8861147a1f1407082ae815f2424053800905a6142428884ab015e374c0fb8655074902be232858d0af22e4412940a7939e002416984650afe14242888579049a16c40538a3d05aa2c0448485f9015e45e40fb40a7895e093400482d30b623e440b08579139e11942bf8b01014e17e4268879a8b6316c437282c714791b9600482d30a2216341538a3c8b6316c400489cf05aa093416984650a1214442c68579121245ec372479b98ce31b412f80af18c916c612684af02c223444b080a7056630d2004c9cf0b6200245778b030a4a0ac46b2873b0e022bf43bec4ab15ee2dac62243a588ca12ac3b184e107491d8e2bf84ab0af22d3c2fc46cb895612bc0c081788b6300241668009058e0024310824d08ca15fc4b08a3d15de2c044688c6909a23b4a057c4ab095e026e0c2817880132e24004809b1919029e4b08b9515dd026e232858d0af202bc61d80a704a2026c78c40a7814e2582057c46518fe12ac2578265015d029e25584af014e02be638817d03e63082053c46518fe09dc11084af04ca30ec2d880a7007202bc0af8c2c8b6308842328c7f0afe12ac25784ad0af201d46168ee902be324c01e84bd191e0ccc5e780a50bfa22b2053c0a701370454629400988ca16c43658009005a002c3be82bb013611a441482b9056a1d8c3cd46cb8b621b2c12687c312c223441598bab14791b2e5fa8b028b632e242e384650b1a12bc2bc824f029a1f1457786cb09a216c41268b030a4a458c35c8afd0e22311629d855e8d972c0457784650b1a15e4128831d0afe17e42fe84191756026451e8abb0c12084c2d1865508d6118c54a8ad9073e1b2a61ccc39188a12f461f4c3d990631cc1328c3c8d37171c2a382d50d352d8e01d803d051526161d085c91f0d11965b1898508ca00ec01e8283049a163425784ad059a11ac811831288cb26142328b62861f0ce4187902c993312b422e846106252e4e5c98cb298f342b4187c467061d31ae64c84b118d530ce6068c1307862fe25c9cc79097a328a4c2c4af130a06240ae824d16c72e4c5b1865519652d8e5b58afc930b2bf45b58dcb16c632745c98c9b0cae17cc6548985020a305a4c2cc930b1a15e412a8e8518660f0c4c24dcb96c6358e3108654993b11a432a4c5b98b630aa637ccb3193a12c46374b87970e317a5b1cb93196632745b18c6e81c303740708e1e9603358c58047638a22163428182ad01e21d8a5d5c5110b1a2eaa6e2c1191ba932b651e82d5139d2e4e65685f117262bf2656c4ab0322375a634cb6124d241c25acc4af16b130d63108c688ecb32b461a476383ae1d943b181fc9b4b2d8435c87391b7131d602881d697eb25843e185090a1e16342818beb057228f489588d097df22cc5814bed855e0b425edc30307c12f3e25584ad08120cca5e5cc65096231d25e4c1fd055d2ede7d482d0975707f41564b87970e31225d0c34306dd2e6e01b80310afe162c2c685850af203f40778ec6972b053c4684b9395ca143c28184ab1e260d046308395152a04041b84b91820e093a5c7c57f0b1616342c28579022a043c7634b8989562bda08fc27b023e401a5c0c33f21592dae2558b6b15dd2df62388ad896e311c45e44b6b89a62bda5b1c4b115dd070625781c116b3061c0ae43a599660e945804b4f8bf60d0c7624b4b8686139258dc06d24623ec2587c34906962a02491c51f1b79246e6438ae091c737e47e448db8b6e11d42cc897f16f6428a455c97f0bbd229e21485f6912f0e847b048158b2a1aea3f5c5d3075e150a3efce2f0cbe3ebc76b47618a923bf2311c54f0ba2472a2adc33b070112ee4e682d5120d120e19d90330812005c1974415882a11e423f8bbe882b2eac23a8ba0835b22ac5a581ad082a120c25d8bb708f22f8225dc2c701b611bc25d84790fee1fe48cb44bb902620548cb4415882a120e2318bf4882b120c1ad841510b5120e1d784bb08de120c0728aa308f6204c40a8be11726188c64385cf15f112ee25d80e52016116c5f0847b16f912ee22d88a68907225c23d8874835b2d2c45581ad0976120a2a1c0270056105a25dcafd112e11ec9198874890722ac0d68afd110a11e444b44518b063a420d6c8ab15fa2d2c072846f035a42cc85884510fee36ec25d445188de039485990b108f2204a0d6cb4b11560b7c0d680e508de2bc424187450cbe150c409881508a1150e072846f08f211ec2a187df0fba114671591970562) (ReplayFast.packedGroup 6 0x3b9444b87330fe2369c1d383e10aea000c4078e3f14da1e1a001c03300060cb45ae8f2e8b5f01cc00f8023069216dc40c85af07c20e6c2c783a70fe211fc22486dd0e9618c4169878701161d7c3cb45dd803e008c1a485491c623cac40c87f10b5e1802179c5dd05e60e3423487e28bbb0bcc03984750f621b942db8033003e008c01b87550bba0b4c31887490e8e1d1437886ef1c5e108c1cd87d509a2135433783e10ea610f2337c5af0f7d17763aa82f30f621b942cb80730b6e007c01187610f9e13443eb872d0bb6177420c877b07c201b42d7866e8ef701cc1d387948e5b01cc23a86e50b6e1ec400f80230e561c8c39686f116f619845b0839b0ef60f8420c84a28faf3bac7858db48f9f1d5403986e508ea0bcc2db87d708462dec36e86e30e9639a43da88790f9d1f5e03986e50b6e1ec41cd83a10f9e1f5c3ed8e690f691f6e3a487470de21bbc3ea47d78dca1ec426a87b48fab165c00f802316c2176c20c83e10ef701b42d7877a8f9f01cc7e987958f2a022c3c247618ec2069c039847506921ec437285970b6e00cc00f8023006e1d1c3a286ef1c5e108c226839b01860abc2be83e1083210f42ed84d109aa1d4a3b0c75505e601cc23a87b10dca165c2db8033003e008c01b8e690f6a1d7c2be858f042a0f8420c843d1fa613442ed872b0de22d843b6475f9dfe0b1c3df4755872a0bcc3af833710450bce03984750f621b942cb85b7006a00dc7188ed91c26419c73487dd09d20bca3a9cfd30f691b962338ae10f9e0e5457c46bb88ea49d235bc47b0ec10fd623d8549213d0bce3fb8fd315e10a9640284d9100504362528e8e80e704343e180730d6e0a94904874e854b00cc00f8023006e15d437240738d6e01cc40b87e107222be2039c4690f7e1654152858108ba0bcc03987d885e70a942c0845d05e611bc8f786bb0eb10bce23487bf0b2a0a941d3845d05e611a43df845d054a16542c08072854b0a9435b8033003e008c01b83e1087a47b43aa8759071a119c3a942a588ba11a43df86b70aea164c3a791ed23de11bc17980730ff61f8440f82a510110bce3f887ff0fb22034152c3a110e101ce3a791ef08de47b403987db07222072039c603094a3d7439c87330d9e1bbc36a88270faa1f5c20f85bb074236d480b870b07ea177c38d84d505e601cc15248278a4a1ea484e87aa8d6f172c3a792090f421adc3d6477d8a3e41d23abc51f0c351b962c085d3087a0f8233fcd3b0462353a086c10d0cfe1f0a35ec0f91b7519fe33f874e8d7711cc3ab467f8b9644bc90491ef114a193c237831b0cfe1e8435bc3910f7119fe3ff87d9102620642cf851f24a919ce02f9137229904363de810d06361e3c062877e8b7316e426b8e96821b043418dc037006600d43d2410d821a0b1c3e180f90cb23fba086c7c305c23fc40d382a70556393c2c180db08de0c6c48d877f0f561db408687bc863719cc18d87be8ce7155c0028035006e081c27481fb03ee43a426481788cdf1e343bd8277104d199615e8eac897b12f43ff847b0fad0cc61988416897b11d424087d886fb25fc35d436d860e36ca19bc2cf06370674299900c861f00a401285170a1607fa0a9c33902a5037606e821d22d10bc60f4820482a3171c7a2410d84ee3e0a050c0a1020a028407b80a10b161634042810d183e0404050410d803a12bc25688ac81c331dc1328c8881432ff407080a102362fda050c0e10142303c5fd8bfd0afe1424287858b095612b40868411027e0cec198838700562ff425784ad0232303402d805f1816006c01a8e35180209b43bf410d982a15fc284850f0b1a161425584ad0af20cdc76683871ca200f419d81191c6a304c6058c0107d6128413689f481c32ff407e80a1181e12ac25680e1182a04340a88336821b01a418180a1181e038460a90cd18662fe40868bfa82a30df45fb410d87c640c2070c0a1181e2fec5fe857f0b1611bc07090ed082103865fc806b00d20c0c2bf858b0b1a161425584ad0af244547668c17067630cc60983e107d60542050cbfb0afe162c18b813f17f201ac187846f082e03840868bf707e201a41788ef106e60282086c0e107e211bc03482f10afe162c2c6857914420284440847310fd03861f8846f00d20bc45fe857f0a12162c2c6857901422fdc08c810d0c9a28840708008861f04fc5fe8c1517ee046c601882918020c3c5fc8bfb00d20c0c2c5858d0af202ec05e83a5180a30cc1f08bff04a608bc49d430f827a2ff20a8cb85084904fe07e8bfc81eb01a41818c6b097a2f2a050c0a10ce61adc18d40cb92362aba034c0690dca433c06580ef020203f464c8bf500760ce407a40a78956267c4d480a709b2269a07ac025004615fc284858b0a2212bc2568b95027a006c08c811302363af4209864d17120022065c0690dca008c2bf85090a1e14442c680ef0202040c64c8bf5061e30740278c21055a00c401d8b9b184a0e1470f813d022a045c0528c23184e19341488b5706ea2932034c6e5183e01a41a08b91189901a603484ad06da2ff2034cbfd004a12b425780230082006c0348c2b18be30b4624858b0af231344148c4b027e032c0ed81ed01ea19bc04486650cd219fc33d86bd02a231640d88339205a2f3c85490188cdf30ac62482311942377462940f598aa31244148c4b00d230ac2c5858d186e))) (q (q (ReplayFast.packedGroup 6 0x1e1e10a8b1a8f0b0ad4524461d8c061872228c58f08a11e0e23a8fd08eff181c44c477b8b4232023acc59f24a91b062cf86c08ccf167c33347538b3a1d6228ac5150ea50cde24983368eeb18446c547718c5221ba19ec50b06790f262d183c889ef149c27b42678a4e099a260c59509811db623c8f4e806f0d7401b403380da00ca3b4c2e3123d1d9e1d891ae8ec301b47b7475f80da3d923aec06d20c9093e036824e84ab01b412a425180da09423adc4870fd51d6630191b28eab181c7d047538a0e3c9a3a7c53b22a51c762d0871c8abb181c2ae47358b2e41b2289c50f0a251cb60148c468e4711d46d8472180060d0c0c78e88811301ac04446f390be211415b882a857b000c8aa82bd00da026406b8dc102ae392a370c7351dc91ace001851117911a262808505070919960158027075e44d22ecc02d027915ce6e786f3172d150e4648e09069d094e0368252888b10147be4299873e170c29e82d722de15cc83d87451cf218d4222829885bb338c67685d919d1027e04f86b305b90f061d385cf1d410efe02f855905be3c7a19bc0030ab2175419684cf0db2210c0b98e451d92029420b431b90b60e3c42542f38b9e16ac45341f78006160c2c78543235e006a02ec06d0432095201bc1a900ba013a01ac395071e293a019c2c11b81008e0d381f68043000c01f8e83031e17e200fc003004e3a6200ec26121c1001e2cf8ef922ed0016280850d03ad000e011801d00061d9c3c7801f000a00cc01a828a800b1ec401182f30006001401a8175006e1ee43e187670efe172c10982d5004209d473b87b5235a153c2f8864705ce1b840034021806e000c3b3801d003f1dfc1df87b1003e008403c82b113ca196a01bc0230f1d001e0018005000e00dc89f86651e99008e19b801d86361efc1e0879d003a1d7400187670eda1a243d8401d800600d4102801d0042008c29a871503a50f061e087a1071e0e3440947158a2e0dc2372c5a1238d0f0617983c10f851ad628f869385aa451a1e0c7b9077e1db434986b50782172c28f82d3228e1e3c84b874e8d6b0efc3b680030f7a1d9c28f85a10006001401a854102ea1dfc13b85bd1e4641fc3da84d123591a4e3b680030d26172c3dc87670efe1ef483e87b08d27443c3b683bf0b42180c87e908f08de1ee43d487ab0efe0e8410585c923d119ce1178d388cdf41c40a78dc90d25199624a832e83bb066c0ee462f8b4a3ef225ec34b1c0a47c2179c31b0f7e0f0425e82f28bbb197c8e342f385e600cc01a80370f4a1ee429e859f1ebe1dfa2d7c59f20f10bce00182f30b5e1ccc6d384670ed2391c3c145af85e63d7423387c88aeb0ae4295814f1b721cec34381b689e3170423c909e897b0b6c3bf445b856e18ba1e1c2b11f910f060018766866f01b475342898416043211cce59018f38248e340738a0e0dc2001c337000608e41448665033a031c039877f0f721e3c3df86f51c120f0219bc33705110f061e0801d00421a9479482b1216a1e72144c0030472031c039875d0efe0f0418d87bf0512170c27843c18b461ec2152c53d0abd08e63b682a50f6208e41dfc7bf063711ac3ce82f38f5a0e543dc42398eba053c25280c700e60ae46b2873b0e721ccc37886951b661dfc2d386050b86082c32e83c104710a963b680730f721ec4152879d0a6a0bcc28e801d00460dc41a883550f4236f43d542a58f720a94179c3370f7d0a9625280c70b4e01cc302838f1e522ed43d0873909a2134c3da8fd30efe1ea42e18ffe818f031c3d842899d5e1e3a063c0c706360a247ae84690f190a263d682890e8a3d74234880b0046000c00f90e70ffa38bc77584670fa10a2603980230006007c87382a508f20a2422d8f5d0ff90a9603985c30c5a14f43dc40c7863601cc06385c30006008c00f90e70e66369c3dc853d0c5a1174144c2890fe211d43f7428988f211fc3ff40c78006008c00f90e70e66369c03987850f160d3c3c34003854a000c17980730f7a1654063878b0a7a136470c423583323b02063c0730f7a022c25e82f30f7a01cc2db8003094a18142ba876d1b720ae413b820b242d000e2ba807305e61ef42ca85b7000618140198023006a16bc39c86ef018e0a243f487890eea09dc15c85df0d2a09dc10583bf046a0f0c64240c78f7a000c06387e90f1203143cc45af85e615d429687bd0b2a185c15886b505e615d46dc876c8aeb1d743dc819d00e60bcc3de85950a7a147c2ba900d05621a9439d87010abe13643d84575854a0bcc3de85350f622eec3ce44d58a7a147c84f42f38f7e0bcc235879c85e71ec43de82a5060e00d4019828b0efe031417982770eda12f6063878e85e700740118ce0854b000c18d416586923caa001c46700061b943d880730f06022c3c980c70ee211a43e885250b2e185439c86ef229e1f2a001c469000605943d886e505e613641528b750eb50bce3d886e502ca1eb4179838d0fc50bce26c80731f021ccc6d386b70fb905960398629006a00dc2748657003a33b2063c215018d000e3d886e500e6110417980030832059425e8a131025059601980370f621b941798003087a10642cb80730b6e00d426a85db0e561c8c37d8da702ca203c2748fd282cb01cc7348e3f0e2a1c8423782d3062e0594339875889ab134426a8fd3101d000e2cb8073003e008c2ee87d90b5e) (ReplayFast.packedGroup 6 0x235c23a8479130d235e4c7847f131122b64ce899508e22632455c5a30b4e2692453d25911152296499838f12291a2624c811b0d1112d62d184b491330e3c46b48918b9e3742444c0351fb229c201ac03514860e4451f41b383660d3a43fc87f112211c4444487f88f211d443f423796ae08da44bc3d523f521e600b8019043d205e01e8039086d08de5aa823717851f2e277856308911f162d082b5089d1dce10b815c8d4f0b1c829466d860601a2331c48d0fe118c62d4864f1dbd177e2e588a48ac3134c5b043f98b761be43778fc5097e0f942ed43cb8b3222aa12fcd171a2a097c68743c584ee16f42ef4183830605d215ec30b08620f82114c5410e05060e0c181850bf1089e1cf90290942088e1838ee71731043640b81f6818f167476c409f84460434063809f0736273c51e82130ea62bba086c09f08d2043458141658a5641cc775410d813e1f140868165013e163c233845d0f962b6454a8eeb0dba1cf443080cf060a3c3c1e58960844711a404f8b02818f031c0b2c3a7013e2b2a063c09f08d22c0c04f80c715c9043604f8ae4818f027c233845d15b211c47708a94813f0e9c233845d10f20af4113809f018e17044b3866d130d031e04f82bd08ba254c1d38879057a089c04f8475021a419c063898a821b0e6c5bd873308ce1dcc4b7851f0c360ac43318230818f21e41138475057a027c2c7816520ce384c2a5863105a623ac7d489491cf6250204fc879044e1a9c22e846917a20e9c2c7839b08ce168404f8899112e2e8c59584790a563b947d387390e660b4c6d3862d09e6152c38d892b041a3ea4535409f90f2089c22e846917a20e9c1cd8467013e031c2e08b9f08ea3b8458c40c78b421c8c0868479018e2ca477287390e66369c31684f30e36082c50340c7818e0d3a086c5a10445027e43c85a1044e0e9c1cd845d1eba1ccc6d3809f069e0434111c7231579043622e8467074e089c4538878813f21e4113845d08d22f441d383d30b020e6c23388a71eba1ccc6d387390d9e14942d087230ea6082c1068211021a2af423c8fa71cd218b429c854b140a132418b809f07f104363a9820d1eba1cec37887390a4a16842688d6d16c204341148223078a29a416188dc878b34642f88d14844f0af443c845d074e0e6c23383c4821b089c08643c5957e0f144c7896902ca14f44cc43c58b420f1456642bd915a0e9c15e856110f2119c22e8acd0f5e2a244e1847f1c2639ec51882bf0cc522b615e83a7157d15862e185c113e90af643c83a70736119c22e82bd0ac2170c2e089d31dca1ccc36a842313e5229e2e08abd150a19b623a8ee0857b21e422e866d15a60e6c391859d08ea119c4538a8f1c261ecc4e282bd1cf628da453c39b08ea2dec3998581151e14ac709861b0c5a39a41588539114e28dc33191cb0f6d229e73d82b7116919b643c839b08ce19b483387230b3a2a2a336c46708ba19b244cc5610b822e8c44bc4751b622f9c7708b1c90f3117423483a708ce0e6c2c788791132225c549489988f211d45d2489788ba11a4233839b0b1e0e9c43c88970dba108c56b4897874e11a43a58ac90b8218c43168e690a7211a457a82d30b02163c23491cb1d0e1f2c7cf4879975e2f0459a85c1115a0d2445386dd0e963cac318854b05a624d47d48e868d4f1174234889708ce0e6c2c783a7113222b435387450e9638bc3308879114d22b623c847f1781229e5e08ed716691a9e2db88a7178211fc35386310a960b4c49a8fa914e6022c50a48a78b6e11e431686310a960b4c453892d1f52282a453c5b708f2107c371cb7b0dc6128a44ccba5163e2ebc21186dd0e96206443882d30a9624947d48a63011627fa44bc45d074e225c55e889908ba2b3244cc5950b6e107c23c8f48912f165444b83a70b6e0e6c3918abe910f0d0417c8310831306340c481ce9103093c10b817490e316dc23a862c90df193c76e4843872223d227ac4f509e649b2414cbad11da0b5c47847ff81b61ffa413c81908ea3cfa411c81908ea48b240fc475103218c431986dd1fbd18d62b98f431d390f6e05c83db222113e62e188190dba11d4302839f089213d427c86351daa1d1240ec4010931206623a874b0c621d2c2e1847514be272240bc15321ee47ec2064813834601440668ebc901f181c68d480d8bc219a2405cf0f1bce08743d246b18b46418233dc2d31f9519a603b91808463289c15a894a83fb09947fd40898d6208c433d86690111000e00181fc9013000c5c7480580062eaa401c003143904ee001813a83b3000c0ec47ff800645aa3fec0031cd51fee00192048fef000c90f47f1800642c23f7c003232d1fae001908a8fd3000c93947e38006477a3f0c00322891f76001917e8fb7000c8af47d9800642ba3ebc00322591f5600191328fa3000c74140d58006035206fc00301bd1f3e00190628f97000c7ac47c9800638aa3e1c0031ff11efe0018dc28f7b000c7d247b980063b223dac00313551ec60018eca8f5b000c76347ab80063a22389c0030e251ea60018e368f4b000c72247a1800638a23cec0031c951e660018e1e876f000c1db47978006378a00dc003003500fe001803e809b01341b147958c1a48f23c9c0cf05c647f23c7c17b1ef206142ff466380063d642c78f57054e030c16986628f1b11c484e478b8b46221a3c4c60713e1)) (q (ReplayFast.packedGroup 6 0x1b40a981bc839706347b8818d040e08140ce85cf0b96173453581cb046e126467d41cb9baa453480f8382837b30a42c8415380da160c2fb828a8113026432c86550be2155c13482e514d607fa035c1c5031a05940de806b040e081466981e9004a119c22e80990476072c502836f1f1501ae65b81bd038a06340b2846701320eec0848207040a08ec028858f1f1602241a0827d003e175c14083391aaa34846ab806b1a1902262c1818d040e06c489e820500da17dc145815301663ce45358088837b07140c6816508d2026432c86550bc618340de866d047608f4122810b05ba0094103804516310b7604c81bd047632da11ec099037a07140c6868904a908ee084913d04a906f60e284690cb2178c32a818d02ca119c22e80990b1e086411d8215047a3e2c0de810b05ba081c3cd8a4d000a193216ec469038a0594233818d0caa163c7c58cb7037b16343068207040a01440de81cb0aae146417b910700621f520e2c06d0132179c23381031ee6163c0b28f8b0b1a160c2c480790eba2d340808469040a054c0e285fb21e60b721b7c58d0b12009487a87d70ca50b7616e839915c1071632c86550bfa155c1a081c506dd179e4f280990bce334a4f2c16508ce11a404c806d0cb2195430685cb0bfa27947b9875d00f216342c78f8b0682071476281531f5927960b2806d08d2196432a85cb0bfa063c344c2c9040d179e084913d00f10926022812301cd06e658f817f96522b820b2c1b908d205fc51f81650387040466f41b988d205fc0b2810102060f3422e8099169a3dc405e8a3f169a081c102813d03b210a421885e7166a44bc124819d2356075c89c8689163505fe0b281010372337c0dc816502063dcc2c1875d020211a404c806d044219640f5843113ca05fc05e803f00522d5a0bfc079044205fc5ab41b988d20594081809900f23dcc2c18b4d0372081405e813d0202119c1c9805f197506e610386590caa10c40dc4165972211a451f8d4d02ca0b2404c81c3169a2e4405f828b08622c72124cc1b183209220e1c09902ca0b245a68b91207e11a451f80bf0362070c10281d904aa01742c18f390516229c21480ab0113343469f8d411aa602246904b91972235345c881650592026403c815908d219642188433166a33ba5c8c1650592026403c815908d2070c6698659086210cc58ecb35196d05960b28b1d19952e3e014803e963b0594233901919dd05960b282068ee71dcc03c4a6d9bd209a20b2c20308ce11a404c802f163a16242c6853702ca2e3c678416588d2119c0c7853701322c7410c858d0b0616245a680f905620634017820308ba1964536842902ca2e3e87a87d707251eae136902e82cb19549058164837302f410287ab027a06e42ab8029096e47ba5c4c6550cb2172c9034b85997e3374661806b19b509ee132827a96af32fc66f8cc319aa28fc0fe8cd6969b061c0c6807887270e641cb83931611218e1ca839110c526a64d48d2094db01b44f28a6c966b009401f4b2989ae2f4a58fc9a509b21a0258ec187031a094a18dc31b10991f763ee830084fb13842a9827c963708dc67d492192422b8a539c8c7117e0e3445e427d8b060d048e587d505ea3cc4267408d811a09f20b2c8551096217c428816510a5242e5398395071e2a72452c90b114a243258cc1570f392c4644c88bc837f11a40df81eb8bde19620dfc09900f23dcc2c7846708d216240c5858d1f160d040f5910709ca06fc0e685190a9e1952539ca931ada2a2a336c06d1f1619b42c8433980560ce401f4a6d859a1962535c8a71ba60952531c60d015618e403f4a4f88d228fa049c06d012619b403f4a4d824a3f3a50ec029143929268f78064947f17cc32c4a1d8faa006c0a08254941734cc32c4a05a2b601443ce49ff9a3a26a469849f9895e16340ae825293eb446405549f1a23227962fe8433085202aa2d8c46702a502c605885b093a720a448448d788d21962456c8d7115926a621e843f07c60eec81849a79352269c63149a9934e26a24d5c0bd222126a60808c1a934f1834305865491b711cc23d8ad88d47140c287837084f301b4130c2430b210076130801d0d4609e241cc39f11b5114610e8450905f20e416d882e904f0e7c413464b969a277c5a8864b1221269657c839507222c42153c5510c220a9c3e185832395267e42a83911099047e6648cbd198233346638265045e047a4cac3951179119632785cb0b52265423286458c8a047432349959baa26521baccfb06ea33e24cac64f0b52172c4ca84650c8d265632785a90b9617ec05e813d0c9e16a408e8eed08cb14042324229833608a227ac4f5244d26360b584c0930f0e847808d8892f728ec37689cc92cf1e8470b445b8332116a4a4cdb90566053c0cc873b0d0e14b40db424180da0902212c50f0a120e121e9c3d308da0ee417f810505f20dc20f5d13120ed07160a081eb00520d046f781c50f42441a035c3ed00d610924a0c0bd086d24ee301905a910340d40c28880843f004410f48a7828e05e243ccecd10f20cca44dc5c30b7e17044fc4899872a226243fc87f114e226a496c53d12f51dc631483730ee2127c67b421f801e087a495c20b0b86489a492c029030a00fa48fceed08de18d214cc213053123ae2d187408287050c0b0466f841a0acc33748dd8a8214fc29d891891af) (ReplayFast.packedGroup 6 0x2b403880bd0c1a003407f81110c7e18dc24b849500fe022479a91ad04d2410c049832f0b56119417e823b23e6040c155819508ce0ccc19c825f07c20ae4588408980e202b407f8111023618fc31d8497092a02f403f858911ae11940fd8089001a02440ad81f5028e050c0ad8d671166241c5768a3b09762bd40cd874e828f04442ba814382860aa2048c071015a03fc088863f0c6e18ec24b8495017a01fc2c488d70b5610c423281fb0112183400681930122466466c88b3124102461dd817d095e051c0d58591079e0244274822b02de097e6bc8d26812313a4115809102df438c459839116e6134c5bc40919a4e40bc688408980e202b407f863f0c76125c24a80bd00fe162446b846503f610c42d585d70c6e046c088800d0126080c10381ff233200bc0c3816f0a0e144428b81a90f3a0224048800d077615d4274825f04db22cc80d425f9a46097c0468d2b1b0e09b46b5457589d215d41c889ba8aeb28344d988b91292285219cc3390aea0e441ca89d08aeb283450a857513ad07ee218811b022202f400682d1035618740d385db03f518760be8203001a05840c9c1930276179e3d183910f5d162603880bd01fe123c24b863b0c7e11a48f986590862179c2c441cd839a446a2f3c11b1f8206742edc093096d1626234800d0bb503fe03888d70bc211942f3858921fa425c08c80ff001a3adc1688cd911660f8207fc071085210c42f090fd023207142f791ad23de40d42aa861d01fe07441c3461d80e2040c0e745e38a0a47222c4c07111ae178423285ab015a16248f7800d0c3a0b8c2f1461d8c9a14348ba864d0a1247bc306800d079a03bc2c88139043e01922f3c8d70bc247bc0388465086210a42f780bd0126080c8d685e721fa04640e245e7a3e647bc00685e388ce09f22c4c10300e113a64a6839112a908ae6b08d7b045635d2146c03d00621ff408c90fc822b269457040ad815a01c4234865908523ff2056c4e9015902c651c8af31396241416a86fe815b01c408b81150c1a235c2d585e11a6614244f8407d851a10f2038ca4f00e202b4222800d00e202b4202807d0b1216ac05a807f024218dc31f82571da2193c05891ad0256125c247800d02c236bc12b81f50bb7119c1a0407d80e202d4056840500fa01fe2f7911280fb0f6403880ad0c6e18ec31f88d70c9e11142d58405016a009c306800d0256125c2478483015609a403e807f0a061444359846706de042416881d30d9607fc1a0c889066623741a082b507c1162605a843d007a3b440af44e988d207aa056c0ad11ad0f4668386731a8502b603885e1015a0f421a0cb3d0666229401a819b07c20d0439d87010abe12c430e84d3161e2b42258c68115b50f86549839515c50f4669980b5085216ac30683ad8a12415a056c64f085216ac03880b5001a18f4531850f16d6119c1c080ad07570b941cbc2e304fb09f4452436f85760cca1a0c5a10d490b7616e84d716ce0e3c59841bf82be40dc0df4339913222da199c977072219f213dc34309d23ccc01c827a80c7018c5a08aea857b138c15e430b966a080403080670026012417bc333201d0bd600991a685bb00d44bb859b0bb61cac39287010cbe466c8928bdc857b39bc21e429b85461642148c38306760712145c8f3152626e45138693129509f613e838f13762a9c4a686b5145109f64798a931372289c35a894a847b08f445084d7113909ee19d8eda84cb0d441c24245a1be125c86d423d89b2228a042c0850f3108ee2568eaa80c7136486c40418082292403141cb828e006a0e2c555070e0e0c1ac833280e301c446b41418c1a18e414d85908183057c00c8141207501c606080711995030608280c0837f12bc2c840c180e217cc6a1800d1a0e119c0848d45045a0302058c60d079a02c20dec2fb065d054e10f80e6829325642698956811b08bc04640898c1a164472a81490a3101c621985e10be610c42f785ab0bae183400683d9079a0f54058846700e2054c6634071821203dc049808919fe340c6858d011a0a3424038826504561a7c13d415387320e5c6688ccf09622cba060c399072e25a2058cc31030e49140af40938052060401f4089811219fc116822f1a790226006839912a900360608153016206fc060815308d202c432a84690cb200346658165018218342e5809302a600940208089050209fc01f80ab074e06f2044c1650b96042404440c1801a03040e180c1037f00346a640c1993a11a432c80990182054c08085cb0bae00340b283bb037e37546e2811b171237448f7905121de2e120dfc3bb001a059408081030b96175c233809900da3dcc2fe858f1f1641dc17a8b84818311a432c800d02ca054c30685cb1996009423380990212010480c80c1050209fc01f81bd07560eb450e8a04837b0264036866d057a1f52060c09900da3dcc03c80c10bfa163c0ac8e611f15054e0a98101001a32e20a9c00d19dd027e4318854811301b40df85fc80d722240dc8d371b360a446c7400d838a06340b2809900d603bc05d8dd5040e08140068025166a044c02c81e922b61e747c5830b00361f54042400d838a063403582051baa0594233809900da00341f08581013e48241c9400d838a06340358207040a06746ea80bb02060594233845d08d2026418183d1067201a404481cb02a63984006907682a7))))) (q (q (q (ReplayFast.packedGroup 6 0x10d432785e10be6010c06d863d015a03fc085901900ae003c078831a81ff01c421a85f3006e010c2f0864f01b618f40568109055102b640b820721da040c72480ac81b701c421a80430c9e11b41b487ff006e205c10385f30c1a02b408182d1022a0bfa056c07302c603fa021c04301e6010c03884350be6205c01b80ad01f201ca056c043006e01c421a85f30c9e036c40b820702c613a416880ac81b7036c90a404380e200dc0218817040e041407e8cca85bb01dc121815d0b2200641dc428b820a1a8a08ac0b50be627e44fa4043806e01c440b82070c7e10d42f9864f022a010c230849b051604ac677428b822a00dc038863f086a17cc3278043102e0a2c15482ab821201ca154c817040e332a145c043102e081c00ec163003909b60848cca803b341c68f8d4307a200746a34043902e081c1b489ab0202040c021815f80e6058c0af41d186ae013a0afc4e9015b09b4056411f95120e44540411580e2057c21a40fb907e0e4441d40f1a21604c2060c11505ba0e541c88b0d102a2c4a039c77304a1010e15487a900e60aaa01bc03700aa010a042c8ef157101ee2c6858b0109010e0388043086901d603d8ab2808700dc08f80710c1a17842f4881706d2030405c80f101f60d4c0e8863d00ea02e40ec85e90bc20e041c185050a1e010c1ac90dd101a01dc7aa801a80eb010417c8075065d0746078860d1a6643f4284804100ee0be20afc64f0636123c23640c180e20da440b864f0bd217842f985ef006e047c306841900a2057c2558f350a9e09a48d6835320a20c441b783290516020c50e801b018205cc0e89101070d0a2e59e860d08da1fbc85f835b03e6098414583e1072a2afc5578bdf15b50dbe03888170bde057c8d6835320a209a4884801921f60c6a0afc03701ee0d4c01b807106d2193c2f485e10be6047c306810108da1fbc329863d02be0d6c130855b10f2403a0afc071006e17a41a9811f0be617840808653102e01040af81310635057e05a80ab032600543ae815f06dd194e2f0803721fa010409a831a897701a41e9c2bb21a90da6018802d086d0d4e0388652865f482c18d42f9863602ac098426184a201e42c681cc806f047c038860d086a17842f482f901720f6c21b8031006e14d41b8850f23560d5c1a9880d00ee055c00d403785f202e40388435006e178440b832f040a47bc08f80d91a660764130831a865f047c01b8071102e10d406c8d3305f202e40ec82610bde09a432781cf029a12c448590e309a612ea17cc071086a00dc08f881701b234cc2f485e10be60cbc1b4810b07a60814727920323de0e9417c43d3823e01c421a8037102e0364699832f19960da629a8817135602f409e837105ca081412f432f80e210d401b811f102e0364699864f0bc217cc197846d06d242fc86e8cca86d301c421a811f006e17cc2f0864f065e042c23680d106350cbe21a881701b234cc4a080bd027a043c14682e51c920814236825f08ae163c128827c8623079c10242618706403c86e825e81b3155c102822e806f047c038863f0c7610d440b85f30c9e098428185110a1e2e041978deb0e5a08141b8875d0f3211b406c8037091e0c6a130c071086a193c2f48637023e1834188880d07b601dc336853508c20dc41e9826123550c4603884350c9e17bc40b863b0c7e047c297846d0a6a19f4085836906e2145c12f91ab06220d44102913b0ce50da6236867d0c1a205c1b490450cff0814665467d8a6a205c4d58941017a0dc479a813d0a2e097c8d5811b040a19ce6e981fe8a5f114c24790ed0215111605e910c823f042408f8445049a01c45c0850f0b16140c91c8e8a888b01c408f824d1702143c281852f06e211b424784448a5f028408f42f98aae183429a8ddf009506fe0ba903a823f03e4084811e82ef0d441ad846c823f01c421a860d02ee047c31e850d00e2205c0df85010aae08140e985551f2e18ec17c82ff82660c6a17cc0bd027a0b2409c90e502bd06fe03884350aae18ec31e864f13560cfc21b80b502660b241618845106e20b441a885f0a5e1c720d8c133133d047e03884350bc2047c3268817020606c410281ed196d06c60818cca823f0be433680710a6a10d4339810702060b242f788170bd217842f985d7036218341b883510622126c0df85e3023e05de05a89f4823f482c0bb811e837f06fc0af801505fd19ce1aa83708cdb01c421a86538c9e11b430ec48f09160c6a2edc1c91bed0c4679a8a6c837f09040df42f980e210d42f085e9067e18348fd8437005a0c4400c82f9002e259c164823a853f00f48264141828216342848a21053e34ca0a0c60d0b220504150917d1a650bde25682f68b2f063c59a4589895a12ac17bc50f05ed01f605f807c884b4334212457589a6271a263cf8f0b922b0a25dc39515190f3e0c088a68673140c28881d6865f140c28881d484bf14147bf422f8a024972115c4d909ae2ce20fdcf3502b507d62d0895c837b0cec19a4193816a298a0b7d04b208210f20adc60d235a09a40de84c6828f14742cb90850d5501c6527807082870ae445e41118f4a0e1207fc333006a02b445982b3119d02b66af8d73045e344203fc07f15c20e544b8407f80fe25cc1ca899a80ff02b440a896c80e301c405e807f027902b61ca8ae1131e3b8c4c44091937202261ca89c280ff) (q (ReplayFast.packedGroup 6 0x332a13dc817070a0cec81d831119bd01ae001806b19bd091613d852f04f6043c40b82450c8607ec2e58011001e183424d846d0b52189c769828d0a0a02fc6ae81d91e3a0e12146c5f90a2602fc0ec838505171e6c1248c7d0105043e0088453001e09140fd801109360f3408784250f3631f2087c5ab0b96183404185910546043a13dc0f90021043e2e585ab08663ad4321849b0492144c17a8385021e40ea122c1fb03fb172c008800f01cd07ee00880f7024b00440928163196d060e2d480f90c4d058e222801081cf114c92f40ad9ad234a40fe8d7680af0d547bd4011801e015c0088183086a058c0738d5d08de015423580ac8307003c0088057086a172c0b185570c8e039c876881708c2126c0c180bf03b207e40f68d4c8307039c008805721da003c21a8163102e060c66541f986a244e20c1c60d0ec6081c82a8ddf0935058e02b881701ce060c12290ed02c5060e02b8817040a039c8768cca81cf003c02b843501ce172c89782450202205c0b1c20519dd057e40b84e481cf004402b800f086a172c89780e7102e19fa073c4350b9626ac7cb864480ef15e42c6858b0f5901ae2aa8d5d1c76080a02bc467002301ac0088434806f16a47eb401181b6172c035800f0c1a3c94247912f102e081463e801101720f6c21b834308da16a478d80770cee039a008c06b091e003c79288170b9644bc102815f006e042c23685a9112e189c7eb850100ae004c0089109030605745d080e782c612c203fc89515c101c66c78d1d1b1a08b403f406b88ba01ac038846908de039a035c071006e11a40b284970756003c73e904f00d501c606d83d9006e01c408584330b960f5c0b2800f08d23c948978245001e44bc1cb800f0c1a04bc1d6864683d7231c15c895480e3036c2e58037001e11a4792811d225e3fac038406b801e3fac03541b1840a06be017802081cf06bc42e40c190d6135c4344037806e10d423481bf006e10d400780c1037611740738555053e183415e90dd0392497c2bf81b08377040c0848cb6825b00c4016843c818306fc01b8497020609ec0dd812d001e39f421a816508320af40b791f3225e2cf42da80c083770a7c15e816f039206ec2ab82e503fe07ec0978179016a3b420dfc10304d906c61bd87a6835f2144429885f1dc6212a0c9c94b1516289c63488bc82ef2b6c4aa88c718d228c201bc03701b5058e5f88d84806f00dc2e5800f225e205c102800f0212337a0afc46508d900de01b80da821f24943cb85f881cf117424d40db90960e5442a403782ca036c01b82e308d20b4201bc00f1e4a172c8978433086216ac01b80250236436c0108cca806f003c2e586470a1210cc2d5860d020600da06dc5cb001e44bc79291f3059e01c60b2827c80cf137c01f4037a0ae04ba00ec3a911a5003e0388067001e02e401b813d102e081c0828cca801f019c0bb801d001e155401b860d00e2036c0af843503d600ec2f085e91a660b4c0b181af008a3c740f991ad05ee020c0738455021e064a0b1cfb902c63c7475b41afa17e144c1c341938c1a16446ed82f682ef01c406d801d00ce003c2aa80370c1a07ac32c85e10bd234cc169815f007605dc0c983511d6e0e040d781f3235a3b34087c209021d06be00e800f0aaa00dc033807101b607ac32c85e11a66057c01d817705cd064e16985550c1a11b485f835b11a6403c2c782fd1d9a40ec0f9884f10be20ac416859f00dd05de40b85551ca6058c1a88eb7070201840098011037d058e2aa860d08da162485f85371b59043e427885f1056192442240ad8de602b2078c4a50b3a3d743038984803b019c7be803700ce18fc03880db147e43b440b820701e20aac00e40f180ce01c4876810e815b213c42a88511ec6217a033c07101b6019c00784971712048c0688eb708d9019e01b800f015a01c424b855501e240641a8855b00ce02e421b4067801e125c01b80ad00e2019c306855501e240641a8838102c604cc17186390ab6017c02d802501b601ec1b581eb035e051400c903a82c702d40b180aa81e3019c24b860d026203c41c1816388762dac88c415f886e05dc2ad40eb86a211b2056c071006e205c10380ad1995036e3278434815b003c0388067892e250421a85e10519010e4a1894f127203144ae400f801e42ec00780f3001e04140338071102e003c05c8037040e010c056813d199502b610381191995010e033863d00e2205c1b4800f017200fc79a83db086a17a42f985e1006e081c021860d015a0c6c145846101b619a416e8f09020e093c17388a703f102b607e813080cf01c400783db086a1784021864d0aae019c0828f9680cf02b403380fd1eed02b609c831a801f003c07b8071001e03ac056810f806e0aa2075c00f01ee01c40078043086a17843268037021e0aa4285850101d604564d58370821f0c6c0388435001e193c07fc0d108d902b608790ec801f00dc0388817040e10d432785e90bc217cc021800f0c7a02b407f8c4d032503fe01b8071008610d42f985e10c9e003c31e80ad01fe0104905899e81ff00dc0388043086a17cc2f0864f001e18f405682a881b7141c38a40ad902e081c8768e490206057a007c00f00e210d42f080431a6602b406d8041026a267a06dc071001e10d40218d33015a3e5c19f8437016a06c2056c9ab02023e5a007c03700e2) (ReplayFast.packedGroup 6 0x3ec09086550c7a3adc85f846c824306fc76e81350ab207b485f8a5108d903ee07c8049037e03ec02f8203038e04845c4829e82ff05fc1ca800e824306fc02480fb00be080c820904b092604a409084290cb23b7413d41219b76072421f85cf024211b41a88d8081f703e4024810301f506ee16884510e3d01261c98467009104b62658330809304b4024809e826b080c16182ec825b1184024812c80cb138c737843e80930a440df81bb004a01240f681f103d20192035c271026a0e4458a4065a3da19540df810301f211b42448dbf0816102414d84cf09ce01aa024c1bf040601940e48013019a01241868e1d04810a460df81bb052247b432a82a8855715f40368bec853710bc14d42a982120a7e0818cd2853710b4010804b0afa01b45db4291840601940e4801306ae46246c0428d83de079c2674249820e0922145c3af2471078e0f181ef0a3104e62ea8e3d099a0bc2076c0ed027109f62bb8cb50042018a13dce4d05d109066c0846c814b02941204271872a04d206dc46701b5095e5708c87162d09264d48d0c848b20a465689d2848309047c9422d8f4a46da115c6bd08d902e624a85cf075e105c17184951c3a1ca40d885050a2e46b405c82d0825b0ac40964201847a27fa0fec5951c31046608c880880833de402041fb83020c420e9c60723c9072e29191868157109405541b18eb6200a0c9c48f0ed1060e1ac876682f715048d841798ae20fda0bbc2a30f6905be24989ec82cb16641be41638baa1fea0afc5d50fed054e29a87e0826b2dbc1c78b36825b213c426885510be214c1cf877c824f2b9454e84811599049624a8e5681f7124c1c184090261039e2e780e70bf2221c07d4121a31240b41d88416822b17bc80a40ff825e101409a40fba05a105a073c5cf0af636a420b40b984ae074a055c50f0a120e1a041c61f0bd21962040c8db04e22aa203ecbb320262dc45ec400f8456003a038c08b1405015e25684ab0a1e14247fb404b840200fa020d03502fa085c127401786ba4482008c02b22060ca40e5400f93462cea001c003086a0f6400840038006003c00880b9002e3bbc0208eef00f901062e580b907ba020a00bc011001e041466f4011801e000c7a6804100223f847be81290521004600780030082015c008816f009500460078003002201042e58eed0a1201c42d585a900ae3d340de84190096080c02a90db002d012e00780030082015c00890db009633ba02bd0471ef9005e1ba80171501010602b8081001e000c7a680ab008103661a18e66810710c40d84057801e012c6a640418082020402b809e8083003c0018e5b0022172c0208f4d037a020404140ad8b52189a041ce5b06ea2132040c00f0006411c040804b02de3532040c00f000600442e58e5b0082012c07b813080970404008c01100ae0204025800f00063d3404180ab9fc20a440f682032082412c18540818102332a041c04b013d0206876804b801e000c823801102de337a00bcaa7153e2a5c5ef8a988023000c0078eef0022080c66f40118006003c77680170096004413f80d880e722e445881dd11bd01c630680b520ad012e00b81030592003c0018eef0406332a008c00f0b96005c03685f9068600440018f4d02bd005e0258011001e000c7768f97067e005c7778072802f012c001800f1dda02040088f97002e0cfc7778f4d102e10dc0bd80bf00e1020600780031dda00440258f970102396c777806500264622040c011002e03e40404017816a02ac00b91888103003c0018f4d1cb6012c776833f002202047778131102e10dc05f80fb02f63b3a040c50b0a02045203ed041086d01ce825843680e335f46898d77045a02b2025c0710006003c7768501030601c400880ff001e000c0254071801e000c00880710b523bb4285857b08ae11b2038c011102e3ae400780030022205c7a685cb169617e2008c46702ca000c00780110097396c04f401188d2000c0078f9d05c6396c777827c80070044079801101ee000c025805788ce10d2001c04b086a11a40388641009610d40018011001e183402b848b00e61e6c1248c7d07ae020a039c0570916012c21a80710c82049400180110c1a10941e683d70102164202bc12500ae0042038c04b001e39f48278125086a0594008846f083201f422980f9047a01c2035c1b91ab5000e008804b086a0eec096829f0242003c30683cd07ae000c07c8f75040a01ac320829a80d739f485c81791afe34a46b487ab1a25015e229849a8097004407b801108a6172c02b85ed002218341a180e7086e432440b806b001e126c92f855500e6049c025853509c6337a093c343024e1392039c06b0b96003c92f82d300ae17b4008834301ce10dc86488170bea134407c846d1fae431c0398163024f172c2f6860d0106357415185e5021f45741dc40818102043a073c60d0022015c07381270bda172c00784530516183400885cb00ae01ac073812708a60f342f6849b02ca109404181530bc9058e0c9839502ed049e15183cd0bca038c001410f82ca054a073c1fd00d7172c02b8011001e049c3238e7d068601ac7cb83d502bd01ae0078011024e39f402b834302be003c00885cb024e033c24b8e7d225e123c0b284690681015e00880f703f6058c2e58011001e091402b80e70c86043c1b48453093601ac17a827b0f36))) (q (q (ReplayFast.packedGroup 6 0x168437042e786c20d7c187801a85bb11bc16980e521661fc215ec5a112750aae2e482130e350aa61629002854339e439f875681bf162c2bf858d01be288214dcb4908422d6a060c39301810a5e3ab8fc910f50a462bc858b17b601a2146c06906061a8a031c06315d2286c57c428b96a2107c5a4427d8b1a2d6412a41f183e22ae213dc5790afe17f20e8c797207506a60d481d084e320d442f82b51089092618a8313007a1b4a075c5a1041a0a5a035c06b01d509064e482d7109108ee2cf859d0b422602116cadb155e0c1c544422b894a1824106918d1b65087e23c8b7c840308045558421158d080620f841b156d07e60358be283e3230415b8a2a82430a0409041eda39e093a0f4c19f0035079e8258f0283cb254c15c88c483c72b8c51882b512a9072616f87ea8283050457c41c195f229f44198a1e837f2be44e4827712b5022e5f18a71011628420dcc9e3090228020a0c883156903b623a839f09e902e605f8e62814b28dc41989c8810726ec13b894c8093020c231804881272ad45748307151d012605c80830c420124284812508d603b2041c093051e01240108141035a020c32a80a5195d0506024842d085242b42878503048102ae22986648127012404980210a1e0a2c052c48508c2039a049c02115be008442d84290092008415881b90012195457d809309260d1c65740619cf2449a024c02115be012416380b90092029403082c30281018602482c3014a195402480ab0b9e10b406791690afa0182055c2030149012605581bf0b5221bc327860d014a173c167846b040605040248eee837f02e405280ab0282008416481bf056206e621481b9156905068f68202815710a40108ab50282118c0e080ab028200841668ad312b6169c0e3c741139107060108a3683770b5c4e441418852008455a82b100422bec2cf80ab146e113c4e440ab80422bf2052c0a500422b7a052c0a5058e029405584290042020c0dd8ab48107173c1d784872436020c0a041bb814a02ac2e7802110b6425c0e08afb15a606ec55141c195a611cc55141bb9d6237e41e141b1911e11cc43a40a5814a10a40108ab4814b029423180ab014a008442d886f056247b451b8ad31546240c4e491f10d5e196a052c0a50173008442d40a58852008455a80ab0376029406881b0814b0ebc05584950c1a173c21682d101a20a2c084923f14f6178c04185ef017202941a641bfa3da240c57d8a3712b61184547852b0d2627220ddc0ab00420ac40dccec3146e2bec569859f073e238c8f88aa31dba17bc4e48fc91fa6084c39c8f8f15e106be30d87cb0c3105fe30285bf1e4239a209ccb27060e2f1209acd650a4a1dfc39d412184fe00fa07dc5250ccd03ae5a3838d16fd02ae6b180ab08520084075846301db10a40108ab500422bf42d485cf00422b4c1a38a8f0c6a2ba2075c22b01cf2b7c060caa3071a2a3a055c42900420ac423580ab08c2216c57d8ab515fa2b7c7e487330daa369c0608e0d01b2281c723892881b3167c1cf8fd50e450306569859f073e1c8c8f885c313d102ae230802110b611ac214802105622bec0498351156a008456982b1004210a4049849315fa02ac16980d90db2017c20480ec81572b7c23a80c081272ad4569839f012602ac55140d9946e0b6448140c19dea1d1440f40aba1323f22049c09308ea12045b4409397c611cc5bf40658a5219ba022c475111d00860228093049a06fc010846900c900860498621037e0114287850300d20c0c6c081c10041024e022850f0a0601a41818d81037e07042558093015619649388edd037102ae0df80450382143c281806906063604049842901f248d4236409389561954010817f24e1008603483030afe12ac2bc842d085e008476280ab18de12c203fcc0915c901160228469008a18840df8045059e01942e785a9085a0182010c025004101261fd80491be1018627181af040d012616682c70c161894231849f0aae191c11d81e3043e0d8a022c061085610a42138049008a101403f910f0caa03ec876824880c303e40df806101f601fc024910f0caa0114201837f06f6100409c809303ca009406082c30bb630bc64b40c1837e138c032842d05560082049c02520964104101859704fa176a030c049008a121420080c103f211b2022c04900fe443c32a81bf01f643b403084270856003406c8025166a024c0c380e7008a3c740f2804b05a2034c150814b024208b2073c1bf0856109c876910f0caa03642cb8fd30852039c0754121864e006a075c1070401039e0df90ed221e195406c8025001a10ac213840901ce012c0dd40e7837e10ac21390ed221e195406c85971fa610a486f823d19d9036621481bf07060cb40f4406181f2012407d807f221e195406c80eb00c215640df8dbb004a11b41a88381080e0a6c03289a720a901866dd81bf004a412c820820300c21f4421f81c906ba039c12040eb809236ec06c81bf01f61024090855901d60e02090c20300c20724009835d2312090206cc0490182294411540c1837e03ec8768203038e32da03fc1bf01f643b402481210806100424884850caa04d40f6828d03f211b421480d91ab603041ca807e824306fc07d90ed0092048421486591dba04d40f38e3d03d3036411e8d5a824303ec02481bf0242195431e81e91d3e07b487f41e98092) (ReplayFast.packedGroup 6 0x26010800b0afe1424013802d005209345ac810108d611a42318103100a09f401882bb045a00bc08c864d0012305423a8363132500be126802e8053002c0148659183100c60058b630e2500b660180298202009e5fe8c4d0212009c2579005005a163412a800b00520aec0538c5e805312bc802858d04aa002c73240278b1a15e42c580210afe03dc5108c4d095e4014084802d04aa002c288824d034a11b414880b9004d00860148103020203f401080ef00ee37541d28339005f447410340299d260084014824d16b21634210807b049e11a423584ba804f01a4181858d074a094415d8b8712ad008601080fd18990086014824d004e002c034858d095e008423584691f0a057412a8f1507a500860148027001601a42358469086a00840494029805e002c2558028804f00c414880690b1a12bc013824d08d6023412880f8811b00c42c68027049a104c12a800b0509009e01780268063009c310802f80161962013c291004d00b6005831c8053018c9374027801601a4181876524e2435c005c02d011a00ac01480270062163425580fd005e17cc2f7810304a2002c15d87770ef21dac07a80e1187100be0188101183100b6046802d01c609ea016c08d0056009c018858b0af201a41818fdb169e0404146840b07d21444081858d01de0ab407e802d005200bc28485d9023a12dc6ec8413049a11b424780091052302a046c08d100a00c405080bd0afe14242c585110b1a12b42bc80ef01fa040414680ab0e4202bc12883a51bd60aec09e811900ee037c32680b308d2081c101803d0302205c0ff914d022604b2059d01d08da324421488ac815f00c404685030af217cc3898dd50c4e10c403b80df08d902ae0188101051a03f4288858d0a060754055825118f6035480e40ab8be63062050c08d0b1a028401880fd04a20404146858b0af201a41818fdb04f63ba41e940a1806202ec03483030b1615e407780fd1fb6040414680a1031a04f403b80df082e11b2050c0310202300a03bc57f0b0a046c08b8076811b040c018c03100af009c05040319d260234235808d0062313402b83a50b1a094c2888805034a1022046c03100ae035404680ab00d20c0c0188c4d00ae02bc873845d074a0aec2c682530caa000c4c889ad133226844c5837d018e25ba057cc4d0b1a015c0348031074a02ca055cc4d0ec600c6018808d0be6041460c4031989a12bc02b858d02c20954802850300d20c0c2878371011a12bc0b08057189a17cc2bc85030c4e163412a9005006202ac04685f50be612ac25790bd189a063405f81d9024200345c988208157015c2818579011a17cc3138c4d095e16340b08255200a00c405583748063015c0468031086202ba0b0cc4d011a02fc78140f9870e435206ac24d00d21634257825102c20aec23490d4816709441e940ab88da015c05780ab021502be25784ad08da03540854057820e0a6c04680690606143c2818049189a0e946c080b300ae02ba059c0690606143c281837b011a15fc2bc829b0bf2188462683a50b1a094c20280490006360407c85090a2218fc05982af0e5a101c2188433009605f41b580ae880f024c03440af8b1a094c057417d9efa05f2202c37b0afe15e414d8d630bf10dee04685ef18c10a6e04685f3080902365fe8105084201ec13d858d04a23ba42eb8c2b0536313c0468c48816714442c682d124221952057cca106f501ee5fe810518ba31340c684af0842042c80284170b1a09546298511055a4074057807b0166376203dc58d04aa1444156840700f510860848bfc882f09341034413895e4082116c22d00d1102e03487c70fce0c1c3fa4409a03a314a203c7910ede0ad43e044058212306214dc0690606316a0bec9c9095612bc0be829b1879100e42e897f109d0a6e4e4872710910a2e145829a8803400c31f900087f320d442e8277106d0fde010800286f30de426740c995f2032450f43d587aa2c021eec05b002d0f6e02485fa870b0e144a543d795fe257c13b89cc87532b841d4895487ab16dc7a043d1872e250a1e6c3a708250f1600d87b921250f0e476844312090a0e0518282824f12846a4406780ce4612040c081024d019e26e8066875b168483c43ab8b862cca117c24d045d07e60cf87b880d701ac0fc43a984ee270a1cbca3904ee26c21c3c16105750306060839315bd0e1654882771371020e0418aa486f70dec4bb437fa1ce13141e0425f91221962117c1a10a6608bc12f851886fb2644238898a86f70ccc7d94375817e10da1b7c48f208e177c32c436b892e2e247f0433b858a0cea1b4ce6915e10d8e4be8947018a24f2145c41b0515018616c806107450d86578816b12050d7e17190970b063d9a1acc3a108e21d521abc59b07890d563978ee11cb10d4e2468312869b253c55b827713790d065aa848108fe2a6219fd0cb0bed0cee33590b90f490cc64a989c104ee2b5217bc5c105ed0cbe2e48288865316548e343238a5a381a189c0e50f921f62188c55323a10bde2e182f6861f2aac43b8ac6861b27cc5c180c517450c2e4e08aad018a2b520a3c4d9028d05fe253817e83f707ec0c791ac85ff154419184dd23a10bee5f28a8285f302cc82b42f78b6e27f2038c071178d0bd616b89c0810b021457f4135894a04d2026c2fb0099096e8e1825b07f10bc62a8918485db)) (q (ReplayFast.packedGroup 6 0x1ce430685cb23de155469981d9001a01b430480bf03c63e3c0fe87530b9203340948ab2819b183403680bf0432125c8f785550c4605bc26d87d711861f6c0f480cd00b60144027412984322b443db88cb15861e2c3eb8a8d0a6a031c0d181e9078a0c9c094913683fb2b3c573816f158207de2e4835883c71bc445a80910f021f5c00689bd043214d406389c5034607a426d89c723ba1ac44df830303ed0766006806d0a3e0e6c2b180bf1e2e471c10b873b0e6637240ec89bd073e27020ecc6fb0ada18240ec88f7155a15040cd87430dd907662b4839d073e23ec55e870515a205ac7108ace8163147c24b85551a660b4c72d85cb23de18244e188fd04261a4c4aa800d155e167c92782b1238e1ce4058839b073e3c5c56640b193863e3c56e8adb0ea6172455f80a79c7a07647e94075867e0c8c03a80a704260dac57180cb15c20b4c172851f0b2a23f4927800d03c5029e4e18075892e0dac32c82e51e9a01d44e688ed139607f44e340758cb23b7400184971e9a0dac1728075120e2bfc5648af502d6135c20f8d711b2a368a03ac6591dba125c1b582e505a60cfc191851f1e9a029c4398af300ea1e140068958814f029c563898d11f1029e10980031e9a029c03184e1016215141f58da286eb080c0e1433f8646125c19f86591e9a3b7451d89b1147228d40538a2c867f0dac17282d30646172c478833f11760dd4519437b8e761a448e24375832e0c8c4d88a3b0aaa16743a7806f14690cfe191836b05ca23c451d851f0b960b4c2aa860d067e289c1a88535018e06541ba8a331eba05ec39d4375864623c451d89b1146a28cc2ce91430bba1bda19fc395067d0d8e2e3816b0d390cfe1918a30867306b42388a6883fb135c2a081fc86470b8c1b5431d92a226fc13b8ac6861b0c340c98a3b15722a4c304841b139a084c2e48b0515d90c361cd839d11a62d4a185c5a723b508c6118846107c22bea118c149056a28dc18e846104610526138895308ba256c274895f12b6078c4a7827112a61184118851f20b21ce43638957176a3bcc26881491fa62542138c271129a257c0f1847312b60c2c28f8759061909c6191895f03c6250c11d894f04e22fac3a0893884e3253c4af81e304e23b74786895084e3257c0f1894f04e208c43c5895684e319642e5895f0476253c4ad91c70e721cec28f85550c1a0e7c3018943203a14d41a880f5018e23940ca827117120b4c49c82131f1e05ec4ac432392be256c2338231063b0e540f140978b560f6404b833f205506f60de90490bed0c36233894e82df05bc71e8fd3042e3cb20d4c5571cba0b84505405380a606a210eccf1020232ea0e1c1c31a9902be0578ad881f7119c161830d20a6033c230821d01f211ac42a885710be213442980fb109d0876161830d0dce42e40d081a5030e07bc10240d3843a034c787430d80aa0b0c0d090248617252c1c7895a85f7170c7df42ad8b8e0ab217cc0491fd1026e04d90bd0bf90bd62ab8646858b0ff41d783fb009210a41c0850506a2189c23642bb8e221ae425a42ad8a8e05ac34740a99d7602a2151c603064507761f783e51a5d02b61a4919080e71cec35f852b060e3f92032caaf015a21540328aaf190e2b842e5864f0b5211ac237848f190e2b845668a890c6a2b6a032caaf190e2b84327846b0b9644bc79285a91dda3e747a6850105a6499431382b1059e222403981dd00ca2b6a0eec997127e077447440ad990e2b842d4864f0b960a8c163846308d602b444588650a02247c44942a385c61cc2026c6110342031c1518dc7206a013426740df858a14cc0d0806d042a3ed48aa823301be055c6e342a7a12e0b8c2c182c722e50a6e8d089c285230b5c10984a50b461c6c3a38e10851b284c545425984d62a4454289b908c62a1c2348a830b3211fc2e0860504ae20e4076825904ba20643688e3884d72a141468a89073a26e454785c10c0a11e472c87490e8e1bec367884b1c72373418b829112960b3454584a50b461c6c104821304d6289c71080cf19160c1454690530a1a17342d984ce852326e41448a8a851b11a4541428788361b7a13ec4750dc509ee3278fe284f311c4596417d82ae05f212dd0091d2d094e23883a11c72106c7fd83c6849b172c327925e83d3068c0f4422d85722342115c319004d05e62e1854b02f1089e17a8a2e84470c2c51741ff873e3fca0f3c4d10dd107662f8888083ab41e44e041cd857e1d820c6c5c3137105f62e787b901d505e616d83bc82ef289c17d8a9080e301c45334161894e066c143400980120be20aec00904f104fe00485ea81530024054412d8012176a08ec00903990466004880a822f00243ba411380121e5207cc0091c7503d60049054808f002402340eb80121d7a071c00921e902de00480b681c3002482240df801205da06ac0091bcd031e0048518817f00242c840bd890229fc75840bb861a296a05ccab924522a9a059ce0914bd02be47d82db138102ae2d0859d12d5029e2ca91c70e721bbc301853b09ae096c26040a1840645540f34093908e20c441e869b111902361ad83dd076d01ee44d8e0e80ef0ad4075406988f23682030c54b00c1015e2d2822a80630b14200402f8aca05e2016d0b9054d00a62d182268023160c008402788fa261a010c52d08b5002e2d182228013015c0048105027d) (ReplayFast.packedGroup 6 0x208c45440ef859e14cc2eb80ef018645541549053200203ec32b863d151e04641c68aa281df3f1c0df80ef200106fe2eb865701be03ec4e485bd037e2a3c1e58f0b231d03be2eb823301de0a140df8d50806f193c01b40a380da085408a8304807f0cb401f4025804a028a03ac02500e9016e012805a81bf009406f41e3804a07a20bec02502f90446012811080cf009403341e1804a0c4a0ecc02506a50746012833a839300940e4404b804a012a0e5c0250cc5071601287fe8233009408c41a5804a0cda09dc025027505ee01287ea82e300943f4416f804a1f8a0a9c02502a505b601287d682cf00943ea4161804a1e1a0a4c0250f9d051601287c8825300943e14127804a1efa091c0250f79048601287b8822b00943d840b5804a1e92015c0250f41006e012801a804f049c6a54025804e009410e40278056184c32a80b5004e123c3a840278ea202d401584950f02184c00e8623004e1e8a078c20b06b1009e0788115004e1fe41c887f2822b20041c8880681e320841c88810804f1ebc18c85c907220e3401380f10f99043e93a85b704b500ae01587bb0f5e0e54235879e805702d4412881b0caa18ec015802507220e543f282650fa503c623387f908361fb205ac02500560e0c2f387ba816311cc751403f9fa60d0c71e81850baa15448e580b102ce02d401f40b19fa615441d380f1202a045405840f187fe3f4c20791b4816315ec1624063803a125c7b5806301620a9c0a040b188d20072031c0f1003a11a405884970aaa483c0318f6b072a05da078c497021e00748fc82e504060b8c0018f6b08c603c2087c10f00be0b9424b926b1cde0712087c01d0406000c24b8f6b08c60a9c078c46900ca088c1008d83061d02c600e809d88d20192037c9c90122018e235801d802a272403191ed003a005455a8903013a0c8c00a801d00c647b424b85551cae3a0456980b10b3a3b0c1cf8f5d0e7228dc0a08213014e3e3c0378af08163005457440a78d52186204ec01515f5018e00a8afb003a125c00a832300c626dc5308a5714e229dc2e48339083626d45ef8739148a1b3c1a88dfd062e403a031c01d002a2ad4562801513920e7410985c90ea62ba200ec015064628dc4e48afb04262ba422e8ad3003a03c4562401d803a125c0538308803b0c8c00a8a37139202c44818afb092e2bc404e8f251dba2be4562859500c6084c30481511d1a0e84061801d15a5027600a89c915e2171c0588361064628dc48182d504262bec24b836b0cb20274562810f04e61a5c32f8f5d15d1043e4e4810f062e151c16a819b092e0fc41c1812303c200743468ad30fbe04762338a8e821f171c2a382d503363acc261409d8a8e097c1e0809d062e0d8a058c497208e0b945c440a7865a0f02051c2c9024209443eb8260811b07ec102407580da1f5405f40418e0a38f419682ff02e22e3c051840e802b00545768075002a2b8c24b85551a660b4c2e591ef1cb60cfc1918373008211742308e8101a20c345644041811a1474252890703362734109860915ae010456485c907421c2437d914302f62bd2046c5a30b4a2ae4006895e80832b5c28e8907033615044e682130c120104356897b074601bc57a84d302c21bfc223809d02a222442d18ab880df0ac43828e3d065a3f4c81a8145078217c4440901d034a11b2020c51d094a150437d880f22862a4c7a88af4802b147c24b855500ea34cc16985cb23de0cfc304860d016200542b2856f041215ac106821311da24e42a0819b00da02fc8e3873b0e0e27141a291c70e721b3c363873b0e0224e400689bd092e47bc47687810aaa183402084611382094c4df805b116a01bc2ba81ca80b714d406381a303f101064dc80a706923a044e04015867e01d4058851f092e155469982d30b9647bc30483230c1a005402d859d023a239489282b50e721ccc3638dc920e20a544578195008223ec22e84611d0223dc4798ef311f101062ce810f11ee01043c5838911e5016e28f84970aaa34cc16985cb23de0c8c04685a111ca0524150805a823b451c0a4924e821f119c1ca88f2811b125c2e591ef0aaa34cc169851f0646471c3998dc911fe016e8a381490745010647688f711ca07fc4804015867e01d405884970aaa34cc16985cb23de1824191860d001a076400c80410e761ce400a84611d023c5c0018995076a163c06884610d8e125c2aa8d3305a6396c2e591ef0c1a0b2402d905d04ea0a04046859d0ea6029c26382ff03a209a2053c9b9137e3bcc4de408d8d322b044e28ab10b92477413791a915cd016e1ad84d10be22204127915b029a04746b687b30119010600688c902d900660cc82b705420a5200ac60d0b96125c8f78e5b0aaa34cc16981d9001a01b428f8609021e471c39c87331b92016c00c8015042e02fc1dc8041116a22bc7c7924f11960ac40534041842e0b248ad8157049e01042f88fd2821f00342cf80cd8b3a2ac202dc60d0b96125c8f78555001a1824066805b0f0223b44de89c1116a15040cd89c50f161d344dc83450a6a031c0d187b91e1a26fa02dc497238e1ccc36a87390c1a172c8f781d9001a18247c7805b0b921d4c1ac8ace80b7163c24b85551a660b4c2e591ef1cb6016c38288c3021e0b243ae85b30be246b202dcad10f6e232c5618c950f72030c02d835d00a24482066c497238e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc425a84b909a2134c09c83911fa62c1a046ca830b062cbc4ec8b250b862ccc585886702da124c409810c80670004167802500f2055c128875d015a118c2358469006614f404683950b062abc5068bbd0b8602f4713885516ca11bc409816d0219023605680330a7a0004167802500f2055c0a681cd0eba118c2348395155e28c45cc89790dd6369c71f86330dea06e4507805183a21c12019c02d08d22aec16784690002118c016802500f205340198ad9029a027a019caaf1786099c5ec4025800214cc932802d08c611a4019814d02ae092c012808d00a202445728abb15b2027e0148aee812300b4299800124ca195c05685330002499423184690c1617c409f8121072a02265578a310112170c2df8a01141a283c8148fd3037102264bc8e110e921bc45cc838f16ca204c42a4051815a00042999265005a00cc012808d0496055c0a682cf0062118c235806d08d2182c54180890c0a02441cd812107620ecc02881490cae0a0404f89d714862cbc2e18290813f06343028a83013e275452082911649027e02884751cb21d1471781e90892030c1a2810b224204f409d80e3208102465418275017e04fc2da80cb012220e44ed8a4711d62cea048c0710e6a2caa046c1a11e12035c0be8656811311ac0168a94804b00b4231846b0112009412c8b2104f20172012c00108c600b4019808900fa21fc8ab814d08d2009401e800b155a11c45c6400b92ca00a4005841b174d00f62528aaf14ea285c5d88b9d1732168c30485c904264632012c00108c600b4299808910fe455c019807d007a092c0ab814d059e02b493284690c1614f4532808d155e032c4bc8b990be20a0437580251b4e01ea046c605094a11e423a8aad017627cc5cc85a3027e170c10986eb07361972044c469015a11ac231802d006605341cc804c804b0bc417f85510b6600940258fc2809b2abc02e8acd069240a40264041872a010202ec259166d01365ec8fcd17510106541825908362c8201ec46900660534016846308d602b401cc23700d612c412c8395071e2abc8148b5e8067000423580ad059e095402e8217006607441c94033800200dc019802d08c611ac056846900720e54541839501222a545138a8b11d62a1a01cc02d08c611ac056846914622b945448acd0692010201bc001005a05a2018c02d0a66000493282cf02b200c403c827f0cad00c6000846b0a6600f40ac82cf007200b4231926500da11a408280fd011e075c8d581cf031206740f1818f049e41bc8ac86570bfa163c18a84370602060c40e84831eee0c6a016c00108d20b3c01b80cb01be07ea000c5330002022404f82cf01f606840698463015a023401880f703ae01340168392809b153c06a85d105c2013481a8378811b14cc0008089013e153c06a85d101a60b3c3058e4f0c9a02341178e2300a203dc81a90530232057c19e409f811200048f982cf006e03ec23180ad08d2027a044c18700a2022400080fb01a602b423482cf01ee3c3c82990010036195c0c59041040a02840c78315239e080440b418b8002061c07b80ad2002195c0698051059e3c3c07d84691c4608cc81b824b0316205c8e74233a0a6006c124820183060e4a0f4cfbb089a0d245414187859e0004044860b045e068429981d7030e40dc177409f847a0802044c00101a60b3c0449053013e074605a866a813f0004056896301f6027a044c00108d202b423180d301f602244b180c303d2074404f41e985a621544298827109d022600080fb15ca022454a400183d20004056846b043b2a541ca8ae4841f0e5454141fb815a0e540fd41e9859e11a4056803703f604de1ca80ca81130e54056404180822a0c4798a89073e0b640f440418a7a3cac29082190112170c16b820f1c4e3aa423788fd157e2154020819b026e2b7210cc395155d083e37a87451c5e18a40408449073e2a0c0fccaaf071a2a5a0f4c4751bfe2062000c46303f2000410780ad0a7a11a410c8349072a0e3c7958aaf073e21543028abf12aa2a742d3820d03d2270c56e86f51f1e1d1a10cc46b015a14f42348a83073e2a244a584750b4e24ac4dc421188ea1204584420f88d602b45438395159900062318a2f08d228ac23580ad006a00040fc8219041e11ac056853d042228d42df8e27144d08467e984d1144e15cc42b400183f20864107846b015a14f40008a3503d200d2107c46b015a14f413583491e560e5452e41e9892607a2000c39f094e16fc7348e270e8e1d144a287891c5e083c1088fbb0002112210cc475146107e60fc80ad08d2032c1ca846b152107e623184690432175c31481f883fb0e540fe42198bae11a411180ad08d216dc2eb853d019625fc754847508d60a32056c0ad15bd007e0c8801e8403212c42b885309ee213a0ffc46315b107f62358a8283f711ac0bb41f9937a28ac4198ab681df096454a40ad81de02b423482cf006e47cc0a040ad88d22ad47fa81f908d602b46e78a8e815b2ba47fa846b151e02b436d41f988c60d1c57e41e9834a01020dfc415179a11c45dc40ef9fea3f1c0df8af901de220a0dfc0ef1f8e0b3c01b846b151e2bf4120882281df3f1c16785330c1606840778af904f611ac0df80f7045e075c0c38a8f15fa208c1698fdd1eb640da0dfc0ef15f211ac13d8fc722aa0aa416989c9037e2d1c27c896e837f) (ReplayFast.packedGroup 6 0x217c46487330daa1ce42cf88450c120e7c058884d06a21244887804f10b2227c41b408f88d62154428841b10be118442984711ce902365e6800717d1022605a8116810f1944022407d8b820e845bd87330c3613ac2778f2a80f70b4480e804480f328dc0dd8afc80e7182415540718c1208a202dc58700b501761af832280a3054c07d403f807e4232027cfd31c7a06141968551071607cc8758174809b181c14c404b8c0e03b2023c5cf07b501166a9810119cd01066288101180d00f60068a82806f03940a240339c1e0b7431640318aaa03e2003c007006600c407d8a3c800f001c01b80348073181c25e4007806e00cc51e803101f62c0c292803912c22aec02080c3000e00f446c40078186149415c800706962aa2020c0391552258455d8039160601044558525045a185c39986d5239a2c044308da509a245a48eb857d04121dec13a82f9159501064558525045a185c39986d511b247c4470403d869608b400340399606181c55d88ab073e258401880391b721ce439d86f1007a369426889cf065e389201ec5611fe6287a01cc61101ea2342019c96115fa00cc1478abb115600dc5f788d1041a0e7c25286070072372432e9071046a1a1434386950e7618bc77b8263144900e60cc814f0a3a1a0c0db403788d600c201ac65506e900ce0008b0312c22aec29282b51156185c39d803110c200cc15a852500aa000425289090efe451c55482d317120a7c6734033957622ac29282b50c2e1ccc36a803100aa000457291f10caa2aa460d80f480632aec018803300022c0a019ca9500e63d72018ca95157600c4468814f00522b92018c99d12ea0e544d7402d88d2005e55a81fd155d004e0078045177d003e23a88548017026404b4005886a01a2000c533059e00040058105004a023c04a802d24ca118c235806d015a11a4002819d03a23f0c0eb804b029a091c32b8013002e003c10c4017800214cc0058105059e0014047802503a202b423584b080272a0c00989d9164a2cfc58583ab165d004e541800f8a3a01ac01c842d0b9e17f426882bb0549001629982cf0002002c082802501e645540478095006200b423580ad000a053401981e30036052400b853d007a00dc00785cf048a41040098b35009e0d1454584a50a3a229401a8b8b0e921bd431989d708f62742007c00108d611a401b8a83000a053400b803d0a660b3c0058105004a03cc8aa808f08c602b406580410b6e25fc0078147072201445854037815a11a409b8001000a053400b803d0016023c1678533020a00cc012801b08d611a4079915508c602b42e78013096214f41ca8aaf03ce022200bc0010016023c1678533020a00cc0a48025003611ac0798095006200b48208b35002e01aa019c001000a053400580f322aa0414016846308d611a41678033006e011c1229159009a292c0cd890e809b3314672829314ea2964537802914f1011e01980010a660b3c0058105004a03cc8aa8087005a118c23580ad08d2011c009806a808f173c2e6805c8067002c000800504860534079915508c611ac03680ad08d2182c01e83b1017e16d42ea85cf01960e54007ca83001e01044bf810f028e00ca020c9db1676291c1098090806711d40384005806214cc167800100160414012817501e6455404780fd012a021c016846324ca11ac05684690c16075c0e78005032a068c0f180330026011c020858f02420bf412790bb0932133c13a813100ba024c12291590ee22154436882304b1010623480010016023c30582cf0a66499404a8105039e00cc05b80fd08d602b40128013000a011c0eb81e3034646ac0799155005a118c32b824522b241040208163062a01b40268300808342ec11b8499086e04bc6c9804110a9013619a8ec51fd203fc18d40338b061604837813f231500960cf919e80270004299800b01e645540478105012a021c018802d08c6499423580ad08d20b3c30580250066004c03c81950a1a01ec02e803d029a013417e831f016e139421b81ed0cad013603e808c807b013401e407da082073a03dc01303060c9c8fd81270a29017603d8aaf00ba2f0c03e8bd8811b2cd4088407b872a2a0c4b2807a80fb157436483c880f72a0c4ee8b3f165a292c5a2890f0b46084c30384d302a101e6000853300160414016846b015a0b3c30581d7029a0574090803d072a03ba026c46b015a0e5412c403d801642ec00080fd01e600b4231846b015a11a4026915908de04cc43f40338a660004005808f020a00c416782050291009603e81e30251002e016800108c611ac0568469059e00943ae81cd00f209440a681570b0600cc005853d04b200f41ca8aaf009a28c45cc8ca710fe25e437581d11026369c0b3807b00fb154426d403d84b201f41ca804c801700cc056802d08d603bc005839517b1002e234800108d6118c01682cf004a01e40a6803301de073401e800b157500ce00082cf004a01e40ab875d005a11ac019808d13ba027c2e38b4500a201aa04fc00108d611a40198a8308c600b40468b2d073e181c167802500f22cfc2d180ad0a3a129459b82510412055c0a6875d0cba1c5c37586dd096a47c42698b1500a22d12046c46b00662a24000846b08d200cc5418463059e02b4012875d039a094403c8157011a08240a689b90123168c28e86050b8603b452086f50e92)) (q (ReplayFast.packedGroup 6 0x1ee000891c80ef0004581407380022bea034c00112bd019e000846c80cb000429b406380022ae2026c0010ca9012e0008ae28083000456b403580022bfa016c0cb0086083415a8603073a169c1f1841b1f9210d439c830b005a00d425985c9014e01cc169835909f613b4655804100ee030c878841b00c62b541f18435009a012a031c5570a9e24da026c5810ba218dc4698b7708ee3292025c64d091e00ba01ac2b51f921ce439986d50c06083418585a707c6286401a85b505ee288c2a7804d009613bc295870b13ee276a026c2b51f921ccc6e486d50836083414a84fd0e16282423089db17be2712025c2d30c9a210424b848f13d61e345044035856a3f2439c820d0c060e742d383590e36282427684f308c213c44ed8a23071a210403789ea805b010c15a8fc90e720e7430183e3086a106c2dd8225008204246084029869636e439d873314aa0a8a013c00103e10076000807a802f0004564400f80020072003c035000304140008fc70002003c003846b001a083a003c00707cd003e0008aaf001a018a000c46b00960004007804d002e0eec1ca8140802f009c016804d001e000400b84a90ba601940a68029012900b60268001001e009c0168b0080cb01b4160821501d604540348122809b00040078027005a0134013806d0776000400b864f0b9649942808eed08de18d4560864f24ca1404092802e809b0e5457e402d802e0e5401682cd01422be2016c395073e108c36e874b08ea208c1b485cd158a0b4c314817100f1009e003800f004e00044ab847506cd009e1dd809101be00ba007c0630776000400b8abf00ca270c1dd80cb059a2b7c1a48ae50a7a170c0078a31004e21f43a486f4804f129456d400f8b9e05bc0b080cf05a6003c1de40019512009c54a8001144e06645478523151e2a2c25285a3009a26e2013c0270002005c542886f144e2a0458784731d622a3c36e8a8b0a7e13fa013c001077605da000c0071296005c542802d0776000454a802d0776095c16380a11521000610a806d058e095c00085d32402044c0b08123022a080c03380d701e601a4090876102aa445c0e1863f004d00b61dd8017150a001c4a5816f019e00ba00bc463002e2b342358a8906922b7c0168fcd15c900b604e801788d2005c074847108d60f8c20d802d01de3a7404ac39515d1018e0038954806f00dc91540619452015e47a82d5137500e61138ad8800f001c016c46b000200c403180c0800f00c400381ff000e0004069802d01ca001e2348007005a000401c88c1156a0acc84089bc8073001c01680010072231c56f82b30a7a0a6a01cc02d000e00e404a8057056611d41cf85a7041a038c0bf806115e1025602b82b308ea0e7c2d3820d210205fc4e38061841a11d41598061138a03dc0d288ec80af169c00080ec8073001c01680010072231c46085a701d900e6003802d00722b6c558819915d22a7c291853d013d00e60cc84a50a52015c2358a8915062a3c540853d0071015e02b81f8800f11a41108006805b0884016809188c62b640488006805b00b456d802d009611d407c402d805a012e0749262805b0004220802d08ea11fc04088c714622afc16380cf01aa475c4e1870511fa2b7c56e90e3032e0b6c156402d820a053c04a8105029e169407e802d0416170c02541058002231c23588bd072a233207fc493145903a60748463072a2b4a07ec46b005a40a44dc40f99466118c16380cf23ae11ac56789c5005a23fc0bc8a8a81ef27240d989be81db1d0445a409588c611ac04a802c81d3118c1b240e585663fd423190811381004600884c881c70b5c8a48db70dad037e000806308d6030202ec05d00c5036e421890281ab033c35340d388c62312003c00715dd014e02c8052817f171411540bd803604843ee40bb801a250a05bc00d12a5019e15f80e900cd02b62ab8e0a80cf08542d6403b89ba00ec2a9831100ce0c840b9801a814325fc2cc85b708ea012c1cf883904122dec13a82510d8a46fa04fc0bd0ace00e202bc4a5060e0d242938199073e18241b6814f00ae1bac814862b0e0502668ab80fa812f242471f8097120223b42e18e0f0a9223d447e847908ea23e469a88fa812f297c481409595b62a248148acc8127033c0184091877600b2047c2e3006101a610a806d049e0f7c0a580d70241013e10f8abd08ea2b2a018c85b01b600be42a802f10960e5442d402f88c2023c427802f00d20244049884d06a21244437910f006243e442f82d3009e20ac416885b106e167c42c837b1f31024e427885510a647c436e873d08d6217c464885a8123214c430885508d6217c77d85c3106d01a6017884f10a60e7c42a808f10ba100c03488610b6e09f2034c85d10aa216c1c8884d06a21244887804f006243e41698859105620b43458836805f213c429839f10aa023c428841b08e2216c048885d086a16642dd8069106e11ac42f88c902ca3bd43aa88590d9a1c94017406990ba214442a8861093a195c034409190b62154429885108e2024443085c11ea6024a048c091109a0d4442a885310a2155404a8f0d10bd025630885310c62093414e80c681230e4442a408f90b6023c4278861108a024442988370dea1d1432f88c908be217a048c86110aa0244049c46b10bd0246422859f0e8220da047c855109e023c235846110a6) (ReplayFast.packedGroup 6 0x182017c037133211d401787331b4e21c4734892d15e200fe249803e805f01cc7c0802e80d72be42db8bf3143d011e0058031008e0afc0398af90b2a459c4818afd13921b8408e404780162be404580470381002e022800b15fa0e9c2e780eb15be011e01b807300f2119c3c18a8e8017011421485ab008e173c300804d0015011e0228047009a3afa030c03700e611d46de86150e66369c7348af116ba2a8a023c045006210a42e7804d05e6064414185b10799011602280308027004c0394045808a00260078009156a119c0734045958a2b7c01b8441037e01cc0228ed90b3a2ba2022c009023a2ad2017c009005e260a01bcad308ba007a017c46712dd007e0048ab48027119c46a4009877600bc0098ad315be007c00480730b3e071c57e401f801e004c0398adf15a62a8c8f886dd0e7a26d4574401380260ebc56f8f17003d004e56f8ac500262bf4007801f95460e342308a8e80272b7c3b68072801301cc56f859f07760024158802f146e004c57e801f15a607840ec848915462b14869806c803f01cc0098afd01b22b7a009c07315be28dc1dd802f001e064c5518ad308e61d6429691f3119900260188013010e0022009c00900c201cc56f859f0c321ccc36a800f00d5002600480c300e6167c0268619008a1ce43998037146e025456f807b08de004c0df91d322d215f42c1858f068e0134039859f0c062f3450f80c9135e0e7c7f98049008e2bc420885f7064a007a03dcda70daa0eec03091d3011a45a410d80dd0c2239a4578855300f638341df80b5030204b4103407b95be01ae56991f1154500de00480c3035a28dc307804d008a02540d3806122d200dc16f80dd0392086c24682e700f61184035407b80e62b7c2cf86190e66369c7348af10aa6031c28d807b0b860fd4551407b827e27ea004c07b001201340228a37012b0b0c003400980c20024043c193001e1184444407b80620024039859f0c321ccc6d38a37020a00dc0e4848d15fa2b1470d8aa280132b4c03d807315be0eec0438849052e1ccc36a844b1f76221400490f90025021e039839f15be167c04386190e661b547dd80b122ee11bc23a8345021239445bf408780e62b7c2cf86190e661b542258fbb14c211d48f68a7c80f70eec0178ad3073e01cc56f859f00f6186439986d51f7602c423a8a53001e29f203dc3bb00ce02641cf807315be167c30c87330daa02c4003800f154501b6230813c80c30eec0174009835a0452001c003028e172c32385551532000c0a38ac50006051c1c88abe8007000c03680090b960bd47ce8e7d0f1e018403d816b1ae20fb46928031025633ca03dc06d00c20c642e586470aaa26ea030c0030b960bd473e878f012a01b403080090c8e15541c880871ade36740b5841b00f6277a043c5cb05ea051c3238555010d025600185cb05ea39f43c7806d00c200240a386470aaa021c03d8aa3063236746b7841b02d627ba043ce7d21de0cd48208cf48007172c018911f028e191c2aa8003083201b455180bf15a501ee2e582f51cfa070c2d585f720823b12036c0610b96191c2aa8e7d15e20e4455040619cfa2b742e586470aaa14e47ce846f00c2034c04e831900da01ec26887370dfa1be436187110abe13bc1bb407b9b3e134c072406d828e034c2e586470aaa0bd473e90ef209203942698cfc80c3172c32385550182172c323855508ce2abc1ce806109a201ec043806d083202fc2308bbe80db17142e585f717aa01b43a9899904162842043c5cb0c8e15542338aaf00c201ec2cf839d1f3a11bc28f84d3213611845de407b96d2134c5b240618b96191c2aa8a9d0b3e1cdc37b865f1eba471c5ea40098b96191c2aa82f51cfa052400480951262245428f80610e6e1bdc717865f071e24346c49059124e1164557406189a624ba004c00907220522004c5cb05ea021c47881470292000c32385550a723e7473e860d123201ec473806d037a17ec03080091a5a364203dc00302961714253807b0a3e172c306820d224a168415e873b06b20e7437d8913122212fc24785ab01520772043c1490b96191c2aa85390a1a3e7423782f51cfa021c1c8807b1226246428f814b02661c3c2af413380f6197c09986e5056237d4473414b89a6245a043c0871f3905262e582f51205051e7ce84950061051601880d10081050628f82b10092011c2ff859309a21a9438682a4827f386c4f44013802622a209eca8f01be150c54a413b8b6e18141ce91e72306097438c41138226012a09cc00d0039045e10a8f5b022e0bba059c0b31191016e1d9802b00b504de086895280fb11fc03e40f19b7216842e480f0826738bc32f81ae826307ac025412f806204bc31b86410b063f747d48374825f172c094c2e31cfe03b40848374824b076c091c0ed06e904662cf847b0471045e02881ef0dcd04560d8885482272b6c4aa8da5118d044604883910095021e230861c80030004043401580020052087c001046104360008270821700041eb4109800206a205cc00101710416000836e810b000404240fd8002407207cc00107c103de000830881e7000491b40ef80023a1a076c0010cb103a6000865081cb00045eb40e380022bb206fc0011525035e00089cc81ab000448340d380022f82050c00115e9027e0008a3a813b00045b64095800224d2048c001154d))) (q (q (ReplayFast.packedGroup 6 0x1ae020803d006100a601080770a7a00a431685c301ad00a6025874705a6011401080770c0a00fc0038063073e035c07785c31fe200a40344045804201dc018804505a639fc0774045809600c401e8041004201dc23a8819009a1b7401f8063104602e40118493013232c46cc80f505d100f623080d11b760e4a010c021022100d601a8003010a00f401ac035009600fe1ca803e806b00d40358016806b018c01a804b00ee16dc04487470dde3a5c2dc84d101423f4c02240898d761adc0208091028a36ea035c077019600d4031841d07c616640768479069e10d43a3874519561b3c377865f027601aa01ec467007902060268d59020233aa028c39101121104040805115510226220808101122a5c5548efb0b8626ea044c51f1b7a1d6455d40878cb626ea041c34500f71c2c54c40658006019401b839500450196001800680a30d5401fc4670045003e0078952807b00c400a8050804700240118031002a047a011ca950012008c06f853d0a3e00f401880cf007e021c1698daf038a48740bd846f00f61534542403f80ca037c29e80230c5201340418375007e2a1c736808e810718a402680650062037c01e851f0a7a008c645896323460ac4861909f011a170c2e084e31e06276c0a08a8480cb008c01880cf0c52020c026808b05a636bc0d5806506ea0374044408b8062022c047403d8b3e00f40554087810e023e541800d01be147c22e8a89150e252c4dc85a105f50236314804d0385021e0438031011711bc06f859f0046022c54381e1056208fc4dc408b81be167c23a907913ad021e05980de81070844591847b160d008e4dc8a2701be008c3e2894a804726e451382d701be008c541859f20f2002203dc94b0286037a03cc12301fa322c01840738c1a155c070406f88c20024036c021018101861078aae80bb14f42e180330061016602c80030445016602c805d00c2032c145806d018a3c344f0406d86521cf43308b4908e2128a030c3910195017602c803101ee47b4065805d07220ca439d86fb0c9603140b289e680bb000c042405980620054552839115c100be15a802e80a302441c780de808f455c0184043802600c201fc2d31cfe20ba01dc963006100a614480e2803b006400e4021802a00c200cc029000e008400c802905a600c416f804d027228f44d885af145500b65188a2b0a8628b2010c0190062008416f809e804300a40034019803203e41478029009a006409c8461009601dc03180d700821d042d180e2803300a401088d10052008416980190426273a010c53d05a60084006851f05a622d485587450cbe416446040298062005408882d300620b940018015001a00a4557851f20b21cec34888c703be23f2014c391145226ec45f922f152d008e0068008803f170423f85a109a9003e56c8a2f0f8a2702002c005021600a41fc802d06620ea400783c30006007c1e880a700de020c1c88008801f042c00283f9005a0cc40148003003e186439986d523da003c18e8d89010500161fc8b01000a042c014802d066200ec1c28f071c623b9418e80830e660e9c01f8da7075211d473480228077119c002402d88ba00161a6810b000a0fe401d80d10326010c0878fc90e6637241cb802d063a47b453d867b078500ee0858029066200141fc8003003e18643998dc9008600ec1cb831d0ba647b424a83c30cf603ca01dc34d0216010c0168396800b001401d8b01069a0fe406880471b76123457080e9063a10d423c8e00808f042c580808315c20f5408c8008800b00ec1a680051236020c1c684610709001601d8b0101d20fe41a68c8706b612345a18005063900ee580834d02160cc41ea8efb123500a62ca81f4804725644e3827715e5007e085810d056a0e5a009c01323c6004c00f88fb039601b200fc0031212002406a88e5019e004c6d788af057214f447685c3087223f2009c00300120b4c06a80970e8a197c00986e511c9004e06a851f001a416447b40038006004c03982c300f5000e0188003008e007c02e8060803f0024171804700520fdc8f980cf035647dc02e812f0aae3eac0d3801f004647b406e8fe701da01642be809b007601940ad84d100f1011e023855700a201ee9008031019e3f9c004807307ee01747d580ed021201e426891cf1e0a007c08d826c80f3044c0228391129a22fc6d28a9e808f011c001806c80e7000c049919900620174036c0db11f9018645280088053000c004804701264664452401380c2080a001c06d00620b8c0c9805d0012147c001854123ee47cc06780ed00521e4c24a920f00263a5415883f70a02143428582af0afa08246f984c50476185c39d87010abe13446c08fe914e60ccc25882750ef500a60398abf12aa2a744638acd08fa00a2039c391153226ec45f8a9b01e22532036c00900620174088406b81ae23244de400380d6023c001406b824a01868f98030808f017401840458722024201bc11701f500462c18010805f043c09b401f85c202b2005c471050d002601880090015004e24a920f0252153c1bf81070f25002e00f80450062011c0058af900d62bf40398595074e00bc01b8ee50c2a004c0528099151d00de01b87390e661bbc6d3903d00c2022c5088b69019e391c01f8933077e45a41e78e0c80c301cc2ca803708ea21c473484eb15e200fc4f483570832) (ReplayFast.packedGroup 5 0xc439986d50722008c47a802100161d5c1c880070e663724043402380e647b40414005953a2abc56d86c1026a00c4237800480430a3c005802f001a00840038a9707222aba010c00b0a3e0e7c82c87330daa008c29f834b0162008456d40238e661b5400b800700161104147802f001a01642e5851f153e1294011834500e236ac47a846f23de00c2011c00700160adc45f82b1051e00bc000853500aa00942cf80070002110400b800d153a01cc47a8a9f0a6a1cec37d800b00b2172c30689bb042607dc8a18a991542153c89f80c700b60cac0d18074802f001c0058051153a002c49180168043180c39d87330e9a1b541499176802f002c010800780620054147800b002e00a40138023000e00b47868aca805b017c000849314a1009e2208015009a04e4005802715760bac03e808109262aaa014c031002a01341478017027200a455740178002005c165802980620054572800b0a3e41643998da70dea270a00bc031003a005c0118441002a00a4027846f0016232439d86f10b3e000429a805506a20dc47a8830315ee418457740298016232439c86c70b3e000429a8055002a02042498acb0d420c0c90640238016167c01880151c2a11d43a08081092626fa00bc0150016005c23a808109262aac06683f2803b119c00040179b2e00060368000801f23f432d89c2800b47bc47e4001802e008c005801d043a00a4005821d001e005c0118001118a0d5423a88c68003003410e8005000214f400b80230016147c01980b70b4200b2019c00b06aa0d247e68475157d00b656684f115790006000800d0062002c10e800f004601341798ebf0272432c1ca84e3006638341c94005843a003c00b80230016079415c835508ea2552000c00d001e0014142802d00f20002016c0ed02063542010c05115c9003e10e8021002e002c016800f00160084016802306aa11d44aa89c300fe0eb2019c95513860bb447e402d8016007400b8023001a00a655682eb06a90086023803b0016087401085a100ca2552010c00b0046008403289c280431b84021401d8776019c00bc01700de087200bc023071e1174030802300163ca43998da7002e0ebc00e80211e2e00c2010c9bb0dea28a200ed23300ba26ea00bc00b00463ca43998da70a7a117401880170a8617040198e1112f200b200bc0230062002c2cf8a99137e2dd437088f8801703e423084670082007400b802100ee012c1a7874b0016018a00ec04b003a008403b847500d50076022802100ee00a4018803d0082012c026881901ae1b7401a803f003a366424980b8806b008403b8035007e018c41384f9018605bc03440298052)) (q (ReplayFast.packedGroup 4 0xe4002800715b2002c00e8aad0b3e0752003c005000e00c456680150ce9001e2308000800b001c0028a31000e00040068467019500360008467000e2abc00b8031019e0034005823b0b9e003c00380010c060e7c46489230e721ccc6d3801f08de270c83c8e4705a6004c0d58679191603740298121003608240248127081a3e3c1958aa0803f3d4c2e189c2801b005c00685cf014600c2006c00d000e032a00bc001001e005c07d800b000e2afc098801f12a9005e005800f000e003455f8e15155d003e0018ae5000f00040058031000e000c04c806500a238341df8181040d001e0188391000a002c5148007002a28f423a8be701fe0202003c00b0b3e168405d8a2a800b003c1c880210016147c007861b0062001400b8007129a08340128023000e015a012c5a123da2a640fb89ba80470014003894d041a0084005851f001e186c3998dc90daa00c400b8671052a23d427e91ed00f5003e0038a9d003a00c400b80070016110402c85cb000a08ec010851f155e185c360873308de37248f7800e800b001401188c70016001c00b8021001a00140118a9d0a3e066400c8aaf0eae1b0439d846f03a6414456e4023800e0014010800b0eae1cec1c888bf03321a1c28f81b4800b005c003800b0882003402c85cb0042000428f80050eae) (ReplayFast.packedGroup 2 0x1200042308007001a00c400780cf00060014000800b0a3e2b64462853d1382170c0f289530b4236e484f8f3b0e760b4c05786f10356014c33c80dd00562b3c2b08db316c22b4418184d10aa602f40088340801f00648f1400d800e000c01b8000800f00042308007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27475 : (runProg 6 (evenMask 217) (s27475,get4 s27475 0) p27475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h32 h40 h64 h78 h91 h96 h110 h112 h114 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u3 := (R u8 (R u4 Z144 4) 8)
  have u2 := (R u8 (R u4 Z148 4) 8)
  have u20 := (R u8 (R u4 Z153 4) 8)
  have u36 := (R u8 (R u4 Z154 4) 8)
  have u72 := (R u8 Z334 8)
  have u7 := (R u40 (R u8 (R u4 Z341 4) 8) 40)
  have u6 := (R u40 (R u8 (R u4 Z347 4) 8) 40)
  have u16 := (R u40 (R u8 (R u4 Z352 4) 8) 40)
  have u24 := (R u40 (R u8 (R u4 Z353 4) 8) 40)
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27475 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4624 u112 112),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1209,(R (R Z5481 u91 91) u112 112),Z1209,Z1209⟩,⟨Z2220,(R Z5978 u6 6),Z2220,Z2220⟩,Z3104⟩,⟨⟨(R u65 Z430 65),(R (R Z5022 u15 15) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1436,(R (R Z5587 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2415,Z6497,Z2415,Z2415⟩,Z3505⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5242 u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1706,(R (R Z5651 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u117 Z2737 117),(R Z7053 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3800⟩,⟨⟨(R u68 Z1002 68),(R Z5376 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2024 u104 104),Z5750,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2937 121),(R (R Z7666 u24 24) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4696 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1288,(R Z5506 u91 91),Z1288,Z1288⟩,⟨Z2254,(R Z6062 u7 7),Z2254,Z2254⟩,(R u110 Z3200 110)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z5044 u15 15) u114 114),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1479,(R (R Z5603 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u40 Z2459 40),Z6642,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3585⟩,⟨⟨Z744,(R Z5270 u112 112),Z744,Z744⟩,⟨Z1794,Z5679,Z1794,Z1794⟩,⟨(R u53 Z2756 53),(R (R Z7201 u16 16) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3841⟩,⟨⟨(R u117 Z1058 117),(R (R Z5404 u114 114) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2095 57),(R Z5792 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),(R Z7847 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4963 u15 15) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1319,Z5524,Z1319,Z1319⟩,⟨Z2295,Z6214,Z2295,Z2295⟩,Z3256⟩,⟨⟨Z595,(R (R Z5117 u32 32) u96 96),Z595,Z595⟩,⟨Z1533,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1533,Z1533⟩,⟨Z2635,(R (R Z6749 u6 6) u16 16),Z2635,Z2635⟩,Z3677⟩,⟨⟨(R u65 Z840 65),(R (R Z5323 u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),Z5699,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),(R (R Z7422 u16 16) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3880⟩,⟨⟨Z1113,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1113,Z1113⟩,⟨Z2145,(R Z5821 u112 112),Z2145,Z2145⟩,(R u57 Z3011 57),(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z328 u72 72),(R (R (R Z4990 u15 15) u32 32) u96 96),(R Z328 u72 72),(R Z328 u72 72)⟩,⟨Z1347,(R Z5555 u120 120),Z1347,Z1347⟩,⟨(R u110 (R u78 Z2383 78) 110),(R (R Z6346 u16 16) u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3337⟩,⟨⟨Z639,(R Z5177 u112 112),Z639,Z639⟩,⟨Z1594,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1594,Z1594⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6831 u6 6),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3756⟩,⟨⟨(R Z915 u114 114),(R (R Z5351 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u117 Z1917 117),Z5730,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2914 57),(R Z7510 u24 24),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4176 u120 120)⟩,⟨⟨(R Z1155 u7 7),(R Z5455 u91 91),(R Z1155 u7 7),(R Z1155 u7 7)⟩,⟨Z2186,(R (R Z5848 u112 112) u120 120),Z2186,Z2186⟩,Z3084,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4638,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R Z5485 u91 91),Z1235,Z1235⟩,⟨Z2224,(R Z5990 u6 6),Z2224,Z2224⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R (R Z461 u2 2) u12 12) u14 14),(R Z5028 u15 15),(R (R (R Z461 u2 2) u12 12) u14 14),(R (R (R Z461 u2 2) u12 12) u14 14)⟩,⟨(R Z1444 u91 91),(R (R (R Z5591 u32 32) u96 96) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2440,Z6526,Z2440,Z2440⟩,Z3534⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z5246 u32 32) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R Z1735 u2 2) u36 36),(R Z5656 u112 112),(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,⟨(R u117 Z2742 117),(R Z7071 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3808⟩,⟨⟨(R u68 Z1010 68),(R Z5383 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2028 u104 104),(R Z5757 u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u121 Z2941 121),(R Z7704 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4346 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4732,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1296,(R (R Z5510 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2271,(R (R Z6100 u7 7) u64 64),Z2271,Z2271⟩,Z3211⟩,⟨⟨Z541,(R (R Z5053 u15 15) u120 120),Z541,Z541⟩,⟨Z1496,(R (R Z5607 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6682,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3591⟩,⟨⟨Z748,(R Z5288 u120 120),Z748,Z748⟩,⟨Z1803,(R Z5683 u120 120),Z1803,Z1803⟩,⟨(R u53 Z2760 53),(R (R Z7237 u24 24) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3861⟩,⟨⟨(R u117 Z1065 117),Z5409,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2115 121),(R (R Z5796 u112 112) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2973 121),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4975 u15 15) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1329,Z5530,Z1329,Z1329⟩,⟨(R Z2316 u46 46),(R Z6294 u16 16),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3260⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z5121 u32 32) u96 96) u114 114),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1543 78),(R (R Z5623 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2660,(R (R Z6780 u6 6) u16 16),Z2660,Z2660⟩,Z3712⟩,⟨⟨(R u65 Z854 65),(R Z5336 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1879 53),Z5708,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),(R (R Z7429 u16 16) u24 24),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3884⟩,⟨⟨Z1117,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1117,Z1117⟩,⟨(R Z2161 u46 46),(R Z5827 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3015 57),(R Z4490 u114 114)⟩⟩,⟨⟨⟨Z387,(R Z4997 u15 15),Z387,Z387⟩,⟨Z1353,(R Z5562 u120 120),Z1353,Z1353⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6362,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,Z3417⟩,⟨⟨(R u78 Z679 78),(R Z5201 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2718 u114 114) u120 120),(R (R Z6877 u6 6) u64 64),(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,Z3763⟩,⟨⟨Z932,(R Z5356 u112 112),Z932,Z932⟩,⟨(R u110 Z1955 110),(R (R Z5734 u112 112) u120 120),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z2921 57),(R (R Z7577 u24 24) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4206⟩,⟨⟨Z1161,(R (R Z5460 u91 91) u120 120),Z1161,Z1161⟩,⟨Z2194,(R (R Z5859 u114 114) u120 120),Z2194,Z2194⟩,Z3090,(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4656 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2238,(R Z6009 u6 6),Z2238,Z2238⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z473 78),(R Z5035 u15 15),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1450,(R (R Z5595 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2444,Z6558,Z2444,Z2444⟩,Z3540⟩,⟨⟨Z735,Z5258,Z735,Z735⟩,⟨(R Z1762 u114 114),Z5660,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2748 117),(R Z7108 u24 24),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3828⟩,⟨⟨(R u68 Z1016 68),(R Z5393 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u40 Z2038 40),(R Z5764 u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u121 Z2945 121),(R Z7781 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4929 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1305,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1305,Z1305⟩,⟨Z2282,Z6130,Z2282,Z2282⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z577 68),(R Z5066 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1500,Z1500⟩,⟨Z2576,(R Z6708 u64 64),Z2576,Z2576⟩,Z3603⟩,⟨⟨Z753,(R Z5293 u112 112),Z753,Z753⟩,⟨Z1814,(R Z5688 u112 112),Z1814,Z1814⟩,⟨(R u117 Z2787 117),(R Z7292 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3868⟩,⟨⟨Z1076,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z5801 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2979 121),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1337,(R Z5536 u114 114),Z1337,Z1337⟩,⟨(R u110 Z2322 110),(R Z6309 u16 16),(R u110 Z2322 110),(R u110 Z2322 110)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u78 Z629 78),(R (R Z5126 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1548 u96 96),(R (R Z5627 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2666,(R (R Z6791 u6 6) u16 16),Z2666,Z2666⟩,Z3722⟩,⟨⟨(R (R Z885 u2 2) u20 20),(R (R Z5343 u32 32) u96 96),(R (R Z885 u2 2) u20 20),(R (R Z885 u2 2) u20 20)⟩,⟨(R u117 Z1900 117),Z5714,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2844 117),(R (R Z7443 u16 16) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R (R Z4072 u15 15) u32 32) u96 96)⟩,⟨⟨Z1124,(R Z5443 u91 91),Z1124,Z1124⟩,⟨(R u110 Z2167 110),Z5837,(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R u121 Z3036 121),Z4506⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5006 u15 15) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,(R (R Z5568 u112 112) u120 120),Z1364,Z1364⟩,⟨Z2402,Z6410,Z2402,Z2402⟩,Z3424⟩,⟨⟨(R u78 Z683 78),(R (R Z5222 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),(R (R (R Z6945 u7 7) u16 16) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3780⟩,⟨⟨Z947,Z5360,Z947,Z947⟩,⟨(R Z1973 u104 104),(R (R Z5739 u114 114) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2928 57),(R Z7626 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4266⟩,⟨⟨Z1165,(R Z5470 u91 91),Z1165,Z1165⟩,⟨Z2207,(R Z5869 u120 120),Z2207,Z2207⟩,Z3096,(R Z4594 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4666 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),(R Z5500 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R (R Z6026 u6 6) u64 64),Z2242,Z2242⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u78 Z485 78),(R (R Z5039 u15 15) u112 112),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1473,(R (R Z5599 u32 32) u96 96),Z1473,Z1473⟩,⟨(R Z2448 u112 112),Z6602,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3575⟩,⟨⟨Z739,Z5263,Z739,Z739⟩,⟨Z1782,(R Z5674 u114 114),Z1782,Z1782⟩,⟨(R u117 Z2752 117),(R Z7136 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3835⟩,⟨⟨(R u53 Z1032 53),(R (R Z5399 u112 112) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u40 (R u8 Z2050 8) 40),Z5781,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨(R u57 Z2949 57),(R Z7795 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4954 u15 15) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1313,(R (R Z5518 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2291 u112 112),Z6182,(R Z2291 u112 112),(R Z2291 u112 112)⟩,Z3244⟩,⟨⟨(R u68 Z587 68),(R (R Z5095 u91 91) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1518,(R (R Z5615 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2585,(R (R (R Z6719 u6 6) u7 7) u24 24),Z2585,Z2585⟩,Z3641⟩,⟨⟨Z757,(R (R (R Z5314 u32 32) u91 91) u96 96),Z757,Z757⟩,⟨(R u68 Z1848 68),(R Z5693 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R (R Z7399 u16 16) u24 24),Z2806,Z2806⟩,Z3876⟩,⟨⟨Z1103,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1103,Z1103⟩,⟨Z2131,(R Z5813 u120 120),Z2131,Z2131⟩,(R u57 Z3001 57),(R (R (R Z4454 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨Z321,(R (R (R Z4986 u15 15) u32 32) u96 96),Z321,Z321⟩,⟨Z1342,Z5550,Z1342,Z1342⟩,⟨(R u110 Z2379 110),(R Z6322 u16 16),(R u110 Z2379 110),(R u110 Z2379 110)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z634 78),Z5147,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1568,(R (R Z5631 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2677,(R (R Z6819 u6 6) u24 24),Z2677,Z2677⟩,Z3737⟩,⟨⟨Z901,(R (R Z5347 u32 32) u96 96),Z901,Z901⟩,⟨(R u117 Z1909 117),(R Z5721 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2848 117),(R (R Z7487 u16 16) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4094 u15 15) u112 112)⟩,⟨⟨Z1128,(R (R Z5448 u91 91) u114 114),Z1128,Z1128⟩,⟨(R u110 Z2175 110),(R (R Z5842 u112 112) u114 114),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3072,(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5012 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z5576 u114 114),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2407,(R Z6446 u64 64),Z2407,Z2407⟩,Z3446⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z5238 u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u65 Z1694 65),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),(R (R Z7021 u7 7) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3787⟩,⟨⟨(R Z967 u91 91),Z5368,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2014,Z5745,Z2014,Z2014⟩,⟨(R u121 Z2932 121),(R Z7643 u24 24),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4296⟩,⟨⟨Z1178,(R Z5476 u91 91),Z1178,Z1178⟩,⟨Z2215,(R Z5958 u6 6),Z2215,Z2215⟩,Z3100,(R Z4608 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4626 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R Z5482 u91 91) u114 114),(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨Z2221,(R (R Z5982 u6 6) u24 24),Z2221,Z2221⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5023 u15 15) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5588 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2418,Z6498,Z2418,Z2418⟩,Z3527⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1712,(R (R Z5652 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u117 Z2738 117),(R Z7068 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3801⟩,⟨⟨(R u68 Z1004 68),(R Z5378 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2025 u104 104),Z5753,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u121 Z2938 121),(R Z7679 u24 24),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4714 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1290,(R Z5507 u91 91),Z1290,Z1290⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6066 u7 7),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u110 Z3203 110)⟩,⟨⟨Z526,(R Z5048 u15 15),Z526,Z526⟩,⟨Z1485,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1485,Z1485⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6650 u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3586⟩,⟨⟨Z745,(R Z5281 u120 120),Z745,Z745⟩,⟨Z1797,(R Z5680 u112 112),Z1797,Z1797⟩,⟨(R u53 Z2757 53),Z7205,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3858⟩,⟨⟨(R u117 Z1059 117),(R Z5405 u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2100 57),Z5793,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2954 57),(R Z7848 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4964 u15 15) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1322,(R Z5525 u112 112),Z1322,Z1322⟩,⟨Z2308,Z6222,Z2308,Z2308⟩,Z3257⟩,⟨⟨Z599,(R (R Z5118 u32 32) u96 96),Z599,Z599⟩,⟨(R u78 Z1534 78),(R (R Z5620 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2639,(R (R Z6752 u6 6) u24 24),Z2639,Z2639⟩,Z3686⟩,⟨⟨(R u65 Z845 65),(R (R Z5327 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z5700,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R (R Z7423 u16 16) u24 24),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3881⟩,⟨⟨Z1114,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1114,Z1114⟩,⟨Z2151,(R Z5822 u112 112),Z2151,Z2151⟩,(R u57 Z3012 57),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z329 u72 72),(R Z4991 u15 15),(R Z329 u72 72),(R Z329 u72 72)⟩,⟨Z1348,Z5557,Z1348,Z1348⟩,⟨(R u110 (R u78 Z2384 78) 110),(R (R Z6348 u16 16) u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3341⟩,⟨⟨Z640,(R (R Z5179 u114 114) u120 120),Z640,Z640⟩,⟨Z1595,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1595,Z1595⟩,⟨(R (R Z2714 u114 114) u120 120),(R (R Z6838 u6 6) u64 64),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,Z3758⟩,⟨⟨(R Z916 u114 114),Z5352,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1919,Z5731,Z1919,Z1919⟩,⟨(R u57 Z2917 57),(R (R Z7511 u24 24) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4186⟩,⟨⟨Z1157,(R (R Z5457 u91 91) u112 112),Z1157,Z1157⟩,⟨Z2189,(R (R Z5849 u112 112) u120 120),Z2189,Z2189⟩,Z3085,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1239 57),(R Z5486 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R Z5994 u6 6),Z2225,Z2225⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R (R Z462 u2 2) u12 12) u14 14),(R (R Z5029 u15 15) u112 112),(R (R (R Z462 u2 2) u12 12) u14 14),(R (R (R Z462 u2 2) u12 12) u14 14)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R Z5592 u32 32) u96 96) u114 114),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2441,(R Z6529 u64 64),Z2441,Z2441⟩,Z3536⟩,⟨⟨(R u78 Z699 78),Z5247,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1740,(R Z5657 u114 114),Z1740,Z1740⟩,⟨(R u117 Z2744 117),(R Z7072 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3823⟩,⟨⟨(R u68 Z1012 68),(R Z5386 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2029,Z5759,Z2029,Z2029⟩,⟨(R u121 Z2942 121),(R Z7731 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1299,(R (R Z5511 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2272,(R Z6110 u16 16),Z2272,Z2272⟩,Z3228⟩,⟨⟨(R Z543 u91 91),(R Z5054 u15 15),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1497,(R (R Z5608 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6685 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3593⟩,⟨⟨Z749,Z5289,Z749,Z749⟩,⟨Z1805,Z5684,Z1805,Z1805⟩,⟨(R u53 Z2761 53),Z7238,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3862⟩,⟨⟨(R u117 Z1067 117),(R Z5412 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2117 121),(R (R Z5798 u112 112) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2975 121),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z4979 u15 15) u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1330,Z5531,Z1330,Z1330⟩,⟨(R Z2318 u46 46),(R Z6298 u16 16),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3261⟩,⟨⟨(R u78 Z626 78),(R (R Z5122 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1544,(R (R Z5624 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2661,(R (R (R Z6781 u6 6) u16 16) u24 24),Z2661,Z2661⟩,Z3713⟩,⟨⟨Z859,(R (R Z5340 u32 32) u96 96),Z859,Z859⟩,⟨(R u53 Z1885 53),(R Z5710 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),(R (R Z7431 u16 16) u24 24),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3885⟩,⟨⟨Z1118,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1118,Z1118⟩,⟨(R Z2162 u46 46),(R Z5833 u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3026 121),(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z4999 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,Z5563,Z1355,Z1355⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6374,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3418⟩,⟨⟨(R u78 Z680 78),(R Z5204 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5640 u32 32) u96 96) u114 114),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z6882 u6 6) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3775⟩,⟨⟨Z935,(R Z5357 u114 114),Z935,Z935⟩,⟨(R u110 Z1959 110),(R Z5735 u112 112),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2922 57),Z7578,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4256 u91 91)⟩,⟨⟨Z1162,(R Z5461 u91 91),Z1162,Z1162⟩,⟨Z2196,(R Z5862 u114 114),Z2196,Z2196⟩,Z3091,(R Z4574 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4658 u112 112) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1248 57),(R (R Z5491 u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R Z6010 u6 6),Z2239,Z2239⟩,Z3158⟩,⟨⟨Z476,(R (R (R Z5036 u15 15) u112 112) u114 114),Z476,Z476⟩,⟨Z1455,(R (R Z5596 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2445,Z6562,Z2445,Z2445⟩,Z3563⟩,⟨⟨Z736,Z5260,Z736,Z736⟩,⟨(R Z1763 u114 114),Z5661,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2749 117),(R (R Z7117 u24 24) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3829⟩,⟨⟨Z1018,Z5394,Z1018,Z1018⟩,⟨(R u40 (R u8 Z2040 8) 40),(R (R Z5770 u112 112) u120 120),(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2946,Z7788,Z2946,Z2946⟩,Z4374⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4933 u15 15) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1310,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1310,Z1310⟩,⟨Z2284,Z6162,Z2284,Z2284⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R Z5075 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,(R (R Z5612 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2581,(R Z6710 u64 64),Z2581,Z2581⟩,Z3611⟩,⟨⟨Z754,(R (R Z5294 u112 112) u120 120),Z754,Z754⟩,⟨Z1815,(R Z5690 u112 112),Z1815,Z1815⟩,⟨(R u117 Z2788 117),(R Z7352 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3873⟩,⟨⟨(R Z1098 u24 24),(R (R Z5424 u91 91) u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u121 Z2125 121),(R Z5806 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2982 121),(R (R (R Z4448 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1338,(R Z5538 u120 120),Z1338,Z1338⟩,⟨(R u110 Z2325 110),(R Z6310 u16 16),(R u110 Z2325 110),(R u110 Z2325 110)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u78 Z631 78),(R Z5132 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1553,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1553,Z1553⟩,⟨Z2667,(R (R (R Z6792 u6 6) u16 16) u64 64),Z2667,Z2667⟩,Z3726⟩,⟨⟨(R (R Z887 u2 2) u20 20),(R (R Z5344 u32 32) u96 96),(R (R Z887 u2 2) u20 20),(R (R Z887 u2 2) u20 20)⟩,⟨(R u117 Z1903 117),Z5715,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),(R (R Z7452 u16 16) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4074 u15 15)⟩,⟨⟨Z1125,(R Z5445 u91 91),Z1125,Z1125⟩,⟨(R u110 Z2169 110),(R (R Z5838 u112 112) u114 114),(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R u121 Z3037 121),Z4508⟩⟩,⟨⟨⟨(R u1 Z401 1),(R Z5007 u15 15),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1367,(R Z5570 u112 112),Z1367,Z1367⟩,⟨Z2403,Z6414,Z2403,Z2403⟩,Z3427⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z5235 u32 32) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u1 Z1672 1),(R (R Z5644 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2726 53),(R (R Z6970 u7 7) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3782⟩,⟨⟨Z956,Z5361,Z956,Z956⟩,⟨Z1977,(R Z5741 u114 114),Z1977,Z1977⟩,⟨(R u57 Z2929 57),(R Z7633 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4268⟩,⟨⟨Z1172,(R Z5473 u91 91),Z1172,Z1172⟩,⟨Z2210,(R Z5870 u120 120),Z2210,Z2210⟩,Z3097,(R Z4596 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4668 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1279 121),(R (R Z5503 u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,(R (R Z6028 u6 6) u64 64),Z2243,Z2243⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z490,(R (R Z5041 u15 15) u112 112),Z490,Z490⟩,⟨Z1474,(R (R Z5600 u32 32) u96 96),Z1474,Z1474⟩,⟨(R Z2449 u112 112),Z6622,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3577⟩,⟨⟨Z740,(R Z5264 u120 120),Z740,Z740⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5676 u120 120),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2753,(R Z7144 u64 64),Z2753,Z2753⟩,Z3837⟩,⟨⟨(R u53 Z1038 53),(R Z5401 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R Z5783 u120 120),Z2083,Z2083⟩,⟨(R u57 Z2950 57),(R Z7796 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4420⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4955 u15 15) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1315,(R (R Z5519 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2292,Z6194,Z2292,Z2292⟩,Z3245⟩,⟨⟨(R u68 Z589 68),(R (R Z5102 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5616 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2613,(R (R (R Z6730 u6 6) u7 7) u64 64),Z2613,Z2613⟩,Z3647⟩,⟨⟨(R u78 Z785 78),(R Z5317 u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u68 Z1853 68),(R Z5695 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),(R Z7400 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3877⟩,⟨⟨Z1104,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1104,Z1104⟩,⟨Z2136,Z5814,Z2136,Z2136⟩,(R u57 Z3002 57),(R (R (R Z4456 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨Z322,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),Z322,Z322⟩,⟨Z1343,Z5551,Z1343,Z1343⟩,⟨(R u110 Z2380 110),(R Z6330 u16 16),(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3319⟩,⟨⟨(R u78 Z635 78),(R Z5153 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1571,(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),Z1571,Z1571⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R Z6822 u6 6) u24 24),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3738⟩,⟨⟨Z911,(R (R (R Z5348 u32 32) u96 96) u120 120),Z911,Z911⟩,⟨(R u117 Z1911 117),Z5722,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2857 u120 120),(R (R Z7488 u16 16) u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩,(R (R Z4106 u15 15) u120 120)⟩,⟨⟨Z1129,(R Z5451 u91 91),Z1129,Z1129⟩,⟨Z2177,(R Z5844 u112 112),Z2177,Z2177⟩,(R Z3073 u64 64),(R Z4530 u114 114)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5017 u15 15) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5582 u120 120),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2409,(R Z6454 u24 24),Z2409,Z2409⟩,Z3493⟩,⟨⟨(R u78 Z689 78),(R (R Z5239 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R (R Z7035 u7 7) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3789⟩,⟨⟨(R Z968 u91 91),(R Z5369 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2018,(R Z5747 u120 120),Z2018,Z2018⟩,⟨(R u121 Z2933 121),(R Z7650 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4306⟩,⟨⟨Z1179,(R (R Z5477 u91 91) u120 120),Z1179,Z1179⟩,⟨Z2216,(R Z5962 u6 6),Z2216,Z2216⟩,Z3101,Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4634 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),(R Z5483 u91 91),(R (R (R Z1233 u72 72) u96 96) u120 120),(R (R (R Z1233 u72 72) u96 96) u120 120)⟩,⟨Z2222,(R Z5986 u6 6),Z2222,Z2222⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z436,(R (R Z5025 u15 15) u120 120),Z436,Z436⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5589 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2438,Z6501,Z2438,Z2438⟩,Z3530⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5244 u32 32) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1720,Z5653,Z1720,Z1720⟩,⟨(R u117 Z2740 117),(R Z7069 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩,⟨⟨(R u68 Z1006 68),Z5381,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2026 u104 104),(R Z5755 u114 114),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2939 121),(R (R Z7687 u24 24) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4716 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1291,(R Z5508 u91 91),Z1291,Z1291⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6074 u7 7),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u110 Z3204 110)⟩,⟨⟨Z532,(R (R Z5051 u15 15) u120 120),Z532,Z532⟩,⟨Z1487,(R (R Z5605 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6677,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3587⟩,⟨⟨Z746,Z5283,Z746,Z746⟩,⟨Z1799,(R Z5681 u114 114),Z1799,Z1799⟩,⟨(R u53 Z2758 53),(R Z7226 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3859⟩,⟨⟨(R u117 Z1062 117),(R Z5407 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),Z5794,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2955 57),(R Z7852 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1325,(R Z5528 u120 120),Z1325,Z1325⟩,⟨Z2310,Z6226,Z2310,Z2310⟩,Z3258⟩,⟨⟨Z618,(R (R Z5119 u32 32) u96 96),Z618,Z618⟩,⟨Z1535,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1535,Z1535⟩,⟨Z2646,(R Z6770 u6 6),Z2646,Z2646⟩,Z3707⟩,⟨⟨(R u65 Z849 65),Z5328,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R (R Z7424 u16 16) u24 24),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3882⟩,⟨⟨Z1115,(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),Z1115,Z1115⟩,⟨(R Z2157 u46 46),(R Z5823 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3013 57),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z330 u72 72),(R (R Z4995 u15 15) u112 112),(R Z330 u72 72),(R Z330 u72 72)⟩,⟨Z1349,(R Z5559 u112 112),Z1349,Z1349⟩,⟨(R u110 Z2391 110),Z6350,(R u110 Z2391 110),(R u110 Z2391 110)⟩,Z3412⟩,⟨⟨Z641,(R (R Z5195 u32 32) u96 96),Z641,Z641⟩,⟨Z1599,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1599,Z1599⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6839 u6 6),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3759⟩,⟨⟨Z917,Z5353,Z917,Z917⟩,⟨Z1924,(R (R Z5732 u112 112) u114 114),Z1924,Z1924⟩,⟨(R u57 Z2918 57),Z7512,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4188⟩,⟨⟨Z1158,(R (R Z5458 u91 91) u114 114),Z1158,Z1158⟩,⟨Z2191,(R Z5850 u112 112),Z2191,Z2191⟩,Z3086,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4650 u112 112) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5488 u91 91) u112 112) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,(R Z5998 u6 6),Z2236,Z2236⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R Z466 u2 2) u12 12) u14 14),(R Z5031 u15 15),(R (R (R Z466 u2 2) u12 12) u14 14),(R (R (R Z466 u2 2) u12 12) u14 14)⟩,⟨(R Z1446 u96 96),(R (R Z5593 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2442,Z6534,Z2442,Z2442⟩,Z3538⟩,⟨⟨Z733,(R Z5251 u112 112),Z733,Z733⟩,⟨Z1760,Z5658,Z1760,Z1760⟩,⟨(R u117 Z2745 117),(R (R Z7081 u16 16) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3826⟩,⟨⟨(R u68 Z1013 68),Z5389,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u40 Z2032 40),Z5760,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u121 Z2943 121),(R Z7732 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1300,(R (R Z5512 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2276,Z6114,Z2276,Z2276⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z544 u91 91),(R Z5055 u15 15),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1498,(R (R Z5609 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6686 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3594⟩,⟨⟨Z751,Z5290,Z751,Z751⟩,⟨Z1808,Z5686,Z1808,Z1808⟩,⟨(R u53 Z2762 53),(R Z7264 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3863⟩,⟨⟨(R u117 Z1069 117),(R Z5413 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2119 121),(R Z5799 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2976 121),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z4980 u15 15) u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1335,Z5534,Z1335,Z1335⟩,⟨(R Z2319 u46 46),(R (R Z6302 u16 16) u24 24),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3263⟩,⟨⟨(R u78 Z627 78),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u78 Z1545 78),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2663,(R (R Z6782 u6 6) u16 16),Z2663,Z2663⟩,Z3718⟩,⟨⟨Z864,(R (R Z5341 u32 32) u96 96),Z864,Z864⟩,⟨(R u53 Z1888 53),Z5712,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2822 53),(R (R (R Z7433 u16 16) u24 24) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3886⟩,⟨⟨Z1121,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1121,Z1121⟩,⟨(R u110 Z2163 110),(R Z5834 u120 120),(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R u121 Z3027 121),(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5002 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z5564,Z1358,Z1358⟩,⟨(R (R u110 Z2395 110) u112 112),Z6394,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩,Z3420⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1603 u96 96),(R (R (R Z5641 u32 32) u96 96) u114 114),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2722 53),(R (R Z6883 u6 6) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3776⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5358,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u110 Z1968 110),(R Z5736 u112 112),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2926 57),Z7602,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z1163,(R Z5464 u91 91),Z1163,Z1163⟩,⟨Z2198,(R Z5864 u120 120),Z2198,Z2198⟩,Z3092,(R Z4576 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4660 u112 112) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1268 121),(R (R Z5492 u91 91) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,(R Z6018 u6 6),Z2240,Z2240⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z478 78),(R (R Z5037 u15 15) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1469,(R (R Z5597 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2446,(R Z6597 u64 64),Z2446,Z2446⟩,Z3566⟩,⟨⟨Z737,(R Z5261 u112 112),Z737,Z737⟩,⟨(R Z1764 u114 114),Z5662,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2750 117),Z7118,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3830⟩,⟨⟨Z1023,Z5396,Z1023,Z1023⟩,⟨(R u40 Z2044 40),(R Z5771 u112 112),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2947 57),(R Z7790 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4386⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1311,(R (R Z5516 u32 32) u96 96),Z1311,Z1311⟩,⟨(R Z2289 u112 112),(R Z6166 u64 64),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3237⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1507,Z1507⟩,⟨Z2582,(R Z6712 u64 64),Z2582,Z2582⟩,Z3613⟩,⟨⟨Z755,(R Z5296 u112 112),Z755,Z755⟩,⟨Z1816,(R Z5691 u112 112),Z1816,Z1816⟩,⟨(R u117 Z2789 117),(R Z7369 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3874⟩,⟨⟨(R (R Z1100 u6 6) u24 24),(R (R Z5425 u91 91) u114 114),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u121 Z2126 121),(R Z5811 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2999,(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1339,(R Z5544 u112 112),Z1339,Z1339⟩,⟨(R u110 Z2328 110),(R Z6314 u16 16),(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z632 78),(R Z5134 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1564,(R (R Z5629 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2668,(R (R Z6806 u6 6) u24 24),Z2668,Z2668⟩,Z3733⟩,⟨⟨Z892,(R (R (R Z5345 u32 32) u96 96) u112 112),Z892,Z892⟩,⟨(R u117 Z1905 117),Z5717,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2846 117),(R (R Z7473 u16 16) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4078 u15 15)⟩,⟨⟨Z1126,(R Z5446 u91 91),Z1126,Z1126⟩,⟨(R u110 Z2173 110),(R (R (R Z5839 u112 112) u114 114) u120 120),(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u121 Z3039 121),Z4518⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5008 u15 15) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R Z5571 u112 112),Z1394,Z1394⟩,⟨Z2404,Z6418,Z2404,Z2404⟩,Z3428⟩,⟨⟨(R u78 Z686 78),(R (R Z5236 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1689 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),(R (R (R Z6981 u7 7) u24 24) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3784⟩,⟨⟨(R Z964 u91 91),Z5362,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u40 Z1982 40),(R Z5742 u114 114),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u121 Z2930 121),(R Z7641 u24 24),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4290 u114 114)⟩,⟨⟨Z1176,(R (R Z5474 u91 91) u112 112),Z1176,Z1176⟩,⟨Z2212,(R Z5871 u120 120),Z2212,Z2212⟩,Z3098,(R Z4600 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4678 u114 114) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1280 121),(R (R Z5504 u91 91) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,(R Z6038 u7 7),Z2245,Z2245⟩,(R Z3183 u46 46)⟩,⟨⟨Z493,(R (R Z5042 u15 15) u114 114),Z493,Z493⟩,⟨Z1475,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1475,Z1475⟩,⟨(R Z2450 u112 112),(R Z6626 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3579⟩,⟨⟨Z741,Z5266,Z741,Z741⟩,⟨(R (R Z1788 u3 3) u36 36),Z5677,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u53 Z2754 53),(R Z7172 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3839⟩,⟨⟨(R u117 Z1053 117),(R Z5402 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2086 57),(R Z5789 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2951 57),(R Z7826 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4958 u15 15) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1316,(R (R Z5520 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2293 u112 112),Z6198,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3246⟩,⟨⟨(R u68 Z590 68),(R (R Z5115 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1531,(R (R Z5617 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2623,(R (R Z6733 u6 6) u16 16),Z2623,Z2623⟩,Z3651⟩,⟨⟨(R (R (R Z809 u72 72) u96 96) u112 112),(R Z5319 u91 91),(R (R (R Z809 u72 72) u96 96) u112 112),(R (R (R Z809 u72 72) u96 96) u112 112)⟩,⟨(R u68 Z1854 68),(R Z5696 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),(R Z7401 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3878⟩,⟨⟨Z1105,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1105,Z1105⟩,⟨Z2138,(R (R Z5817 u112 112) u114 114),Z2138,Z2138⟩,(R u57 Z3003 57),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨Z323,(R (R (R Z4988 u15 15) u32 32) u96 96),Z323,Z323⟩,⟨Z1344,(R Z5552 u112 112),Z1344,Z1344⟩,⟨(R u110 (R u78 Z2381 78) 110),(R Z6338 u16 16),(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,Z3323⟩,⟨⟨Z637,(R Z5168 u120 120),Z637,Z637⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5633 u32 32) u96 96) u112 112),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2700,(R (R Z6824 u6 6) u24 24),Z2700,Z2700⟩,Z3739⟩,⟨⟨(R Z913 u114 114),(R (R Z5349 u32 32) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u117 Z1913 117),Z5724,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u40 Z2865 40),Z7491,(R u40 Z2865 40),(R u40 Z2865 40)⟩,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R Z1151 u24 24),(R Z5453 u91 91),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2178,(R Z5845 u112 112),Z2178,Z2178⟩,(R Z3074 u64 64),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5019 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R Z5583 u120 120),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2412,(R (R Z6490 u24 24) u64 64),Z2412,Z2412⟩,Z3495⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u65 Z1700 65),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),(R (R Z7036 u7 7) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3791⟩,⟨⟨(R Z969 u91 91),Z5374,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2021,(R Z5748 u120 120),Z2021,Z2021⟩,⟨(R u121 Z2934 121),(R (R Z7651 u24 24) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4312⟩,⟨⟨Z1180,(R Z5478 u91 91),Z1180,Z1180⟩,⟨Z2217,(R (R Z5970 u6 6) u16 16),Z2217,Z2217⟩,Z3102,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4636 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R Z5484 u91 91) u120 120),(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R (R Z1234 u72 72) u96 96) u120 120)⟩,⟨Z2223,(R Z5989 u6 6),Z2223,Z2223⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z440,(R Z5026 u15 15),Z440,Z440⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5590 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2439,Z6513,Z2439,Z2439⟩,Z3531⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z5245 u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1729,Z5655,Z1729,Z1729⟩,⟨(R u117 Z2741 117),(R (R Z7070 u16 16) u24 24),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩,⟨⟨(R u68 Z1008 68),Z5382,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2027 u104 104),Z5756,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u121 Z2940 121),Z7688,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4722,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1293,(R (R Z5509 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2270,(R Z6090 u7 7),Z2270,Z2270⟩,Z3206⟩,⟨⟨(R Z540 u91 91),(R (R Z5052 u15 15) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1495,(R (R Z5606 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6678,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3589⟩,⟨⟨Z747,(R Z5285 u112 112),Z747,Z747⟩,⟨Z1802,Z5682,Z1802,Z1802⟩,⟨(R u53 Z2759 53),(R Z7228 u24 24),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3860⟩,⟨⟨(R u117 Z1064 117),(R Z5408 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2112 121),Z5795,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2956 57),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4971 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1328,Z5529,Z1328,Z1328⟩,⟨Z2313,(R Z6234 u16 16),Z2313,Z2313⟩,Z3259⟩,⟨⟨Z619,(R (R (R Z5120 u32 32) u96 96) u112 112),Z619,Z619⟩,⟨(R u78 Z1536 78),(R (R Z5622 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2658,(R (R Z6779 u6 6) u16 16),Z2658,Z2658⟩,Z3710⟩,⟨⟨(R u65 Z851 65),Z5332,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),(R Z5704 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),(R (R Z7425 u16 16) u24 24),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3883⟩,⟨⟨Z1116,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1116,Z1116⟩,⟨(R Z2159 u46 46),(R Z5825 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3014 57),Z4480⟩⟩,⟨⟨⟨(R Z332 u72 72),(R (R Z4996 u15 15) u114 114),(R Z332 u72 72),(R Z332 u72 72)⟩,⟨Z1352,(R Z5560 u114 114),Z1352,Z1352⟩,⟨(R u110 (R u78 Z2392 78) 110),Z6358,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩,Z3413⟩,⟨⟨Z651,Z5197,Z651,Z651⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5638 u32 32) u96 96) u114 114),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2717 u120 120),(R (R Z6847 u6 6) u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3762⟩,⟨⟨Z928,Z5354,Z928,Z928⟩,⟨(R (R Z1949 u6 6) u46 46),(R Z5733 u112 112),(R (R Z1949 u6 6) u46 46),(R (R Z1949 u6 6) u46 46)⟩,⟨(R u57 Z2920 57),(R Z7568 u24 24),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z1160,(R Z5459 u91 91),Z1160,Z1160⟩,⟨Z2193,(R Z5856 u114 114),Z2193,Z2193⟩,Z3088,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4654 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1244 57),(R (R Z5489 u91 91) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2237,(R Z6002 u6 6),Z2237,Z2237⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z472 78),(R (R Z5032 u15 15) u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1447,Z1447⟩,⟨Z2443,Z6542,Z2443,Z2443⟩,Z3539⟩,⟨⟨Z734,Z5257,Z734,Z734⟩,⟨(R Z1761 u114 114),(R Z5659 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2747 117),Z7097,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3827⟩,⟨⟨(R u68 Z1015 68),(R Z5390 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u40 Z2033 40),(R Z5761 u112 112),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u121 Z2944 121),(R Z7768 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4925 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1302,(R (R Z5513 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2278,Z6126,Z2278,Z2278⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z574 68),(R (R Z5060 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6706 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩,⟨⟨Z752,(R (R Z5292 u112 112) u114 114),Z752,Z752⟩,⟨Z1813,(R (R Z5687 u112 112) u114 114),Z1813,Z1813⟩,⟨(R u53 Z2763 53),(R Z7286 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3866⟩,⟨⟨Z1070,(R Z5414 u120 120),Z1070,Z1070⟩,⟨(R u121 Z2121 121),(R Z5800 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2978 121),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z225,(R (R (R Z4981 u15 15) u32 32) u96 96),Z225,Z225⟩,⟨Z1336,(R Z5535 u112 112),Z1336,Z1336⟩,⟨(R Z2320 u46 46),(R Z6306 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3291⟩,⟨⟨(R u78 Z628 78),(R (R Z5125 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u78 Z1546 78),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2665,(R (R Z6785 u6 6) u16 16),Z2665,Z2665⟩,Z3719⟩,⟨⟨Z882,(R (R Z5342 u32 32) u96 96),Z882,Z882⟩,⟨(R u53 Z1891 53),(R Z5713 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2843 117),(R Z7434 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R (R Z4070 u15 15) u32 32) u96 96)⟩,⟨⟨Z1123,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1123,Z1123⟩,⟨Z2166,Z5835,Z2166,Z2166⟩,(R u121 Z3028 121),Z4502⟩⟩,⟨⟨⟨(R u1 Z395 1),(R (R Z5005 u15 15) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1363,Z5565,Z1363,Z1363⟩,⟨Z2401,(R Z6398 u64 64),Z2401,Z2401⟩,Z3422⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5212 u91 91),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5642 u32 32) u96 96) u114 114),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2724 53),(R (R (R Z6934 u7 7) u16 16) u24 24),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3778⟩,⟨⟨Z944,(R Z5359 u120 120),Z944,Z944⟩,⟨(R u110 Z1970 110),(R Z5737 u112 112),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2927 57),(R Z7617 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4264 u32 32) u96 96)⟩,⟨⟨Z1164,(R (R Z5469 u91 91) u120 120),Z1164,Z1164⟩,⟨Z2204,Z5866,Z2204,Z2204⟩,Z3095,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4662 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1270 121),(R (R Z5493 u91 91) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R Z6022 u6 6),Z2241,Z2241⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5038 u15 15) u112 112) u120 120),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1472,(R (R Z5598 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2447,(R Z6600 u64 64),Z2447,Z2447⟩,Z3574⟩,⟨⟨Z738,(R Z5262 u114 114),Z738,Z738⟩,⟨Z1765,(R Z5665 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2751 117),Z7128,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩,⟨⟨(R u53 Z1027 53),(R Z5398 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u40 (R u8 Z2046 8) 40),(R Z5772 u112 112),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨(R u57 Z2948 57),Z7794,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4394 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1312,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1312,Z1312⟩,⟨(R Z2290 u112 112),(R Z6174 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3243⟩,⟨⟨(R u68 Z586 68),(R Z5090 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,(R (R Z5614 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2584,(R (R (R Z6716 u6 6) u7 7) u16 16),Z2584,Z2584⟩,Z3620⟩,⟨⟨Z756,Z5304,Z756,Z756⟩,⟨Z1817,(R Z5692 u112 112),Z1817,Z1817⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z7397 u64 64),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,Z3875⟩,⟨⟨(R Z1101 u6 6),(R (R Z5427 u91 91) u120 120),(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨(R u121 Z2128 121),(R Z5812 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3000 57),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z277 u72 72),(R (R (R (R Z4985 u15 15) u32 32) u96 96) u114 114),(R Z277 u72 72),(R Z277 u72 72)⟩,⟨Z1340,(R Z5547 u120 120),Z1340,Z1340⟩,⟨Z2347,(R Z6318 u16 16),Z2347,Z2347⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z633 78),(R Z5141 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1566,(R (R Z5630 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2671,(R (R Z6818 u6 6) u24 24),Z2671,Z2671⟩,Z3735⟩,⟨⟨Z895,(R (R (R Z5346 u32 32) u96 96) u114 114),Z895,Z895⟩,⟨(R u117 Z1907 117),(R Z5718 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2847 117),(R (R Z7482 u16 16) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4090 u15 15)⟩,⟨⟨Z1127,(R (R Z5447 u91 91) u112 112),Z1127,Z1127⟩,⟨(R u110 Z2174 110),(R (R Z5841 u112 112) u114 114),(R u110 Z2174 110),(R u110 Z2174 110)⟩,Z3052,Z4522⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5010 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1398,(R (R Z5573 u114 114) u120 120),Z1398,Z1398⟩,⟨Z2406,Z6442,Z2406,Z2406⟩,Z3430⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5237 u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u65 Z1692 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),(R Z7006 u7 7),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3786⟩,⟨⟨Z966,(R Z5366 u112 112),Z966,Z966⟩,⟨(R Z2003 u7 7),Z5744,(R Z2003 u7 7),(R Z2003 u7 7)⟩,⟨(R u121 Z2931 121),(R (R Z7642 u24 24) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4292 u114 114)⟩,⟨⟨Z1177,(R (R Z5475 u91 91) u114 114),Z1177,Z1177⟩,⟨Z2213,(R (R Z5954 u6 6) u7 7),Z2213,Z2213⟩,Z3099,(R Z4606 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4682 u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1282 u91 91),(R (R Z5505 u91 91) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2248,(R (R Z6042 u7 7) u16 16),Z2248,Z2248⟩,Z3197⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z5043 u15 15) u114 114) u120 120),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1476,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1476,Z1476⟩,⟨(R Z2451 u112 112),Z6634,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3581⟩,⟨⟨Z742,Z5268,Z742,Z742⟩,⟨Z1792,Z5678,Z1792,Z1792⟩,⟨(R u53 Z2755 53),(R (R Z7190 u16 16) u24 24),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3840⟩,⟨⟨(R u117 Z1056 117),(R Z5403 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),(R Z5790 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2952 57),(R Z7832 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u72 72),(R (R (R Z4959 u15 15) u91 91) u112 112),(R (R u68 Z174 68) u72 72),(R (R u68 Z174 68) u72 72)⟩,⟨Z1317,Z5521,Z1317,Z1317⟩,⟨(R Z2294 u112 112),Z6206,(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3247⟩,⟨⟨(R u68 Z592 68),(R (R Z5116 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1532 78),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2634,(R (R Z6736 u6 6) u24 24),Z2634,Z2634⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R (R Z5320 u91 91) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),(R Z5697 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),(R (R Z7410 u16 16) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3879⟩,⟨⟨Z1108,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1108,Z1108⟩,⟨Z2140,(R (R Z5819 u112 112) u120 120),Z2140,Z2140⟩,(R u57 Z3010 57),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨Z327,(R (R (R Z4989 u15 15) u32 32) u96 96),Z327,Z327⟩,⟨Z1346,(R Z5553 u114 114),Z1346,Z1346⟩,⟨(R u110 Z2382 110),(R Z6342 u16 16),(R u110 Z2382 110),(R u110 Z2382 110)⟩,Z3331⟩,⟨⟨Z638,(R Z5173 u112 112),Z638,Z638⟩,⟨Z1593,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1593,Z1593⟩,⟨Z2701,(R (R (R Z6828 u6 6) u24 24) u64 64),Z2701,Z2701⟩,Z3741⟩,⟨⟨(R Z914 u114 114),(R (R Z5350 u32 32) u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u117 Z1914 117),(R Z5725 u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z7502 u24 24),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩,(R Z4174 u120 120)⟩,⟨⟨(R (R Z1153 u7 7) u24 24),(R Z5454 u91 91),(R (R Z1153 u7 7) u24 24),(R (R Z1153 u7 7) u24 24)⟩,⟨(R u110 Z2180 110),(R (R Z5847 u112 112) u120 120),(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R Z3075 u64 64),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5021 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1435,Z5584,Z1435,Z1435⟩,⟨Z2413,Z6494,Z2413,Z2413⟩,Z3498⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1703 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2736 53),(R Z7038 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3792⟩,⟨⟨(R u68 Z999 68),(R Z5375 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2023,(R Z5749 u120 120),Z2023,Z2023⟩,⟨(R u121 Z2936 121),(R (R Z7659 u24 24) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨Z1181,(R Z5479 u91 91),Z1181,Z1181⟩,⟨Z2219,(R Z5974 u6 6),Z2219,Z2219⟩,Z3103,(R Z4622 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27475 ok27475)
