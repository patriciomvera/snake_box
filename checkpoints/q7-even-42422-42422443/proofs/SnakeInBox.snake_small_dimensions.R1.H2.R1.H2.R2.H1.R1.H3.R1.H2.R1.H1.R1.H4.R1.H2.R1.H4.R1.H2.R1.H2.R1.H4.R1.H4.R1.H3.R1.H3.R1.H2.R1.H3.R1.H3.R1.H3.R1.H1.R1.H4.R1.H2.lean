import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s31061 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 8412526040113757855876) (lf 1116987273641377836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794251) (lf 1022399588717477908) (lf 1794251) (lf 1794251)) (node (lf 9076870068535266394310) (lf 104463671476246) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1253521) (lf 3424633) (lf 1253521) (lf 1253521)) (node (lf 12819243179) (lf 1026919677798547508) (lf 12819243179) (lf 12819243179)) (node (lf 14698569875) (lf 1022438072698765348) (lf 14698569875) (lf 14698569875)) (node (lf 1941613) (lf 127554087092256) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 1035926879402246196) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 1035930175722340410) (lf 134702591025317) (lf 134702591025317)) (node (lf 136904298930391) (lf 1044959922079203408) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131093) (lf 13153894460) (lf 8121131093) (lf 8121131093))) (node (node (lf 87971266199692) (lf 119855827861588) (lf 87971266199692) (lf 87971266199692)) (node (lf 12416589985) (lf 1080990361923141716) (lf 12416589985) (lf 12416589985)) (node (lf 15034212570) (lf 8191075022739054264334) (lf 15034212570) (lf 15034212570)) (lf 3178761))) (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 963864884029325356) (lf 3288670245) (lf 3288670245)) (node (lf 15906414733) (lf 1022405086409916438) (lf 15906414733) (lf 15906414733)) (node (lf 66527500738601) (lf 90170288537626) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176731369614) (lf 9150611980239078457396) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1761367) (lf 1022424879364341808) (lf 1761367) (lf 1761367)) (node (lf 909415) (lf 828753594928267302) (lf 909415) (lf 909415))) (node (node (lf 5838675991) (lf 123151745204231) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 8265123232001670463546) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287955625001034) (lf 15571116136) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 974951) (lf 107764890763326) (lf 974951) (lf 974951))) (node (node (lf 4228079639) (lf 1035945571099918422) (lf 4228079639) (lf 4228079639)) (node (lf 1613893) (lf 8855464095949909688410) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 118756785979406) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293461))) (node (node (node (lf 1220741) (lf 3342685) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 9150566939844758159404) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 1022407285701640218) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579048063176) (lf 8191093047033168429088) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301739535) (lf 94566926155820) (lf 5301739535) (lf 5301739535)) (node (lf 132503030833321) (lf 123151745400886) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441649815) (lf 1022438074040942648) (lf 119311441649815) (lf 119311441649815)) (node (lf 8892402629997261095088) (lf 8191210149419573297200) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825475609) (lf 963872580610506757) (lf 3825475609) (lf 3825475609)) (node (lf 16711622825) (lf 136347495596110) (lf 16711622825) (lf 16711622825)) (node (lf 53332555817045) (lf 6789140486433576091660) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775325369) (lf 114362497499206) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15100813465) (lf 1117015861816655968) (lf 15100813465) (lf 15100813465)) (node (lf 118210990497987) (lf 1022405085738827788) (lf 118210990497987) (lf 118210990497987)) (node (lf 1013431976446263456) (lf 999880487445430292) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162407))) (node (node (node (lf 204817) (lf 3342697) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 1008905279020384308) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 1022424878290599968) (lf 132506252353681) (lf 132506252353681)) (node (lf 13355938164704931299370) (lf 10737909792) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10805715087) (lf 1116987274514333740) (lf 10805715087) (lf 10805715087)) (node (lf 837768498751226002) (lf 1080983764853276726) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348821) (lf 15235268670) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007251) (lf 12348522552) (lf 2007251) (lf 2007251))) (node (node (lf 12550627475) (lf 8926167118) (lf 12550627475) (lf 12550627475)) (node (lf 1126002723126591642) (lf 1008923970718318676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338127) (lf 81373390077966) (lf 6510338127) (lf 6510338127)) (node (lf 208914457788476) (lf 127558247841886) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 88253503491431971867082756) (lf 810742496564248620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 1022399588314824718) (lf 5973352521) (lf 5973352521)) (node (lf 128108474179749) (lf 7010483406417541988374) (lf 128108474179749) (lf 128108474179749)) (lf 3211577)))) (node (node (node (node (lf 548871) (lf 3227975) (lf 548871) (lf 548871)) (node (lf 10847144904496058220550) (lf 8043618180232095678508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027415749) (lf 1022408384810631188) (lf 14027415749) (lf 14027415749)) (node (lf 9076870067985174806694) (lf 108861718052886) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646745) (lf 3219847) (lf 1646745) (lf 1646745)) (node (lf 16040468647) (lf 8265105214304626065460) (lf 16040468647) (lf 16040468647)) (node (lf 48933972369429) (lf 16845668388) (lf 48933972369429) (lf 48933972369429)) (node (lf 893029) (lf 855774093315112996) (lf 893029) (lf 893029))) (node (node (lf 12013756563) (lf 1116991672695062580) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 981886979388637242) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930377) (lf 1022439175700070488) (lf 136904298930377) (lf 136904298930377)) (node (lf 958517) (lf 972891874627551292) (lf 958517) (lf 958517))) (node (node (lf 120957017686156) (lf 125353251864660) (lf 120957017686156) (lf 120957017686156)) (node (lf 12752126112) (lf 8412697199984778100822) (lf 12752126112) (lf 12752126112)) (node (lf 53332690051161) (lf 96766553096206) (lf 53332690051161) (lf 53332690051161)) (lf 3293449))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 1035922479140995116) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472298791052) (lf 1022418280549646358) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 108807751456828358694338600) (lf 101165404979226) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 8925921287) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 102259816349750) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 1022438073504071728) (lf 48934106488855) (lf 48934106488855)) (node (lf 1958119) (lf 11140562982) (lf 1958119) (lf 1958119))) (node (node (lf 83573018345606) (lf 126452763508790) (lf 83573018345606) (lf 83573018345606)) (node (lf 66524279136309) (lf 9150566947541339553850) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765570287405265141786) (lf 7010402336126691033100) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7986798647) (lf 114361960628286) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858203) (lf 1008926172358901850) (lf 6375858203) (lf 6375858203)) (node (lf 97926681115941660810297348) (lf 8486529217773582450784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212065) (lf 127552879132686) (lf 123710025212065) (lf 123710025212065)) (lf 3227927))) (node (node (node (lf 122887) (lf 3490145) (lf 122887) (lf 122887)) (node (lf 1417387) (lf 9150593961442522431532) (lf 1417387) (lf 1417387)) (node (lf 53331750412305) (lf 1022425977399590938) (lf 53331750412305) (lf 53331750412305)) (node (lf 9150666052579047833768) (lf 7674638256163890004000) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1187857) (lf 981879282806915077) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 123151745450038) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 16845832248) (lf 118211661586583) (lf 118211661586583)) (node (lf 974965) (lf 108863462883376) (lf 974965) (lf 974965))) (node (node (lf 10805780631) (lf 1008908580038639674) (lf 10805780631) (lf 10805780631)) (node (lf 33539064487979) (lf 1080981565829988430) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567305453124927572) (lf 7674638245168773726220) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 1121531563521933528) (lf 122059079008326) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100813457) (lf 1080989263820882020) (lf 15100813457) (lf 15100813457)) (node (lf 1035937878814244998) (lf 1022418279878557708) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876195) (lf 108861583835156) (lf 1876195) (lf 1876195)) (lf 3457325))) (node (node (node (lf 598041) (lf 3285391) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 1116991671687888948) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107603027) (lf 1022438072430329888) (lf 6107603027) (lf 6107603027)) (node (lf 1941707) (lf 104464342564896) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 98964972617780) (lf 11879456909) (lf 11879456909)) (node (lf 33538661834773) (lf 1080987063388209206) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348761) (lf 16845930564) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023635) (lf 8191291218610912624696) (lf 2023635) (lf 2023635))) (node (node (lf 14698373275) (lf 119855827861582) (lf 14698373275) (lf 14698373275)) (node (lf 4094124077) (lf 1008926169741606996) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 7010438366023221690382) (lf 6376087639) (lf 6376087639)) (lf 210014640652350)) (node (node (lf 88255274414894044227608580) (lf 8412526040109193527340) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399367) (lf 1022408384407977998) (lf 14027399367) (lf 14027399367)) (node (lf 8707908163813707907236) (lf 90170020102166) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3457359) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 8855274919476792344620) (lf 15503532199) (lf 15503532199)) (node (lf 14832771269) (lf 1022425976996937748) (lf 14832771269) (lf 14832771269)) (node (lf 57731273498665) (lf 8191345243114743496726) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 12819194023) (lf 8855419039062914973748) (lf 12819194023) (lf 12819194023)) (node (lf 51133264076869) (lf 1022425978204897318) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974509) (lf 104464611000356) (lf 1974509) (lf 1974509))) (node (node (lf 10182836929063844724740) (lf 9060335670) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296204436) (lf 1080966172667183162) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1117015867454570648) (lf 16846094424) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712114405) (lf 13959299132) (lf 16712114405) (lf 16712114405))) (node (node (lf 6375612443) (lf 131950455947348) (lf 6375612443) (lf 6375612443)) (node (lf 5570601027) (lf 8855464093750886432854) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018337) (lf 9529950222) (lf 53332690018337) (lf 53332690018337)) (lf 3260685))) (node (node (node (lf 1597603) (lf 3342681) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 8265105209906579554348) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784583) (lf 1022435872735952918) (lf 52232238784583) (lf 52232238784583)) (node (lf 136905372803303) (lf 104463939911706) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1206988890263601156) (lf 94566925910060) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11216124826914660876304) (lf 1008908577555300406) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038389123694614) (lf 16845766704) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510992432) (lf 108862791794726) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 131948911968263) (lf 1253401) (lf 1253401)) (node (lf 66524279119897) (lf 9150593969139103825978) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245066907) (lf 7010438364923710062604) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577781975) (lf 120959030493246) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613844508694) (lf 1117012563281772634) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1026930679425286276) (lf 9150666047623862812768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961617) (lf 8191075026037589147668) (lf 123709890961617) (lf 123709890961617)) (lf 3490079))) (node (node (node (lf 1171591) (lf 3424613) (lf 1171591) (lf 1171591)) (node (lf 1400995) (lf 8855473077860397006892) (lf 1400995) (lf 1400995)) (node (lf 12396716465226540187664) (lf 1044959918455324698) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 893003) (lf 7674674284960909033504) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 1008900883457245228) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 981902372551442486) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 124809334456380) (lf 135804116066455) (lf 135804116066455)) (node (lf 974931) (lf 8191327243009885143088) (lf 974931) (lf 974931))) (node (node (lf 12416393365) (lf 1035930175722176517) (lf 12416393365) (lf 12416393365)) (node (lf 11584834534455803985946) (lf 1117012562409111630) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1843421) (lf 9395732492) (lf 1843421) (lf 1843421)) (node (lf 1121531562716496056) (lf 122059750096976) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1022431474018287628) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 122055723565076) (lf 1876069) (lf 1876069)) (lf 3309873))) (node (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 8043618184630142189620) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151171) (lf 16845635616) (lf 5839151171) (lf 5839151171)) (node (lf 1958091) (lf 8117504229121800667168) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 98965106884660) (lf 14027202705) (lf 14027202705)) (node (lf 33538661720085) (lf 1117018059967332406) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865737) (lf 1022439174492110918) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056371) (lf 8191345261806441168952) (lf 2056371) (lf 2056371))) (node (node (lf 14832378011) (lf 126452897726542) (lf 14832378011) (lf 14832378011)) (node (lf 4228341815) (lf 1117012562409111636) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 5903651735997144842254) (lf 6376054863) (lf 6376054863)) (lf 3162371)) (node (node (lf 99517413531813) (lf 94563234922540) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 1022425976594284558) (lf 14564270277) (lf 14564270277)) (node (lf 57731273252903) (lf 96767089967126) (lf 57731273252903) (lf 57731273252903)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 1008900880974069804) (lf 2751782949) (lf 2751782949)) (node (lf 14832771213) (lf 1044959918052671508) (lf 14832771213) (lf 14832771213)) (node (lf 66527500754985) (lf 7010483408616565243930) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 16040583311) (lf 8855446060660679245876) (lf 16040583311) (lf 16040583311)) (node (lf 102762974726248130400632900) (lf 1044959919260631078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941677) (lf 122056797306916) (lf 1941677) (lf 1941677))) (node (node (lf 12147925139) (lf 117656804573238) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930775) (lf 8412679170193105797178) (lf 34638441930775) (lf 34638441930775)) (node (lf 52233044189267) (lf 15235514460) (lf 52233044189267) (lf 52233044189267)) (node (lf 991351) (lf 1044956066809086012) (lf 991351) (lf 991351))) (node (node (lf 4228128783) (lf 981902375437156438) (lf 4228128783) (lf 4228128783)) (node (lf 13624729795) (lf 8412724223781565628506) (lf 13624729795) (lf 13624729795)) (node (lf 53332555735073) (lf 8191246159524894654478) (lf 53332555735073) (lf 53332555735073)) (lf 3178773))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 8265123224305089069100) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 10067140630) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835899593) (lf 118757591285786) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187981) (lf 837764097751072812) (lf 1187981) (lf 1187981)) (node (lf 1450153) (lf 1116994970222805046) (lf 1450153) (lf 1450153)) (node (lf 122610110881991) (lf 1022424879901212728) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856689) (lf 127554489745446) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893719) (lf 102263641718842) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 9150666026733141884986) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029609626) (lf 7010483400919983849484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496543863466164280) (lf 118760409858116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6509830169) (lf 1035951068523839584) (lf 6509830169) (lf 6509830169)) (node (lf 47834057990211) (lf 1022395190134030348) (lf 47834057990211) (lf 47834057990211)) (node (lf 1013431976714764496) (lf 91269397528596) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195173))) (node (node (node (lf 139271) (lf 3457383) (lf 139271) (lf 139271)) (node (lf 12550758539) (lf 98961281433652) (lf 12550758539) (lf 12550758539)) (node (lf 16175079633) (lf 1022413883174158368) (lf 16175079633) (lf 16175079633)) (node (lf 909355) (lf 855771894291857440) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 1035922481221517356) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 1080981565829988406) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 1859644) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13651122103079349665842) (lf 122057602613296) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14564139161) (lf 1080966174076698682) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 1117018059967332430) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338139) (lf 114358605185036) (lf 6510338139) (lf 6510338139)) (node (lf 7315628093) (lf 122060286967896) (lf 7315628093) (lf 7315628093))) (node (node (lf 12013887651) (lf 1117024658043895920) (lf 12013887651) (lf 12013887651)) (node (lf 7047028807) (lf 1044959917515800588) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 8117261029244364079126) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359031))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907596) (lf 9150422829054728552500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698602707) (lf 1022421580024102948) (lf 14698602707) (lf 14698602707)) (node (lf 2056395) (lf 8191345248612301635616) (lf 2056395) (lf 2056395))) (node (node (lf 1812127763) (lf 1026919680013271092) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 102260219166778) (lf 101716973740197) (lf 101716973740197)) (node (lf 103972048106303450790821912) (lf 16845946950) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9224480056518695862450) (lf 999903577189630012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805747853) (lf 136347495546887) (lf 10805747853) (lf 10805747853)) (node (lf 1564859) (lf 1117015860944044116) (lf 1564859) (lf 1564859)) (node (lf 123710025195735) (lf 6493974567954688507918) (lf 123710025195735) (lf 123710025195735)) (lf 3293443)) (node (node (lf 6641602578041397330052) (lf 1008900880973873196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 1022439170734014478) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777095) (lf 990874387568099350) (lf 131407277777095) (lf 131407277777095)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 837764093925867564) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 1022401787740766228) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266394278) (lf 107762206408726) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1384593) (lf 3449251) (lf 1384593) (lf 1384593)) (node (lf 11879669903) (lf 1080962874132299828) (lf 11879669903) (lf 11879669903)) (node (lf 981902380672499858) (lf 1022439172210409508) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584194661) (lf 91270471270436) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 1080962875541815348) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 1080966172667134010) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 15235416144) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131061) (lf 999907975236206652) (lf 8121131061) (lf 8121131061))) (node (node (lf 120957017735316) (lf 123154228576340) (lf 120957017735316) (lf 120957017735316)) (node (lf 104465954111648) (lf 1117019159478976596) (lf 104465954111648) (lf 104465954111648)) (node (lf 15034212566) (lf 87970459942926) (lf 15034212566) (lf 15034212566)) (lf 3211529))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 981879282807242796) (lf 3825541157) (lf 3825541157)) (node (lf 1062970472298791108) (lf 1022407285433204758) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 66528037642313) (lf 8191102050933888303130) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731336846) (lf 8855473082258443518004) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 48934106587159) (lf 1022425978875985968) (lf 48934106587159) (lf 48934106587159)) (node (lf 909391) (lf 101166210285606) (lf 909391) (lf 909391))) (node (node (lf 5838659603) (lf 123154362794038) (lf 5838659603) (lf 5838659603)) (node (lf 93696104703966975552176150) (lf 8412697184591615311930) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12765570287955625000986) (lf 16846225512) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 974935) (lf 108864402407486) (lf 974935) (lf 974935))) (node (node (lf 6375563287) (lf 1080981567373705302) (lf 6375563287) (lf 6375563287)) (node (lf 55531042054213) (lf 9150612001129799385178) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738332016672) (lf 8191345238716696985614) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3326229))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 8412724198492798189612) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 1022413882771505178) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063144) (lf 90170691190816) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5301723147) (lf 94563637493767) (lf 5301723147) (lf 5301723147)) (node (lf 11879686289) (lf 125351037091894) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 1044959920468590648) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919390896) (lf 104465416306736) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972959257) (lf 963872583899070522) (lf 5972959257) (lf 5972959257)) (node (lf 16711622809) (lf 981902372551442510) (lf 16711622809) (lf 16711622809)) (node (lf 6510321755) (lf 90169349013516) (lf 6510321755) (lf 6510321755)) (node (lf 136905641238713) (lf 8191327255104513048646) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319057) (lf 1117015861950873696) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 1022407284762116108) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013430876934635680) (lf 9932603412) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260711))) (node (node (node (lf 335889) (lf 3359083) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 1026919677798301748) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080987069898621072) (lf 1022425977802244128) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1958125) (lf 7674701306558673305632) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 98964972421172) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1117012562409111606) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 16845881406) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007219) (lf 104465953177656) (lf 2007219) (lf 2007219))) (node (node (lf 14698111123) (lf 9060384846) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 1026938369496236116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 5682272792713718054926) (lf 794719) (lf 794719)) (lf 1711431637323710524)) (node (node (lf 88255274378863047984037892) (lf 7896017206044386557996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 1022401787338113038) (lf 7047094345) (lf 7047094345)) (node (lf 134705543946405) (lf 8117288050842128351254) (lf 134705543946405) (lf 134705543946405)) (lf 3227961)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 8264979109117012951084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027415693) (lf 1022413882368851988) (lf 14027415693) (lf 14027415693)) (node (lf 1908841) (lf 8117504223624242528278) (lf 1908841) (lf 1908841))) (node (node (lf 1646761) (lf 3375485) (lf 1646761) (lf 1646761)) (node (lf 12819243151) (lf 8855401024664405458996) (lf 12819243151) (lf 12819243151)) (node (lf 51132995625029) (lf 1022413883576811558) (lf 51132995625029) (lf 51132995625029)) (node (lf 7315693613) (lf 936838887815741476) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 102263507337270) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319124) (lf 1008908577555513402) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930329) (lf 1044959922616074328) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852564565) (lf 990906273405468732) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214813719) (lf 125351037140999) (lf 2214813719) (lf 2214813719)) (node (lf 104465954111648) (lf 8855419057754612645974) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690051153) (lf 101164599672846) (lf 53332690051153) (lf 53332690051153)) (lf 3326217))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 1080958476085788716) (lf 7046897705) (lf 7046897705)) (node (lf 1062970471896088716) (lf 124804636573718) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132506789404901) (lf 999883785980313626) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1155085) (lf 8926167047) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 102260219002934) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 1044959919931719728) (lf 52232641372183) (lf 52232641372183)) (node (lf 1974385) (lf 8191210143922015158310) (lf 1974385) (lf 1974385))) (node (node (lf 963853893275631750) (lf 126452897726518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136297) (lf 8412724206189379584058) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610379350227) (lf 78074720927756) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986667575) (lf 8191327250706466537534) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228046863) (lf 1035947770123173978) (lf 4228046863) (lf 4228046863)) (node (lf 11953940565910847266820) (lf 8855464099248444571744) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123710025179345) (lf 82473304375316) (lf 123710025179345) (lf 123710025179345)) (lf 3277079))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 8486529189186280128556) (lf 11611234467) (lf 11611234467)) (node (lf 62127843434513) (lf 1022431474957811738) (lf 62127843434513) (lf 62127843434513)) (node (lf 9150666052578913616040) (lf 7969786161343779700768) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1140973581) (lf 981879285692973100) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 125351037141046) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 124807320944700) (lf 135804653068487) (lf 135804653068487)) (node (lf 958547) (lf 7969930285327948841008) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 1008908580172857402) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487963) (lf 1117010363385823310) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101305051) (lf 96766418878476) (lf 15101305051) (lf 15101305051)) (node (lf 1121531563521933496) (lf 127556637229126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2617548835) (lf 1080989263955099748) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 124803965485068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892579) (lf 114359142055956) (lf 1892579) (lf 1892579)) (lf 3211569))) (node (node (node (lf 598057) (lf 3375473) (lf 598057) (lf 598057)) (node (lf 90673421238057828838834188) (lf 837768491972378676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5704933443) (lf 1022439171941974048) (lf 5704933443) (lf 5704933443)) (node (lf 1941675) (lf 107762877497376) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 98965106835508) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 1117015860944044086) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287332425) (lf 1022431477910601798) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023603) (lf 114361557975096) (lf 2023603) (lf 2023603))) (node (node (lf 981886983751221386) (lf 123154228576334) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094074925) (lf 1026940568519524436) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 8117243010447808053262) (lf 6376087631) (lf 6376087631)) (lf 210014640521278)) (node (node (lf 99517413499043) (lf 8855247897879028072492) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 1022413881966198798) (lf 14564270279) (lf 14564270279)) (node (lf 9003056068993060733092) (lf 747680005542428694) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 9150422824656682041388) (lf 15503515811) (lf 15503515811)) (node (lf 15906513093) (lf 1022431474555158548) (lf 15906513093) (lf 15906513093)) (node (lf 66528037642343) (lf 120956346138646) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812045835) (lf 3473789) (lf 1812045835) (lf 1812045835)) (node (lf 11476983951) (lf 9150566944242804670516) (lf 11476983951) (lf 11476983951)) (node (lf 51133264076821) (lf 1022431475763118118) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175177901) (lf 8191246171619522560036) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182981044251920580612) (lf 8926167094) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 1116994970223018042) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117012018962432152) (lf 1022439175968505948) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114357) (lf 999917870841004092) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214780943) (lf 136348368306260) (lf 2214780943) (lf 2214780943)) (node (lf 13356277955) (lf 9150611998930776129622) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 8191210130727875624974) (lf 53332689952801) (lf 53332689952801)) (lf 3293453))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 8412679162496524402732) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 1022438071759241238) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835915977) (lf 108861986488346) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1206988890464952324) (lf 94561624227847) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1450157) (lf 1026922976333217846) (lf 1450157) (lf 1450157)) (node (lf 122610110882003) (lf 124806918275128) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510795824) (lf 114360350015526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 131950455947318) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 8855464078357723643962) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245001371) (lf 8191029985643268849676) (lf 122610245001371) (lf 122610245001371)) (node (lf 2039929) (lf 122058542137406) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844475918) (lf 1117012563415990362) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1630279) (lf 8855473108646722584676) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 87970862596116) (lf 123709890961569) (lf 123709890961569)) (lf 3211553))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 1532075) (lf 9150620983040286703660) (lf 1532075) (lf 1532075)) (node (lf 12396716473473078722576) (lf 15234973722) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 892971) (lf 7969822190140798730272) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 1008900883591462956) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 1008923970718318646) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571270) (lf 124809468690492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974899) (lf 118759067680816) (lf 974899) (lf 974899))) (node (node (lf 14563877013) (lf 1035930177802911802) (lf 14563877013) (lf 14563877013)) (node (lf 11584825526706189451290) (lf 1080987063388209230) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826911) (lf 8191210129628363997196) (lf 1826911) (lf 1826911)) (node (lf 1121530463204868280) (lf 127557308317776) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013838499) (lf 1117019160351539302) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 1022435872064864268) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 127553281785876) (lf 57731139018789) (lf 57731139018789)) (lf 3375413))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 792728653582860428) (lf 8264979113515059462196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 1022408385884373028) (lf 5839151123) (lf 5839151123)) (node (lf 1958059) (lf 8191291205416773091360) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 963869285229969460) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 1080990361923141686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426865689) (lf 1130525565549002822) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859795) (lf 120958627840056) (lf 1859795) (lf 1859795))) (node (node (lf 10403094669) (lf 131950321729614) (lf 10403094669) (lf 10403094669)) (node (lf 4228341815) (lf 1026943867054456916) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 7010456380421731205134) (lf 6376054863) (lf 6376054863)) (lf 3195139)) (node (node (lf 125905692598437) (lf 94563637575724) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 1022431474152505358) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 828744798835245078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 1026915279751987244) (lf 3288670247) (lf 3288670247)) (node (lf 15906513037) (lf 15234924564) (lf 15906513037) (lf 15906513037)) (node (lf 66528037642341) (lf 8117288053041151606810) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 855780697633505422) (lf 9150593965840568942644) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762974726248130400632852) (lf 15235072038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211047) (lf 127554355527716) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147957909) (lf 119855693643830) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 8486466146488078221370) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189259) (lf 1044959923018727518) (lf 52233044189259) (lf 52233044189259)) (node (lf 8121147495) (lf 14764703804) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375612431) (lf 981902375571374166) (lf 6375612431) (lf 6375612431)) (node (lf 14161600707) (lf 8486511200076538052698) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 108861181181966) (lf 53332287299617) (lf 53332287299617)) (lf 3195157))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 8412697176895033917484) (lf 12416589993) (lf 12416589993)) (node (lf 52232104501263) (lf 15234940950) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835899561) (lf 8191345245313766752282) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11611021453) (lf 94566926106668) (lf 11611021453) (lf 11611021453)) (node (lf 1450129) (lf 5637783606) (lf 1450129) (lf 1450129)) (node (lf 135804653084887) (lf 1022425979412856888) (lf 135804653084887) (lf 135804653084887)) (node (lf 132506789224625) (lf 101166881374256) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 102260219002885) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 119852807913550) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 7674566187574735667212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496543863466033208) (lf 120959433146436) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6509830161) (lf 1035951068658057312) (lf 6509830161) (lf 6509830161)) (node (lf 56630687948871) (lf 1022398488668962828) (lf 56630687948871) (lf 56630687948871)) (node (lf 8302034753247350751392) (lf 96766955749396) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227941))) (node (node (node (lf 204807) (lf 3178857) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 98961684086836) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 1022418281220735008) (lf 15101206673) (lf 15101206673)) (node (lf 811083) (lf 936836688792485920) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 1035922481355735084) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 1117010363385823286) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 2056252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023669) (lf 127555160834096) (lf 2023669) (lf 2023669))) (node (node (lf 7969822190145161576596) (lf 1080966174210916410) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078634) (lf 1080990361923141710) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338135) (lf 8191327223218675843084) (lf 6510338135) (lf 6510338135)) (node (lf 208914994790492) (lf 127557845188696) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1351717) (lf 810742494550982700) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 15234859020) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132901) (lf 8191048005539336503318) (lf 130307766132901) (lf 130307766132901)) (lf 3408183))) (node (node (node (lf 1253509) (lf 3252619) (lf 1253509) (lf 1253509)) (node (lf 1062944631225090188) (lf 1116991671688085556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 1022425978070679588) (lf 14430134467) (lf 14430134467)) (node (lf 2056363) (lf 120957017227296) (lf 2056363) (lf 2056363))) (node (node (lf 10134659219) (lf 1026919677798285319) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 981886979388588090) (lf 101716973740181) (lf 101716973740181)) (node (lf 103972048137830297584074776) (lf 1022435876628267088) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 12751192124) (lf 2007157) (lf 2007157))) (node (node (lf 14832378005) (lf 136348502523982) (lf 14832378005) (lf 14832378005)) (node (lf 12819308721) (lf 1035953265466703956) (lf 12819308721) (lf 12819308721)) (node (lf 123160269373654) (lf 720654009731645454) (lf 123160269373654) (lf 123160269373654)) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 1026915279751790636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1044959917650018318) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 999881586957058070) (lf 128108608413863) (lf 128108608413863)) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 837764094328520748) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504387) (lf 1022405086275698708) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 8117459187627968741398) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1646737) (lf 3473785) (lf 1646737) (lf 1646737)) (node (lf 12819243175) (lf 1116991671688134708) (lf 12819243175) (lf 12819243175)) (node (lf 51133264076883) (lf 1044959919126413348) (lf 51133264076883) (lf 51133264076883)) (node (lf 925805) (lf 6789194542823244169252) (lf 925805) (lf 925805))) (node (node (lf 12013723795) (lf 1116991672560844852) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 1116994970222968890) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043081) (lf 16846028880) (lf 136903762043081) (lf 136903762043081)) (node (lf 958565) (lf 1044943972181000252) (lf 958565) (lf 958565))) (node (node (lf 120957017735308) (lf 123151745449991) (lf 120957017735308) (lf 120957017735308)) (node (lf 12752191664) (lf 1117024657037197396) (lf 12752191664) (lf 12752191664)) (node (lf 14967062742) (lf 90169483231246) (lf 14967062742) (lf 14967062742)) (lf 3227913))) (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 1008900880974118956) (lf 7046766629) (lf 7046766629)) (node (lf 990906280788394124) (lf 1022408384944848918) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 66528037642281) (lf 91269800181786) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176328683662) (lf 9150620987438333214772) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 52232775721031) (lf 1022431476434206768) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194343) (lf 855775192826740774) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 125353251864630) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 8486484160886587736122) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287955624935450) (lf 5903597691702104670220) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 974903) (lf 7969930293024530235454) (lf 974903) (lf 974903))) (node (node (lf 4228079631) (lf 1117010364392734806) (lf 4228079631) (lf 4228079631)) (node (lf 11953868501719538221060) (lf 8855473103149164445786) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123710025212121) (lf 120955809267726) (lf 123710025212121) (lf 123710025212121)) (lf 3162391))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 8486511174787770613804) (lf 3959775267) (lf 3959775267)) (node (lf 53331750412361) (lf 124804905009178) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855486620552901755048) (lf 8191102054232423186464) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961593089371192508422) (lf 94567060373548) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686381) (lf 131948912164918) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 12348842040) (lf 122609976631495) (lf 122609976631495)) (node (lf 1085498367650955440) (lf 107763951239216) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5973155865) (lf 981886982274367546) (lf 5973155865) (lf 5973155865)) (node (lf 1116994424494424216) (lf 1008923970718318670) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6241869909) (lf 8191102043237306908684) (lf 6241869909) (lf 6241869909)) (node (lf 136905641107641) (lf 118760544075846) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1843361) (lf 1035953267547095140) (lf 1843361) (lf 1843361)) (node (lf 127008023044291) (lf 1022408384273760268) (lf 127008023044291) (lf 127008023044291)) (node (lf 827491) (lf 104463537258516) (lf 827491) (lf 827491)) (lf 3309863))) (node (node (node (lf 598033) (lf 3391851) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 1035926877187260468) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 1022431475360464928) (lf 1728595) (lf 1728595)) (node (lf 1941731) (lf 7969849211738563002400) (lf 1941731) (lf 1941731))) (node (node (lf 14026940559) (lf 837768495663366196) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286643) (lf 1026943867054456886) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106603545) (lf 1022425980218163268) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056439) (lf 108863999754296) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 117656804573262) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 1080981565829988436) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938767) (lf 5903633721598635327502) (lf 52232909938767) (lf 52232909938767)) (lf 7986864191)) (node (node (lf 88255274414891845003001860) (lf 8043591158634331406380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 1022405085873045518) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229124) (lf 8191075027137100775446) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277113)))) (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 10847144912192706764806) (lf 8412553061706957799468) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14832722117) (lf 1022418280415428628) (lf 14832722117) (lf 14832722117)) (node (lf 62129454243941) (lf 114359276273686) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7379454317793767374980) (lf 3391869) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040583345) (lf 9150548929844295155764) (lf 16040583345) (lf 16040583345)) (node (lf 51132995624981) (lf 1022418281623388198) (lf 51132995624981) (lf 51132995624981)) (node (lf 892973) (lf 11006345252) (lf 892973) (lf 892973))) (node (node (lf 7748434236364146507923) (lf 102263641554998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1026922976333430842) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570696) (lf 14496325720) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564533) (lf 999913472794427452) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214813711) (lf 126452763508820) (lf 2214813711) (lf 2214813711)) (node (lf 12349472928) (lf 9150566962934502342742) (lf 12349472928) (lf 12349472928)) (node (lf 53332690051105) (lf 855761998687207438) (lf 53332690051105) (lf 53332690051105)) (lf 3195149))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 1116987273641623596) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472298741900) (lf 1022425977131155478) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 136904835916005) (lf 10335256602) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887652990688889487364) (lf 810742499852582956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1369121227708629008) (lf 963872580610506806) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 103367511432038939215151174) (lf 11811971120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129454063665) (lf 104464745218086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117657945956486) (lf 131948911968261) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524279136281) (lf 8486511182484352008250) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610379350171) (lf 666609714691473420) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130791) (lf 118760007204926) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375530511) (lf 1080983766262743130) (lf 6375530511) (lf 6375530511)) (node (lf 15369543875) (lf 9150612004428334268512) (lf 15369543875) (lf 15369543875)) (node (lf 123710025179297) (lf 84672327663636) (lf 123710025179297) (lf 123710025179297)) (lf 3293463))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 8855464070661142249516) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192777) (lf 1022435873004388378) (lf 62128917192777) (lf 62128917192777)) (node (lf 909421) (lf 8191147090228696973344) (lf 909421) (lf 909421))) (node (node (lf 2214731791) (lf 981879282806915079) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 131948912214070) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 124807857881148) (lf 122609976533143) (lf 122609976533143)) (node (lf 958515) (lf 8191291214212866113584) (lf 958515) (lf 958515))) (node (node (lf 14563877015) (lf 1026922978548154426) (lf 14563877015) (lf 14563877015)) (node (lf 11584834534455804051498) (lf 1008926169741606990) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305051) (lf 101164465455116) (lf 15101305051) (lf 15101305051)) (node (lf 1121531563521802424) (lf 118761215164496) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2885984291) (lf 1117018059967332359) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575462789254) (lf 1022421578413490188) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859779) (lf 118757188632596) (lf 1859779) (lf 1859779)) (lf 3244337))) (node (node (node (lf 79791760605869320014184452) (lf 3408241) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 837768492375031860) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 1044959918857977888) (lf 5704933395) (lf 5704933395)) (node (lf 1958115) (lf 8117459193125526880288) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 98964972666932) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286613) (lf 1035953265466703926) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769429) (lf 1022435875957178438) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056419) (lf 8191327247407931654200) (lf 2056419) (lf 2056419))) (node (node (lf 10805797013) (lf 123154362794062) (lf 10805797013) (lf 10805797013)) (node (lf 1423171021246464044) (lf 1035947767908483156) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6376087631) (lf 8191029986742780477454) (lf 6376087631) (lf 6376087631)) (lf 210014103650366)) (node (node (lf 125905692565667) (lf 9150395803058917769260) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 1022418280012775438) (lf 15638012103) (lf 15638012103)) (node (lf 9003074083391570215076) (lf 8191102048734865047574) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 1035920284480454790) (lf 94563637772332) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027366541) (lf 1022435872601735188) (lf 14027366541) (lf 14027366541)) (node (lf 62129454243913) (lf 122055857782806) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 12819193999) (lf 8412724202890844700724) (lf 12819193999) (lf 12819193999)) (node (lf 48933972254741) (lf 1022435873809694758) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941733) (lf 8191327236412815376420) (lf 1941733) (lf 1941733))) (node (node (lf 83418980840614172431630340) (lf 9060384822) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796951) (lf 8043744288718243676218) (lf 31339772796951) (lf 31339772796951)) (node (lf 9150593986187843141784) (lf 1044959922884509788) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16443547829) (lf 14496235580) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228128791) (lf 136347495596039) (lf 4228128791) (lf 4228128791)) (node (lf 13624713411) (lf 9150621006130030886998) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800657) (lf 104463134605326) (lf 53332555800657) (lf 53332555800657)) (lf 3326221))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 11879653541) (lf 8855401020266358947884) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784527) (lf 1022439171270885398) (lf 52232238784527) (lf 52232238784527)) (node (lf 136904835915945) (lf 8191291202118238208026) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155211) (lf 94567060127788) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 1035930175722176566) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 1022421581366280248) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312604388730732592) (lf 118758396592166) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797335) (lf 136348368306230) (lf 2214797335) (lf 2214797335)) (node (lf 94300641405253634983526424) (lf 9150611983537613340730) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956933029675210) (lf 82472767504396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66527500640313) (lf 127556100358206) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10551960982613441822734) (lf 1026943867054456839) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 47834058006599) (lf 9150666049822886068324) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709890896033) (lf 7231862348601457147924) (lf 123709890896033) (lf 123709890896033)) (lf 3244321))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 1400971) (lf 9150666019036560490540) (lf 1400971) (lf 1400971)) (node (lf 15101206729) (lf 1022407286104293408) (lf 15101206729) (lf 15101206729)) (node (lf 909411) (lf 8191183119025716002848) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 1026915281966759980) (lf 3288473613) (lf 3288473613)) (node (lf 3691405331) (lf 1026938369496236086) (lf 3691405331) (lf 3691405331)) (node (lf 8191327264458147414166) (lf 127558583386172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811059) (lf 8191345257408394657840) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 1035930175722176519) (lf 12416458905) (lf 12416458905)) (node (lf 11584834533905444192282) (lf 1117015860944044110) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034767) (lf 104463000387596) (lf 53332690034767) (lf 53332690034767)) (node (lf 2056411) (lf 8191345279398627213400) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1022438071088152588) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 5903651740395191353366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424565))) (node (node (node (lf 1384583) (lf 3359091) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907620) (lf 8412553066105004310580) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586627) (lf 1022418281489170468) (lf 6107586627) (lf 6107586627)) (node (lf 1859787) (lf 114359947362336) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 981883683739484212) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1117019159478976566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769417) (lf 1044959921408114758) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859763) (lf 122058139484216) (lf 1859763) (lf 1859763))) (node (node (lf 14832328853) (lf 131950455947342) (lf 14832328853) (lf 14832328853)) (node (lf 516155) (lf 1035951066443415636) (lf 516155) (lf 516155)) (node (lf 778327) (lf 8117261024846317568014) (lf 778327) (lf 778327)) (lf 3227907)) (node (node (lf 125906229469349) (lf 963864884029079596) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564335817) (lf 1022435872199081998) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798886) (lf 101165136543766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244349)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 1035922479140945964) (lf 3825541159) (lf 3825541159)) (node (lf 15906611397) (lf 16845537300) (lf 15906611397) (lf 15906611397)) (node (lf 62129454227497) (lf 8191075029336124031002) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731369638) (lf 8486529193584326639668) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 102762974708232082422267924) (lf 16845684774) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 925807) (lf 8191147093527231856678) (lf 925807) (lf 925807))) (node (node (lf 810731505810817156) (lf 119855827861558) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 8855401027962940342330) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189211) (lf 15235530846) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147479) (lf 14898937916) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375858209) (lf 1008923973335646294) (lf 6375858209) (lf 6375858209)) (node (lf 14161633475) (lf 8855446081551400173658) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517712) (lf 114358739402766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227925))) (node (node (node (lf 565253) (lf 3244381) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 8486484153190006341676) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465414) (lf 16845553686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 122056126218266) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1417357) (lf 94567060324396) (lf 1417357) (lf 1417357)) (node (lf 1974449) (lf 117653516173366) (lf 1974449) (lf 1974449)) (node (lf 122610110881943) (lf 1022431476971077688) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587536) (lf 990888681219260464) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410069) (lf 102263507550266) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 123151745450062) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 8191075021639542636556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496542763149099064) (lf 122058944790596) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1297089471455625232) (lf 1080987064797626464) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 1022399588180606988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714764448) (lf 101165002326036) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260709))) (node (node (node (lf 335879) (lf 3211625) (lf 335879) (lf 335879)) (node (lf 33538124898341) (lf 963869282075590708) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948497) (lf 124805307662368) (lf 16174948497) (lf 16174948497)) (node (lf 811051) (lf 972865486348320800) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 1080958477495304236) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 1008926169741606966) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 1130525565012131902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 855785088431390776) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 1116994971095728186) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1117024657037197390) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338135) (lf 122055186694156) (lf 6510338135) (lf 6510338135)) (node (lf 208914994790460) (lf 122060555403356) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 55528357437477) (lf 6862999537914772619308) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286981) (lf 16845471756) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644037) (lf 84672461881366) (lf 134705812644037) (lf 134705812644037)) (lf 3424567))) (node (node (node (lf 1384581) (lf 3375481) (lf 1384581) (lf 1384581)) (node (lf 1062946280693858444) (lf 981883680853753908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 1022431475628900388) (lf 14430134419) (lf 14430134419)) (node (lf 1663147) (lf 8560289137286418513952) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 1026919680147488820) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 1008908577555464250) (lf 99517816152213) (lf 99517816152213)) (node (lf 103972048137830297449857048) (lf 1022438075651555408) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 991349) (lf 936856480001851452) (lf 991349) (lf 991349))) (node (node (lf 14832377997) (lf 117656670355540) (lf 14832377997) (lf 14832377997)) (node (lf 12819308705) (lf 1080989262411497556) (lf 12819308705) (lf 12819308705)) (node (lf 123160269373654) (lf 7010483402019495477262) (lf 123160269373654) (lf 123160269373654)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 1035922479140749356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 15234875406) (lf 6107553867) (lf 6107553867)) (node (lf 131407143297191) (lf 10066821142) (lf 131407143297191) (lf 131407143297191)) (lf 3195205))))) (node (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 10846928731713944436742) (lf 7896044227642150830124) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698504331) (lf 1022407285298987028) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 8191246163922941165590) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1384601) (lf 3187075) (lf 1384601) (lf 1384601)) (node (lf 11879637135) (lf 8043744285419708792884) (lf 11879637135) (lf 11879637135)) (node (lf 48933972369477) (lf 15235055652) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584194605) (lf 96768029491236) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 1116991671687872519) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 963872580610719802) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903762043033) (lf 1022438076188426328) (lf 136903762043033) (lf 136903762043033)) (node (lf 958549) (lf 13288128572) (lf 958549) (lf 958549))) (node (node (lf 120956615032972) (lf 123154362794068) (lf 120956615032972) (lf 120956615032972)) (node (lf 12752191648) (lf 8265123247394833252438) (lf 12752191648) (lf 12752191648)) (node (lf 1843297) (lf 91268994875406) (lf 1843297) (lf 1843297)) (lf 3260681))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 1026915279752036396) (lf 3825606697) (lf 3825606697)) (node (lf 1062963874826322060) (lf 1022413882503069718) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 108807456308923179341512744) (lf 96767358402586) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 9060139013) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 9150666023434607001652) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1022435874480783408) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974511) (lf 999890383050080294) (lf 1974511) (lf 1974511))) (node (node (lf 84023517546404981246148614) (lf 125353386082358) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 8855419042361449857082) (lf 1515577) (lf 1515577)) (node (lf 12765561280206010400794) (lf 6493893502061884063756) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 7986798679) (lf 8191291221909447508030) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375563279) (lf 1008926172224684122) (lf 6375563279) (lf 6375563279)) (node (lf 11953940559313576148996) (lf 9150666044325327929434) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025212113) (lf 122055320911886) (lf 123710025212113) (lf 123710025212113)) (lf 3211543))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 3959775243) (lf 8855446056262632734764) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192783) (lf 1022421579353014298) (lf 62128917192783) (lf 62128917192783)) (node (lf 9150634525732254580904) (lf 91270202834976) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79174434898054) (lf 963864887317676076) (lf 79174434898054) (lf 79174434898054)) (node (lf 16174686377) (lf 119852807913526) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 15235219512) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085497268139327664) (lf 8191246178216592326704) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893333) (lf 981886982408585274) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 1026938369496236110) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 6789194529629104635916) (lf 6510321749) (lf 6510321749)) (node (lf 136904835801273) (lf 8191345269503022563398) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813465) (lf 1035953267681312868) (lf 15100813465) (lf 15100813465)) (node (lf 963880284776317062) (lf 1022413881831981068) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 843875) (lf 107762072190996) (lf 843875) (lf 843875)) (lf 3375405))) (node (node (node (lf 335897) (lf 3457387) (lf 335897) (lf 335897)) (node (lf 59927477723173) (lf 1080962874132054068) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839167571) (lf 1022435873407041568) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 8191210140623480274976) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 837768490630152199) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579221) (lf 1035951066443415606) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 15235317828) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 7969930289725995352120) (lf 2023651) (lf 2023651))) (node (node (lf 14698111115) (lf 119855693643854) (lf 14698111115) (lf 14698111115)) (node (lf 4094124085) (lf 1117010363385823316) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 675618013457858574) (lf 6376087639) (lf 6376087639)) (lf 210014640652382)) (node (node (lf 88255274414894044026257412) (lf 8264952087519248678956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512069) (lf 1022407284896333838) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229092) (lf 87970996813846) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309881)))) (node (node (node (node (lf 548875) (lf 3408207) (lf 548875) (lf 548875)) (node (lf 127004935774371) (lf 8486340038001930223660) (lf 127004935774371) (lf 127004935774371)) (node (lf 13624713357) (lf 124804502355988) (lf 13624713357) (lf 13624713357)) (node (lf 66527500755045) (lf 118757322850326) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 16040468623) (lf 8265123228703135580212) (lf 16040468623) (lf 16040468623)) (node (lf 46734814781461) (lf 1022424878693253158) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177957) (lf 8191210142822503530532) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 8926117942) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 1035930175722389562) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008925627905540248) (lf 15235481688) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 1044949469739221052) (lf 7852433461) (lf 7852433461))) (node (node (lf 4228128795) (lf 131950321729620) (lf 4228128795) (lf 4228128795)) (node (lf 4765294659) (lf 8855446079352376918102) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 999877188910546958) (lf 53332690018385) (lf 53332690018385)) (lf 3244301))) (node (node (node (lf 1597587) (lf 3293529) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 8043744281021662281772) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139655) (lf 1022431474689376278) (lf 44535523139655) (lf 44535523139655)) (node (lf 128108608659657) (lf 8191210137324945391642) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1206973497100812292) (lf 94561624227845) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1369155862660448272) (lf 981886979388424246) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 103367511432038939215151126) (lf 15235153968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992464) (lf 8191246172719034187814) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117657878806662) (lf 131950321729590) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524279119913) (lf 8855446063959214129210) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245066955) (lf 81373255860236) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712130775) (lf 8191345265104976052286) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375858199) (lf 1080983766396960858) (lf 6375858199) (lf 6375858199)) (node (lf 15369576645) (lf 8855473106447699329120) (lf 15369576645) (lf 15369576645)) (node (lf 123710025113761) (lf 7969714097152671875092) (lf 123710025113761) (lf 123710025113761)) (lf 3326231))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 9150611975841031946284) (lf 11611234443) (lf 11611234443)) (node (lf 12396644407632502259728) (lf 1022438072027676698) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 893027) (lf 96767761055776) (lf 893027) (lf 893027))) (node (node (lf 3288473615) (lf 981879285827190828) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 136347495596086) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 124809065988156) (lf 135804653068439) (lf 135804653068439)) (node (lf 974947) (lf 114361021104176) (lf 974947) (lf 974947))) (node (node (lf 10805780629) (lf 1026922978682372154) (lf 10805780629) (lf 10805780629)) (node (lf 11584834534455804051482) (lf 1080983764853276750) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1810651) (lf 999876089398919180) (lf 1810651) (lf 1810651)) (node (lf 9187586568371679461560) (lf 120960238452816) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11208532131) (lf 1080990363332509798) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 1022425976460066828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859747) (lf 120956211920916) (lf 1859747) (lf 1859747)) (lf 3260721))) (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 7896044232040197341236) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 15235022880) (lf 6107619411) (lf 6107619411)) (node (lf 2056431) (lf 108862389141536) (lf 2056431) (lf 2056431))) (node (node (lf 14027071633) (lf 98961684070407) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 1080989262411497526) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332377) (lf 1022438074980466758) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056403) (lf 118759604551736) (lf 2056403) (lf 2056403))) (node (node (lf 10805797005) (lf 125351037091847) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 1080983764853276756) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 82472901722126) (lf 778331) (lf 778331)) (lf 1720439936224313406)) (node (node (lf 125906229436579) (lf 837764092583657516) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 124804099702798) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 91269531746326) (lf 1892455) (lf 1892455)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 981879282807193644) (lf 1384489) (lf 1384489)) (node (lf 15906611409) (lf 1022438071625023508) (lf 15906611409) (lf 15906611409)) (node (lf 62129454243881) (lf 127553416003606) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 12819161231) (lf 8486511179185817124916) (lf 12819161231) (lf 12819161231)) (node (lf 51132995510293) (lf 1022438072832983078) (lf 51132995510293) (lf 51132995510293)) (node (lf 15906676909) (lf 118758262374436) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981059645284720644) (lf 117656670355510) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638441930791) (lf 8265105217603160948794) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117015867454455960) (lf 14764761180) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136355885383860) (lf 999920069864292412) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 6375612439) (lf 136348502523988) (lf 6375612439) (lf 6375612439)) (node (lf 14161584323) (lf 9150666042126304673878) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800609) (lf 107761669537806) (lf 53332555800609) (lf 53332555800609)) (lf 3162383))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 9150548925446248644652) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534087) (lf 1044959918186889238) (lf 52232104534087) (lf 52232104534087)) (node (lf 136905372803301) (lf 114359544709146) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11611021453) (lf 837764097616855084) (lf 11611021453) (lf 11611021453)) (node (lf 16174686381) (lf 1080966172666970166) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 882806688678707256) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 122056931524646) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410071) (lf 102263507501114) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 8855473085556978401338) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675162) (lf 6493974566855176880140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164312) (lf 114362363281476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1318945) (lf 1026943869403299936) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 9150666050922397696102) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709622460577) (lf 90169885884436) (lf 123709622460577) (lf 123709622460577)) (lf 3277089))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 837768490630168628) (lf 12550758563) (lf 12550758563)) (node (lf 16174948553) (lf 1022408385615937568) (lf 16174948553) (lf 16174948553)) (node (lf 909387) (lf 101165807632416) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 1026915282100977708) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 1035945568885194806) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571222) (lf 811068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 120958090969136) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 1035930177937129530) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 1035953265466703950) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338139) (lf 8191246158425383026700) (lf 6510338139) (lf 6510338139)) (node (lf 2056379) (lf 120960775323736) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 1117024657909678192) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 1022439170599796748) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 7010456384819777716246) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473717))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 8855274923874838855732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 124805576097828) (lf 6107586579) (lf 6107586579)) (node (lf 1859755) (lf 118757993938976) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 1008905281637974068) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 1117024657037197366) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103971162662587912732344344) (lf 15235334214) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1728691) (lf 127555697705016) (lf 1728691) (lf 1728691))) (node (node (lf 14832328845) (lf 136348368306254) (lf 14832328845) (lf 14832328845)) (node (lf 516151) (lf 1080987063388209236) (lf 516151) (lf 516151)) (node (lf 778319) (lf 84671925010446) (lf 778319) (lf 778319)) (lf 3260675)) (node (node (lf 125906229502117) (lf 981879282806997036) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077641) (lf 1022438071222370318) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563297027211302) (lf 855766396733718550) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 1116987273641574444) (lf 7046766631) (lf 7046766631)) (node (lf 14832672909) (lf 1022401787874983958) (lf 14832672909) (lf 14832672909)) (node (lf 66527500738633) (lf 87971265249306) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403045515) (lf 3441023) (lf 10403045515) (lf 10403045515)) (node (lf 1071953479747289230) (lf 8855464075059188760628) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 102762974726248130400518164) (lf 1022418282294476848) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211023) (lf 96768163708966) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 123154228576310) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9150548933142830039098) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278171) (lf 16846143582) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147447) (lf 15570108476) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127759) (lf 1026938369496236039) (lf 1812127759) (lf 1812127759)) (node (lf 8338874188302428700867) (lf 9150593986731289870426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517664) (lf 8117540248023215046670) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277077))) (node (node (node (lf 1155205) (lf 3277149) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 8855419034664868462636) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929432590) (lf 1022405086678351898) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803241) (lf 127553684439066) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 94563637493765) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 119852807864374) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415303) (lf 1022435875017654328) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587504) (lf 11811651632) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893717) (lf 102263641767994) (lf 5972893717) (lf 5972893717)) (node (lf 16711622837) (lf 131948912214094) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 87970325725196) (lf 1810525) (lf 1810525)) (node (lf 136905775456473) (lf 127556503011396) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319065) (lf 1080987064931844192) (lf 1319065) (lf 1319065)) (node (lf 98531217821732469624815622) (lf 1022401787203895308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714698912) (lf 882786895388966932) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309861))) (node (node (node (lf 598023) (lf 3309929) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 981883680853508148) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353737) (lf 1022421579755667488) (lf 132506252353737) (lf 132506252353737)) (node (lf 614443) (lf 999887084515196960) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 1080958477629521964) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 1026940568519524406) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 12751495230) (lf 1777753) (lf 1777753)) (node (lf 2007267) (lf 999900278654730296) (lf 2007267) (lf 2007267))) (node (node (lf 6107389979) (lf 1116994971229945914) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998013082) (lf 981902372551442516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510338127) (lf 127552744914956) (lf 6510338127) (lf 6510338127)) (node (lf 208914994659388) (lf 127558113624156) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 55528894341157) (lf 810742496161595436) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 1022398488803180558) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644005) (lf 720658407778156566) (lf 134705812644005) (lf 134705812644005)) (lf 3178809))) (node (node (node (lf 1646725) (lf 3408249) (lf 1646725) (lf 1646725)) (node (lf 11879669927) (lf 1008905279020630068) (lf 11879669927) (lf 11879669927)) (node (lf 14698569923) (lf 1022435873675477028) (lf 14698569923) (lf 14698569923)) (node (lf 9224444023323630321834) (lf 122056528871456) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 1035926879268028468) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 1026922976333381690) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 1022439175163199568) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131109) (lf 999906875724562492) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832279693) (lf 117656804573268) (lf 14832279693) (lf 14832279693)) (node (lf 12819243169) (lf 1117018059967332436) (lf 12819243169) (lf 12819243169)) (node (lf 123160269373654) (lf 8117288046444081840142) (lf 123160269373654) (lf 123160269373654)) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 1080958476085542956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 16845488142) (lf 1663171) (lf 1663171)) (node (lf 135805189808295) (lf 8191210135125922136086) (lf 135805189808295) (lf 135805189808295)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p31061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x419644c87e90ed2418e369834ca0c31a644f64ff39f26222a7b2c6b1054e0a72292c15f0ab2149253dc88f108d20d60b4835e8ef729ec3518ff3106a1dec44e8f64a0bf1c843508766a03319d4379853aa00b0eec2f950018d9640627f9d0051fe605a480050059fe62424482900506c240068008a92a00b40142a78a92a00b3fcc800d0052001408e07180c69fff0fcc0464f659fe63ffa1b0c7571ec60d847b282dd05be408a82ecfe300d93d8e3ab867d04ae09647b1505b8f6a1f8e43d87e2a0b31a14359482f905e1f9e42187e6a0af11bc25750558bf6191a419c69d1065414e34e8766a0a31a9c361486790ce1982827c3bb1e9140863ab86f705ba0b7c810853ca09b1d5c29b86f706c5412e3bd888ca093154405e81c503091dfe3bf888b0eb90d7e3ab825306f20d7a823c2530cfd20ce3658833203140e681c88229f0f1a647c35045849a3e1a419c8330ece1dfc364888b0eb5410e44d8832a0331494291865720314106351876ca07f1c1c54248498e4a1daa365c899113a1dfc3bd888b106a1b2a3bec77d10913f960368fe506711b2e29285230ca21b2c3ad503d820604ba81dc75706bd144627084ae8a1b1a34818876689b71434044851089ab136c37484d4a073220c44f50378eb640d680390338e421a843b445f78b8e17da818d0070ec13d9e3bf88630cc120e641c8f671f4940be3be8838a05b1d5c1b0501d8eae4072815c56b20521d6c445877f106622647b650298ad60ff435186c90d961d9c813cf8b0a4140964478834a047101c810c4050065407e20183ff00653e2e7c588349ffb1a647fe501d82c20d8280dc857113d40663688766a02f17342e78032a0271a548098aa0a02b1c8c2b887669fff3ffc3b350138e0a1d72808c6b1111a223c436500f9ee621aa806c6991f91402e34e8768a0131a5433f50079fde2262802c3fd14f5215e4418856a00719cc3318274a0033ddc542486590ca1982412c85910e620927ffc72514d13ff605e827a9ff70b441aa4ff9829a04a27fbc46709593fd633986631f0d3fce2bb8a7a9fe320cc7f7c89b11153fb635482149fd703ec08e4fe98d523eba7f3c33700da3f963f28fe390d21e1a7f0c39307910c46021822d039e07f2183c3070dc60c427efc8890f653f7623c853681ff040407f86f89fb70b5c1ad4fd9896612ec37c4fd7821614c42414fd58082054404644cb8bf60fb42654fd3839e07ea7e6c0571f993f461b487ea9f9f08bc11682749f9b0e641e343cf879e0f347e5c3e707d2108a7e4c757049a19fa265c05509953f1e02a823101193f16113833280030034000822303c13f0e299867e9f83092434c8fbf880219fa7dec8890f95132e10a80310795131626584c50df13eee1f484629f73015c1f6808c9f6f3a043568e749f6b0dec7274fb382f20c3a7d8c37d07023b0a3dcc8890f713eb602a8fac9f5f08b402a81cf04293eb610a801d01193eae0078003000201b41de8781100b221c4024fa988aa02327d3c341068602327d2c72506ee1dba7d1c3f701193e867d0876311161dfc3f48875069a197436c4fa18c9e194c36c834d1f3f21e444187ec9f3b02042874f9391361fa27c8c2d10e4a0d547c7cf970ed13e365ad859c9f171dec44e46438c8614f27c2c5c50e1a1a2c7c64f8189c216727b8c5c90bc93dbe3aa8f8a9edb1a8c1fe87670da214827b4c33f06152ede1f887489767057c1aa4b5b9ee621121abcf6906ae2eda4e7c12503610d5e2b18357166e2d6c3bf888b1eda27444e78f850ebe1d6c1b483670d021a245288aa3176602f419f87130b9207dc13d8309062217b4125824f01fe3dae1d68032974b06fc0f8808c96b70dd45ad43578ac63e441ab888b0efe2d6e44c8b5a86af3dac1ab8f6f1ee205747c086c90d961dac44e81690ef62e9441a85229edf1d5c1b0824d14a23e147b74f8182ba3dc43ad864d0ca21db444e81690ef62e9441a852486af273c37186eb05be0b5c1ac835715461c247bd8a511f021d6c34080bd04f20dfc1bd874d0302054c08e4f818eae14fc2a18ba508023d927bdc7090d1a3dea7b5c2531ed53dee1b5875c9ed71d5c1af835b05ae3dac551889d0e121dec41a8f711ef63e045d24f718a863e3a3f5cf930efe222c7b887eb0ef63e6e44e8f998ed61db4364864d0eb93dc61a786cd1ee13e5e44e8f95911e1faa7c9c7e911320d3c369876a96b72d6c3b64f9186ee2bca7c7c16917493e360ef85d89f17100429d4f8985663e1e05e82789ed33da47c2c54717013dc61a886530eb93da638c85631ee2222c3bf88991ed13e0e3ab835a9ee31bf4399875b0ebe1a04344868d176629442e48f71166e0d9c55180bd0e2a07dc13e85e70bda0afc1f986489ee31d5c7b8824d174a10040b4854f1ec93e063ab816906bd3dc637e87190ac63dc42a18f7b1eff20cc41a877f0ef6222c44e8f7d8eb619343b34f7b8eae3dac44c877f11161d6c328868d0a4a29440ae824d06bd3dc62b1836f0e321dac44e877b106a3dc444c877f11161bf43ad86511eee2e02432c88f10c93de616e82149eef11a42a285209eeb0e4c1f3871107613dce44d88989ee315045c04f6f8d1a1d6c7b6c70717013dae57987251ed31d9c5adc6a316b53d9e3be88a29ecb14ec37b83609ec714ec321c47f090200ca1e7c399079d1906320808b0c85) (ReplayFast.packedGroup 6 0xa7c7d7827687330e641e448518dbe1b9c3a447e98146031a3ebc68b03be09a23e3c7210edd17963888bb70bc91d4e126816f04f11d463a886db0ea5198621b85c28a3f0fac1f8839e886f1424674435b9c8236c41778e54859301d401181fc80df0b2403e804300de010445d863106b610dc8528900886f010402190a5059201f403788bb0c620d6c022867b115a1a3421b894d11f224944e282430e120dcc53d443780f201f403d88bb0c6201fc7d6806f057a1a9c1ad860b1ef20a74120867d086e147c471837311a9147e38285c50d1a077c16788d90bae1f1c1b98851113624a444187e910ea1c8444883530db21d8c0ae851f08ca14fc29d891a886f1c142e2868d0d4e23944a9890b03be1c8435082cd0bae1f1c49b8853113621cc42a886311321f5c2f985f50cc20bcc21b83170edd3de6382868d117618c430586a706de3de438285c50d1a23944a9890b03be1a842eb8937109a15dc44d88991f4940d67b9884c91ab1a3438288d51ef3090c46c88ff14f71a847f748d98486077c1678bdd0f8d23560218a7b11c922b6164807d00de22ec318835b215e011433d88d911aa1a244568709116e1d741ba903486b70af4353825306f20a747bc835a94f7077c748488d94f62232480c03f008642b448088e506d622da863c13d1fcd431637084b70e99225e44b8f7a8fa71c1434485c5109a1f4c44585d905ee125c3b150c38e0a1a243ae48db8b96236a3e3c5c5109a1f1c2eb82690c160a9c35f47c990e61f22860ce8d1b860bbc77050bf807e011422c842ca17b0ff47bb48db8c621cb446d50bb83be3a32832c6310d4a1afa7f7c75d1fde4192408c873102142e62b38766a16f010401f801b003206240c090b58a5a05aa3bfc77f0fd142ae24a90aa896b12d437c50b385c21be2858c04100864292857c03f008642b615b824904ed429619f8306a13719cc3614f9f9f3e1b6284bc5d31a41424e10c8c98a10b42940364cf980da42940594bdd91361fa41a648fd88b21af246dc6a50c0522ee35382bd0d7d19ee2e487110c6e1792164c2c9007e010c02288db11fa19ec33c8cf90d7609dc215853f0d121d545ee88bb2056232a5eec03f00862f72644c87310a52f766588c8904c22f7267cc2c9007e011433c84268be71a842f9478590f61e140364815902a01b2377c06d210a0782372c85111062242337c14b01190b2647e88db212e1bbc33786c321261d5437286dd059241f47d3874d0a0e142c84d47a5910e1e92674c50b011920960aa8ce88ddf1a24318860b0b8a014402b88250e8e42b467c86ee90ef223c43b86d899f3341467c843317fd1bbe377805300ae1b9426c89651a2212a467c50ad80a630f2412c0530eaa1b9436e874d104a30f4856831b199142b602a8c9c904b137c48e892b12221a842b590ad0a02246423783bb104942b649190a38a8640aa84bc8db2126117437286dd212e1d3435d90a31f4d1e1e3c3806ca157429c0898fbd90521e6e444879a8f1b1e347de82b0a1530d9c50550a787ba13f2852ce890f0520ae415887b213f1ed40de509788ba1aec31f867b0cde427c84b90a180a2428284fd09f214719bc028867b2143015414f509f8eaa0234283909b8af6347c84d909d8aae159c2b58b44a1371d5484d8b87969a15c45c3509b8eaa42662ad855f16853f7e7ef878ca12f142c848c46101191f7644187dca11f1c3443cc88310f21b62843c87b10551e5e4438796904b1c9c25688250be5204e4098e8991121e32691c15719d303b404648db91fa424c33786bf0d7a236c02180451a4632242e98ce892030da41b388ac91b703c436e86e50e9608ec84786ed0cde1d5c0468fc70046015c301833f058a0dec843909112ae240449588db03be0d9c1b98e88a123348c64e85f119f123f684986ed0dca19bc36e909111fa18dc35f86bd0bca1d2c2f3823b01e201140468023210f08ec19f82c503f123f6849866f210e23f411d863f0d7d424e372866f0dba18f435e908d87ea1d2247ed087211a1d5c66d82c911f9423684390910cf619bc3ab86c319b623f40758279067e424c8468a74a1270d9c84948fd867e23f47d3894d06ce23e247ec94f06ce23f284ac0ef0119421e84886e50dba1d2c31f863d19b6421c1b39094a10f19bc3ab894f129a421c84b808ca12b1bc433d86dd2126425418550978d8603bc1c6509586d2010484a88d7011a41f40e1838ca12b19ec162838d02f209e2849c8fd11f20da4046907d13d202dc13c50918de21b943ab86dd211e18dc66d83430e9a33240ab8153061630741768a75071a0da416289e8a11f1b9436e874902b21d2a846c36b1419422e2a18b6aa1130e8424c4b478ace15ac5a35087929e253483e50858f721e0a3c3c787022621a43cf4fe380da3f8c4164815902a1e12841c82b102b21ec40a47bb90f61eea840c0e5011941fe0ac808ca0fb0b24163808ca0f7090c1b48350a0f31a9c1505077826e051425750759eee1c1c839c6510eb50e6e23c839b078d41c680c853b0cfe120423f824f20df092c01947f985be0b7480f47f385a2057c5d985230fe61fe441d506d86e62122835c243048a0782809d0130ef629e2411c883104541a6078808ca0c31fe43f95013a026418242cc87310b1404e340836920d2226c4459012a0d30da43f4824314d2419e16883710699)) (q (ReplayFast.packedGroup 6 0x3b241f182b0a1ef07247d350058aa6401457950f5847e1912877c553056a2ba4877906b95e6417c44f88410e420c9c57b86fd20d61cea879c6ff0c1e1ce2877c55315e6417c44e904b21dd43c6126902ca1df2ba405dc0bb1f23151c56640bb867e299c384875f0eb63dec34089ff126624bc19f83431f4e299c15f80bb06ce09e41268ab69eef11bc26f84ad159a2084719d0251eed226e0ac851290af0a84151825104291f163e287828a071e0c3e282ae856b215c7c882b5010e42b48278ce90a062bdc324889b1ec1215e7c882b50102021c5798ac510ae2bdc32490ef15b20f341dd8ee51e961cd47a28157029a39bc7048193031638ca877caf30aa615e457090eda0be3f5e44e90251fad43ae7f88762a1d31a343b150e78aa2170a42bcaf31f220ad428580870ea21914388874d0d421bac3058ce915b21c9c2a985c7158a21ec42b889f0ede43961b78375156e43861298f829f232ba48698f9121c2413a871c54f084541d6812904b20e943867c88582a1bf049c3d287769f232bcc15a8ce915ee2ba45668f89a1a6417c44e904b0e023db62a3875b0ebe1a043468f6d1f1227fa674c72f010e141c3a88f910e990ad667482b515b215d482742b5856a33a48568af320e3417c8388ae108f243762a590db880214d2838c89d204a3f5c5624ce9856a2bcc2e3855321b615e456c8ac5079a1a8482f83bb11423b9442c887b19d22bdc39a85131e8933a66749070a1b7161457982b521b3154c802d05f113a409480250d7813e408a719cd9b1c66435604f80c6871724bc49990cf06de0dd41c58ab70b5a07241298751011a08cc14e50718e4e2284838889ea19f0aec15c808ca0e3216441185f3095a182c26f8750856b2ba48699071219e41c457490d315e6413c82f889d1146412c3be82b4a09f2b145798ad9079a413a7b6c24904a63db44ff507195d2434c579858320be2274451904b0efa0ad457490d320be2274825902520e10ad63978acd21a624cc49787070a8e1d6c344868d15de27fc388874d0e96137c31d859f011a06dc15a838ca1a7158456250d195ee2bcc57786410c1e3d82867cae915ee2b3428b84ed1eb143360c685a0a19712e428a4f818a8e3e02864cd83032a35ba7f3c2271fcd431611e8644a17f11a4857c3fd0a410afe16182bf011942b62bb8ac4a157040c094507195ee2b348388ae90a2e13b42a38f5720ea153c57050a58e0213b439b50718af22b1485e8ae085631e0c3e282b0a0d713b456650058af22b145708fd787fa3ddc566447d89aa134c23e81289f6b15e423c85349f231c443224f6d86d22ada67cc23d0c91226e77a87351eb1223e1c983ca91131dc43bb488789c61cda441c03719f122063aa907090a70ad442947f386e21fca321c7550c8517962e485e490f71c9c80243cf80ae0f3a43ac56b1ed921ce1b98f9090c7171c43148718dd243122f9c5c70be521a634990ac904b08ec4124867807641aa430c4b31fad213e1be8fb48bab17142ea4111807204420f3c03b03cd078e01d81e283cb00ec0f241e1807607821d3c03d074d0e9601e83a4875300f41d440b1806e02c2056c037015902be01b80ae816700dc05941278096049a08ac0390229031602480c484130134104420b809a082a103c04d040d045e01c8116875700f41d541e9807607a2106c04d0419044e01c8112877f013c1df43bd809e0ef22fac5c70be92076447881c9097223c42746d991361b623ecc89b0fb1005e4348016900321a440047c390d21f0a3dec8690f791e4643487908f9f21a43e7481790d2205a3bac87b0ee91ffe43d87fe8f5321ec3d4479d90f61e72404c87b10111ec642587b090bf21cc433484390e621c2420c88311011f5644187d4903f220c40f47f78fee2102401c7f7100520c63fb886090331fdc418480d8fee20623fec7f710191f46421885e8f8b210c3e847c190861f123dfc8430f7d1dce44487728f1722243fe4771910e1dc23c4c8870f811b6643a86d880db1e2c03647838f1201b23c0c78300d91dde3c0806c802f1ddc00b47798ef2005a3bac775002d1dce3b98016a08b076c2ec45d78b8a175a2ecc5c50bb10e6602b83988fd301443f4451f8b9a147a7fcc0531ff1408e0289022a07b1a6482250198d2242fa1cdc05707353fb602a8fec9fd701047f54fe180ae3f8280ac05320793f7635190149fb71d547ee4fd38eae3f6a7bcc22d1fa5132e11984ca842b015410a43cb80ae0f2a1e4c05707910f1e02b83c6879b015c1e641fb808607ea29cc7550a7114de3aa853686c71d5c1b1453d8eaa14f229ac7550a6914ee3aa853a873f17341cf46098b961822095c053025504be029812e825b014c09640c780a2031a08ec041023904a602981288bcf17242f345eb8b9217aa303c5cb0c0d18162e586048c07172c30146018b9618020fcc04303f10806021820083fb010c0fe41ff808607fa1d8c04507610d763ab835c8bd317242f445ed8b9217b242ac05110a90b2602182c88cf71a3c33d4f758eaa4062712c0451ee9350e131825f1a851dc63b880169b63138c5664ce988ce2b325dbc0a30cfd29ee7128e47031a361a480cedb1da61cd475d48d988f611f401948d59cc23c442cd8f14913319dc44c48ad827e00f485548998cea02a480b48638d4217d242ac0e50fd1214e12480e501d6) (ReplayFast.packedGroup 6 0x16f422d84371f4e18d43a5412195ee0ba457080bb0e5a3db4319820f126624bc090874d21ee15342de41218176083c2e58f6d15ee1cb41748ae107162b64319850b025a3db457b850b158a02ec396820f126624b4498892f0802152c29a8e11073604847a383b50d52433c3008ed50c6a1d1c21b8ef101923f9a222c72d08890e2e3aa84790a021be426b84ff0e990ba605d8f6d041e2b1456684690e0e151485f8837205e207c44a8f9109be140456c872307162bbc2e2868905d221e27c8c72d0c6624cc497874d21ee3e9c22d85c09edb3db457490d3041e153c7c850778e0e1c8c270904f90ba167a7b6cae115d22b1456683fd21a611a42a08521205240bc44a8f6ca01b18b43a447d18e222b3457785450fa13dfe1bc90e09eef1a6405e84288ca33dfc29086510cae1d6c8038766956f1c3c43c481d8e0e151483a8f7f0a42227440e4a67a07212ba42ec847108a412c7b98f7c903b195c3b347d18e1611a4344875b1116410c291815d02be0d7c55b449d8c160ecc30044458c5a440a1c5c5450e0e1cb4237862d220644043a483b31042137c7bb881d2096194432d82e910ed083e05d8ac521da083c2a985ef088a2ba42bc86fb0bde11145748ad91fba227c42088230e461b6c3518acd08ce0e2c57b84e30e6e12b430583b322050e2e56c8acd08ce1c8c37d86e10e261c445338aef0b8a413c1c58ab6888b2b3437d86a3125a24c42a3849d15ee1c643b3889f113a228c420904b0efa1d6c3448444893b151c37d86e30e222bbc344875b11163dcc872876c841f083c57b80bb21da2b1435187190aa61d9c44f881f1046210444e904b0fa221742bc8ad9159a0b9682586fd15de1a243ae85c50a9624cc4968931125e138c23387370e7612b443b90770c16187c310832707660b2c1728401038a0e34533833306160c243f2810f023608d482e849d01920e8404684550846198c34c8f790c09217657b854b0af22b645628553159a048e2e886fd0bde138c23387370e7612b4257860b07b241dc11583b30772048c313885d0f361e2c88186e90ba224cc49784010d2a0e9c29d8f710bce12741d681111ef6059c0b189ff03da00ca3e8cac50aa6083c57b90ed0eaa02ec2e58ae90b0611e439886f90d461c643b388a30efa227c42085ef201a24b449885d1159a111637e84ed0a8e1cdc2cf859d0e7606e40dd844504561e0c3e88626841f083c05d8ac521da154c5748583220a02ec39685cb0eaa11e437c900da01a2b3285dd0070eb9403657787050d121a8c2e585470eb6222c2008f730eda0dd455b82d705ba1aa4533900d13fe07fc1b590baa20b1cb431687490972440e35486008a5f074c0fc449b82d20d821c5c4010a9605a429d420f817643b42bc8ad90e462b143518553041e1dbc39686330af224cc49784010a960e2c3a68fa721ee116c2e1438b8d520dd455b825306de1cb4499892f0a1616ac867838b05421d1c7d380df0c0243fc212420fa1da15e456c8acd08ce1c1c05d872d0c661c8c3aa85530b9624cc497889f1046440457785c510f20b2c37c852b08fe1204297839b07621cb431981c5041e1d342e1845b1f4d083e396850b0b56109421180b50172198c019808d041e1822174c2cb0e0e126c3b1810f05d23da453351018e5a18b43a4874b09be0d0425683b30c02181c3318fed039e179a87fc393078d43b687685848c6714243198748a1db2b1457085530d4643b457b87191faf3f5c3b350ed8b0202ec3988ae1158a140487f87490c6643b287fc711159a2bbc87ec5450d1240aa876c5810a022b1405d873115c21d348768933125e07147d382bb071143b62a9836f1fae4102868c18b1c01401673a8e6f0866360a579c38f077e201c3c583a68bcb22543ad44ff820a0ad205dcac50aee2b1487690050bca02ec57984ff15b20eec7a483eb21fd16e624a8dd089ff43b480285e50176022423c84ff21fa43442a585350b7219a41f783e907ee3dc436d847ca1ff0fa42a685b8a1db2b14570856d21da2bca87ed005017614242f280890e5e11f41f481c50b813e467c88f5ca00b2ba486985e5017643f48028ae121a21a541d784010a9e14d421186e107ee41aa87ecac515d2434c2f280bb15e64014570840121fa2b641dd8f4907d63d642708acca1fb0224397850508f2135c855853ca00b2b148028ae8a1f70e9487cc80300d940168698af3159a417c2a0889d204a42fa2f2d00515b217945628af715e62b341dd87270aa6138c23384ad1046227c7ee45e5a00a179405d85850a12152c22a9070a00b40142f24f898d2a3dc22f2cacd0bca2bdc5748f8915e543be19f8750a1b339dc73784a91bcd179657485830aa602ec579872f159a1c1c2f285470eb6222c7b9905e8bcb1a043448aef0c721792838c1c50b8541ae34a83af1ee1413e1ba82cf0ede36c643b889c91370c9c18440bba15a02ea158d04b10fd02ee57980bb056241c4827487b82060ad60a5812881770ad457490d3017641aa1e6c1590a2d02ee57490d3056a2bcc82f889d209602ea158c2b521de0ac45798af721b22b6456283cd0776226c6d88f44856343bc2a982b515e6171c8028ad90e4e1a8482f88a1113a204442c904b158a0f341dd887b0bee087c499892d126224bc19f83431f4e43dc533812d019239bc7bd8e09026a27fc0c982bf087e))) (q (q (ReplayFast.packedGroup 6 0x180a76ac2dd1da9495e34a83ad0bd9495634c827aa4471bfc911525381de03c41c4521181d203c4213436182d2153c1b0459f89da1c64908859ea04310042a585388c871bdc81042578cfa095c12c8642a4a31b141c08750a49f3e9c046863f0ea12076234856b1039493616286bea4971c943b452498d4a18c435e489b8d12183c44d46518e4611bc3285247a1761d9a328c5430ca11b1e83e86c58d8e198c36248fd8d2223f27b1c1ab1af514ae37b852b0a623d8c1b150af8eb63fc485742b18eb60ac439b5245829604b2810c53d080e408285cc7232171427e3c2909ea487110c30586aea483186c39b523f8c361ce22dccf3d0b723d6291ec545205548ee1d085d49fb715e47ed52398af243723e5c0d5055a02b474487caa46f1da432c834ca46b1f54420887905ea122439d52338e72210443752318e621802917c239040148b6316874ea457090c1a652298c160a9c35852278d3a1c6430d92090ed1273e1bb89ce9137228444f8c891082175c39c81db113548963758308a42f485c450486d83ee1a5c13a484b909621b2784cf09113d488630d85d724421ce2911c61b0ba94886425887ea43f1abc2ca8736a43b3dcc3b4521b85b6046418552198c1a175290bc8430d614856374874ea4271c241b3875ca4232d6c3b3520fa01e1d9a822c3a1208948360b4920b88f20ed2887c697221d482680786aea40f151c902c7070eb50d5e1ab8baea40348042a385431445480e31f806f011948065128545147147fe17781e0a3fb04ac8fdc107020a1be28fcc6a9053947de24a80f5022944963318671084d10b632291250c9510962168669084947d608891f3866647c63f387a0a3df0f4c1c7811323db472c1d251eb8be208228f4c14b04620d128f3c789040d17e62fc83c8a3cb19ac33e8428a3c70bfc08e51e18e2a17b23d7c7fd0f5d477e24a91dd871e0e928edc59b1eb147661d2879590061e528ebc0eb08c547560088206a3a7472c08951d18a9e18ca8e7c6630ce210a28e6d1cd09da139c51051cd945a138451b51cb90061e8a8e4c6ad1ec1471e045808308c540463429010a38b0f643c251c38cd219f413a51c18816106c33f51bf844600ec025813720b946f609f80f50952049a8ddc25b03f5042608486f8a37303d408941d383a607f28dbc5b10a1d46d62f0864a8f2701a4032806b03c21efc3d087932367044400580aca363130409551af8f761e3c05951ad8f7e1e4a8d5d169022546a62f083b0a34f03dc08951a5899a0f1a8d1c79b0225468600580aea33f1efc3d0519d8726223c31683b0a33745a405740c5812203128ccce89015d465e04d80df018d1b3e36786d5232b1da48c9cf970699464611a81fca02340443ad518f86160c3c11b81faa213150c2ab9108a31b1c1c2a3875e9fff01147ff518b8aa23dda5b6d18b16ea150c5b6518b8a8e15145cd4f0990821ce272ecf131e12164c72e51898c9a1da28c3c6d910f936d601c803d007636d28c2c3e11a01460e6768c950be2342a8c0c493022545fe34687070eb945f646c84d68be71c84819901b0be5223e1f3888ea2f7210444f5179839607828bbc26f03f545d6022803f084d45ce3929136a2e31db45ad85a0a233153c88c516f829204b23d3c1110f361e9a6bec19f1af91ca61668728a2db089482e511788ce445a874c70721d145ae270859ea2d31e443cf5167a0ba20b427c5165820604aa8b1c6d10cae14828b0c2cd0641457e3b6876b0c9a1b243ad515d864e0494190515b8e3244da8acc83b205e4184451914aa2af454c05d515583be1c342eb515386ee21228a8c2cd10f1453e32f8354a29b3e545d9514b86ea1db43b586590da60d528a4c71b10f1451e12482a0a28b034c059514383be0bca8a0c6890d1a293289fc4690a4544f62e883a6a2771a3489cc7d1147d44de3ad90070ed5446688c80bb06ee0de479951358a024472899c7310df144c634a912f8e2a3dc2896c65b0a414436384868d221944ae04d8032a25302f40fb827ca24f1a343ad51258e5a1822891c6a10e52227c7d251018e224402890c3791fa5447e1bc82b3071144763979112a2371a8c7d251198aa2160288bc125222b138c25751138e260cfc3a65111828e04a241cc2d720591fce0af87f30a46196441c510f83ee179a886c36b0ec51ca62e3872910f1442e16b835ca2131b2c3b55107862a21e2292c37105a2057c1aa865f0a493f4e1298fd2a20b1c243af50f784860da483350ed817a1a6412482b304f143960979015020a0d72869c6fd0e0e2e12856c6d91115415e04580870a2d3f5e08d808c8a23119c2884f698e263da27c8c67d04f13db6092872b20ad0d3e168834e9de305340964ed584ae3e0a56cc2d706152b160a4812892631e6c3c0492d8102145a40ac69507611f46159903c8c6710047bb44ff82d20ed2228c4df064e1cea1dac4010a9e14ea1cdc2d70df10ba61f1822b05cb2054228420f8e321bf43284123913a412c3ad41218d121c143ad40bba15a02ec3708f6d041e048486e8ae0824302ec3e882e8817742b4566812115ee0e6c57080bb041e3db456287190d461d9c44f889d103e208c420904b0a96437423c8ad902460b921cdc12105d32bdc38c82e915890e2e234881c85d31a8c7eb41218e6602ec57b872d1eda18cc1078933125e048429f81c50b7e) (ReplayFast.packedGroup 6 0x20b427d53059d124b425b1c5d316c504260858108a607024406580aea6031a542f352ff807a0f6c82e52fd87d6023297dc7410e8a03fa97cc04f213d4ba601792e8a5ef024c96952f587d6055c25c85ad0a1d4bce8e292f18f1e02ba977c09301ae421496952ed85de0ce22d9c5b325d7055c28b427d87f24b92139c2730cd609f2974c4c1078d1ebe09387af077d4b9e01791a8a5cb055c14751a389f2468c414499f8b36267c0de52e38bfa13da970c5fb04294b7e2fd83ed07914b761f983b0a5b707e426881fca5b305643a383f90a254b5e24a91eea5ab0fc428752d381ae02ba968c093015d4b3e11f808ca59b038406352cb808a0fc404652c98c6e1a3c35f52c78f6606f2962c0fb0255471602791c48037006c010808c8603006400f808c85f30c0417c86f8a3673a248d951f1a3e2045a961c04f071e43ea181c11d05f60c0c37c52bd897a4af2960c039037a1ecc3da879b0f0a001408951a987e646a292ec22d24b91e1e01c8786a57f024405652bd829a4592147c03f01ce0232141c283051e19fa8d6c0f7092e47ba058c0b1235a45e295dc0f705de044295cc087011217ec32451b587e646d295bc14d097a04aa95ac7830fce0cca105c7c104154ace043808b076200bc08e52b1806200b41d8808902394abe07b813f09263ef60898fbd09ed131e263810702554ab60818ff89f3b02147ce41e58432072c0f252ab88c64aa6348842aa1ff0f9c87f52a781e23e8a952c03d07ba4172951cc090be23042950c4a9186d3f3e7e78214a53f027c80b529d989a166c62552998cee4a6294dc59b197d32ce9418c7519660bc4606529984f6464413c5297980a04fc6334b7b8c262dea94ac0d701654a06176813d02212a862e485cb153b2a745508613153d424e940909319094a4e1789178a523050c09d8c14a51f010c01f827aa51b417439a87e506714a2e0699289812602b28c8c5c90b9e4642943c1530a2d49ae06e80cf17e52a969358aa4a50b0bc45405283a506303c1758c06a5070bb41778c76a503089410f8c728ddf072c377527ba4f61e0293fc0d301b62f4293ec7850f021e3c8d9c79b236549ee3cd8116a4f30bfc93352779a02166c6854caba4ee32ac10d8c98a4ef08a410f8c8aa11b0fac846527599fe319c635858f18c933fe93a8cfb0b2233fa93ac59b0b263422939cc150b36304a938c15907d6145a937cc1109523002936c0f71159489e341922697072dfc3068b82a4d71834553526981964172933c5c90b9e26d2932cbab1752186c5d74bab8c1e184c5d54c618ba63182931c6e70de6172c2e683c909b1497e24b8a80a4b334846878735198d47b68f6859b0b32341a8f6ccfd0b2e33ea8f4cce7092a343a8d8cc61092a319a887c5c90b9a0ec2846c5cb0b9a12e41e550559a1e340c2cd8c6e9fc7183469042c1858208fc35f4fc78636308265ccc8518320bbc6614c358b92172c03b80750c892d1601f8b44970f31d42e98cb8968b19d4022842a8f8b1f14156431186220a7258ac6e70dbe0fdc84649cd8aee2d124dac23703f9265684e8b869317316c62a82ef180925e66788d09095230d2483c5c90b960224043864491f703c423148ab82ce058c019488f8d3a1c643b4482f8e2a443a3a1c5670aae2c5a2ffcb150ab62c8208ac04b022a35ba2f1cfe309ed177619b882f09f1134634b8f70899705348d843c387d6144a08ac4d1009e366c26584c11b420f0c4478d61022a365c71283930b821c542ee85e31b5104564478d610786013c6cd84cb098236842668da7094213440268d87092a22ac08a88ef11f617fc2e883111b0a174c1778da91b161d0c8f448fb80a616442c78d831b3a0524077808d1f8e08b46c582ef1b09045624a8009000a016c02f82e323da0452447c3c3009e366c26584c11b4213440268d871fd60c1418187130e2a36146c585c11b2e223c6d4823320a9223e39a85d3139917061c983b08787013c6cd84cb098236842668da7094213440268d8707860fb41f483e71f5e36a46ce8d971b0a163c2e985ff092a12446b08da51fd605ec38a85c1136917fe004805b00be13dc1d485fd900220b2265c4cb011204b2265c5ff1b42013c6cd804d1b0e132c6d485fd0256051c0a58d611b161d4439a8995092a43fc6cb45fd89a2013c6cd802f005a03ec1e58d610bfa178c38a83b11b2e12544ca898b0e6a174c6c583011b09178e268804d1b0e47a46c58735132a241c24a82ef1b2e36142f183b08bfb013c6cd804d1b0e17f436d87131c4a1c4492c8d971b0a12542e9898a8bff013c6cd804d1b0e132c6d484d1029a0fac095851301f61c4c71287450e2235846cb8d8b0622361417785d311f513460268d87009e366c5ff8bfd111e053426083eb025600bc8fd85ff0795132626484d10df1223e0268d87009e366c5ff8bfd111e132426886f923f6075c4bc8215010e04a24bcc04f1b3613346d38bfd17fe13448fd8da1009a361c2fd925f1b5225e439a82b51b15267e3d9879b022125e62bb8978911f01346c3804f1b36223c2ff8bfd17fe47ec097488f9b4201346c3804f1b36223c6cb92631f5e132c6c285eb1b52174c4c5899f09c62732931c4cb24c6052c3a852638256132c016875124c308c410a525f8bf617fc3a44feb828e3faa92ec1cf03f1496e117823d0c0d49660fe83110472)) (q (ReplayFast.packedGroup 6 0x1b46380881f10821cf439d860b0da242247b853c789020ed29e2c459277d44562339114a787100421453c182d2094c41c53bf8802462a9dec737092217528a4c5c722914eee9d984988993015c46c84c902194ee633a86f89f430b443838fa0a76f4c5437c538f8e0e119c9c746d58cba1b541a64fa188ce3e829dac5d3074d44fe2a2913e8907151424152158dc248529d9c60b07423dc29d8c72d0c014ebe34a932aa75b121439d4fa18e563e829d5c737090e488a9d4c05500ae18229d3c54527454e961278aa6a74715b485f48138e3e0b3491a469b9026113a2fac69b0c261c6c2fa53a1a1aa0a829cfc54d02d23f6a9cec6130e361ce29cdc69f0d614e3e2e3938ea16700bc01890b2a73309541288032a72f101c2029315006607ac18453958d1617528f2c0bd23ca3e1a9c9c4790df1221e3808886a6d71c049b5539187621092443c71d110d4e3e3938878a51f154405e81c1251d1efe3df8778a71b03f408e483b906e20ec43c90610cba0d5291ac701246907060e0811b26fd4a3e34c8673239e495494781f11f514e2e334867d04f542e685c816aa713010c01f8272a22b1c7488a5371a62a4dc29c3c02f02d54e16084816a9f7f1a447df51518e3e45429c1c1eb04f535ee6bd8ddf035a397a98bcd7f1bc606b473c4d8f9b1e4c5c6fd4d8f832e064c6c7538183e20c1a9bfc55126fb02f40c4537b88d215b41fe85288c87094c81d425784ae190c8164f6b8e2a3daa207c40f084219fa9bcc8430d654886341922090971a0c30d922310961ac29bbc66326eb19c4211537387e20ec29b8c1ef06114dbe39686029ed71a547b88f6b0bcd4db6036880d089d4c06388862d26014dae38e84e30e7541360a9811c878b015c1e280328a4f435414d448388d2149a1cec39d090514e6826867d0a714da601580c6a6cf10942148045203d42e60158482a04f11a443b4f6b83de3daa7b3d0b908de159c813486b9ece21aa9b2c2c50d261b0a9b1ce9104ca3552912c6db24494d1690b934526a1175e64488430bae097c35852298d520a749148602a6c319643b4535f8e321c94567535d8d121c142eb535b8a9a4d669ab88ab0a6e14e4240840700654d5e23f84050a694d5620080bd0d3210aa7d4c45b1f514d4e9a986f70a694d4e29c85350dc211fc18481eb11554d4630d8f099e12223a90bc69d0d06223c30d921697bb222c32c8bdca69f0924349867ea69b1d748039152a697153424d523988f248e2919d2330d6142ee85d8768a123117c84853498d0a1c2438c888f0c36228444f889d1912210482585d70e720bac3ae522b859e0d949155345854e0c9c1c24b7b8c362dea997c3290e3e1ce2960c13b258117760a285dca40718f490141238d0a048a837c68520dd43c61ee90f0a34704fc8d152c387a64b0a058c21901610c0e0a88302a3eb04f48fa4f8f8e4a3e3a2fec3d70bf94c2e0a2932e8e871c6498545ff8e8617fa367c6550d9d445e39591168fe715bc3f94ce9811233a2925c69d24954c8e0219322a6430f94990509580a6425295dc13d25754a4e10c929285831a4c1604b458cca2d129a1c13b0225477e1eb91dea3ef04e48fb51eb843e47aa8ffc22323fd46761f9919ca233154c88c53278ac6454a83ac54520e943ce38d90f2a5c308e499352c5828e4b128dac23923694a6611992e0a2f308648bc52238d06488a8f1c665253146960a891e28bf30fb42fc517787d24692062c0cb0189450611a9176a2371a148a048638aee446a430c72110c517061cb8860822b012408a43e787ce17029a0c3f1221d0e661f483989fc30f9c7f04f7980863de27c7c3731f1e419a091c12324954c5616d9314a03b407c3fc901ca0df42ec9254fbd827e3ef2440c0bd0b921004440842b0cfe058c0b383ad20dd093e38a81f71ffa495c127824b00660b6c08c830ea67b10042a78538a25344a43468a24a2531a145bb82c50d122dcc99e868126822c2c8949343268a46549a3c72515914d161b786a704920a729a1c2d1159144a61b3912914fd4d063428b77267f0b1481e533da67a2b228cac64d0ca6465299ec68916e61a145bb868106ee4cf45bc863711754cf656487250c9a1da41018ac91142227c42c87dd267a29fc1668329063d4cf6101864d0d0a1a243468b7716e62894417860b0c5617d45ba533b87f2145a83fc23b20fd4ce63548604a66f08d40fc533587ee1aec11e864a8bfb04e41c784a9075217f427c5333a6020ec2998c3f50a254cbe39a8336a65b012c09c8784a25f07e489781fa83c7072c0f1532b8e22179a3cac06b00c602cc3ca83a6a653039486a53278bc207f28c0c0f7027e4602992c1450f094c8e7bc925d0e2a41aa990c1450e6a13f2004c03d0ffe1e1400483a4a63f3a249814fdf9fbe06f298ec02507614c6e3e787b6a633055c0778ffea54f1cbc26e40a7847a4a9a052c0a7014a19fa98bc19b1acd4c5616c8032a5c71a4433f509582924252878d2e307490e6e3ab839a9f9343c47e4931382ca058480b48718dc21ba43a644d389aa1cbc43884d2a62317342e586f30dce134c151c3e907910a6e151867305354c3e29c853b08f2160a4e7c575139d205640a8428a4331a0c90c4b5ba0a62d6c2d1530d81c243524e7d153139e1ec44515079857a41e2985c6fd248d46e609991b8a61313340955307a0ba) (ReplayFast.packedGroup 6 0x2a3c1bb934897370b040b4835d0dee13fa3fcc2c10dee13fc34882c105ae0b2c38f870117322a3c2e283290ff21a245cd860f21e6221443f8c89209621dc2ea848b0eb51fe616086eb0d4a4ea437b86f50eae13fc4d387f9208d445e15984808cb71c64380865a902711e489946cf86520dcc1688719246e1b3c409483b86e60b4429a853b0aa6057441d876aa08b291c5218bafa846223a319c575222d0b0616083750c652eae34788ba91a3501ca1a485786ee2ac2319cab106ee0b02241c60b06973dac59542c1858248fc1608ab109061c0423c8633165a40cc450889f10b22104200854f076a3cc41a58b2f0bea4e74189914886971a441a582bd0d4e22ec14d823310ad18ce160848319c211e4558871f1292252c3aa87010e622bf43518769113a412c200854f076a059c0b188d1165e18cc5058f7b268a29cc59587150df20b64a09931491a3120c2008ce10eaa4d3c4684a9986d642ea468c2c114161a34241847915621c7c4a4894b0eaa1c0439985cb0e621a9457e86a321760dac53983b51f7e059c0b18251153206fc4684a998e6209441c3833d11a304a4a15434ba32e4ca421442c189060d2c3aa87010e66234426d90450e3e0b0466f8f2d09c62e3c9258a97113e26e6242887885832a6435289b90d260b14a0f9365070a4e2435f81bf03860fdc160860b0c5602344db899d0b8a461a54cc9b9058a3384a0a49b98e66136c7cf93991e5923461a5943711a226e454c853f0c674d5431983ef24a6118a4dcc9b90e6223447cf8cdf0e3e11e43808a4724962a5c44f884110f21214a0c8f2d0e6e12e45d4c60b220526e6468871f1f463bec1b389b91533153c7984a978d3a048a4dcccdf0e022a645d789b913762a5c9a2824f17512a663809033113e210443c9149090a26fc4de8a990e6e093c5d54fa38e023e7c5238a4524961a1444f9149206d234667088d10d4a1cc49d494330d260b14a0f9365070a4e247d186bea8673e7ca1948d19f3e338423c875511a20b14a0a543786963e7ca1ad0ed13f150ce23c875514320ed47df86a302ba090443954158d4e4d3c12491c31f5e0a72468c75511a6234452286a1076a05740b3816310e621b680b82410d4e3efa240c24910d90d2e38086d305a20b3c48f892314c23bec1b489f906962ba49a2824f15c90d2e1688efb069638c41b489f90902507c0b88f30a08b1ccc26d941515a5120616882cf14c2248c48f86d30eaa1c0429f943315ce172c3528fbf09021dac2a9825126b11206348875511422274644904b280e27e42409355017a1a2482254339246247c81988a1113a3224825940713f202f4127886915ca076c307935c8907337ca1a871f09061c04a1984690a8a50b2a19d43328693e8e0df81c305823e8aa1ac48315622b7423485451246247c3808cdf1f3e27e477d836714c2093c572812111221c6443c4483a862120a91fc73309b6505458b4483a86a2ac41678a610a8a248c48f86d30e023cc477d8369069627e47188483049e05c443f8ae5283e0e1c5748327247d50d659082d115b94fb69f6906ca86750c45908f9f21da28e2a18c2d127bd50be4a4894b0d121a34595824f14154eae380861b27553e7e1218369280e3fcc1a64bb3903a2b0241dcf9706a9196e2b7837105a211a40af883b0a52197c32d8f9f176550b643b8879113a22448c4483b86e20b440af883aa85723641e284d926761802a14c71920a54fb644f93ed1139461e3808467230d509e2e586411a414ece420881f0e02127c9d98736a84b0dd49155051857a414236ac3750daa48ac32a8f9e8dab0dd42ba86d5113a1dba41bd0ed1485148643c88370a41508e30d85c50e321c04450889f191221049d58878909b3e4c42654218d4e1d54348847ea83f0b141c4541d857a0a6a279c70109e61cec0a081370361005e0de80170f6d506e3398278a833153c86d5189a3121d6aa0bc58326b150562718f2ca8270f141d6839e86631c0427983310e75504635185770ecd503e3078860a81b1a4c13c50738c1e45522fbc6a10bed411682288688907409482590730905502e38e84e308ce208c42084ad093a221a8a4c8410e021c6c3099149090a1cdaa04c54f26a9501e1b4917ea80b046c18354038d06217aa00c183031202740b553ff82d606029fed19703014fee88d875aa7f3227c42453f79e2a3c7c39a8ee0a7eb3fcc83d4b458b9a173c7ba8b4511554fce2a99136a7e3010c020830ea2b3204c448452382be15bc8ac85229e77373c7ab84951e754fbe51c881d14314fb643c912da04a44b236acf950da94fae2b3838a939b15d44e653e98d3a1a1485d53e78c36488c2488736a43b487444552378fda227c91b46cf8cba1b3a9f2c5770ade2d329f1cd9103363982823c6a7208d4f8678a8f01092a370a9efcb2127bb1c649edc56f07154d3e353934ea7b30fc428b53d7817a06129eac0a502d54f4e73b8da10326383a9e8d23511214e662718a30a2eb3c746c881ad1bf91b5636a88768903153c4fc8923123e2204572447f8802153c1da8f7508fe12049cc867ea03b01fc022803f00f24aac8ba4fc9856e09247c341eb85ae09347e48ffd03d64072528ca4d0c1e29429e7d38b08554f3615381db04e542262a09088a30f1c748c38886a7973f6426d53c9808a010c2f650898aaa42fa39ec1a30641)))) (q (q (q (ReplayFast.packedGroup 6 0x21e4246848b1b8d4e7639981c50a9a0b441b98f9f0e3e1c041c68327067a0cec1388553216e41b444f884126d61cec26f85c321da231c7d448c98af20dcc168871f0a9a3f6c2de888902ba137c193873b10fe21f47ca8f7311914e66163854d11120d140ac939588b2170a138c27102b216f29c0c6690ce21afa9b0c7310d52180a9aac08301020d1290ec54b21ba09c42de86e10dee48729a7c1c5070d45660e2838884e316f499885be84db09b4138867ea2a305b49c0808c93330bfc0c448c9a6c20d523ecc24927121a4c3539051117609d48509354890b1f6439c444191a21104464837714e23314504871f0e02121459382c515f61a8c3b4889f108226649974cc586520dac7bd8cd722b1121653883290e3e1c04447834b152e227c1b5853f038a2104504873b017a4dfc242818501fa04748a88151198923264648b27057a4d3c9b8c1c507194d5611c9090a69f25144a3833d067642447ebc69120a123261bb86850d3a25144a3871f0e02223c54b88a1113e14fc0e28c891086210446483150c162c8c38a869520d6179c0fa8fd7071a486c1538f6b0d66110c91f4fd7867a0bfc04680b9031113ce1c68285070d110622084f2971303f48264a3d8e72266630584590d8911863528604888311044cc88d1038a0b441b98f9f0e3e1c0435382bd071a0c9c19e833b147a1ce430588bb0d8a19ac349845f08c24284465808c947b0dcc43e8f730ed2196439e499985a20dcc7cf88cda1da28fa3ecc60b21221b1239ec37305a221fc43e8f951ee61f641aa873d20d9222615e838c88830dcc16888d1175e3e7c444870106e61a1438f81c51192071487684409193223c45088430d3a3c243588327054e0e32444c8811332266c5c4824f145d13ce1b982d11f3e131487689e48883182c1b9888f113e0b443808a97229214fc7cf8baf147a233c46488cb1476233439887150d2a440c50b906b0bce0ecc0fa844102ba06140c180b91fad11062bb86230c4a0dcc44788a30f62227c42088a110221a74168871f0e0221cc279865d0cbe091c1228879088211b423580c1111148c61b984c524614d26200869501724584211833b075e3f52929c7cd055922061bb8880a47f02d42018428a2671a5480f9133006548c64408a8aa43b0cf40a9830aa2c31c5490d86950852108c05a83ad26e200ca899c3ad08452ece200854f26a5247e23c941891a30b0438c8bb30582248c48f836105821c6455888d111163dcca088ac0a0df0ca48b0503990821c042e29038a08f465485d5045911619647c99066a0734eac43c48138b96204a804c6a924613fd635287310c56180218ac70127cd0b0618a837905813e8e0b48ba58802153c9874a19804244ca4a4c0b51ed521a634882c510d228623b1c7630699226e1b490f70ec73fcc3b148698d260b1435f936507ee02f422e904710d22e941c6464fa85a193c32a921d0eb50c5687682c106de0c5438f943127be3e7c9f748818c6615d441193f88ff31a14380875b0ff2224c4488c8910824eaa424cff511010c568768314890715dc5a9434b8d3a41ba18ac34b062a120a3a9c12f202a4f1a241c71f05820dbc3a982d11f3e28c42418a468ea71c7c58b8b2f090718cc2ba903920a50c561a582c106de11e42a794190aa6212444e8f952096120c50583152691120e20087550e3e0b041b782d11f4643dc41d90450b961aa41209008862b1c04160836f0e3e11e492994190aa6212444e904b11420d2c3a983b502ce058c0ae8401247e50bc5058b2f0eba120c18a8695165617d630d85d6862b0b041b7923f1292405c42488a30f62228442c889f0eaa0c54a1191491656226c38a86a90e62204c33f82d905222e6a18ac32705820dbc18983150bea06c444d81b70d520e34140867e89072524784935109050d2e7e4834a94331afc162854f017a3e1c9aa886904964b82367c7d505e513161b386ce86970b041a58a1906de48fc200854f098a4076348901c94331a442a7840106de48fc3aa8479076a506450c901d02ba058c0b385530d4e1a8c80b88491f7e2274120904b10e6282c9a4cf7b14e54d162a793d686971c7c160870106963f241b7923f2689226e596889b1489286657e889b14314d161b7854f24a61b8437b847927e21312929c54f080250642a991370ca620eca17434b9f9214fc160836f08021a441a5923f203a131634886a70eaa131423f523f9296226c46944c582ce058c3538755202e3efc128941686970b041b78691080214fc35387550e3e1c0423c83b52832131480e816302ce154c16586eb0dea0b648a98fbf2866227c148894b10822e6c5969123090a1cdc305860f0695226e1688f9e898b11e4160836f076a50640ae855322a622747ca84c5129641ec46944c5913e21044508c8908f20ed40b381630a7e1004348901d28321a9c3aa871f05821c0480b8fbf04820944148883b1156282c91f8813098a2cb41cf889b075a2caa91fc7010db61c545958b9b165a183c39b849127292e6e1e2860885830b0438c8b9b17672ecc56e52378d0a1d6a899c073023942b611d8fd4a08f0cf419d907d011a117436147f98b8a42b409042c185821c7c9ed47538d3a1a8c5a942c185821fe45cd9047151e0d7c1bb8efb06d628e4159911f0d2e1d4a823d12105811fe61608b9b173243843fc82d7173a) (ReplayFast.packedGroup 6 0x39dc24a8db294970b7c1b146cf8d9e224251ec0f50f0d2886345907292931724a13492d87be4ed2467c7551f8123263aa8fbe913708ac98546518aae1942210c723084121b680c901c90271d5440945f78e4217da434c68b22a91f0619d87c090930acc1c6483f8566292a41ec6910d7d20ee09d8786900f07142a880bd0d324dfc0c280fd27a91f6622c8429084a473c1ff92dd11f91cf60e284590e7a41642e147c184720c1a3bcc6130c1e2a7a3bac4590ee71544838437186e20d523b8c5511a2d1d661628f870ce621a239ec1bf20891b469c487550a9e212232ec68d1135196e2488dc68c4b021449646239086167e34f84470d5d150605e82728a534eec852451984064d82251cf95204a14a2246c6930d4e493223ac4470d650eb634e86ae8723098c3e5432d8eaa172c3548fc082b70cb42a7871f06e61bf4196853f089643b42468367243a056c25186530d021934344876910e6227c0ae83910c461c541d684ed27661cdc087860b1ee2107c0c081b70ac6167a1d6c15b243a43b4196871f0dfa14fc251864d0ca621cc0af8a22872328ec2a08a26865b43b42468367243a1bf40ad83730e3e0b44196840108ea1d642a3839113c21c541d68519118a1a549e4865d0caa21cc0ae9420875b231434a8715279217243aa85870e6628ac34e888f1142227c4218841243e182c2f38f7103de0eb49ac88ab1ede119437b847910f24f2c8e68d0c88eb0dcc168847487231bf490e83730e3e151c4618a27117e17141c88a2b0a3314643b486a31429146646088c508021d54168889f10f211941da883b02ce058c436432da1da487437e815b0b0e0dcc38f85190d2a189438a93c92402112c25186530c9a21cc3b4815d113e0cb44678a2309da1b449d98737064e043c305921b1292061a196c15b21da1c7c37e921d0b0e4804251864d0ca60cb2251c373048a1d6c4458f73094518962468367243a188e4f2854113c11466876921d0a32194c326868910e6057c51d45198e3e0dcc0ad86fd243a43b42c382450946227482592010eb5128e1b987690d46285a23bc6c10846182c91d44758c9e119441d85350ca64fca239c85d0b39112e43f887d20963dcc8c4432d82be21ca160c15d030909162ab8543226d0826447889f1082489c2ca914882b743b40ad82c1243a28920adc15b02be43b416883730946223c44e8f9506aa090c12282470cbe1974329847302b6227c38f86fd152e21e428c847708ea11bc38f888f113e1f7423888a110221a7445f87790ee61dc43e088071052196c31286230c2608241df831f065a28543bb844b0879196e447889f10822284421869d0e3e1abc39b8f0907c20cb427b44738cb6056a238c04d00960c920add0ed0dfa128c1b98a970a7e1a14447889d2096484c90e834702b6071445088430d3a278446188c1118a288c238815d030a060c08c873d08e6289a39ec6fd152e223c44f88411142322438f921726a2489c911914901ba0cb419592a5107e1522238c373111e22747ca889f0e3e0b441aa865d048e091443c8a23117e230c91c854908e22882239d349016a490c7b54471907a11cc23887748a53453c2944485864e0cec19e84848947128c51e88c9147a128c39e84c5130e260c512848d06ce093c53f473d8e7a0dcc16882430fb2453444e4a3d8cb61cf6251834702b61cf4528848d243a0d9c5128a7f09030b14240473d8e7a23264c78991091a48741b38a2b049e2a0a39ec1c50e3e1bf490e873d1192227c1628841071a0c9c51e48c98e7a227c3ee81c506e61c7c1688a23119222248ae8a2089474874251924114a24cbe7e48a24a48313145d747d98ade41b2251c65b243a0d1c0ad87d9094648c68768a2489470d1c0ad84a3175f43b451544a3838a1bfc2e2834702b60dcc38f82d10e7a227c44e87dd108221e482581210a9220f48438889064e0c8439d87390272128c1f284f68e7b07145d783730e3e1da483688630cb2154c39e873b09be16f42a68b3a8fb30d1c0ad921d16fa2dcc513848d038a0b141b3838d15020cf43ec521d86d212322a0c71f0e0215028b0c703265d0e461b9888f1142322444f871f05a2171437f921726a2489c911887901ba0cb4195844d072243ea2a0c2d10a82155c23493eca2931bfc92050b78dfe17d282cc5130d2211641fc83f126ea23f2822c33d11112ebe193888894a30b045bb4a4b849209d23f8d061114a1fc4817846f0ace1dbc32b8528898b11647eb448d8e3e1bf413844418abe111c2ce44218d4615c43b7427185a20dcc8ca875d208a411a0adc44111a248e416883731f3e1314399854d038a056c246923127320e34138855320da227c4208420891b223c44f884108420acc44089e2884307141c6832726d643b44f1415b838a153438f87010e66056c444832704e2154c836889f10821cec26f939482b707142a6837305a21c7c3808733273a056c193827106f6154c66f8f3120da227c42093ad10f1056e9ce82a70e6607142a682d106e63e7c38f8701070e0acc15c828505020a342008753243a154c85b906d1142227c44e884310823e54825815b0842170c26f851307861cdc03b83f922c24ce49fd8a51175e4524525442188863ea446f869d20b1056e200854d0eaa01cc08d815b0312060c2d5809d02ba058c8b0901706aa4fec33f865d0842)) (q (ReplayFast.packedGroup 6 0x3044c989970ed2227482581210a7e126a1a4c1cd0e2607045c286fb159e1c6c1a541cd8e2607041ba8600838307042918713039a2d420e0c1c10aa61b84a0c41cd8aee07060e681c10182254434187130dc20d2490381212186270c4e0853f1ede05a45988369060a29221a4c9510d3a222c7b987670e4a1db41ba912103d71c4c55c41cd8382254434e80c10d06148c3898b9f240e222c7b981cc8383148c38981c1136226cc4a8869d06921db444e904b03d60fec52041eb8dbe1b740f5880687f7501c8908b288693148c38981c106de0dd47e98b28839b148c38987670e4a2b8a0e0c9510d3a030434186fb0382073492387250e2648e456d41cd8dc21c4c0e080c112a60ed40ae854d0d3a1a0c2e293c1139e0dd41b490411142227c44e8c89209607341a4885f07f63ed4123d0ed146d07360608121039a122c2e287130df61b6c43c87250e4225bc4e941cd8fba1a7406086830b8a1c4c17186fb0db617542ec861d0c1a00ec4e9896f0e4a21cc1688879039a091c433847108d611b43df49cfa4722c7a0e0c6e10182254c7ee86fb0d061a743919247139e0eec4e986db0e2a0ecc450889f0b8a119c43c84ff0382294c5d485d694a71c4c50982d11401274e38989d513a64d2c00b8369060a294a4e7c71312a63f7444e904b0182048444f88231142322437d86830e46119c25884ad09221754306812515ea254c7ee889d2096227c411872308ce12c438986db024a25be35493a9126a0cb49a58a01280e2ae24abc3751fa1254e34e8953113a412c389897b12ee4d2c5829407060a287a4a9c7130ece1c8c91c8b4a92a31c4c5ae895112ae222c7b9895292af1c4c2918ba713b2275c9a58b39280e0c1452a49538e26218c57b495181821c4c3448bb1240e222c7b98b5d0d461d9c3928af6919f40ac5ae48318e464faa291c0c10e261bec2918b8516821a2434f856b26be491c300871b86d243b4516452388d2151429180c10d121c4c91e912116091b0634e876c8c4f22348b5449f88d2127a300d1211625127e2a290ae860b02f437086df0dba1b6ca0483b523a20c141f782f9067a127a060c0c10e261c54578871501821c4c8908b3505a22dfc1b98f9f21da293a257c72527b5116e3928270860b153c05e91d128120fbc22d8189060a046c24fc2bf04e5116e0df81c322a1115635388c881831c540608acb0e2a03040ad91211619030638c84af11a203043428953240d030625788d108b6481c326868101821c5422a86a5139e1c6427685470df61d9c42e859d113e110c42090a50c161b0222dc6fb0e3212bc46884ed1122210439d90a50456151c40f849f112a1df44458f7301821c542f789cf05821d9c2ce81410d46036c1f18627106225bc0364455a242233a0e0d3bf2812070422a845b008a0f9c1d88025251e023430482330c0107ae34c81ea895f448438c8715095e154c38d888b1ee61d9c35189568e371c6425785530716030435487150db62544591923916322bfc7ee85712816227a257c7190e2a255c257881d156a1c6a587c685240d2c069fa94068d731ae433f41eba51e07aa24fc039007a127a403d28f100d2ad60ad8ade923f1b8c3708169205a19f429e42b18aa202f434c87d881830ac446880c122420dbc38c87150dc2247c819889f113a208c55a8b01164648e486e8b190aa6119c27184ad07762bfa580c38b0ad62bfa55ad04b12a3501c0ad871521da27ea493c54b1edd030615888d112a203049ee87151fa62c8c91c8b1911022aca060c71527ba2ad444e904b280e1c5406090ed1475030644e904b280e056c38a86df124e03044fd4ab58e3240cc3b486a316ad25467e9871506ea0ddc559471ba2422c8a158c9510df6151c27682b10e361c5435089cf0ece21742ce889f113a110c420904b214a1d6c30586812242233c507c6a70d830af436049cf8e2a157c890895795fe056c56149518e2a25424aac88b1ee60dd43b5495391163dcc2b1905292a32bb40ad91210185247e576815b01850ac638d86850c260ac2467cb3302b62bba437c6a30ad61d9a425c8a1113e322442081b487731a0c30d83b889cb0dd41bb8ab8895f1b8486e43b98d62212c43784911082452216acb7d170a183c5c042d396f62e0a0dac7190629030e00b8b2d01860b4c44e81b485a7005c5968b0f0a8e1c1c4a98957209641d43ad9127164a1a145078759166d0b062a3870709da1c6482741b5a2a62ad2061c5530ab21574592891f1635030694788ce802f487c58d8575161e1c8c1c58b2516023f7444f88230a96119c2c3870712aa25440e28ab50ea6049461c84af0962384c43c84df09ca12441dc82d305aa380c00b85c3082a0b0200bc12506ee3f7445187b10aea273c0da80c10186005a90fd239164a2c3c2b7838b0e4a2ad290ec3eb079545ae2ae916aa4131cbc3a746b58d0a186c9ae93cd0d69473e34e920920a54626162940ca003140c11382290e71029605293848bcb1b2c80091090eda40bc364864d0bc9457604f816aa2ab15dc820514f832610fa8a6c4331c1941ce730818d20e3465c6c8505987ee4b3a822cda70326385280ec55b20331c8c8294fc18e321d9a7dfc60b10d10b861628f870ce64b220ecc1d905c13c262ab838a9a2f1db483a889c9a1b137c2d146ef84321bba54fced31b7612547624a519cd6) (ReplayFast.packedGroup 6 0x93c44e476f86e63e82251d02102d22ce41ba9239172e093c44e842116b911962bb8b5c849f2e14869824f06d20d42127c24f06a343b452a424f9f2a090c127815d06a1093e57b8f9513b2275c39282d120ce43dc1b38a55154e093c5da85c510ee409c23283b5174d11be2b3846f0fe2128c1aa889d0cb21dba1e5c3e9079525be7cb907a92ab1c8c2ba876e92a31b343ae4407802e1d5433a8407276d14f63aa93b90a7923f62348ab690cf1714a01477f816a10aa39ec77f06a5191e2e585c90c8d02de05b82728d97416c0de448189021a34433448192a22ec424086cb16620da47e48a4889031cf4240484b991221a2240c84b12a22ec43658b3112a612044458f7311fa1da2240c6cb1662090c52492130901254e7f789530d9a464a4a9c7690d923fba4a8caeb0d962cc434e872506e61da444e8f9521ee219a48fc373249523f63928aea90df1a143ae4481953612048618bac90db1b341a94867a1da2922425c6a316a91b2e365835e907308e40fd46cb8d9605a45cf48079b1a39640c98df68f9b37f40c98d908d9715bc0ae873d0f9a126436547cda0822d5239ec37715d5027604e80328e371d549c9471586ea15dc3b74713a32a411c5ee875c8ddf005c021804106191ad62c98f2483c3362c6fa81931cad001e11082ad0f9a1eec3c2800703c11abe02686ee87470e8c30f85d48beb1a649e745f3857a4dc22a5c88b218514d6344849e890b1a4422c846b8802152c21142b18cfa108a0e0cd7f0b5a367a00bc1c10dc2005c2a982b108d6158c86e88d088ef2afc0ad8afa88d7005c2b79121002e11ac2bb8afa88d7005c0e0815b0aee2afa21cc53f02410ac600b82b1002e154c0e085771576056c48f8af885f32c2c0ad8ac8856315bc2bb8b3a84d709ac06a826885233d442db8e7e848b4224120cf8b10dd06ce27688d08183212ca1440178382091406086fb002e1a2438c860f20be228444f889d1912210482593bd0241005e12281c1052209040d988d1002e03040e087190ed61bec1228689226e2284644889f10824ef43058823109614fc1c58241036623442e286db08720ac42508467222a4dac88382f8887344842628b26856348e415883058d4a23f2158d12116390a460e0871904820ac444f8290856309140e08719071609040d988d101821b6c158889d2096048429f884b002e0c141bb923922422aba182c37705f302ec35293a928162b44556891709350ac60e0871904820a463b386a306ee44845544017a242005a120c29103821c6412080c0855305040de905b06650a461ba81c1048a06cc4688291056207040ad82450df61c640608689226e1dac42580ba8523070438c876b048a1bec0608689226e212c29f83690716056c0d988d1017607040ad871b13ed09160e080c10df6091414882a921da28ac1ba87190ed6228464481eb242e4d449139223028a089c06e83e10012494a154c291038206cc0ad8245265e071417c89f2852309140e080c122422814154829116210aa634494290d3a186c450889d1912210c825922326ba1abc35881210742076c22182a70a7e470c34c8422852344840d98b0b048a0ac45024245a24206cc1228b0b2242091449f893d0382030434487190df60aa414886a32822228444f85f510822c4415e848526e10aa68908af88523030434486fb269a2aaa122c1c101821c641b4824192aa430a104c2ab05524ad20d9d121036507ae38c942922f645220d9c0c103d6454c44e904b0dba07040f5815b22a62274825837701821c64090820916221a4437086fb0d120914584853f1ede058c0b384010a6a430c49f893d1142210c64485870b8a1c5436f86db0d6a1a9c50288c90482094445582bd08ee2be42c186a310ca06cc06183c517360e7c7bc8291082a4d8a0d9d15311461ec444f8841114221641bb87190c1e503c87985f30e6e0c6c21c8597036507ae06081eb113a412c235812121860c1455546b59f92474405e8b1108861ad2182c5430382161c38c80c106ea08241b4853f060a2dbc7e49200860b0da42008713060a26447e488c48e2721b44c74305860a27ca235c1eb113a412c39e41eb83821c643b5941106ea2aa20e0c0c10382430c44590430d121c4c37d8807269a20e40e0846b018207ac8614839a782094c41c815d159e44fc571446b88d6158c06081c12186222c7c98f7310bf0dd429141eb91163dcc0f541c188d60304344885f240e222c7b99121038207ae235856322a607aa0e0c36910be11ac0608689240e222c7b981c108d61c4c2b19153140107067e481c090bf44840e0871316260da47e48a2c900f158c23547bfa00e1db239ec0c10dbb1a24903461d86d209c2235c7130c3a2d54389873d0c3a1a8c2358aeb0e4a1dbc1b99121166111ae389861d0dc2154c2b59419173d0be638a87130dc21b7c36e86db0d260b149c4838d05f20cec19e846b2006424422f86bf2752191a3d3c15d04860d461ba83508e7b227482580c10e26048429f861d16f2270c4e08499173e126c1828b31280e292238dc71324721cf230ec4c50381148e3b6876b0cb2418a24cc5430a8a2de2158c715056111c685e854521d511b622c90e68693119c1a4446b8d26400c36143fb81ea04cc3d3434989c212620e6c2b304e50706291871303822e145b8869d039a0d249af87131626))) (q (q (ReplayFast.packedGroup 6 0x6941be8c7894d719d433b86f50b92173c36f816f02fa05e48168cd1182e3ddc8c785c90b9e07fc5358c80969b19d422183d501a2012467386650a7e2d34637906702de05e4601923f1eee41b48874a6b85e2277e535836913bd41b602285c90b9e173403b808b07e60fc401981fb18a231340798c41027e124c1128786a0cf19d43328428969b14fc33a86f302ba14ec5a685430a8e2cea831c4bd0af92d3629f86f30cea057429d84430cee1bd466c902d169a2bec2a28af8969b057c1b48b4d2316285a82dc5cb1fc12ade6908ab71a05265684c899492f3340c68e858f1a1d12964bc905b094a129c616505b99da12ac618504f8292459204ec05302060272823c6e70de6014c02b84d8a03719d4332901aa0433f4c240501b82f210aa7fac05122553fbe1fa92869fc70fd428a4fd38b92172c93247c381f6405a103c1370636081c19b87c30fc935d60288d748797172c2e683ca9f9313dc0d984fa813b173c2e6803f01393f1e04980d501593f060b8842a9f6b0bc40884015a3d617c400a83be9f4316ac2874f97847e1d1c4e94f8b809a087c3c04f67801a02b2792c6f50dbe0c2c8c84e7184ca45e2103c21d0636081a736c0cd01b22faa650cca10cca22ec8288e638466274a650c6e70dbe2ea4650874a9997183c306824e94eb1bd4650837719963dfc2e48a750b96030c33288bb1fc629da665cba90b923de46658297196611946158bef033e064c622816d18b935fe6bf818b031a2f82256c55f09590a96336867700a201541524e5984c21f2a705c31d1851381637386df0e961d340a9842c9b3f19b433286c301de480a52ac6e70b92172c36f8a550e9536362e585cf045e085260fcc1f18b535fe610819f17c935d602085cf0b9a027c07e803299cb024c3e54ca18b96173c647c233042931866128c370be230b260fcfc718ad2f769518c1897632ec46754bad975a318a5dacbb507ca0f8c67d4bb5a30a342a5d8cd010be2324a5d6cc570be231b25cdcb9b1a412ea62e585cf24c12e9e2549306973f33942e98c7a9737326c2f88cf6972f46c46024b859a42339c2e98c8697072c0c6364acf959e329a5c0cc1b24da314a5bed26d18852c6e33b86f516352136434884d24552dee1fc8b5c96f308fc4e94b5d847a191a553c5c90b9e2a9a5abc66d0cca1b0a54dd10f0aa22a6a5aad1e918352d2e60f8be3032630fa5a0c3f90c8d2ce637386df0e992cde35d838c966332342f88cba965b31cc2e98c8e964b14b42c04b1ba62640b2581cc6118a92bde17791f495d71bd436f830a95c700ec111909e8eff19d4332877e9577173c2e68aba95a30bbc63f42f3859e0d9c1794acf981612546504abf990e32bc1308bda8c8b17242e580850106191255dc8ab1ee92ade3568cae954f08d40fd4a9b8cea19941f784289533002c9a14a558e9a0fe48624a5382064a7a524c2cd063d276631289d787ea118a4e9c3f70c8d19ce33586730d7d273e1fa908093871a1481545f7a0be406c2fb49c191a212024c8ce7b1e9e164c7ae495f9cf63d5c2cd8f4e929f23444c145738b32165c7a6456d83661cea216c63d0c7e0232148c42d129624e414885012472257c49f89470e322072148c94303820a440288057127215cc3164291885a252c49c82910ae615b44a19239128d0a46216894b088601440e080530521236e6ce843b1e8118b67a88f490866369a148d0450521155623c90da885b161c0e0807300ae014c03b842d128e155423c84dd0c0b1cbc28b45558b0e118603980770a1d10b62168555127110b649c854300ae137c1fe842d0b3a111c4ad86a31ece40ac4a18689129e3fd406187211e1224fa216c847108a4094170cf7310e9070649c81c10e0e24fa0e0c1c105c2252c2a3893e85c3154c26f81c1129610b4302805700aa0b8444588951ee61df42ce844712b618dc230905f01850b863ad91270d0a22e4170895a885b07042164605838201cc03b86050a2d188e3518fc08c0b253c302805511b6030c34481c11296154c82f889d2096481c49f4605929e07044a5855300ae01544ad84ad01861cb43548608895b1a2482f860d0c462282216c07300ee145a0e0c5530b5624e40e089470af21a8c4a1872300e6015c02a807709be144c49f8467277e22e421684ad01861cb43168606895b1a8c39183bb095a208c44f8fa5121910b6346893f0e0e015c02a802500ea01dc4a783b1090a11ac4ad866320a610b492388a10c0a175c30680c2838307042a2893e919f01cc03b8512838324e42d585a5119e16b402b8021003e014426f89910382062c6ba816b0af2250c092890c9323064c73684331ce1233e02b805100a6381470584331ad518c631893b089970fac97484ca8907233c4c8939f090525d6029805709b925ce4ba8973006526ce16683292469120e2b18482932315d42bb8b48919f15dc58147158b1e398a36ec4a509523852232c0fb22210d4602b92fc849f093c59c8351174e27644eb84652232126a232c24f16720d445d389d913ae05a412b424f970a093c4458f7308ca1c52127c24f13b2275c36e918d280e2ed41b393a514a91fc60a591648e2b41b457b435186a2093c2a1868d119d093e57b8b8516ba218c44e90250902093c9d38ba689471a3454c424f894615e45ae824f167227644eb934a849f2e5c35187230e2a) (ReplayFast.packedGroup 6 0x2f445e386bb17b2304c5ea8c410ba62f0c1c08f249883019c24b83a910061e8c8dc4c1394a62f040678bc702e231e45df4c1194a62f040bd8bf980ce0e845e9c6750cca10aa55dc0510082019c1d086e70cea1bcc2d7817b25562aec1fa8bd294a7034c0668c1124fe2ee45298bbd2652418a529c0d318222fe493f86bb17b203345dc8287178a300c5e785f1188201445298c129883019c2e485cb008627142e98bc29827034c6088bbf1822034c5fc80cd17720a2c0c78bcc982303348cb8bfc9813019c1d08b9f0be22cb2237c72505a211ba601c5cb0b9a0a8a35dc3f70d750ef61c783bc97f342048cb8e6c95333a243cd8a99015d2fce5f8908d17f12e568b492d0969b0f5482e4ad187b2417254dc1170f364b1a033cce72682339c5a68a9b172a019c685821f17523252033cce71882107c03342e58b92173c65591412125019e5ca8ad1043e300c54d8ce7188210441728bf31926166c0334bf397522a6a033c06700c6085c2e485cf175230245e2909324ce07ec171825b18212b466018b9500ce018c10b8a9b19ce310420882e50b92173c93b8c1917e6499c0fd82e304b62b445ec8c11a3664b1a601cb95153649e45f9cba921252e566878ce71882104417281b720aa2e525e9c4d90af92ed69828780972b339c620841105ca2f4c6208ce708222ed454d8b9521322fcc62682e502860c9c6408cbb18ea2f6c3c0806d1d1220349688c03182205d46244c038822300c0ba8c529807304c601845308661ab45ef90d7181532ee20f8ce6990331046738411176a2a6c84c8c4d05ca050c01c87850f6a06f41724bf3989a0b940a1832719ce1044022910f00ee107c93f8c750f0201b4744880d089e33ac5e892d1189602bc9818fab17e612a45298c2e98eb00e401d8037214a2eea626cba919212f4e20f927e972b339c2e58fe105ca339c62084111a02036c0a18bb519ea013c5688bd9006e1e04744910f010a02bc981808f018e2fea568cce7083e310254dcce718822e5454d8ad1083e2f625d8c0f70f0d2b466738c41172a2a6c37386df0e9e0b94208841f17a62f445e487350b362b425cac6770b9219942e585cf042e2e541158225043e31d46468fcf03f52e5610b85cb0b9e330c10e821519312a6e5ca82e51faa339c6208411176a2a6c17280d3006e339c2e483e725f233d254dcce71882104454d8b9505ca034c01b8fd5176a416c97c8cba95372e5417280d3006e1b9c36f874f1faa339c62085c915362ec460a83e719da47143c78c4c97631cd4568c55109012a6e5ca82e501561b9c36f874f1faa339c6208411176a416c568873515361202568cad119d92e561728fd519ce31042088bb50b9249dc6ba9273172a32fc56883e719d92b4611582e501a600dc673804f238a1e3c01b87810f3617242e7910f011602bc441800b04b604440fd8ad0972b0b946738c41082249dc6ba927319fe161c06980370dce1b7c3a78fd5176a011437985cb0b3632f439a822b19a214b484c8ceb009e4714036878f103242bc2708c81221e2fcc03b808b14a633c426c8bb1172942be27c84a10af9426682d8ce699a30b946738c410822034c2e5929d19a2024c01b92f29aeb0b9406980371faa339c62084110b920f9c0ba929d012602bc3c78d75238a33b42cd8cea9aeb4264115929a989b02bc981809317ea35d462650a5978649e45e450998456089465e927918f942262e485cb0c36184c4e347c380a61f0a7e9c3e1089e420c27b4c4199ce17242e692dd18810ab60de931b055931066738c411fa5420606c80d3178d41b60a181351861418e0c58bbea04312a42f14fd385ca06dc2e182e523da19b43328fd29923013c0268c9097972f2c6774fd390a2120435e8fd31a413f560a18fb5828232fa705cb750c1e2dca67ec48111a229fa678c5cb0b9e085265acd0b254233d2552cc8d1c1632d2551c09b013e061a550c5cb15422a94665861b1545335662f8c55050e315c0e580f3180a308418e91e718ba1e647da497981aa220a172c2e512f231ba535c23f1fa925e6673934119ce2d3466a8bfd12f207145354aa58b962a945504a6b81c24354535858092f30714332866d0d7a21446908979204133566208ce6985b014483e4a6b8a9e3dd2172c2e519ce443c1f785cb1fc233dc2198d02943b086c1c84a17863647d2172cce70b9629ac1728fe118c50b966738c4119ce2d3466a8cfd0cea1bcc33b86f50b92172c82d8cf51822285c0be816f017a14ec6248ccd205a2bfc17280c306d2287257fca1b06d22bfa172c03907c60344024860d0c220b94099813f185a33b40d38cf10b5a418a50bd05b142e33d2833c7910159285e67e83e301a2285a67ec5cb19a33f846754a6b99ce29ac6684cd582f205ec8334cd19882340a640c49319fa107c9818bd0947b04cc51e4c79834a0dfc5e646bb8b92172c35d4c7787ae4c92620c3ef221d1aee35d90c494d729ac6374b4d8b92173496e4a6b969a29ac6734bcb9a0e12a46194a6b88860f540688a6b142f1bd483381710cee40b42a7817b268217242e785cd221e4b740458c4103f62f2c6018bbb181e301c1328a1702be280a620c6770dea1b7c8f18f8707020c2a5e5c039009217242e781fb188231145e58ccf19aa31dc04c80af027e08948424c418dbe1bd41878677205a277c65982f11882)) (q (ReplayFast.packedGroup 6 0x1d741b4890512ee09c437e81cd0d1a1d6c7bd8b8311da0d7c2a2816911e9171e0e6868d04e21bf438c80410086171c2f788a1113e227442c884120963dec3ad875d06d2241449a88610e721cdc193830711c623b418989b88bdf073434682710dfa010c02290330bde3dec3ae8369120a25744bbc69523c125760e68f7b06ee238a482c8f9224225322f7c27120660dbc03c807d00f601fc2f78fad039a1c6444889050c2624d44e489250d4e0af40ad829d04a62532482c2710e32504448249358b8e010c022860b0c2617a42f5868f002e24bc4c7890306d626ca482c8911082224c42c827120661bf438c873910c20c5c48741cd839a232e40588c0839b073440582710e320d7c0b488b7a7b6232a0e6c03f008624140e688b6920b09c40ad880b1161238634e8685248d09c6138880b11c109c64c98707120a24d4392827112ba25dc41a89b092ef24d44c98725103a25da482c36b06d22414890895c92cf010401f896697073dec3ae836911c92d8e1508fed05352d7e02590de9663157c3114b2d8b8a423a57ac6850ec12bb60d3819f1bc92b3e6c081a31ac92aee70c8d7d1bc12a961dd8ff6942f118c21249a78d2a4f224b5c91b11ea0ca44d84967838a0622478c8f1134e157c4b348f18aae15ac4b5480b85664e223d7c5750aee2592376c56f0aee25a234dd30308661a6a2eec037009249a22dad1ff233e4aea29ac6ad07c6140a00cc56b0a69004652980670de61bd42e485cf0dbe004400c8c2102fa05e40b78c331802043461584970b6a2f8406785dd184e30dc8a08c231f66174c94245dd803203440678c2f0d76309a105c7350bb901860ad8a6c8033004400c8a5302f231ba00cc01114a6019c00c816f02ee3014634849700c23164067919717c901865298c5d180a004403383a10dea17242e786df22821bb462a830f0f5e2f9200cc01114a61bcc37a810d0b6a285c37986f5021a0064008803f00c219d42e485cf0dbe05f429d820b01a2033c55d85b71016450435d8d8d1f6623c40cf8c4e91e3019c1d085cb16da1dfc80b805717ba015c03380f5092e47bc4788ccd05e231ea405c19f1885082e0be80670b6a01845ef8bf717c603d424b91ef03462fca00cc011007e019c37986f50b92173c2e686df00324504376880b021a2a947d9820b17ea2f7c5f78be7092a0bc447880b50065082e37a801100321bb44058aa502fa1b7c2e785c922823ecc03380d115761aec1058d0b182a31fc6678d070ba60bc492f4abb833e312a105c5cf002217248a08067138a0f2c35d820b182e301c9378c1909222d8a105c0670742172424a820b19ea333463d8b9f2509082e07a820a954b294c50bcd7f187d202e2e785c92282019c1d086df14a61bd40b78c67180a31545f28c5d061e12543d7c2f101a22a0463286bb17051bb62e780110b924504529806100c61bcc37a85b5021a05bc1458cd48033294c00c8c5918ce301406e80f518ca300c1058c628033004433a86f30dea05f40b7853b021a16d400c86ed17ea12a43d746ed894203440678ca5194e0f2c2548ca28033019437687af01a2033c65289c500311ebe5f58bf1177249aa376c6f300ca1b9c1d984d90032033c5ef80f504162fd22dac03f0b9e17347fa420b80c24b5c033401980ce0e846538c0b159e32a407a8fbd0a862d7a008ca5300c2019c1d086ed01aa00642da89c5079600446518c59184e2fe40bd8c0b159e03d48f740118dda032c5298a17002236341c08c2117ca315c18e828b18bd004650b86ed0196294c008828707022f92008ca170b6a1aec00c89c50796294c030806500c6019c552838118ce315c5d68c63071e12a41df87af101600441054aa5942e294c1c08c20942f16d435d8019138a0f2c37680cb14a6032437385cb0dbe1d3c6c68a1715da2a946188c371852318455d4aed8dce1b7c3a78aed18b52a966c686e70d761b7c3a789c507962a9492c85c90b962bc457a8adb181232d2576c5cb18ce31b45d68abb8e6a2bd2552cf251b1a1b9c35d86df0e9e27141e585cb24b22bd456d91830952129455d8bf0942f363460f8a1718760c6c64d4a179b1a0dfc55249c58dce1bcc50b84d88b6b1bb406b8d0280331bb406b8d030b6a1bb406a80cb01920fd45df8157138a2fac028846325d62bb400c80c695db19b4332842d0d7d27165df85b50dda032c6018381138a1aec6c68c6115da2f0c5fd8bf10be22fa2576cd8d0dea172402180410dde2bb46048b31250623e2576c6f50dde01040218c991972330c18d88e2938b1aec1fa86f50b92172c6c6838115da2f0c0218041138a1bbc49488ff1972019c1d085d3165a2e1c18d8c22978701440ab83f51a4630b48e34aed80ce17242e58be117f62fa45f6831b12562bb449485d31a4608d45f34bbf94a631ba2daca53177a019c1d086750cca10ac2da8c6e977b019c1d08bbb8cea19942134bb98796285e1f492628ddb1bb45e78bbd14a62f0403383a10cea199450b8fc1177d285e0d0819f179a2ee46018bd101ba0a2c5e346ed977a1bb406481a3035a2efc86a8bb88ddb30445de8bc317721bb45e880dd178e0a1c5e28bbb01ea294c5e0806307023c945e48cb3142d1bb65eb8a5317822f0c5dc8051019219b437686650b5e4ca4063801908fe16025e1cc111776019c1c78bbd14a62f0403280d1019e) (q (ReplayFast.packedGroup 6 0x2c0445e41c18382157c42f86ed00ae014443085830c59218623c88691ede05748e8886090d30ddc1ba890c90c3157c820889d2096218449f88b90d1a481a430c55f2082227482586a31fa222d446288730ca6481a42fc6ed080205a498744ff80ae014c23c84fe83831bb44b6885f0b0607044c344ff8e5e1362191c14302821cea0e0c47900ae014c4e0872f09b2217c8e884ff1ede234c0e0815d0645217e2bb805700a218b242cc05700a611e4953480b833206546b646ed8b02015c02886ed101618b47ae854312d1202e376858100ae0144316896c8ff32c3c803901c8ee3090c1b4886d0eb916d60e585b4861b005c1864763897a3bc239cc14b025204b426791fa8e2f098c7e346ef80323e9a372c855018e118c05086a725c51b3e00c905887530e3c1e983a88cfb0f6c01e80db02821e02337c38f092e0e92318c03701961dda315c153023a005c8d283f10a264b643a09333072e0c0a23dc15307e2145c28787450e821d1c97d8303234a11ec999461d82ae16b428b850f0e824bec25983028c0700dc2f7c7850bdb1e3c98145e9810a020c32445c78dfa1c2481f40b184ca02c226bc0d325a10bce159914705363fa4801426986ca090c16781df0e1a1a2c4498891111632243e487d51f263e14134826b05e60bdc1a983df044e04f45d84309802e0c22253c3dd0749123e01d916c891304fc06d899e890f005c16d830e890b06cc4e084e1163d11c67ef928a887309cc13c81d103f90ee600c808d20fe08f43a543a3803203c4053907f0e950cc600c80530cdd06d601e83db21f501fe33e842680fb1c348a1406f9d0e01bc6a540799d0a09946a3406f84ca3afa022c7190e7501063528630806b0da44a9401d8e0e15ac2384019803242c401a801d0082202c45b880b00821c944584041806a1a3402080450e4a246c392801d0a8a443444590432746243a022c68d00820dac0378035003a01144d683310a8a171403e81df221a224444587d5036a24ba022c68d00820dac01a801d0e0e1a7485d804506ee246a022c69d003a1c1c346836b248e00d4478801d103a15142348f7b0e0e224448782cd0ee221e2020c035003a23d42a2902b11d100fe1668b2c806b01e401f804500fe00d435580410a9e285a091c69d06ee048a01ac489106a202c0208035003a1c1c4de890311ba25642a38365059e1a3412183750ec50106020803f038a15340c44331803201bc4e48711134d01be037801886470dd458042f59f263dcc2b1885e80df1a4403742719142210c1d642098e4a18720e6c69d0d6106d63878725059a1b6424782f680fb44343728f8480f70de41c44043809628f200ec01d003201ec03c8043008a01f403f8913131219ec3889301131e17ac2f68fad0d0a1a7430586630cd61a5c460803511da3dec1b5870911260d2c421836f1ec900d68588018803b00744b3803508710076489801d122600d444e8f95119643dc7bd893d224223b200ec725036a00743b341b59306157c4b0403591163dcc4898725003a0ddc3b4401d8d46258200cc2710dfa073400e80191226056c49e912111da3dec1b581df06520b343674019803a073434682710dfa1c6401a82f511520c8c4858369280e224c448888b19121f244208f7307460cc400c892f0d3a186c0da91490e7240440a2820880331bf4022890f00322cc448d8485129d0cc61d1884104861c6416781df0fae0cc481c826b20010c8e17a801d039a09c438c82532242238c7bd88931912288443489290c36172c354892f11920c8a17ac01d0b8a0734138871902b60bd41dc88e506be05a425343b9890e09c40ad801d039a1bf438c80410086005c890830727e20c9c16584d712b21a743fc922104be0ee226bc27102b624dc138801d02b61bf400c8945091300fc02284010a9e4aa2243c0410086121c193830704e21bf438c801d0b8a430c4488487091221e42348893191240e40e682f502b6096c472890312d6094c3538379057a0a7453a88c8891309c4193801d0e3207342e282f502b60b2c3778f7f11c9121e138801d218622444208719039a171417a85d10dfa43cc39d936b090e21e416584890dde1c5c47f88f31026129e47a881d11d1122603d807d068a005c9f844878082011424484871b7d0bd67bd836b06520b349e8401d839a09c437e871900f6011403e85ef1122210442c8345003a262449288f906520dac17a873a803b21642f7888b1f260734138801d02b65094471432392362074487401d90b217bc4458f73112221043ee85c704e21bf40218045003a17ac2f486db0dc21b8c331868f0646129c43088e2894f17bc448884104e21bf438c84d70e760ca425344d7839a0dac03e807b10b20d142f7889104e21bf438c804505ea129e7bf890a85eb1f5419482cd246a0bd424a8cb686471c64489898d11da263c3018329059a50a4101873b0aa60c8c26f811f094e135c4be401d90b217bc448884104e21bf438c860b0e6e0074271891322c223b200ec5ef1122210413886fd0e32182c39b84df0e72222c7b988931086171c0e6868d00f600744828329121624a448b825306f218ac398892f0d3a50a49148553253211f2482c5ef04e221644458f730b8e238c47f862b10c3240c1bb888e90b309c40218045224225dc492815b129917be0e6868d04e21bf402180451ef6) (ReplayFast.packedGroup 6 0x86c75d40a58cfe14cc0524bb1a3960ea2571c14115c52eae1a883f922052e7e11192ec970f119c4c7c723131d2e0e39884d89663375c70c81931ae52b3e56781a5031e06846b24acf957606340c58d68945f004c517818b032235b2009c013145e2b3a009cd711baa06b470e400b915a125400580131441254609e8786886b18b421a84311b3523fe11182271d0d11be70984971c0500261ed800880df01bc6a188fe8137014404d890d073e00ca1a6c36904861a344a8834c82bf057c2374b2d82aa03bc3674b1b8492172434b867e95db151489f8ff121d100d6121803492ef090c1b48f8e83cf01444bb4063801e1e7c3c887bd03d2079c0318f6695af00e493e43c781c24da41e3428980ae0fb453540158f12201400a426d839e0a2402a85e11ef22434136470182ae143a294c7010a5128be0c68aec83af075c10a49fb945e27ec51c4a2f8aae156c5174a878e4a1c843918ad6949f166c71b4a4d87c213f2521c0e3011928ee72b8eef0b363baa519c5e1245d289e02a82330119286e7c686c0941b090c7fd49fb8ace28c24f4c9e90aae156c54349e9951e159c54449cda3b63d424cac22b02821b2e365833892bb09942e981c8924f389c71b86ad1c7d235e1b98ac0911b164c2c88f4c863f1c9418f46b18ac627321b0d09d13290b1e04580870a1d0a5614a88550cfd072616381c914750b1e16383611419117e384836708b50b1e163836f08be290c3588a4d103a22748258b0f144d1ac622f8a43111a22743588a26911b4c9c4fd46b188be290c2b188d72096481c83a86530c9a28ec4fd887302ba257222fc45f13d21c241b3845b13f5117e22f888d149e17ce19f85f288bf117c4468a4e88bf0b1c1b78a4d124e227419189e92236286c51987231142210c34e833f26e20a9c358860b144e1d44233845f13f5286e50d92391475286e5268927113a40940af8a2726f6286a493cb2d058e0dbc360481d8ac61b022f2c3750fd515b61ba856302be179222fc4df131d0b1e4fd845f0ada28341b98a270e0e116c1b38b8313d2290c19f8547070a0e1c7988a9702f629347b48307058e1b1e16c81fa8adb072451d8a270ada290c2a386c7221627a44fd82cd0a8e1c1c3928377264e337c3278b3111391b1e4fd83770ac63cc42968f328adb072451d89fb11ae0ddc5968f330a5615e451981251c024054493445f944e117c52781b3148627ec0ad8a0d0e4a0ddc993856311023384796889f1e6628cc25d84b310820e6c2b6832913d1117e4fd8a4f02b628340e48a3b144e220458d41c993f61c94513881d1435071e0e481c708be10b428485b70d8d117e0e481c7124a10b422f925097070d9c4f4833f269d22360ad89fa880f089c84f4405880a101a3b0c5a1111a1d825a6c1711c9d2cc636b8467204e28cc9068a3a965b15dc50d4b1ba73e28ca1b0c8d706c115b6380856c8e770ca438f873a95ef4de44504ad9847208fc18649e593ca0da453849d5a752275254cc3f3072e0ec2080c53b0202047253ac0f715ed299e07a9280947b00dc06a905c916304e41eb84a91f910c8e1b388b085d3036c39d873706460ba2290c6570caa1482510d1d925a5285e2e487110df11db62ab87c70ed61db48179162939f1a5c9954535845214d24e4c15325a90a861298379054126f6388874a8f8f228c44a85570a86457a350c6a10f8d14a62768528937302f49c58f769367070c0df842c93631a14818901c931b1a244c649ad8e1648624c7c575024a299c4c749a7838a21224cfc0ff2099264e31b8baa931f15d47d2498d8e0a17624c4c0d5043642147e34983a5260bc43de897d8f3e003a00cc0191c091f0e00c87c292ef00644e7496b80322c6a216c0190859101e00c840686a300641a846c780321b1a3acc0190eb1259e00c913284af006412b496180322eca4aec0192841132600c84c888ff006423f495980324d6a4a9c019272d0f1600c83c4929f00647b5494d80323ea24a2c01926b124f600c934a926f0064848493580324d4a497c019212924ae00c93149253006483f449b8032126a1b0c01906c122ae00c88aa814f006405349258032493a295c0190a55246e00c917c91b3006446c49178032433a44cc01911310afe00c82be8cc300643304437803210da489c0191a45209600c8824921f006483e490d8032407a485c019202d241600c8fb880670064019408d80320232481c139204123fe6a882611d19196632986590f7e1d6a47cc7bf10dd23d600c83f520d123ce86481ab0332379a478c68b216d22d602788b48ee31a343b8447181a611c2476c0d3153123a60278c76840f087410346af80761aba17cc8d105f1127e383849e88f74d0423d45698ad23db245bc55b116d003e099800e91cb03dc94043bd87a60ef2471c01715b10e6e00b839a91bb005c95948cb802e486a187c017061d0c2e00b830a9193012c70a45d78d06175a368c6950da11f6634887d89183005c7d946ff8dfe488245cc03d258522de2a39076836b00641fc823d1a45003e07a8110801300243c780af0006003c0da48b581b62d32458d04b1f2a0b3c9098653069922a682f9153125521b67098da5032639ea434c73127512186a1490352445217e2a1854713011bb624b80f5026647ba36dc6db0dc213620e0c85f0dda070449c837508024c3c4b191d102ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14de2c185369e9f08a482e45738ae639dc2ca8e748b1b16347a74651a05219427a7ce7f0b2e3d626c0c63d1e9d16362c4858d1ced1d7e31e875e97fb31bc68c8c3b0b32064c681932917f92fb66c081ab1bc919c600b847917d919a633486710d853dc603383a1190e326c6598b8503c93dbe03383a1017a2f4a372c0e50dc9385e7048e170be237ba7b6c15327b13dae1fc83f50d8935e61f88d789ecf019c1ef83d319e93d962a78b449ebf1c2453f42e18a860b823afc6910c6e10b422e80b907fd0b86814875f1116410c170484b8d120722134c89304d2212a7a7c637263a10b27a6cb9b138d1a0e34192329e7f1fa414148d791ae2bf21ffc3ff08510ee602883b893230c646de43ff87fe4e42304c28d050a18222c5c9910b1639d42c68f508b17162c2cc8e7e9b471a144194d6ba62e35ac70881931b453cde79b8ddd9bba06840d28d6e9bbb35dc0d58ddc9e6f3654700819f1c612fb65f688129e330e3c1e983be9e1f20141df4d7f8d56471a316cd7f0c5a41124ecc6ab13b13bf623c8f6e9c6b38d40c78f268013035c00448f98d3a23e2315d3410c551a6e1ea869a9af7363c6bd415f86e6057a5cfc13d173d15b62a1856c9dbb1a142cf466f87a619ba5eec13317b9078e10c81e283e718ec0f94ea18196180a264c02d09910e8e1fa83a2800f00ec003469b81ae1a6a29ac0dd0a6911fe3aa847e92a7005c4a94e8b9c8e37bc0c98d869ad7065c0cd8d6a9a4b34947944e858ac64f9273ec08d12562b6271dc6ab23ad357e388863b0e952a663978d5f0e9618ec54c8e3a90bf217c4c38545135139b61fa8c1e9c7f1bf44374e3b87ce137217cc2f90901357e39786e11c4a13725cacf3f1abe3b125c9c3f90e7e144a5acc0d717292d1e7a891c91db115962b28b47156a2c8a0e6d00b201e07322b2cb59172615945d14e378cc619ac14e4e1b9cfa39343568e72939f08d410041f383e6273a702c039218d378e90786b29bb31a0c34381c884031b1c1004bbb9bc62eec0c881971bb1378e70d8de3034639e26becd7d0316064470a4df582e6301a6f9c33f0719372e01783b091b701bc944462d8336065c6b74435886a236c3164dbf838a136a6bfcde71cfe06b46c14bdf81aa035c76749bda6e646a44de454997be1522517c13b028236f2009c013145e35f66ee81971c7935e61fa84248f9b1f347304d758aa2136a5eccbd91d0135ce6f881951d8535c606680d31a5535a629890b89acf064c7094c03980639d26b2c37d0e95358e72b8de70636391a6afc6ad1e6d3526099813d1be9351e0be9376969735fc5a54bdf81b22f7a6a1c69904f134ee09a81411be9349e70b8df10d5a3832692c6ad1e69348e18e831b1dc5341e7008def062e37d2680c33f061133fe3a580ff060533c66ce8e37033e38325f3cccd124e062c5f38c610d5a385a673cce71c3e379c0d08e6899d7352c6af86ad1ab1339e6738e31032a3772673c18f21a1338603b80730a29337e6dd8dd30d5a372a66acf4f1dae1ab47af4cd19dae36ec24b8ec4980f301c6688d7703263772668c18d031635ba1dcc0e3077133367db8e4e977738ec0c58e10902b06540cc8d6680ff19ac03f4403884a00ac2018814861b108c0bf8bba83af3ebc0eb830c8847199433a84228d8f0c2c3638306821b1bd4379810c998724ac185439787e20e5c9994cbf82b20d12521c23d148532f60a08fe484f7199433b827a997719a47c84cb98cc6506a65bc6ad1e3132a66f98edd063a3a82652c923088e2442651ce8b1e1e174c77e4c9986ce284a64ad2ad03051e5e1b3836b1405074e96d81d30f2d320611881d697eb320406c8bf499032fd406e80d51a7531ee0159386966306547084abb87d6432a485cb3115750ac633582b0821b04344854acf8b9a42ca55dcabb159e35c40d58dd4976f062c0ca81971c5d0ab606c82ac8f2f173c37c463185da2eda062c6310f2e031263cc5f114c931de02a822f011931866308e2698eb3da4375911298c73624713819f1be13186727818b1be1317e2c9859b1da127364798d951cd2064c700488d911a2732625c66b04a209248974c49827a04fc7774c4181ae032c6ce4c31807249ea5e8c22b17a130be71e8da7034a3cca5fcc0db17f130b66ac92bf1b39290e0288a42985301540464c278f3e1e449814b31959e2cc40cc81951ac5307e0e18462982707c419d8306866b0c6c19a49d7838607144eb4c11846a08ec1834c09a60636225facbf501a6036c6a44bf59a6e035c724454997ea35e40658d368a3b14742a4401587b20052603ce1f1b06067c6f34c039b3a064c7064c0180a2037c0464bf9819a36725fac0d3019a349a5f9c5991d9d2fbe6c48e4f032637c25f6c2d905b624ac1e2839e97d70c6c95a4be98d524ea25f3ce3717ce39d233cc38d02ae19e25dbc13d23e20ce212ac255176e0a7a5f3c18b1c192f960eb8faf061d2f8e110888297c3098c0594bdf819e03546924bdd81ea049a481c04b12052f6670b81931b512f562e786650dea44bc1864ad1809e2b4254dc13b15352f461f2928c8cfb1e6c33e4bcf899a04ba5e6c8cb02512f2609e91f3022d1a5e34b87111ee12f1625489a09787055c96a467983860232333c6790cce109a5dfc5631a3d2ee61ed92ee97671d542bf4a2187b60e3c51042fd802e0bf437c45339d46) (ReplayFast.packedGroup 6 0x319a5f8c04f00922fc267dc06707b60f7467d4e4ba5224a5a005c0671a1e0f7439980671a1e340c60d800b17b52e5e03383a1172d38ae11c830898b705140a18c5a9843319c09c8c20992701340258c2498fb324c10c8c7c98e7088410d8c729c1712044688e0a8a2b3dac28a4e198be22682003c261000d26de24089b70c1e26ea6fdcb85157e07226ccc66d0cca366435f4df780ee01d43234d9996f21b0a35cd1f72396477a35bc6b70d71341e68383191b3137ae09b81411bcd25463aa8fc28a6725442994dc18b023bf42c144bf897e37045af478d8f1a38e2691cead1a4638026f2cf1b1e2a16547884de18112022c1a24cb7996e3af2676c3d307ba33b26edcfcb079132de65b8f0a9bab087c5684dc7807200f46e34dc19dc6366618e8ea2995336646548df706363a926d8c94919662a826d7cd71126a34fa25fc137097d19ae335909a9b3332a418c83171bd535a637b84d89a9f39746b48d4e9237135402b891a897f0c645af44b5897e12d2538ca711525225e2c78e4a8bd3225c2fd85e89b2727744f6815b13b5363e09e81411b5d35ae1f0844f210635aa6bdc5070a0a02326b5c3e109f535a62c8858f1cb510e634c8438954b056428747278e4e2a92532c0c302b62992538ca7102b6297a6a7cf0d0b36397a39bc59d0e6e110c3058a0e8e771c0c39d42e990820ba2696c90f07093496388863920d5344e689856b0ace2d22689cb4f0ae22e2a635c72318d52a3637e8709151931ae3928c6a9a132dc40ad8ac68c6b3d746e884971e790846108863526dd31ee0a591fc98d71c6456d4bbb8e321c8c58f4ba38e0e1bf45894ab5956a2e8a5b0c7070e0a2c3247ec89f113a44b447e4b31a1861d7434681c896371c1c7af4b078e5a1c449164b018e560b4443c40c580920312547c01706161bac3a54a4f8d5a3d2a526c6e10dd21d2a2f2cd251d850cbe2f2832f1ccd28961a98e19035e375250ec091143924c601c893111c9254610e82271d3d24d66b880cb1b0522c611380cf12a1225e1f692b9144d02a612c80a88a5714ac29d410b821635a2446c039006e34b2429c0891f8d1fc658984e7160d1cf64718c7b19850ffe1ff873c8f1b293c70f431196360924188475f844e1f2a1ffc88d07fd1cf64468e768e2f08e410040998126026469546b184c61e3438b4693809e01246cc45e5865e3792246c3f3144d0cbe1978bb71bb606746eb43ff9cfe163c73a4111827e04421a9c1a303523782197c18f031637fa161cf33032a38520f6c2c303da25ac19783610afe334c6898f6f0d250cbe0f682c306c215fc6898c6b0b2e3422161cb4503db0d4c0f6849b06c107b61a9835f06a6160c0f68e7906f23cbc8728b3080f70af403d41ed86a644841a9832f258a05940b0849b0eae160c7c881ed06f23dfc37586f7060648041c19023091a35ea126cd931bfe064c73341ed865e05cc1a9824d2312058481e869924aa0b0c08e808908c60ffc0f69366865f160c7c881890d6217947898e5f1b82124c1978f0d01d6405486a8d7a865f050c06d83e1153606f496087b30f6a1e6c84391b9149a37ec19787f11dbd1ac689083528bcb0d4c24d8f9126fa4804246c36b151e151453f43538d62160c2468e5f06a638ac39e8182891b0d4c0c185830bca160c1a9848d1f224cf4349473da58a062c6fd45e5a58a2eea246c35327ad0b161628df286a712341b085831e3a0d4c7c890ed1f9e0cfc465848d0b061794349d20106d23fa21a9d0ed091a05747c88fe50d2617fc4f489fb059e090c1a99061112d1a4e7c890ed1fca160c72f8f131e2e12340ae873d0926370407e92c522ba363a2f2d40101fa45746b5448d8d6217947c8815d0ebe160c349833f091a0574512869326ae059c4a2892b0612076c0f78857283248543058db116023fc458b9019165d17967c8875f0b061ac40ae86931fca289478b8f131cbe179424981431b82058c0b992c5023a353c6fd815101a606f4a0c87b5242a421c8ce88b11e051d7e2c18f9105f21d7c19f816312a624d23afc583128a092c3af81ed1ff9179677f85e51e2e1244789475f817a50249588188891b05747c8848d0ebe1a4c15e8df28d271a4c24088d114491d7e7c8858302ba1ac47ef94190dc21ba4438874906861d7a349c48111a215d45b0448d85f21a4c162838d20ca0d0c24686a720a2214c2164fdf890223447ef8b0a9feb27e41b98a0a9fe3228444e8c891f2a412c9ae834d165536c66d88a0a9fd32c842a28b0a90af0dd442b4a25961628941b485e49fcb3f941b590a89fcb29cc1b489e68bcb17945854fcf93822c2c1b48a248e7b2c2c512824322522c2c53f8fcf0e120b3c39e4fdf9f9e17927eac4971b993f3e585836714fd3f1e040846284df09bc4e74de59c3a06846f24fc18c1609c26b5d2c51ad53ee68038b0e88e71c1c2394fb787de10aa138c2710d812a1e54387669f670ddc05d4fad94220dac53b4bd1828a2f427d5c25306f241e2239c71909da11ca1cfc3ef07d20e7a7d4c36906d629b2425c68d10953e9e18492250dee101429d4f918b0616327c7c6fd22b50a7e335829e9cf73464687859718dd36c65238a31144a07244fc86c112bf119c39185c50e160b446d845738ae6257a2c6c58d1cf5094612884549f1b3e54825834c9eaf1b8437487489cf739ec7ab85911eb9)) (q (ReplayFast.packedGroup 6 0x19045ae90550d564d9465083ed154e05441848fe50c8900664b582770aa220b4152866d0cca1af42e485cf00322146690800b00ce0e8437a85c90b962e1418784a5153920b60058b7b20aa0be2322cc5d14a6191233ec00b0cda199433e480d81e20fd449442778cee05ec13b409d813a322c1138c8c84ef0e3433b817f10a249e413b477996f22cda33bc80d0aa219dc13a46c3827a24c233bc17d02ae002c5de835787ea145a13ac38d0d86154433b882d0cca19dc13a83b90cca19b435f835708322ada1abc00b049e1bd418785c90b960d5c25287791a41191e1fc90570c8d20b67c3882c901b19b4332880d0d8725ac332800b0cda19dc37a85c90b9619043618d9913a60c2c11c8275196621440be8abf1b25214600585cb0b9219046cc866d0cca2cdc361480d8d7e2032322ccfb17021912406c00b00ce0e845aa86cf85aa252233ec6bd1b610b5600585c90b960b4c16a46458c8a2f1c0de87b7102e114c63e464580ce00f4036909f101a114c63242d5801617242e582d4801719d403383a10cca19142158851001619f42db86450d9e014402988988c8b1b3c373866d0cee1b7c32288ad0e961aec85048ad801605f432288511f2e0e0433286cf00ea19dc2e485cf04f207ec1dc489982de3dd442f8c4f1866067c5fb48518d9e1b9c36f874910a21aec33b866d2141214600586650dbe1b3c3738749186a1d3433683810d851b3e367800b10a2055c33e80ef07ea16dc37386df07461d2c6cf846290a32ce4367c00b0cfa03bc36783f50ddd1b3e00581550cfa03bc367885086030c04669467d85121916005817d177917fe2488d0e89af1244481433193d227ec1b285fe8603019c2e48d1b17ae257464140eb920e019a00cd1411779004e1118cbc801703ac2e485cf00261bd40058309228219dc52a9189154d002e07586e70dbe004c3a586bb00ce0e8418680eb23221b9c36f80130e961aec00580670742108c03383a10cea1994213804709ad002e07586e70dbe004c3a586bb051203ac37386df00261d2c35d8a550cca002c03383a10cea484421380192406053405a81770219004e075800b0dce1b7c0ac87470476004c93c830101e22ea41d1835100ce0e842e485cb170a3d32180c2890026002c3a382a5a4f205fc0f3c27b0771004e332800b01d608ec0ac8067074219d4009921108460fd40f3801b86620dec4e6401381d608ec005815900ce0e8433a86770dea1994908801307ea106400d830106f63e0c2a793fe8027002c075823b00ce0e8433a866524222ef40bb837b054a004c7b28d7b06c215ec68e43b980ce172466c8d2117b625746434013801603ac11d81590dce1b7c28485a507720cc400944a599b2306c1788c8681d70e3419f800b00ce0e84252842307ea2f4c075864514321bba322c00b0e8e1294332866d0d7e019c1d0842317a60fd48eb800b0e8e2ea465585cb0b9a161c280921d189a3d9c6378645183512961c686770cca129420c827900161d1c33e44a580ce0e8437a84a511320c341854899894a2ef40058747113202f4416489980ce0e8437a830d061d1296252838c89af05dc26b44a580ce0e84186926700161d1c55b8b57177a17242a880b5017205dc44c83411af612944e5489988c23bc4086467d905a09da322c067007a294c09d909e8afb04ec0a08c0c89af019c6378d03190e306c6298cc7044619f495d42778cee199413b8067074217246fd44a580ce425c643428980ce0e84211400b80162ce20a8cbf1050e324204ec21d0436327a005c09d02a2302c26b818509ae027425280eb1eea054400586e70dbe1d2458a8e7b047e1b3c1448331208e267442f8bca89af0274252817f02a21b9c36f87490afa135c36780fb01ca2d2a2bec0531781140e19f8fe489af1b3c0728898894b019c1d086750cca109c04e8067074205fc21143cb9a2a165c685409d89ae39ec5cb8645001606242e486e70dbe1d2435d85cf013a271428183cb094a3dbc41c44a5813a19dc37a8665061e09d47f2816912d615f4252899c89af135c6374503981e22b407a8c2a89af172437386df0e92172c3228b1521ea1aac35d8a53172e05dc7258067007a19dc33285cf04f220e465783431752326c63990ab009a27141e584d70a052e5e0c18645083206025bed31106c1191603383a10c8a108a483c491092e3052322c64500ce0e8433a866502ee109a322c00b0e6619dc37a8645067e40b482a8b9705663f92416c067074219942e78237225d19166108b5719f61ccc37386df0e92415411f89070c8a444c5d4890524ce31345be882c9843294c63280dd18b1002e0058b3898170cfc9c6400b80161b9c36f8749162a17242e5845921e92f060288b4a89af33b4033400b8dce1b7c3a6800b09ae05d42e144d79816002c2c3833f24f233ec2e585cf1fd60044610926119262f045e384d706f6308c0ca818b188d308e611821918492f06033803d0f02427c7448c65187e4bdc5e04c0b801605fc2e14bc798aa086462b44d780ce00f40de909f0f6631cc7448bc709ae310a5c0cc5d0286333a005c5870016170c0bb8b80915b1ccc0338ccf115a303a5c0c7330b0e019c5c08d0e972f019c6678c0f24da3112416ce4b0e66019c01e905d213e20b46338b97214d2df60338c73194e2df46054c21a0da308262dcc5b1f6a) (ReplayFast.packedGroup 6 0x273235dc68d0eb91ade00b872f067e444c3a5850708591026209840909491ac611885268caf0e1c145838c865f119c2b4898f1042195c71942899e6639a40cb8e0084230cbc144821086a715bc1a9467f9f5228141b389e08cfb1c7c8374677867e31d46f987510236029a33ac56f1a2d19b66848b0886030c04127466586ee0932328c7070e0a2dfa1a9c57706a50a6614c82948c8f2ad45914645a65242ac316464186f63e0a30ec8ed1051002e00589508bff002c35b44b5801612d22f1c00b18f50bf600582fc84a3002c1284455801611522e9c00b19fd173e00591fc814b002c05242558016095214ac00b052909b6005826c8b9b002c4cf45cb80161ce2207c00b081d172600586e48afb002c30e456b80161c6a264c00b09910e6e005839a8507002c141410980160422181c00b060514f600592fa8a73002c8fd452b8016470207fc00b01fd135e0058fd8894b002c33f449980161be2120c56b048242fa19ac335049d108e80386c087970e3c1df43c991fa3e921dcc6c9246d0e5e097812d004e02040634371867e21221abc37724950d4e2ba8b42866b2b840ad8b26861b1a743df8af481c7002c0718f3e86032b340ad8b1085cb08a43e242d5980e0a2c6734211865e08445128bb71bad0a962bb857515790a260ce8a2484f714ac29c42758a861942108c19106a502ae055893483cf0b441b840478112011a00cc137003107760a28d8e82a31b841cb41318d520842024c0491d4103ae01b898880cf00e45dc404781162eaa01ac68d0069006610e83348023088c53a400b8016004403b8073008e145c0f38011802200640ab804700160d5c0758067094903ae14480110032011c7364067808e002c323801982a204c413a80eb00322d1402380110016019c1d086750b9219942e585cd16da2f4c0b78ddb054a382c13d81dc854b019c6858c1918a233d409f91ac82a3006400880670742406a098c27501d600645a280470022002c03383a10dea17242e78f6f08462f4c41c8b79118232cc67e810d8a8629f204ec0d50d61011e0e280118032002c03383a10b92172c2e7809d00ea015402b8df700222eb463689c716063dbc0fd4011813a002c6fb807300ea01dc0a8801900ce0e842e486650b96173c02389b70022165c7b7912f0a2e002c6fb805700aa019c2e485cb18fe460c2e989c6802302740a8800b054a00442508ce0808f002c04e8df700a6014461b819317f500460058df700ae3d9c029801100aa011c00c8067007a30cc64b8cef1a2a04d410f838f0be23c3c3bb409d82a2006400580670742172433285cf013a04c421183f51ede4a1c08690570a2e301416a912f02b2125c6368bd51606262c540410d8032019c1d0877f013a108c1fa813102a2002c2e485cb05ca382c28b814d17fa0432172c00b00ce415c28b82d5029a306461b81970dda346c8468cf4826300646348a53013a054400580670742136c3129057094204c404683f5084504c6033801905aa34541ef803d0b96173c098815302b2053460b8cc1186603d41158b5f0636085464b42d580162d0213dc60f2115077600c800b09322d145b8409d8032054400585cb0b92027473d8e0a813b027400c815100ce00f42e486650b9634546368d0b14a60f2c1ee849102862dcc4c28b451ede48040ee85e3117212841e78cf483bb17242e7821703ba07ec642409d803205440058067074217242e585cd0c82108c22b86bb16f2398c1e48e7b18b6027424088d116ea2cf467b838f11720eec52990f118cd054600586e70de609ec14481510b5625d446741518b0e11641528019001637dc02b805500a6019c1d086e70cda05445e982e506020b54844849123062752180cf670022019c01e8d0b186e135c67a42a5a08e002c6fb805700aa014c00c85cb1a2a325c6778bcb1c3109ee1528289060209d413d86650cda1afc40683f5121e054c7928d8d0af909ee00c86750cca172c2e68ddb0b561b9c00c800b00ce0e84379827b092e306c0a9933109ba1dfc3e142a5854a0a2600c8288860300642e1845900ce09d42ff827b80161b3a13acd19003300642a8800b00e601dc28b827484ef01c403b846284eb00640f3d047001637dc02b805500a6172c6878c3b17362f1467b4151a08e002c6fb805700a617242e589a3139627446658cb480331bd436f86f302a21b9c0f381750a7a05ec0bf82770aa2002c00c8fef0d76002c13a86bb24f209ec5be830084eb49641dc848083cf19dc0f38275061a0e0433e430d84ea191433b427582fa079e18682750c8a19f43228067007a31bc60d8d2117b6294c09d83df03ce464455382e304b646cc7c58ba9193519f679281e68afb019c01e8c6f1a42326c7b88a530afa0f7c3dc8f8a8c8b1aec5de43b99a3a31bc2c88d0e861b10642a8815104ea17242e79141061a0ee4252c66d0cca1af21dcc5c90b9e450418685c90b9e4504428430d8dea0c3c0058b7b0d7649d42528cfc854b002c2e485cb0ef219020a8c277003205440bd817d07023c9413d86bb0771054613b801902a205fc35d81e705662a9a0a8c0190aa210645928180803309dc005866d0dea199400c817b07023c941858cb302a21af45508d2082a3002c2e485cb057a190200cc0670742154413b896b00320c340a88f2515d619f20a8c00b0cda1bd42e485cb16f6))) (q (q (ReplayFast.packedGroup 6 0x393c086804318c637c471381a11d860df444c4043812a393c0868df100863b640d6930d1b11010e04a8e4f02de352c75f810d1be205b46dd8043265236240d5809101963ec475d919b14cd010e04a8e4f037e04b4769812902da010c66883f1038605bc6a5810d1be236ec099809f1d923b3c1ea930d1b1206ac0248fb1042e30a42994043825a3b4c04a8e4f038606fc0b78d4b021a37c40b68dbb0266032404f8ec902261e7c3c8880108763b3c5ef83d5260647740218d891d8a085c02892ca88770254727810d1be205b46dd81330192044c3cf879102de352c9948c08825b0254727816f1a9604346f8816d1b7604cc0948ed70192027c76483d70952124c7de91a3022616543cc879f1d9e1e9499491bd1b1206ac2ee8fb106563aea064c0950192393a04fc0951c9e04a4064809e825302545a6409f812a393c04f8ed7012a393c9868d8902da36ec09684931da612e4094412d812a393c0868df1026602ba094c0951c9e025c5e18cd0819304346f880f901ea0324713410d829242ac2328dbb021a04f4094410d821a04a675d8e2706fa1a1a086c4651b76389c07b873d1d9e0c9c08683d107ea0fdc1f78ed3153e24048d184a122dd043671387d90f32201439e8ecf01de05240298097196202340968ec5021a0b1c25084c1097a3b2476c83bd087617246c4410d825a3b140a480530e7a3b3c077808d1c4e1f643d188190f421f9c19384651b7603dc04b8ed3153e0f74269812922de00bc013810709423f248d18901065208e45138e7d1d0e3a7c2da806f02fa3b5c1da810c825b0524229812c89a7004444d8e8704723b6a229c8171c4e1284769814900a61cf476780ef011a085c3ec879f0f7a0c9c2328dbb01ee00e4269882d099a3b24027905d08a63b5c24991a3120208e45138e871d3e0bbc0f285d11b9604a2229ccb10b4e05f42298d8889a73b4c04b8ed909a61b7c2c484111dad134e397874d1c4a134a40bc14900a61cf476780ef011a085c71387d90f421f9c2328dbb012e145c399883906711f662328dbb11ca3afa39ec73d08ca36ec0db884f1d763afc2448e2711ca45bc3ec84bd1da61e8c40c84cd1d920f5c2508097027a3f242ca8ed70f3e1e440be92f71a951f660a484891c4e04a40138ed9034e4b346c4473d8912389c343c1490252009c76181c30d0d08de00b8237136a1c441a24687834a031c6c44489829242aa188c273197232ec18844538196352a227c3f7144d0ec61158ad0812f071404b40c982da36ea057d1ab2605027e0b78d4a812f393c04ac1b7076231845f788cf1be2065c76c93291d9e222404f80c9009635cc3ec8cad09123b5c5f9909f115a06f44818d4b0f661edc7448817228a02bc22784530d0e025c04a939b0d3e21aa244c1b70762318424481771a9512261d88df1036e31845f781971db205d46dd8d731d7e233c9948ecf1112027c064804b0fb2122476d890320ba1e7c007836b110512261d88df1036e31845f781971db205d46dd80f51d7e1cf49948ecf120e243c7698a9f09120b8c1788e87235200c4970490f82b216943a3933a920f1cf40db83b117de31846f881971db24ca4767809f01921f6407a91b90f361ecc0de85870b363b4c0ac874715764f6476491ef1d89240e10f88fd852e3a7a456c3b1036e465c5f7473d836e0ec463088cf115a3aec0db83b118c22fbc4678df1032e3b649948ecf1112027c064805100961f648cb8bf31a963b5c0ba852d1b761cf475f8a670f3e1e448df905d1d0e14cc92e825b2529233e01c80371b7605cc6a548ad876237c40cb8ed9036e2fbc630809f01921f649948ecf1112012c6b9909f11330a5c299488987c20f541ed8ed31d923b14428c4b921fd0ec61d88ed9033606446c48e27036e195e08182b50cad0ec61d881b7056a0e32276cc3109da32f22d3c5a707de172241cc2ed1d7d20b61ee83d71d8a3b241c991768763040c713818d1b1203ec6dd8107020a03cc013802f105a3b4c65880c7010a02040728ecf0b360f8409684a1099e4abc7de8ed7153e15441d88a170dbd20b63b1882c81930324063482d829a3b640c890ab1c4d1f6609a813b1be211946dd477598824a54616463f8b2a3d6231ec59b1dd9142e2c985911dcd0d4e3ba87d90f8a1164348850b06a611ac05c8d8086a71f643e2863f06a602e421b43538fb21f1431f863d0a16300428084df08b216144168353122225a44b1832f12c920b602b84349043014c60347d98f8a18dc2a887d8901b154433047c588b21a4450741c7838e22223e1cc8f24c21d3a3dfc49309ed1dfe7d781cf1fda4ec23bcc49500111d763548fe08e730fe43e0808c8e3f361c18d8d6e8cfb049433e471b87de502229cc5391ff11c4e0c68e2c8df30b4c5ec46f58a8e2aaa379c11b0d8d1b9e2a885bc8dcb391c75b819b0cae361a36fc4810d9f234417c46b79366359233cc9e506d60d9c504456b838a120217ccac90ad629fc17c8b0b106a19e41b592308cf32da42b7856b163644a49a6456b85f2448458542f985f22ddc564869d12ee48c217cc2f90ad629fc4c3833f057a37cc0e189b30d6e1d44163867885f30d1c17c456ba68e0dd416782e316360d9c38945218e5e15aa1e4c521079116ee2a885ba8d7f158c1ba836705ea0c8c4458f9a8cf33dac33c45078a0a141c69646bd8702) (ReplayFast.packedGroup 6 0x8400f8023004a11fc4b941c19fae0dc421a81c12232256c4df856d0a9e26ba21ac0570042007c011802500a210d44b9437186e21a740e0853f00a2006c02b8053087605c46ee835f1e6e33c41be8ca50e4a1da444e90251f2a134c24084ab063611d2269c96d127214945d2896888770144029862d139a301c1bc843a86e3014402981c5180e0574316855311e6273423f86c1113a3e541bc8939122241ec191815b117a23ac1b8897a8957014400d805700a645347044485885e2192240c0510036015c02a8eb108663aca23fc05100ae401400d80531806064c2198e08824f1e943c491d5024d11d677584331dc9114e1b3811088930154028941c8877008400f90b488731604906858287f7015c02986eb1ad10f2e49f815b12290f261ba915485e3216428b42e58d2a4f0a16dc72d17d10b26164899709ce25fa164c1b309c22692134c69f08e9095623c87550e5e285a10fc1851712062210cd3e31e3907ee24287f083f3164c44b41ad802e24ac24c413b87ca0b92094c36913b504463bd8a7906ea04a4088824f0ef629e434e8375006a43b44f6412da3a250241f780bd238e23ec36884388223044454984810ef629e4809890906ea158c35390ed13da3f440ae847e82531dec53c90ed098a27b4127869d006904462b78111113a41d45424111a2a629a2086c14101b2101a078c255018d02ce38784690e4a0b341e440b18a72130c77840ab85ae340204cc60b09be482204bc269242501d619f88e302da442a031c2db061500c62e185bf09ae4b6200dcd910036360c031816f0062362c029837d1e6d018e00d8d8300c605b46bb80991a5600c46c580551b0e01d417182ff0162361203aca1900c734ac00d8d830062362c02a8d8700a635bc01180751ac204cc0558d8500c6025c0fc82c904b60434078409780a635bc02a8d871ac202ac6c2801b1b0600c46c5802300ea0b8c007879f0f22025c0fd825b0166043606a810c812f35840298d6f05c6003c3cf80551b0e02ac6c280311b1604cc00d8d8300ae366c08a85e11b52087c1ec8a3d0219018e695801b1b0600c46c5806305c6025c131810d8702010a031c0531ade01546c380ab1b0a018c164409780ae366c6cb80531ade34ac00787990f3e20143c88775012e1ae46d0409780ae366c0298d6f026603d42db91ef00ae366c1e980311b1601546c3809708c236a425085f1079502ae132898280c7365c0298d6f026603d400d8d830062362c02b8d9b004601d403b85d100c636140fc8095092e12546d28da10b661d1c34b40959762044a00dc0571b36014c6b7802300ea04d400d80951b0a07e4164825b0ba202ac6958d7101e2365c1c7879500ae366c6cb83d304b6014c6b78135022a220a078c0571b3601546c381150bc236a410f83d9110502ae00d80951b0a01d401180bd03f102560298d6f026a015c6cd80551b0e00ec10c80ab1b2e03c40868d61012a1e7c20a88b51b3904360298d6f02e604b2078c0551b0e006c0298d6f1a5609944c18a191ac102ae02a8d870432014c6b7813500ae366c08a83d3015634ac6b88265110502ae05580f11ac102ae02a8d87043200ec0298d6f026a015c6cd80950f3e22d40868d9c8037015c6cd80531ade02ac6b0801b1ae204445fc410d88320432088c4150832365c086c6ed1b49006e17180531ade02ac6b0800f0f3e20043c8879b007204d40db80571b3601546c38025022a37546d4810d1b0a04443c091a91b2e0e3c89e80551b0e086c02180311b16015c6cd802300ea07ec8a0825b1a561dd400d93350e8e3682088c0571b3600941e98110821b0b8c0298d6f01563584007879f0f7a00e409a80571b3601546c38115043239c445a905d1a5636741e984151b2d02ae17180311b1601546c382ff1b0a02ac0788d2b04ca46bc73840f180a606dc6fa40ab836e35c40b98820806301540298d6f0e3e043409480ab00623582055c0531ade02ac0bc8173025a360a055cd2b006e043402b8d9b004a04ec05581ad07b20f4c6d48d9723524b746c285d101e106b6094805500a61c7c6c3821d1ade04dc08a92b4827704a4086805500a61c7c6b7813702da35dc07c81270f5a1f9c7e2813a825306b40948d60835b0b8c50c413b8342010c1bf8d94825b062c6bb410d80a635bc02b8d9b00e601dc25084a9095636846d38fa1021904a61768d90821b014c6b780571b3612a46d084a100aa1c7c6c3821d026e01cc03b810d0fca144c3998336822346a46cb410d80ae366c6ce83d500aa014c38f88a71ade12ac6d384a91b42361c10e8137022a22d482e8d830b5a248c224891081e301546c3821900a635bc09b871f01e2358450c82e303ca1ee43f0833281e30bbc018c3fb17b9006e10b80310436362c02183f701e2006a018c3d71b0604ec0558037022a087482e87810f3e3a2408684951b2e00c46c282ef23420442018c2390bc246a401891bb1105043608a80ab1b0604ec01b88ed0f01027e10e831b16bd025e24a84971b4236940ac87470b624cea04ac2f1001d018e13282f100c5010e04b80951c9e04346f880431c4e318c0d180e11db21fa404f817b01934c3c2c0409f9b760254727810d008637c471381a11d860df475d80f91d7e0bb4064809f23e9032604a8e4f021a010c6318df11c4e0684761837d1d760c6c47e409f812a)) (q (ReplayFast.packedGroup 6 0xee644988a10772414a177c04b04460bbc56b800f0f261e7c00690668a9734d469581931a7d14e616783670fa502ce2b780b28a5b15bc2b18b9c84b309640b2903a8a4b111c390855f239d11ae00b833b03ea118c92b830902ce0ab21d7c551059a11ac9e183af0172015a285c5452409092e58785470c4d0426125938281ff03fc08481808a0f0dd440e44e78d5604b2011c0231ca639442c78e5483f7161c0fd44ab81fe047201ac375006901d619f8075070d0d3629f829085eb27cc0ad8a2c85e707146f982b90576023425584e6838f141c1798b0905ea2b1c1a6866d067e0dcc51181c721ee2dbc83088a52495141e1798b0905ea2b1c1a6866d067e269a188c66b093619ca179c37922421d5c179912106f21d5c3468b3b158e29f43848577269a0dac179ca2305660bcc8cb831089ff15843b0434d94fa1c2458483670e4a19b41b982f527d20d4c5b742f585f20dd435f856314fa141c17a84ff11162dac7cc889d1f2a0d3488b8a228a0f0da48768a2289ff0bd42a544a38e061c6425141ad8b36163c70d401b803606b2096c01b025913a600d8738838f006c0e344e78036203226ac01b0d6d134e00d85068957006c33b449b80362cb2240c01b1af509ee00d827a88ff006c8564475803619c20f6c01b03d9118e00d8fa688c3006c6614459803626ca224c01b11e910ee00d92e4836b006c0da43a380360e8a21bc01b14d510b600d842c880b006c202443580361d621fdc01b12cd095e00d82568797006c4b0437180362562178c01b12a50b6e00d894e859b006c4a642c980362512162c01b12790afe00d8936856f006c98c42ad803624aa147c01b051d09f600d827c8523006c24d4277803622aa053c01b014d092600d8924840b006c7ff41f9803623620e0c01b122d057e00d82be818b006c330408d803610da03bc01b122501ce00d882480e3006c4864033803600ca02bc01b0119015600d86ee80a7317c765405198be3b32011c50b0c7a3ba2010c0211e56166c79340218b221ad200fce4d03f2392200dc01f003601447d580c4803f006c01081c500aa0144029801f08920a6c485895b056605741ba88df20f641844528022803f006c00f872300e200840e2836f00e6256c499812502b60b4412782db13a21a8444f889d0fba3e5419090f7064e212446f4023803e1c8c038876a8037014400d80550046110c038801f0e461a140b582a705360de402b869d0ece228442183ad0c164ce4114889d20963e5401081c50b0e014c0af862d0b56436403b8193055a385c3b880c282d71a746f140c580e200840e2805100a60de406286651265057e0ae8021038a070203bc1350286383a00fc021038a0144029862d003e031403b8942818b007c41a858480ef007c1ba807313461a7401a90ed118d01ce0118459004101c600f87ae8043007c0388073056e01c400f80770042266a03bc0770ada01ca010c07300e200840118277088626ac82f88a30efa3e044c0407780ee0314391807300e224747848914818b007c48c4077803e01c4039872500ee266c784897e80ef0ddc392801f00e215fc0398021004609dc221805100a604946b6807713561f1c88485430efa433203bc01f00e215fc0298377024a37fc03b8379128d01de1bb86a1113e208c029801f00e215fc02b81251c0e0edc1dd80551bda08140288d6d00e615a426f84e9018a34cc00f80710afe01cc011854308320dc2039c071003e014c4ce89a90ace248c039894b0afe04941bb83791bfd01ce491801f133a01c40af89a880e3007c039899d0aea008c200829102ba008413b816912960dd40b5807100ee09242314291803e01cc4ce85750046008413b89bb05f2118423387070522248c89182cd059623dc19f8f6902f621c429d429180e60144029890b06de248c011802104ee01cc4dd82f9003e26742ba86a1113e4e3c16582d11efe252a04fc1db131901ce00f846100e6156c2c1843a80e700840118277003e110c028805313421c844b2854f12fe157c00d85470e0e21746b385a08043008400f85828043007c36f82c900e6008c7f185631eb1007e029801f00a200840e2862c8043015c029801f09aa01cc03b82f1086a008404f91531245027e01089a9113a41d417c4021804601c403b84630ac600844238845204a3dcc82f809f0d4a21a204fc9ab12e2150c43a40218046158c02b8053003e135426f844310be167200fc01f038a160404f84df0042007c0e281b70aa6008c221920b02ba05a414882c50b46211c4228f951ee6452a162c96d06ea1a8c01a824911a5027e00f81c500ae014c36d83fb013e06dc2a98023088611d490584ff02d222a445182c50dbe1df41e54475803e07142c043cb8a8e168204fc8130b01008600f81c5013d007e011807100ee007c010846282d726ec469896f0d4100862a9801f038216040b4852d00420574028805302d6151c49f88f31fa243b446242c58796265a0b5c15d0aa6252c1ba8fd10fd60d9c46988f7058a1b7a010c05100a621b200fc1c10046008400f85ab0af205ac1fd8f7e8877015c0298f590dba3d2215bc55b0aae266a13bc07100ae01dc13b424984920adc35390a0886b15bc2b189a886e3015c02985751c223d1c2548f5484ef010423141c180a2208204fc2770045009609b809e80473f5c1b881c1038a) (q (ReplayFast.packedGroup 6 0x4fdc19480a711de28f402140fb80da3c54079814902f6370c09f817d111a35442448e2d01de04ac2508ee10ad2004474680fb125e0f441fb83ef1e3e4f8410540fb9dc23c54116823504723aa40218f1f27ee013406a83e51fcd03ce244806d012a1194075cdc31c5a3c5478e8f1b0b12124c8c087a30fee1472067c21b1d5101b60e2814919b604ac26084c3096e3c1c02784891c5a01b41fa80ef125e085c562802f005a009c079810501f6006c1d28dc31e02371c1e983a91dc204f40d3837f0086033c95d81131d1a125c11685171e363aa450b817d03fe354412d80ea819f010c1e9804f0f3e417408780cf20e1069e77d81a707090ea62448e2d012a3c740d4c37d0351069e783823b036a304463b807724b63b8478f8ea921820c5c63c406d812a3c7409584c11e0e3c4421883d50912013c25b84c30942052466d8ff908ca00bc0828dc30072069c1bf804301ba0e9478083bd0ffa0df477081cf027a01b21d2c3f126e6285c28b41a7834e3c720d4c1a91df5069e77d81a91c5904ae0a481a702550b9e11c90c0834f413c71680951e3a009c96681a71b2102563b18094839f3b8410e82270456088c1178ea91d7e3c7c74681cf1e0108660338bc31e01025620683a50292131c66d80950432354406580d701aa36447888ebf10aa16bc20b853b0b01086604a821905ce3c1a10cc3a50292465c9848d91005e034410c42e785ce3c041d283a91dc210340be81791c5a370c78a8f1b028a46b2173c3a507523b84206809502fa05e47168dc301ee3c5478d849305ce3afc8c087a31032052420a8f111bca03449908d911e3e0fcc52142e79b86016403288b11b222a8c96640959e2a0e942d38d5102f20e940be8f1b1b86124c2068e2d1b8603dc1d48ee1028a0b9c783804f07ae1e1c1138223045e3afc7468f0104de174404a42e7881a38b407b83a501ce0ea477081450292465c17381150f0e085c11589051e3d169e1d48ee11e2a05142068e2d074a05242d38f07099a4c24962802f1b8645dc78885a30b6f43fc9f045a7881a38b4049803707523b8478a85a711d24bc22d3c40d1c5a024c1d48ee1074a0524113822b08ca08bc75f8f1f0762029c7884569842e08ac02b83f71e3d0ea61d2837d1df60ea46c8840d034a38b227cc3811d7d103624483a487633c049f08a2087530e94966802705690e961d29015074a4b147308e2d031a4ff46c8422f9dc2088c11743a59cc20cdc25084bd099a3c547838143009e0f5c2328dc300720ea477083b11aa20e9408685691d7e103478d422f845e3a32206cdc31e2a0f5c66d84f927c2104420e840d1e221a6c1418d9089f3050c30e84f6874b3c541eb804f1cc2336c46a85971e3613e420b8d9108224c0c78093e10f1e1ffc1d244f99cc23c542cb8f1b11aa3b846e1814319b6010c1038227147a169c994879f27c2469c71643b188ca12f478a84cd1e0e398419b83b10b2e465c78d8d9102ee1c4a1d8cdc31e2a0f5c7308143094215a478d83b1083e4f821d8cfbd01ee05dc71643a9875221ec71643a9a0e6119443d8180866f034c06690711aa10b9e1f081fd043345dc78842079b223984770818d0f9a08647168103256e3c547308043006e089c06c8bcf1e0e23a42f641e3827212a47808f1f07b200dc02581e31d7e0b9c1d485fd0ff6200c4028f190be21864754820700d90b9e0258f1f1e0212a409c81e31d7e137c1ec803705ce201441384f927ee18843bb80d307023982173c1e31d7e0f6401b8f190be2183c3088ea922ce081e14380cb1b21078e1ec803701aa08a43c0877722ce1e2c40283a90c1e3c62087cee10f7a354401b80ef19b6010c06a82270762417478f83d307ae3c0478a85b702ae0adc24682391d523a3403781e322f2174417190c111ba3db44e4872f0b99003608790c11dc20b9c6fe804b007239840a08cd7032a1f3477d828b2652010c78880d9044e17745ee82971d5214d478f918707f208e419b820718021f8400691991aa1177618d826d852e3aa2117cee119b60874113822b1d523afc78f92e704d903e687f8f06804b04dc02582230076076c2d6816d02f238b46a880f90b6a00943c08ea91d1208bc46d45b599b6035c0658f11091f17246c8411d8266012c0ed8073008605bc1108d5100de25e2009c03b07e216d473085dd19b6012c24781530a261ccc0c58e2d01fa18ac08e8ee105c6004a302ca430f99123e6e183f10b6a398409a804b03b6177466d85fb02b24b642898f1f02a21d043a2848f266612643cf81950316003c77d8e2d05c60d6456745fb9b86076c77090c1237e25f22eec0db01a63c4420a8d508b6b16b438045b39e3a16c60b681a31c590eae0b88e2c87274c346c841fd87ae0f7478383931e01073e0fe81cf07023b820fec0fb01fa0a1c1428f36839f06d478a8145064e0f740798027005e073c1d082351b8611849f081fd0ba2474c1d5443381b60f549b69197086636422d1cb59234d0e961c783d3074911c6130847080ef08d403b45a187ea16dc38045958b5e17222c9c72d0e62144a2bbc6050a1d0e660e7929883ab0e4c2fc8413253217ec0ea8399094915a641587be840b08f4102443b87ea46da117c22f00ed07461f881b525c228cc11c81d10876350a2b3c1330072012c1eb8ba6882f105c07144d38e5e005c19f84d30e99) (ReplayFast.packedGroup 6 0x125c78083f10e02145c039804901ba070475f407387e2055c036917501c2015c02a8a988093004c6e180c91e36125c78083f10e0212840ab8517004a3c440368dfd01ea04cc01c92f51e0e0f540248bdd16be1eac039822e8093009478892f51e0e0f540098dc301923c6c24b8f0107e2055c2bb851700da37f4073816f1aa20124746811d0bf501261ea83f100da37f40098dc3026600e402580770086012477d83190a6a3b843a38f1e80930df40368dfd0026370c0998ee1045e17740248d9081cf055c009806d1bfa38b40c3819f01ce0a3c02a81a71b22177477040c9804a3c440368dfd0026370c0998039009605c40be8e2d1aa2068c0cf81a101ae3c746c88efb25ea0dfc1be8f0700863b841ea822720ba08643d584a10bba2f72039c06d1bfa004c6e181330072012c039874700863c7c06e83e31e9d00c6171806d1bfa004c6e181330072012c77090c100ee010c06e822720ba4bfc1f18f0103a23c7a012c3f5004a38b40368dfd19b60612012c01902de354401283f501de055c02b821700da37f40098dc3026600e49868d9122ea032c0d5930309723bec3c78f0706fa1e748e2800f05ce3c7a012c5a100334ca401840138026064400980191e2203bc0368dfd02ba068c0cf8f1d1b2216bc06440198032110c012801302f603f42d681791392109200cc01302f6043478a83e11aa2035c78d84431bca06a471692d10f1e421c0368dfd1e2a04e400981c505f23f2424880191e01033e1458297019e010a012c01302da01b46fe8e2d03fe38b40a18f01004a3c541ee806d1bfa04e425080130292161c2d48f1b092213dc08688291aa23a240954149829238b207ec0130322024e78e806d034637f2012c1431e0200941f58f07071e0fe478f83f51e2214141e8801302da38b425081791aa2024c969878f10121ffc1df83a719960af47b54025802605b471681431e0200f4250806d1bfa012c66d81791aa2068c78e85ad0afa03f42da8ee1004a4b4409b8e8d0f1e1e1403b82270085050e009806d1bfa050c0b68e2d039e16b40ffc1a31e39073e66d801302860fc40bd8f1b02da053c0368dfd1eda11ec2bb85b302f212cc0e7802f072a413429d801705fa174c0da827300de48020e7c17907e205ec9b989bd0e22357c99985cd056e100c00d414380da050c78e80130b6237f20d4c16d002506460b68e2c8293004c0368dfd02ba067c0a48d90830b067c2474143802605b4716810d1aa200dc0368dfd1e2a04e4025819f0342364477d8143030a16bc0958f1105161e3c06b82970086033c3c241858026052607080c982f61fa4064414399b60f441f085951e2104ae04985af25a63c42087c16f1c5904360bc801281fb0f741e98f1509723c1a07dd329025503e687f8f00806301b43e6401380da37f473080130255006678a806d1bfa128425480f88027004c78a806d1bfa398409a804b01fa05d478d859702e6354401b80d3032a1f3477d932905163c4402183e1021a3b848d28e8d00de2f8a009ce6100da37f409580311e020fc407d810f0b563c4473083370b4a054c0368dfd026a012c66d817301fa17046a8821f006e0b8c0a1862b0a263b84117873300262e4c2c992251e3e3ebc1f18ea90f061f9c00c401387e2054c289801700da37f466d85d305fa46747468f0707aa004a0a1c0fb01fa01b425d8579073645743e640319cc201b46fe81a901f6043c2d58f110b4a0f6c01e8e61066e161c0368dfd026a012c66d8d51030a087c07e8017032a1f3477d828b0086043477082fb0062469478f806f0452220a087c06d1bfa39840a1814905f227040a980fb00da37f473081350096336c0c88f1101b6073c37086e90966143c4e483d107d60fe47808f071e3e1d2c01e838f021e3a3411290f91259073e0a482f91382336c0e78ee10a7a1d0418141cf9cc20644788814905f227040a9806d1bfa04d402581cf0aee1cfc04283f107d63c7c7808f07045600f421987cd21aa06120e7c1911e22052417c89c102a601b46fe8e61026a012c66d81cf0a1e27241f583f91e023c1c78f85d3007a08ac00b8433043d073e73081911e22036c0a482f91382054c07d806d1bfa04d40258cdb097214140c58f071c5a0f540b98d51043e00dc00b84070ba6181475f419182920be44e088d102a603ec0368dfd1cc204d466d83f50a1e15dc25981ff1dc206440a982e3002e0bf41d1804311fe0364365414982a603ec7308cdb02923c6c2cc8f1107ea143c2bb85170966073c0ffc53d0605073e0a98e6102923c6c2cc8f1107ea15dc28b81cf1aa2061410f9329002e0e8c10341cf80da37f473081a982e604aa0c8d04d01fa04aa0a4ce6100da37f40a1c1750257062c716410f8a7a469207dc06d1bfa39840cb8f1c81e70cdc73040958286036c7e988d11ad501b60368e61012a3c749f181910cae38b2075c72f1b863c549f084931e3603ac1f38fe11c4a4032075cf1d1e0e10c42088f1080db11940e2806d1e2a370c09f80f31e220f8404a8f1d0b1e04ac2508fc910523a240758e2d02de4c346a893031b2103ae78a8dc3027e128478883e11e3a163c7e488291d120574075817d25ee3542079c0f3091238b409584a100da3c540a480951e3a05ec0be8dc31aa204fc07b8ac5020a104478093e1234e06a41ee91a30f3e3b840e7830b01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x448908013001207141c08031001207145308563057a0d7c41a80bb02ba297c2a18da280630dac4fc835f106a05b40b889f70a8600c2008c013001207140768381036e0a9c008801705720af415980bb009201cc1b489f900ce27ca039cab11556019e7dc881c8093215c1ba8aab0d3a158c12585470e0e0b0455690111572182c2409208802300440098009038a03b41bf81bf009205ec0b682b31fca019c79b8f310fd20404036c5430cf10126004801307020dfc15980671dc6371417680258252295a008c38100920acc2448013004a00241c0837f0022019e1ba89ef06d6295a008cfeb1c623b8c6e2801101ee0bb48fa925d043a3ab2031c69900e23edc7bb40319b9e0bb4779402586fe0092008cdc51dc63a440088e3080130024232816d07020dfc01882871e6d00c66838d22801301cc1c0837f06ee0024471802500263b8c6a48e011a4609fc143807720763654748816f1aaa4d8c06582ee804b12240314009801206fc0e082b906ee01cc076838106fe004c771813d05da019c0128111009238040188a6703ae1e8431787e71e6a08ac19c40259dc6338c31c8711004a02c41f8835100621dfc2f5406786ee0e041bf8ee300260ae4159800900e607140db89cf0d8e3a447f28b9f0ac64c9c3f088a30f361ec44728a67036100260df81c105720ddc03980ed07020dfc04a806d07e20d4422480131dc63ca47908f23027a0cac176804f0012125c798817102fa38c40338d548013045c0048092812b06fc15c837700e60714076838106fe06d40538205120a004c7718c491e5a3ca47908f2306560bb40d98779022e024e6aa879f02fa20043378f3080e701cc0498381062e36f2039cdb906fe371403984891b5a06941438d6081270dfc6e2407785664972039c37f1b8a36ac1c08990806300c4700406d9dc63cb439a8f3480c70d7416f8ac4809311940318ac480630c6c75640258c721d4200cc0bd04e626e42fa83ef02bd003e00780f30027003c0368dfd00263644065819f021e3542009d30d232e003c0098cdb1aa2061c06b80d51e22105c75f400f8032003c0188de511aa00946c8806d1bfa067c1d54031804a01b43e68049004a36440368dfd0026370c07a81330226067c3cf8e2d0f224c0c018404980323c540098dc327c2124c2088f1a804b003c2c380191e2a336c01283d107c217247884025801e00640128f0700923c4446a80e100323c540368dfd0952004c6e192cd232e023c6a883b100e601dc10b822f02aa015a03bc039265a4bc2039c06d1bfa004c6e180f5026600e402583f31e3e14d475f838105160a1c11784bf1df5012600c8f1500da37f42c3801319b6465c2e48d5107de0fdc9f081e2804b003c00c806d1bfa009473080fb11a90096007858719b603848cb930d259a1fa46a88e2d014200941f485c8804b003c00c8cdb1e223794012875d083a1292012c01900da37f40098dc302664f842d1400f80323c540398f070026370c007802509263c6c0368dfd00ee39843e681951df60a2c02180490ace15440d9407780323c540098dc3001e00942498f1b075601cc78380191e2a004c6e1800f004a124c78d93e100da37f404985a90366159c0d0822f06fa3bea039c0191e2a004c6e1800f004a124c78d93e100da37f4208841f1e2235441f08073012a16a478e81a31c5a01dc3c79303072501de00c8f1500da37f40098dc3026600e43d49087265a2f7403b84fa812b003c0368dfd0026370c00c8f1500e600949f084931e36104478883e1083e35440998fc902e220a49828e2c80e7004c00c802527c23c546e184931e3610447888e610aa21b7c2a7809521fe1604075402580323c540368dfd0026370c07a813319b63ef408983e107ba0f941eb81fd0f323c447808f1f1e0e104c3d285f917ba0754754831d06363bec770829509361f32007c0191e2a01b46fe80131b8603d4099804b094212a4783807302261e7c00792a501f1003e0368dfd0026370c07a813300e6044c3d1881900323c542548f070942336c03584fd0e660094730800f1dc24fdc113821d07da3afc7548fcd0bd209fc2ff400f842e003c78f822909f1003e0aa806d1bfa004c6e180f502660fb41e3828f001d01de1958ee10702010c10d822904423aa478f83991d1901ce00c8f1500da37f42548f070942004c2db4025836e01b46fe87cd032a033c77d4019801a009473083370b0e01b46fe80131b8604cc01c804b0f9a065477d828b0086012484f80251cc201b46fe818b1c5a006478881971e3a0f541ed8f0710a23c02024c21b04d900c60b78d50804b0714006400f9b2202bc6a8400d801a0094788806d1bfa004c6e180f50266012c00780491c5a067c0d08d911df60dfc1be829700863b84754853301ba0c6c3c3811317920f44018879e8093003c0b78d5100da37f40098dc301ea04cc00680af0725003e00680251e2201b43e6806d1bfa004c6e18e6101b603d4099804b02261e7c3cd81950f9e1ecc77d81bd05160a5c0218ea9043620ec22682ae801b00940368dfd0026012473087cd0316065c0ca8e2d1e3a3bec0398f9d01be12e40c48f0701020a2c0218e611e2201b46fe80131b8604cc01c804b019e14d445a8f1f0f3e1eac487800d001d01ce0368dfd1cc21f340c590d51c5901260ab80251e22004c6e180c91e36) (ReplayFast.packedGroup 6 0x70c02b8351008e019c64083f11b6a022c7d9804a813708c476a835f261a037a025c1d71e523cd46e2804b0265022e2f28d27035e06845a3810b17661262037c1c300de055c047808b0682145a047c481197d01be11c815700121b141be833f06764484021814f01c2015c1a883f12012091c07e8e37049603ac41f830f090e1bdc16c809b018e01bc04781910f9633aa075ce37189603ac13c912f00524b32125c17b02f235e2123cc8117ca3ebc460817b1af1053e19d8157001208e41be829b03860d44804814f17c908e611f81c3018105467f0815109b908be5fa93290a9108b66a391248457005c15e8f6b1be6055c2bb84d48353157c0d4422582ba412210dc33f004906760ce828883ff284c0ff8110843309dc1da421788462c3a109d2071415082e0c084190305081e6d0859b1b3908160ad8012836317140d84099888202642cf41ff864622741b385231fe63e620dbc36b0221014610e805080f701ec58f8143048d01ee89081ff00f604441b5835f106a05745c681b715da2d9a0ffc7d1146d01ee2b5912102222a3456d8c6b06ee07fc03d824e83ff4fa41b5824683fb158c8b841a1924e068469341e390f6292c15a41d79dc6491470041d58a86151c0e341d181060ae49d041cf8932134429785ea833f48fc1fd419583221a145048a05247a280a0a7c11f004a053c2828054829f05ec0bc8f6d0849047e0e2811e824338f470a819f1b4d047e0a7817902f635e428740fb82021452035c06b05da18c427a8a9a81f31cec03040c187f2056402b40af85be00ca030c111015e018452d40af822202bc52b80c1110229ba060c111015e295c38c86fd06ee4f6c53892390dbe06cc2a38563152e44dc42e844b14ee1a0439b40af82221c6437e815b015e0dd49ed8a71247229842a38563226e11cc346844323a2364a057c11102b62974088883114e2138c0ad8a590ae23f7444f889d1046412c393940714ca0cb46c9404181f627d405789ff024227c47ee889f104621044f9804113f20d4c50080fb13ea138c44387270c160c144fe40af815e030407c80fb13ea048480c889d20961a1402089f9023e27bc90982f313b5047e1a680ae818303ec4fa8a010e3a1bf434280af0a7e1a7409092470182004c14880f8818303040e480fb13ea048480c889f1082208c500804113f227cc418888726d644544fb860b064e047c0e2818b26e2059c16a40c19402048405780c113e5048607d89f50ae227c207dc0af008227e491c80f993ee15144f940af81f227fc342804113f202bc4fa923913ee40ac4f840af81f227fc4f88fdd113a412c057923681f3010426289f8815f1c1c4f94041839e02bc4f786bf13b6005c1ba80f9008227dc2c389f10792227c44e881f10823e54825812103aa07244ff868f13e61c1c32c8ba502ba059c0b1835505b61b5c36986370a52280207cc55f13e102be05789f5008248344fb404193e603e44ff85570a8641d41c5880f113a1c64390876d140227f43488765008227c41d983fd087a110c92440f98a86270c4f840af815e27dc13a89f0815f075c4ff855b0e4622bc45981cf13e61c1c27088b703a203e442e80fb0b3a0d2441183a10a2206543b59137015e212c33d8a0083af1fe44f941d5961e27ca0e8cfdd11461df444e904b113e207c2ad87070a8e481c7c083490d02110c1d0840121c5073e2a389f2826f05ec0b6853a80a73d7431f8f5080a3012c09b8bea803f007c028859100a506de2ae8559171906d60a685ce8363119c3858b0080fb01f442641ab86820d0c16641a9888e09c203ec1df0d161c341218365059e1fbc3f68c890f921f547c287d704d601f417b83df044e381206bc0d71e763f5479c41a7a6c2402410983c4834b0f4c579419d833a0b0c73f419d835e06746f341a387ee03bc02b4191849e28440ad89fe8317232c16d41878836102c1414185802a1dda028c0511c99055608c818082930ddc1ba8aaa826704cc29a413996222a0c1b28a2a825704e4095414386d2003a095cae502922bbc095856f0aea2b7c91c8ad48257055456f93c50256050c0e4815d12ae2aca0aac35315e21c641c58aca82931a140a48adf0ade2b2c24f8ac282931a748768143039200d4559412b82862acc095813915ca15347ed82a515861a8c56a8375084222747ca8149038a4d120a4c37502722b9442581c906d250943a188f914c62bc42f98aee828704e41628ae4827304e45598ac302862b7c2a190a31386212c99f8aee828704e455985871f4504e656186a3006a43b40e4412b8e0e2b2a094ce351ce50476045808315b2015c21b8e2a822f046c02b4113867a0cec02b40dd82da0372087c61b0d0504362938642820310b436240fd8452086c75c40fb9122227c7be40f99036207c7b988911ef903de355885281e7096c92e40ed8cc60a7a075d1970535039e04186b081bf3fb415040dd82ea07b206dc4831a2500860108e650e2a399a06bcf3b0926196a067cd291a62064c69c40cb81ba03546ac40c98a96098c02140af8dfa0ba444f40a785ea281204ac5c50e120b3c23386d90a71018e05e80628127153c23540858d2a0eba03bc13f0f7d01ce1bd86bc80cf08b43bf4047810a011a012c0250709012601384c880631c7c6c5402580120e1a009c02506d60d9c4f7401187821362004c0110fa2)) (q (ReplayFast.packedGroup 6 0x241bc828d05020a2c00988cb0c5a301c0bb8173280209bc34a800a8003007c007837b0012004472182eb044600846d98001004e379c07a91f500470a146b14001801200441bd801f0046019403480011a7e39dc1f083dd1cea10547354027803e0024008837b0042008c0328069000234fc07483d1029a4ab402b8049047a39d41f18e8080430024008837b003e008c0328069000234fc010817305163fac6034021801200441bd84f30042358c0134021801200441bd801f0046019403480011a7e03a402f83d1001e390c175803b258a051c02b823d1d0201bc1ec84c11cdd00067218223001e0bac13280010fc20ccc19c815b0041008e004801106f6008c18384f3009a11946b1404d8046009e0088009001e0dec1838e4309e6391c00f822305d6009c19984651bd5009e0e591e70fbd008e00f800f0012004472182eb05660dec1b782a70046276c0108725068e081401782bd13d61a140e6860b0ea20dec00482bb05720a142408ef11ac5008e011800f06d200240088e4304ce0acc1458d8301a20de41538013057a3eb434e8af706ad008e00783690012004472182651a7e099c00f82eb044600ec159837b06de0a9c1bc801311ce1c9401182bd1f5a0a140e68d630c16119464a806e804705dc0bf8e1f0d8636ca008c2b3004e013402d801106f20a2c00f837b06de002415382bd05720a140114011850a004202dc07506f60c1c0268027003e003c004828b00b60704232817307a2017203ac37b2809017608a8223007605043c080010a95008e08a8223001e0bac01d814100261c940118ae30f0a32f42b187f5040a0db453b82671f1e16640b54023822a057401186e51d161d8c0818eb5179e0f5c7584023801e004c39282eb02820c4c02e81bd264e158c44e8f95004628341aa89eb0ca601d2011c00f05d6008c53b826700eb11340b5405d84460bac3d987b50f721f8c0f28339242e08147d64011809a007c007802705660dbc00483790516045402d8a7b180e11940c081830a7e01741e881c1029a15447f2841900221e3202ec22305d600ec0a08ae3197a1abc2b182671f1d016e145837b00120c1c2328c0680230634008404d851600246d78bf9019a00ca024c009041500ce5ff828d050214aa000c7b91d120bac13280010159009e00f800f06f60a14741804d057a0a2c0138d85032601246f48089028e05346db80331d2e00e41768103202a066c5e88e991d36133c5e7860919d233e2019c0331b0901260c98de9215600ce0c68e20805f32640884027819a0a2c6c24023801e00ec175822306da1fd43f187bb0f0a0ce40f4917907a21ccc30f85d10c9613cc75c4021801e390c175836d0fea1eec8bc84f31c8d007e1bd80091cae009c00f828b1b16063471492bd06f63bbc0048e570042007c01380231a9a0a2c6c58177019a3bcc2cb81bd0f6a421c081901508ca2f3c2508dbd1dca0f5c03b402386f633240048e570046161c013801f0ec628ec77785971de6105c6c5818d164a38a200fce571dea066c00f402785160782011c37b0012395c0698021037a1ecc744828b2606362a010ca2f08ca34ea00fc28b1b1500461038d82800f01d4397835f02ca3b54012816103f20d040478055002200ca001c081052e0a1c8cb88c9000601741cb80071d82354c1c88ef8800f232404082970042001c56280a0800f23242328081052e0a4c01080a309be0a1c8cb8003005e00b40138103020a041c06392cd06c6020c07282150b7604a43988857003e166c0118bbf1a7a001c3af801b01e5008605184df01020a1c8cb88c900b6017443d814b056a4914232802f005a009c0828293052e498406392cd06c61cc4072847d0b7604a496f802110ae007c2cd81ad1a7a387404e8d4e804300b466e8ec11aa638bc7338021009211c411b8e8e8147028c0408287232e2324001805d009e032c2658ed11ab6037c72c8e9481bf2324027805d000602048cb82870146032c2658ed11ab6497412d87ca81973b1c6ab87cb04b6098492e8e928147020414391971192013c00b80a319e602c47a140a39192000c02e84cb1da2356c1c88f1281430a1c1c14081809e013475791970102032c966802b0142028c0048e37053a47e43ae82a3084d032e0268e4501023aac065804d232e3514001805d21ae3a743e582631d4d032e0c78e22810301341458e9d232e351446480cb1c46435404090aa819701746728263009a3a9a02cc04d009e17dc061400780b2016c02f8d3d1c9a0d6c0038e408137212c3ad406f9cae39dc5e88e8080cf03545f0400d800a011c0124005823e070c6df806700de0de40e28009008e055c006800502fa0b1c2d0870104fa03ec1f88a4d0a6e15fc1b0804b017a18d409c4005838a003400480431b7e1ccc037811f008e168438083d107f20fc46e380051dd63bdc7148d4d04521ab404e40058086032c113809b05da04f419c87e10fca1e6c82e80052501026e0218dad19be0274697408b940e0d9c4f1406f82e207140b78d790e01019e023815709d22a3a023c1c502ae011c1fa80ef00aa415c02b404b8afe0d845a3404780de136c19f800d02ae0024021806f023e08e41be8327008e0a6c71b80e10682015c08683f11b8e03ac025883f06ee004a023c06f22de1d043a281570012010c08f82390d8a0df419382310136) (ReplayFast.packedGroup 6 0x257c48f40cd819a036c88e406589ae15fa005c0650015036e115800a81a70af400540d18d560652028c05100150336269800a81971f1400540c59326002a060c353001502ee3558c1e8167094400540b188aa002a057c669001502b635589d6814b116400540a3907a002a050c46d0015027621a800a812b4144005408f857e002a046c6ab2369022645d800a810f1aac7dd40838d4e002a040c691001501de22e800a80eb115c005406f8d8a002a035ca4f1e8101a62c0891a80cb096415e8389004a070c0df8459008e0c44124810127023d5c7c1839f05ba02ba02fc3470409016e11d80e680a30af4832404d847e0302001c0030d2500fe04386f28073073c0e9403181c603c2017c2cd0061002e05d802f00722a0c005856f005e454c22f889d1622412c3e88f7b145500e6005802f00720be42b69121162100e601782f322420c0201bc69503de067a018c1c50ee6114401d400b806e002c0184037817600e4092872b006e3ecc05d802f16222cfc1688863113e1f74190832700b900e601c802f16c900de05d8fb3005e2c4417c9327006e227201cc031017648e401782f9264e0ddc44e800b162200de7c68bae8063071c017c031005e151c383856306ea1afc2b6865901761c9416891730c9e1934233887302ba00dc548920b151500de01780bb0062158c383854706ea19648b9864d10e6057439282d10c9e119c32e856d006e445c51f920b146900de3448b9124162e82018c0bb005e161c01880370a5a00bc2a387070e4a0ddc8b98f09227500de0058031805e151c2c387071f66158c3928f09226e2c9c346868914222ccc88b812c805f00bc05d804d00b500be02d8467007e00c438380370a8a0bcc548802f00a22c9a017c367005e233201bc037006202ec02d8039007e344c02f832f09be07142c286e680bf0bcc548405d838a00ea01bc03100b602ec0928039006e07142a8803b248a37e201bc0bb016600fc02d8037164e00c41b58a3f038a447a02dc0bb007200fc5c580310a8a344c234820f049e02cc1798a8a807f002c01f404d9102093a01fc0391f66013458e846701b600c405d87250e0e455c44f88230c66093c1798a770e5200fc06191011665013605d8707009a1fb483088a510c6016c23389550caa2c0202dc0391691013601880bb038a00e487b804d0fb622744318b4905a21c940928321064e00ea026c0bb0e4a00e43a9804d21da28d2026c2d10e0e119c0928c3910ed00e601c84af017500e601c9121007200c491c80bb1522013412787d1198a28fa028ca91001e0dac89c404d80620714024c5010ee606ac01dc38d0002009201cc0bb006248e41bb8335164e44d45488b4f06ce218c44e8f9521ee0d3c1128a3e806f0d9c3b7403180722cbc018870715d2197401b4039906a2e7457480310e4a09045a940318a8a2e7441a8ae900620dbc59782d11f3e00de8768a4680670cfc438813718e900c62a28b9d080214fc0188b2f21da291c1b4940711163dcc7c98033171e1e9c77e40339fba2d4a018c16904f500be39182cf0da9009e0ef8094804704740d14021868608ec0008009057643840e080c5011a1b8c37583f70e91007e0c586c6802b1b7c8e6836903f500460db802e80170a440b4911904ad00061458011022a00040058285003e003c1bd80090566119401081dd002a31c464e8c1d1a22033410e8030804305347fc8bcd00410056000823506f60acc00584650402174415e8011050a007c00480231b6636e46e6818d033608746d68dd12156405426684cf011212846e4860907ae33a43248dd30be21cd400a885b0c51008e004800b08ca007c0ee8011057a0acc14682810046000411a837b04020de408a82850072009c73b8eb5031a066c10e8e391eb242ac80a84cd099e02242508f450c1233a43248f5b07b20612013c00f05da00e423281dd022a2f440138031043a29ec3728eb9202a133c2ed85df014900c6176803100d613c427586ca806300e4276909e804f00e40ee8e4700de08742f08e6b14a20f746184023819a03446d7852b1ce90046000800b050a08d400f800f06f600246c18bff0566361c0a0821d06f211941008d6105da008c6d080111b5e00cc5fc4023829a02c45e6871100c100860169336802300e408a8bd11b5217846cb83dd092a30c2005c2b30016002400f8deb001e0dec15d82bd06f20a341408285051600440108027004634fc7238d83002608741718333263e1f82013cdaf1bd6064c69580311b0e00dc009821d05c60ccc15480510fbe161c3c481271f7608341db8d9a804336bc08a8deb1bce35bc69a8c3d1bde087431686030042161c2d581bd1c1e1edc95284091c05008661e8fbb1c1210241e98e0280230024005828b1b5e045414282bb003e37ac000823506f600446b78d351bde383401b821d0bde0f441f083e307b6015c7078bd91c06054c2f0871680230024005828b1b5e04541428379057a0aec00f8deb000208d4007837b0022008c69f8e471b06004c01b8c27043a0b8c53392b51b660f4408b4011822a064c69580311b0e367401b80bb0026087417192b5089a0aa2005c01f001e0dec008828d05020a14145800b006200840c980cd001230f47068c0702ee05cc709840f1b561664176846f153500860c98c3d0a550046004837b0046002e000800f06f6))) (q (q (ReplayFast.packedGroup 6 0xac0208ff5019a28c2015c6df008a001400382f90e1600cc0058001068e17441b4803f15a62cc4391888b1ee600aa01fc00106d2001c01f82f8808b0be4019800b0002001c5308a8913ce019487b40338a9e002c04e8025008a1b7c19f88cb05e200cc0f6404589ce0272005d0ed00020d1c42b86cf000e002c022892114c2010403e9424808b000417c834700163f94003803f8e16116a005c0070d1200041a3885705f21c2c36f872f08f217442e28017000a0cfc202852111960b2c7cf80410e4a492c09188a1113e14fc64488790a76122c0b385d501d2182c0d340018dbe20d40038ab10e0a0004171800b10ae01b41a5400b956200040038081013a2bf45058863114232247df8088800329cc002833f1562001c2e8854f0016282c0378001001201c40ed8463007e0c1c0b390ab02e6215c02282652046033a038c0071562001419f800b14160be42e8807080df001c5588a73000a0cfc0058a0b05f21744037807180e23de417c80050d3a005c5588725000e1c143aa85c510ae048c1ab834b1142227c64485d7131a182c30684910916030c5c388790e5a181c58b82cb096a1d22038c7250e0a171468082cb02460d5c450889f191221e4245898c80df153c002869d067e001c382873303b6118c183817302da215c11783570696228412f826500f2175c4ca8d3680171c94344940923a20f2c1d084430aa60d5c0b588a1054e322404f8540800f1b7c003806f001500ae34e900b0ece00ac2b888d680df43b403780c50d3a00847f280710e12215c1a5407193ce25dc539406f80820084062869d006a2ac2005c00702562a54010845f1655001e00282f90e0e002c095869d000e2a5c29f854517320a445958977106d001e0038373165500ae58b837315a5002e00580050d3a030403782f9067e215c33a93af031607bc01580710432485423c800c80e328e456e89771641002e06082f90e0e0cfc4658005002e1d5c00382d70156002c0f780c7014e14fc34a8037031644c403884150532059405440c7888a2c1c25a800c81830cfc06081bf0075030631c863b067e02de02b81c30075029e3428123206e2b9a037c33f03ee20bc0f983070c72046c02b815f016d01b62738fe480d73e4c29c406583621fb2027c71b0175012e3cb89de808f01b47f24039802203e40094025804a011a006c00d0071011e006803a807300e401d404581c60a1c6544039804a056401c804507ea03042874045804a4b640374039804a056496c933100dd00960128d7502b2009421d804725b21d043a280390eae178c0058001199a349c5f3819706b205a45a385a500c900e60128551067e0d043a2874102b2009421d804725b22a941f880450a9e02f434c807f0cce03fc2139255073a00e2022caa507e2056419f87450e82009421d853f008e4b642a78d251bb2011433384ab030205740078331106619e2022c54f02ee012c3a28741008e00042bd83610422347c0da402580421a74022833f0682056402392d9009e3e74552802506a20fc41fa8d7926ee162c05e93b10aa62a1c007889d20962c3c33f404f867e011c06380b9043d01160ac92d9064e137c26d93310786144c1f88d79017a01ac898804f0d3a31ac053804502b604ac020870503d61bfc30d9149021e090c2a981db110a0a9c12f88670052328c65b8f050a3610bc23b40458d3a03d4022888510fe21f48258f731c7e50a42a980290aca23c406840a7809e1a7426f807b014e2ae45c38b12814f01ec0ac85131af20fc4035804f25b244c405e81430392010406d80a6819b257c925404f80d60564998851307e20ac416b8641009d01ae0ac8de10a25013e96c8cd5172a011c6668159084a02e402785870b32136c1638d050e821d1419f83510bc617347a08d270dda039a027c0b923ca4b6401e8047199a056401280c70786144c1e8804300d6036402792451a4e04d484f80fd044208a49918e9a818f142402a402589b62a946bc80bd00420092002c0d31be6086c06680a5000a43ba03cc07904c6097c6a04095810210a2034c3f71c75016e6bf81a2805b020404a40258a06003a010c37900170d7c005802510f6435c039400b8016001c1af87d1071205bc6aa8043001e098c0b4817124023cc2005c02122b1001e129836f000e078c012400780160dbc0038021801200ec0168551004100b6004803b005a0ae489082530eae32fc2a885c301de061c0c4402d86be0aec890817508fe00846f0400780160ae4004912106de00947bf835f1daa1bac0b48165000e32fc034805a800f0d7c0b480090576001c86b80ea8017031c1b7802d07123b541af825301ca40f489081c3021a49741af8ed504a603c40058f7f0dd61b8c09882330f86003405681d102a208b2016c36f005a070c086810304620092081ced506be094c072d30d16c500b676a835f2242094c01640c786de456421c402d870600b49aa90d480b715fc0ce402d8706016c5b14029838a48e42a6802d06e200a406380e50b7d00b63168371005a04ba080c685088e13fa07dc4470d3e2044421843d093a167a037c0d300dd03d637e865081e704fc2d140eb86c215fc075824c81e312245258ac481df456401281e300e503ae4058bec81d329144d681c881c7201c40a80e281cf337c03740e39ec6377a070c11b0599037e1098a0481b7) (ReplayFast.packedGroup 6 0x6602087d10032114c55c401b94822ca400c8452802f000c8aa86c1111e154c2b7802916a100561938008801f056c02040099196005c0e286950012182c1d68443006e48fc18492570559002634a801705b6179c05a923f03ea03840c440038002006c07b80150b023a1400e81c30012008405d80ad00b6021c02183d107de3d647b080031e923cf4114838f003e003c1be80231aba465c0b78c2e80470354131806711061e3c27787ff094d007e05d83ef1e7a00f4004804301ee016c7b082290386021c7a48003015a3d641e88ef5028a007c6ae80d5004622e471e816d0b71007e07b805b1afe05f405e8179016a3d74007801f008d008e06a8bb4803b00ec00d8d7f01ee0d1400a8e850b0239fc00d80f7000227642c684190c8a35f40aa82b4802b006c00087550a9e2e9420081672652005400e858313b2008c01280170b96003c9e9886d00e6165c013841502e601a406b8f8908ea1be2013cd83008626642a580c91c86024411087ca804b008c00d8d7f01ee0d12011c015007500762a7800113b2163200ac54f106a006c000804f015a003c00e85550ac600547ac401d8a9e006c0568ba502da02ec200816f07de10ac34a868101ae070c04388350886154c2c1853109122e0c169801c80370004011844700360084015854f174a47440b7800f05ca10940128aff0742009c2a98860804f00840008563004d00ae00d802100461604742802780122d1c0078027017a1a6413c8273011a01fa013c009168e06fc0008447004a009c99d8052804f05f40b8817b2676357471e8dd11eb206cc079401b8002008c223801b0a9e160474290ed00420ffc6ba86250942003c01d804d004a05649388f6127b23d2430d8613034a3cf200dc0010046111c2c585730b0237042c1853109761d5441a91d10802059c007803b0096006c28f83cc804b287c1b48b0480470004011854f174a009c012858a804f153c0df81c300124c340b78043001e36742128d5901222874759848d1ea608a41c840258b0634140008573097a300c01d9197031211ec21240238b023a147a840198a7e02f434c81090046046c08c801900c60bfc0f880b680471a6405e8c13031206fc0e1800900ae479465d8fb6803b0524138400b94823e3459440058002158c002808301a6020401680a300ee01d408988cb00762b140df81a30046113c3e086f1006205ec0b68dc102410016002800700420182003c00701a6020c01680a300ee01d405280550075001e0008007001643b42b18021003a280c50a8375042d00762b183b910861a1401084471dba09a400e821706ee010200ec69d0ac6281446188bf06ea07f450d81b9037604ea005c00b067e232c00386850002158c010854703aa2e94876815d02ce281450a83750a0e06a4450889d0c163e5416d81c9095a010451481e70d521cb432f80fa8017001c0028001001643b44f0400b8ac6008410b837706ea295a003c69d0d0a00042b1802104b600d4003800b161e085c2a387f9112622541bb88430efa004c0108017067e2aa404c8aac8017000434e80350d0a158c010800515f2428c00583b910863b743058a6d067e232c0e38ba502ce0b6c5b081231555002e34e80350042001453680010a7e0cfc0ea8ba502ce002c012858301ba4d5c230400b800207545d28167067e232c34e80350042001457c84470d0a158c00580c302923f040d3400b80022be43428525095a182c0008a6d03aa2c3419f8ba502ce062a003c0010d3a00d434285630042001400380c320be1c84450889f0a1a238440888430fba14fc2a386fb0d9a2be40058edd04d20aac49d8aab0042030c30b86150002111c390856300b21a743998377003a2d6c65e831f064217c48a7401d8c16008402c80c309be00742f883bb063e0c9c5e892091281007601080c30bee10fc10180bf01da1d243978583079e3c0a003c69d006a158c01086a90e5a001c450889f113a228c40888430fba412c3be917f0d762be437d86c90d9a111c76e860b26de440c10183b3087e2aac1bb831f064a0c9c0c98d0d0e9d001e34e80350ac600848a99019103a414c36486bb11262044421869d0ac61bd400e400580021c24002868d06d600842b186bf269a1bd401086bf0ac63dec4458f730e120dac346934d000e2aa43118ab8800f008435f85631ef6222c7b9905f0186224c42188110e120dac346934d000e26c4186869d003b2aa45568101088e3b740cc843f0c160ecc804400780421afc2b1905f018602040284005800243b401080070ac20b8c002400b854e09a406940078d7e280a002c021000243b402080070d7e218c3928377113e2274420904b00162824002868501bd00165d281630a9e43b400080b1016607641648583000a1c24882809b04aa28140ff81b30071002e17082450cfd001e00080210d7e43b450140058a8e2812000c001000a001c01082f921fa2bf2000c001000a00845904005800e00040058705000a43b41048a3880170be423480050a8a1fca002c00105f2270456e8545001600144e18ac08017001c34482f900022b745308367003a2b02000c0070002002c01580330d1600fc56989210e46009c04b403f800e00ac01981df00020be403590f6806700cc000834700560b8c7f280070e1a116c020402b8dbe00cc0058001068e001c17c8045000a)) (q (ReplayFast.packedGroup 4 0x2274420904b10de48dc00a80190012005c58692390a8a191a004c0030042002c008800f0d0a004c450801d113a412c91b853f113e2104421871900120cf419d802e8033322447883151409005e58688811631005629f88430d3a1a140208aab11e215140958019155d004e1ab94290aa615bc0148aae801f002c34e8035001d0046005801d0006004444e904b10de017c00e80030016004444e904b10de227c3ee871900421a740098377002a182c30980c3002e2774194867d1492146404540178946018200ac01d0006002c0088021113a412c437889f1082004c8b0806080231c64010888f285250441ba85530ade00a457d400b803a008434e8015006a002c008886f11163dcc00b400b8d3a005401a801d00421a14001860100162cd42e2801b1142227c44e8c891086208c825886f246e142c594802924722ae42a98b0500f62eec5c38467024a124425885d904be097424286b280371a7400a80350042005e1ab8ab880171a7400a80350c02008434280030aa2139400b86751142227400588430033024c004833d0109005600e80210d3a1a140018a1306ea005c450889f113a210c3ee904b064621bc91b8111145a14fc33a801b247201ec63580190362049416881c9002a0c8200ec0210d3a1c1c37e80f50b8e2e8c88b80351459) (q (ReplayFast.packedGroup 2 0x564050400780061544001800101a6001411f808f015e07142e1804d000202e404a400580ba000e00280018002161c00380028003000c00081c5001648e400690e703560022005c001038a000c02480010aa2071400685850b79002602e8000800743b400e80210d3a000c00587190022003c00988a1113e) (ReplayFast.packedGroup 0 0x400180cb000600040e28005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31061 : (runProg 6 (evenMask 217) (s31061,get4 s31061 0) p31061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  intro h15 h62 h63 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s31061 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z916,(R Z5099 u91 91),Z916,Z916⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6102,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2660,(R (R Z7264 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z168 68),Z3860,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1157 87),(R Z5376 u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u121 Z2128 121),Z6386,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2753,(R (R Z7488 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z422 65),Z4296,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,(R Z5537 u103 103),Z1329,Z1329⟩,⟨Z2274,Z6666,Z2274,Z2274⟩,⟨(R u57 Z2949 57),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4560 u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1649 96),(R Z5779 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6943,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z5148 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1969 102),Z6174,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2681,(R (R Z7319 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z213 65),Z3884,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1179 87),Z5405,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2189,Z6462,Z2189,Z2189⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z7578 u94 94),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4343 u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1364,Z5559,Z1364,Z1364⟩,⟨(R Z2316 u61 61),(R (R Z6710 u64 64) u128 128),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 (R u57 Z3010 57) 63),(R (R Z7775 u64 64) u128 128),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u15 Z717 15),Z4604,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨(R Z2478 u64 64),(R (R Z7030 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3749,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,Z5169,Z1023,Z1023⟩,⟨Z2003,Z6238,Z2003,Z2003⟩,⟨Z2713,Z7408,Z2713,Z2713⟩⟩,⟨⟨(R u15 Z290 15),(R Z4150 u106 106),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1221,(R (R Z5457 u91 91) u103 103),Z1221,Z1221⟩,⟨Z2224,Z6518,Z2224,Z2224⟩,⟨Z2908,Z7657,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z563 4),Z4385,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1438 96),(R (R Z5714 u103 103) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2349,Z6795,Z2349,Z2349⟩,⟨Z3088,(R (R Z7822 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z797 78),Z4662,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1793,Z5970,Z1793,Z1793⟩,⟨(R Z2505 u128 128),(R Z7134 u94 94),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3800,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R Z5320 u91 91),Z1088,Z1088⟩,⟨Z2076,Z6318,Z2076,Z2076⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R (R Z7452 u64 64) u94 94) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z365 68),Z4178,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1282 u91 91),(R Z5484 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2243,(R (R Z6598 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u121 Z2933 121),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4514 u103 103) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1498 u94 94),(R Z5754 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2410 15),(R (R Z6900 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7852 u64 64) u128 128),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z885,(R Z5078 u106 106),Z885,Z885⟩,⟨(R u4 Z1836 4),Z6034,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2602,Z7193,Z2602,Z2602⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z940 u23 23),Z5107,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u102 Z1951 102),Z6118,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2665,(R (R Z7277 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z172 68),Z3868,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1162 87),Z5383,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2140,(R (R Z6400 u64 64) u128 128),Z2140,Z2140⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7522 u94 94),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4304,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u94 94),(R Z5543 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2285,Z6678,Z2285,Z2285⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7754 u94 94),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4566 u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5790,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2455,(R (R Z6981 u64 64) u128 128),Z2455,Z2455⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R Z5152 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1974 102),Z6190,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2690,(R (R Z7352 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨Z225,(R Z3915 u91 91),Z225,Z225⟩,⟨Z1195,(R (R Z5420 u91 91) u103 103),Z1195,Z1195⟩,⟨Z2198,Z6478,Z2198,Z2198⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4350 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1398,Z5563,Z1398,Z1398⟩,⟨(R Z2321 u61 61),Z6722,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z3014 57),(R (R Z7786 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4624,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1736,Z5838,Z1736,Z1736⟩,⟨Z2484,(R (R Z7036 u64 64) u128 128),Z2484,Z2484⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5175,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2039,Z6266,Z2039,Z2039⟩,⟨Z2717,Z7428,Z2717,Z2717⟩⟩,⟨⟨Z334,Z4157,Z334,Z334⟩,⟨(R u96 Z1228 96),(R (R Z5466 u91 91) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2230,(R (R Z6532 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z2914 57),(R (R Z7672 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4394,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1452,(R Z5721 u103 103),Z1452,Z1452⟩,⟨(R (R Z2370 u14 14) u38 38),Z6823,(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨(R Z3099 u128 128),(R (R Z7831 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4678,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1814 u103 103),Z5986,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7157 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3823,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,(R Z5324 u91 91),Z1098,Z1098⟩,⟨(R u57 Z2089 57),Z6334,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2740 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4270 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1294,(R Z5490 u91 91),Z1294,Z1294⟩,⟨Z2249,(R (R Z6628 u64 64) u128 128),Z2249,Z2249⟩,⟨(R u121 Z2937 121),Z7720,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4524 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u62 Z1509 62),(R Z5761 u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u15 Z2414 15),Z6908,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z890,Z5082,Z890,Z890⟩,⟨(R u68 Z1851 68),Z6050,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2609,(R (R Z7214 u64 64) u128 128),Z2609,Z2609⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z950 87),Z5111,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u102 Z1961 102),Z6142,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2670,Z7287,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z176 1),Z3876,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1166 87),Z5393,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2147,Z6422,Z2147,Z2147⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7538 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4328 u91 91) u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1340 u94 94),(R Z5547 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2291 u106 106),(R (R Z6688 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2974 121),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4576 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u1 Z1668 1),Z5803,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2461,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2461,Z2461⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z5158,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1982,Z6214,Z1982,Z1982⟩,⟨Z2697,(R (R Z7369 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R Z4130 u91 91),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R Z1208 u32 32),(R Z5424 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2215,(R (R Z6492 u64 64) u128 128),Z2215,Z2215⟩,⟨(R Z2881 u64 64),(R (R Z7617 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z546,(R Z4355 u91 91),Z546,Z546⟩,⟨Z1410,Z5569,Z1410,Z1410⟩,⟨Z2334,Z6755,Z2334,Z2334⟩,⟨(R u121 Z3039 121),(R (R Z7793 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4638,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1762 u106 106),Z5847,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2491,Z7079,Z2491,Z2491⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5183,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z2053 u38 38),Z6286,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2724 53),Z7438,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4162,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),(R Z5473 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,(R Z6554 u94 94),Z2235,Z2235⟩,⟨(R u57 Z2921 57),Z7679,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4401,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1471 u61 61),(R Z5729 u103 103),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u102 (R u78 Z2389 78) 102),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R Z3103 u128 128),(R (R Z7841 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨Z2560,(R (R Z7171 u64 64) u128 128),Z2560,Z2560⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3829,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,Z5332,Z1115,Z1115⟩,⟨(R u57 Z2097 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2744 117),Z7475,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4276 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1305,(R Z5496 u91 91),Z1305,Z1305⟩,⟨Z2256,Z6642,Z2256,Z2256⟩,⟨(R u121 Z2941 121),Z7727,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4536 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u15 Z1565 15),(R Z5765 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u63 Z2418 63),Z6917,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3317⟩,⟨⟨Z901,(R (R Z5091 u91 91) u103 103),Z901,Z901⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2623,(R (R Z7237 u64 64) u128 128),Z2623,Z2623⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z5141 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1965 102),Z6162,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2675,Z7298,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1175 87),Z5399,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2157,Z6442,Z2157,Z2157⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7565 u64 64) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4336 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1347,Z5553,Z1347,Z1347⟩,⟨Z2296,(R (R Z6698 u64 64) u128 128),Z2296,Z2296⟩,⟨(R u63 (R u57 Z3000 57) 63),(R Z7764 u94 94),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u15 Z713 15),Z4590,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1698 65),Z5817,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2469,Z7019,Z2469,Z2469⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z5165,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1990,(R (R Z6229 u64 64) u128 128),Z1990,Z1990⟩,⟨Z2706,(R (R Z7391 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4136,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5428 u91 91),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2220,Z6502,Z2220,Z2220⟩,⟨Z2898,(R (R Z7632 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z555 4),(R Z4380 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),Z5581,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2345,Z6784,Z2345,Z2345⟩,⟨(R Z3074 u64 64),(R (R Z7811 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),Z4654,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1776,Z5954,Z1776,Z1776⟩,⟨(R Z2501 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3789,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R (R Z5316 u91 91) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z2070 102),Z6302,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2729 53),(R Z7444 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4170,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z5477 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2239,Z2239⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7686 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z592 68),Z4406,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,(R Z5740 u103 103),Z1485,Z1485⟩,⟨(R u15 Z2405 15),(R (R Z6873 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u62 Z3178 62),(R (R Z7847 u64 64) u128 128),(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨(R u65 Z854 65),Z4712,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1828 4),Z6022,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2585,Z7184,Z2585,Z2585⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1126 u94 94),Z5337,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2121 121),Z6366,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2749 117),Z7483,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4290,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R (R Z5532 u103 103) u106 106),Z1316,Z1316⟩,⟨Z2266,(R (R Z6652 u64 64) u128 128),Z2266,Z2266⟩,⟨(R u121 Z2945 121),(R Z7738 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4543 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5771 u106 106),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2428,Z6934,Z2428,Z2428⟩,Z3325⟩,⟨⟨Z911,(R Z5095 u91 91),Z911,Z911⟩,⟨(R u68 Z1864 68),Z6090,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2645,(R Z7253 u94 94),Z2645,Z2645⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R Z5104 u103 103),Z917,Z917⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6106,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2661,(R (R Z7271 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z169 68),Z3861,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1158 87),(R Z5378 u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2131 u106 106),Z6390,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2754 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4298,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,(R Z5538 u103 103),Z1330,Z1330⟩,⟨Z2275,(R (R Z6670 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u57 Z2950 57),(R Z7751 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4562 u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5780 u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R Z6945 u64 64) u128 128),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R Z5149 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1971 102),Z6178,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2683,Z7329,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z214 65),Z3885,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1180 87),Z5408,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2193,Z6466,Z2193,Z2193⟩,⟨(R u63 (R u53 Z2820 53) 63),(R (R Z7587 u64 64) u128 128),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4344 u91 91),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1365,Z5560,Z1365,Z1365⟩,⟨(R Z2318 u61 61),(R (R Z6712 u64 64) u128 128),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R (R Z7781 u64 64) u128 128),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u15 Z718 15),Z4608,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1726,Z5825,Z1726,Z1726⟩,⟨(R Z2479 u64 64),Z7031,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z5172,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,Z6246,Z2030,Z2030⟩,⟨Z2714,(R (R Z7410 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u15 Z296 15),(R Z4151 u106 106),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u96 Z1222 96),(R (R Z5458 u91 91) u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2225,Z6526,Z2225,Z2225⟩,⟨(R Z2909 u128 128),(R (R Z7659 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4388,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1439 96),(R Z5717 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u62 Z2351 62),(R (R Z6805 u64 64) u128 128),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3093,Z7824,Z3093,Z3093⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4664,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1799,Z5974,Z1799,Z1799⟩,⟨(R Z2506 u128 128),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3801,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R Z5321 u91 91),Z1090,Z1090⟩,⟨(R Z2081 u103 103),Z6322,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2737 117),Z7455,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4254 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R Z5485 u91 91),Z1288,Z1288⟩,⟨Z2245,(R (R Z6600 u64 64) u128 128),Z2245,Z2245⟩,⟨(R u121 Z2934 121),(R (R Z7704 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4516 u103 103) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1499,(R Z5755 u106 106),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6901,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z887,Z5079,Z887,Z887⟩,⟨(R u4 Z1837 4),Z6038,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2606,Z7198,Z2606,Z2606⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,Z5108,Z941,Z941⟩,⟨(R u102 Z1954 102),Z6122,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2666,Z7279,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z173 68),Z3873,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1163 87),Z5386,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2141,Z6402,Z2141,Z2141⟩,⟨(R u53 Z2760 53),(R Z7525 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4314 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u94 94),(R Z5544 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2287,Z6682,Z2287,Z2287⟩,⟨(R u57 Z2954 57),(R Z7755 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4567 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5792,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2456,(R (R Z6991 u64 64) u128 128),Z2456,Z2456⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z5153 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1975 102),(R Z6194 u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2693,(R Z7359 u94 94),Z2693,Z2693⟩⟩,⟨⟨Z228,(R Z3935 u106 106),Z228,Z228⟩,⟨Z1198,(R (R Z5421 u91 91) u106 106),Z1198,Z1198⟩,⟨Z2207,Z6486,Z2207,Z2207⟩,⟨Z2859,Z7602,Z2859,Z2859⟩⟩,⟨⟨(R Z543 u91 91),(R Z4352 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1403,Z5566,Z1403,Z1403⟩,⟨Z2322,(R (R Z6730 u64 64) u128 128),Z2322,Z2322⟩,⟨(R u57 Z3015 57),Z7788,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4632,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1738 u38 38),Z5839,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2485,(R (R Z7052 u64 64) u128 128),Z2485,Z2485⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z5178,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2040,Z6270,Z2040,Z2040⟩,⟨Z2718,Z7429,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z335 4),Z4158,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R (R Z5467 u91 91) u106 106),Z1235,Z1235⟩,⟨Z2232,(R Z6534 u94 94),Z2232,Z2232⟩,⟨(R u57 Z2917 57),Z7673,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4396,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1453,(R Z5722 u103 103),Z1453,Z1453⟩,⟨(R u102 Z2376 102),(R (R Z6828 u64 64) u128 128),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3100 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4680,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,(R Z5990 u94 94),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3826,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1101,(R Z5329 u103 103),Z1101,Z1101⟩,⟨(R u57 Z2091 57),Z6338,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2741 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4272 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,(R Z5491 u91 91),Z1299,Z1299⟩,⟨Z2253,Z6630,Z2253,Z2253⟩,⟨(R u121 Z2938 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4526 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u62 Z1518 62),(R Z5762 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2415 63),Z6913,(R u63 Z2415 63),(R u63 Z2415 63)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z895,Z5084,Z895,Z895⟩,⟨(R u68 Z1853 68),Z6054,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2610,(R Z7217 u94 94),Z2610,Z2610⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z956 87),Z5112,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u102 Z1962 102),Z6146,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2671,(R (R Z7289 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z180 1),Z3877,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1167 87),Z5394,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2149,Z6426,Z2149,Z2149⟩,⟨(R u117 Z2783 117),Z7549,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4330 u91 91) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1343,(R Z5548 u106 106),Z1343,Z1343⟩,⟨(R Z2292 u106 106),Z6690,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2976 121),(R Z7760 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4578 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1689 65),Z5804,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z7006,Z2463,Z2463⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z5159,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,Z6218,Z1984,Z1984⟩,⟨Z2700,(R (R Z7382 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4131 u91 91),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5425 u91 91),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2216,(R Z6494 u94 94),Z2216,Z2216⟩,⟨(R Z2883 u64 64),(R (R Z7622 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4356 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1415 u32 32),Z5573,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2336,Z6761,Z2336,Z2336⟩,⟨Z3052,(R (R Z7795 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z730 15),Z4640,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨Z2493,(R (R Z7081 u64 64) u128 128),Z2493,Z2493⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5184,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2056 u38 38),(R (R Z6290 u64 64) u128 128),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2725 53),Z7439,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4164,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),(R Z5474 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2236,(R Z6558 u94 94),Z2236,Z2236⟩,⟨(R u57 Z2922 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4402,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1472 u61 61),(R Z5734 u103 103),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2401,Z6853,Z2401,Z2401⟩,⟨(R Z3104 u128 128),(R (R Z7842 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4698,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z6010,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,(R (R Z7172 u64 64) u128 128),Z2576,Z2576⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),Z5333,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2099 57),Z6350,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2745 117),Z7476,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z4278,Z387,Z387⟩,⟨Z1310,(R Z5499 u91 91),Z1310,Z1310⟩,⟨Z2258,Z6644,Z2258,Z2258⟩,⟨(R u121 Z2942 121),(R (R Z7729 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4538 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u63 Z1566 63),(R Z5768 u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u15 Z2419 15),Z6923,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3319⟩,⟨⟨Z903,(R (R Z5092 u91 91) u106 106),Z903,Z903⟩,⟨(R u68 Z1860 68),Z6078,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2634,(R Z7238 u94 94),Z2634,Z2634⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z5142 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1966 102),(R (R Z6166 u64 64) u128 128),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2677,Z7303,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z202 65),Z3881,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1176 87),Z5400,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2159,(R (R Z6446 u64 64) u128 128),Z2159,Z2159⟩,⟨(R u53 Z2807 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4338 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1349,Z5554,Z1349,Z1349⟩,⟨Z2297,Z6702,Z2297,Z2297⟩,⟨(R u57 Z3001 57),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4592,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1700 65),Z5818,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R (R Z7021 u64 64) u128 128),Z2472,Z2472⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z5166,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1995,(R (R Z6230 u64 64) u128 128),Z1995,Z1995⟩,⟨Z2707,Z7392,Z2707,Z2707⟩⟩,⟨⟨(R u102 Z270 102),(R Z4146 u103 103),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R (R Z5454 u91 91) u103 103) u106 106),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2221,Z6506,Z2221,Z2221⟩,⟨Z2904,(R (R Z7642 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z557 4),(R Z4381 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1431 96),(R (R Z5709 u103 103) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2346,Z6787,Z2346,Z2346⟩,⟨(R Z3075 u64 64),(R (R Z7814 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4656,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1782,Z5958,Z1782,Z1782⟩,⟨Z2502,(R (R Z7117 u64 64) u128 128),Z2502,Z2502⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3793,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,(R (R Z5317 u91 91) u106 106),Z1076,Z1076⟩,⟨(R u102 Z2071 102),Z6306,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2731 53),(R Z7447 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4172,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R Z5478 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2240,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2240,Z2240⟩,⟨(R u121 Z2930 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z595,Z4408,Z595,Z595⟩,⟨(R Z1495 u94 94),(R Z5743 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2407 63),Z6875,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7848 u64 64) u128 128),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z864,(R Z5073 u91 91),Z864,Z864⟩,⟨(R u4 Z1831 4),(R (R Z6026 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2599,Z7185,Z2599,Z2599⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3854,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1127 u94 94),(R Z5370 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z6374,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2750 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4291,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,(R Z5534 u103 103),Z1317,Z1317⟩,⟨Z2267,Z6654,Z2267,Z2267⟩,⟨Z2946,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z691 78),(R Z4544 u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1637 96),(R Z5774 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6936 u94 94),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3331⟩,⟨⟨Z913,(R Z5096 u91 91),Z913,Z913⟩,⟨Z1871,Z6094,Z1871,Z1871⟩,⟨Z2649,(R Z7254 u94 94),Z2649,Z2649⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,(R Z5105 u106 106),Z926,Z926⟩,⟨(R u117 Z1914 117),Z6110,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,Z7274,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z170 68),Z3862,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1160 87),(R Z5379 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2137,Z6394,Z2137,Z2137⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7501,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4302,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1334,(R Z5539 u103 103),Z1334,Z1334⟩,⟨Z2276,(R (R Z6672 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7752 u94 94),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4563 u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5783 u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z6958 u64 64) u128 128),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R Z5150 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z1972 102),Z6182,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2684,(R (R Z7331 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z218 65),Z3886,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1181 87),Z5409,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2194,Z6470,Z2194,Z2194⟩,⟨(R u117 Z2833 117),(R Z7588 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4346 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1367,Z5561,Z1367,Z1367⟩,⟨(R Z2319 u61 61),Z6716,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7782,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u15 Z719 15),Z4612,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1734 u38 38),Z5828,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2481,(R (R Z7033 u64 64) u128 128),Z2481,Z2481⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3758,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),Z5173,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2035,(R Z6254 u94 94),Z2035,Z2035⟩,⟨Z2715,Z7420,Z2715,Z2715⟩⟩,⟨⟨(R Z304 u23 23),(R Z4152 u106 106),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u96 Z1223 96),(R (R Z5460 u91 91) u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2226,(R (R Z6529 u64 64) u128 128),Z2226,Z2226⟩,⟨(R Z2910 u128 128),(R (R Z7666 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4390,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1444 u91 91),(R Z5718 u103 103),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u62 Z2354 62),Z6815,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3094,(R (R Z7826 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4674,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1805,Z5978,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7144 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3803,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R Z5322 u91 91),Z1093,Z1093⟩,⟨Z2083,Z6326,Z2083,Z2083⟩,⟨(R u117 Z2738 117),Z7456,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4258,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1289,(R Z5488 u91 91),Z1289,Z1289⟩,⟨Z2246,Z6602,Z2246,Z2246⟩,⟨(R u121 Z2935 121),(R (R Z7717 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4520 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1505,(R Z5757 u106 106),Z1505,Z1505⟩,⟨Z2412,Z6902,Z2412,Z2412⟩,(R u63 Z3229 63)⟩,⟨⟨Z888,Z5080,Z888,Z888⟩,⟨(R u4 Z1838 4),Z6042,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2607,Z7199,Z2607,Z2607⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u23 23),Z5109,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u102 Z1955 102),Z6126,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2667,(R (R Z7282 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z174 68),Z3874,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1164 87),Z5387,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2143,Z6406,Z2143,Z2143⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z436,(R Z4316 u91 91),Z436,Z436⟩,⟨Z1338,(R Z5545 u106 106),Z1338,Z1338⟩,⟨(R Z2289 u106 106),(R (R Z6685 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2955 57),(R Z7756 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4570 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5793,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2458,(R Z6992 u94 94),Z2458,Z2458⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R Z5154 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1976 102),Z6206,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2694,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R Z249 u14 14),Z4126,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5422 u91 91),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2210,(R (R Z6489 u64 64) u128 128),Z2210,Z2210⟩,⟨Z2878,(R (R Z7604 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4353 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1404,Z5567,Z1404,Z1404⟩,⟨Z2325,(R Z6738 u94 94),Z2325,Z2325⟩,⟨(R u121 Z3027 121),(R (R Z7790 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4634,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u102 Z1744 102),Z5840,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2487,(R (R Z7067 u64 64) u128 128),Z2487,Z2487⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),Z5179,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2047,Z6274,Z2047,Z2047⟩,⟨(R u53 Z2721 53),Z7431,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4159,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R (R Z5469 u91 91) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,(R Z6542 u94 94),Z2233,Z2233⟩,⟨(R u57 Z2918 57),Z7675,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4398,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1469 u61 61),(R Z5725 u103 103),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u78 Z2378 78),(R (R Z6838 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3101 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4683,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u103 103),Z5994,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7166 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3827,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,(R Z5330 u106 106),Z1103,Z1103⟩,⟨(R u57 Z2093 57),Z6342,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2742 117),Z7470,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4274 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1300,(R Z5494 u91 91),Z1300,Z1300⟩,⟨Z2254,Z6634,Z2254,Z2254⟩,⟨(R u121 Z2939 121),Z7724,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4528 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5763 u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u15 Z2416 15),Z6914,(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z897,Z5085,Z897,Z897⟩,⟨(R u68 Z1854 68),Z6058,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2611,Z7224,Z2611,Z2611⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u91 91),(R (R Z5138 u103 103) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1963 102),Z6150,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2672,(R (R Z7291 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z181 1),Z3878,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1169 87),Z5397,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2151,Z6430,Z2151,Z2151⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7558,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z464,(R (R Z4332 u91 91) u106 106),Z464,Z464⟩,⟨Z1344,Z5551,Z1344,Z1344⟩,⟨Z2293,Z6694,Z2293,Z2293⟩,⟨(R u121 Z2981 121),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4579 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1692 65),Z5808,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2465,(R (R Z7008 u64 64) u128 128),Z2465,Z2465⟩,Z3380⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R u68 Z1008 68),Z5161,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1986,Z6222,Z1986,Z1986⟩,⟨Z2701,Z7385,Z2701,Z2701⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z4132 u91 91),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u87 Z1211 87),(R Z5426 u91 91),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2217,Z6498,Z2217,Z2217⟩,⟨(R Z2885 u64 64),(R (R Z7626 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4358 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1418,Z5574,Z1418,Z1418⟩,⟨Z2342,(R (R Z6763 u64 64) u128 128),Z2342,Z2342⟩,⟨Z3072,(R (R Z7796 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z731 15),Z4651,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1770,Z5857,Z1770,Z1770⟩,⟨Z2495,Z7087,Z2495,Z2495⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5187,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u102 Z2067 102),Z6294,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 Z2726 53),Z7441,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4166,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1251 57),(R Z5475 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2237,(R Z6562 u94 94),Z2237,Z2237⟩,⟨(R u57 Z2927 57),Z7682,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4403,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1473 u61 61),(R Z5735 u103 103),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2403,(R (R Z6855 u64 64) u128 128),Z2403,Z2403⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7843,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4700,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z6014,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,Z7173,Z2581,Z2581⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),Z5334,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2100 57),Z6358,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2747 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4282,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1311,(R Z5500 u91 91),Z1311,Z1311⟩,⟨Z2259,Z6646,Z2259,Z2259⟩,⟨(R u121 Z2943 121),(R (R Z7731 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4540 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5769 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6928,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3321⟩,⟨⟨Z905,(R Z5093 u91 91),Z905,Z905⟩,⟨(R u68 Z1862 68),Z6082,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2635,(R (R Z7247 u64 64) u128 128),Z2635,Z2635⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z5143 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1967 102),(R (R Z6168 u64 64) u128 128),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2679,Z7304,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z206 65),Z3882,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1177 87),Z5403,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2160,(R (R Z6448 u64 64) u128 128),Z2160,Z2160⟩,⟨(R u63 (R u53 Z2808 53) 63),Z7575,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4340 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1358,Z5555,Z1358,Z1358⟩,⟨Z2299,(R (R Z6706 u64 64) u128 128),Z2299,Z2299⟩,⟨(R u57 Z3002 57),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4596,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1703 65),Z5819,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2475 u64 64),(R (R Z7026 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3745,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z5167,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1998,(R (R Z6232 u64 64) u128 128),Z1998,Z1998⟩,⟨Z2709,(R (R Z7396 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z4148 u103 103),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z5455 u91 91) u103 103),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2222,Z6510,Z2222,Z2222⟩,⟨(R Z2906 u128 128),(R Z7648 u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4382 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),(R (R Z5710 u103 103) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2347,Z6790,Z2347,Z2347⟩,⟨(R Z3078 u64 64),(R (R Z7816 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4658,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1787,Z5962,Z1787,Z1787⟩,⟨(R Z2503 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3794,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1081,(R Z5318 u91 91),Z1081,Z1081⟩,⟨(R u102 Z2072 102),(R Z6310 u94 94),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2732 53),(R Z7448 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4174,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R Z5481 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z6592,Z2241,Z2241⟩,⟨(R u121 Z2931 121),(R Z7688 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z599,Z4410,Z599,Z599⟩,⟨(R Z1496 u94 94),(R Z5747 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u15 Z2408 15),(R (R Z6882 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7850 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z877,Z5074,Z877,Z877⟩,⟨(R u4 Z1833 4),(R (R Z6028 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2600,(R (R Z7187 u64 64) u128 128),Z2600,Z2600⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3858,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1128 u94 94),(R Z5374 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),Z6378,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2751 117),Z7486,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4292,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,(R Z5535 u103 103),Z1322,Z1322⟩,⟨Z2268,Z6658,Z2268,Z2268⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7742 u94 94),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4554 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1638 96),(R Z5775 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6937,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3337⟩,⟨⟨Z914,(R Z5097 u91 91),Z914,Z914⟩,⟨(R u53 Z1885 53),(R (R Z6098 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2658,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2658,Z2658⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z938 u23 23),Z5106,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u117 Z1917 117),Z6114,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,Z7275,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z171 68),Z3866,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1161 87),Z5382,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2138,(R (R Z6398 u64 64) u128 128),Z2138,Z2138⟩,⟨(R u53 Z2757 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4303,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1335 u94 94),(R Z5542 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2278,Z6674,Z2278,Z2278⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4564 u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5789,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2454,(R (R Z6970 u64 64) u128 128),Z2454,Z2454⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z5151 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1973 102),Z6186,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2689,(R (R Z7342 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z219 65),(R Z3914 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z5412,Z1182,Z1182⟩,⟨Z2196,Z6474,Z2196,Z2196⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7594 u94 94),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z517,(R Z4348 u91 91),Z517,Z517⟩,⟨Z1394,Z5562,Z1394,Z1394⟩,⟨(R Z2320 u61 61),Z6719,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u57 Z3013 57),Z7784,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4622,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1735 u38 38),Z5832,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2482,(R (R Z7035 u64 64) u128 128),Z2482,Z2482⟩,Z3424⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨(R u53 Z1043 53),Z5174,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2038,Z6258,Z2038,Z2038⟩,⟨Z2716,(R (R Z7422 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4156,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1226 96),(R (R Z5465 u91 91) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2228,(R (R Z6530 u64 64) u128 128),Z2228,Z2228⟩,⟨(R Z2911 u128 128),Z7670,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4392,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,(R Z5719 u103 103),Z1447,Z1447⟩,⟨(R u62 Z2360 62),Z6818,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3098,Z7827,Z3098,Z3098⟩⟩,⟨⟨(R u96 Z803 96),Z4676,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1813 u103 103),Z5982,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7151 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3806,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1094,(R Z5323 u91 91),Z1094,Z1094⟩,⟨(R u57 Z2086 57),Z6330,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2739 117),Z7458,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4259,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1291,(R Z5489 u91 91),Z1291,Z1291⟩,⟨Z2248,(R (R Z6626 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u121 Z2936 121),Z7718,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4522 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u62 Z1507 62),(R Z5758 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2413 63),(R Z6907 u94 94),(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z889,Z5081,Z889,Z889⟩,⟨(R u68 Z1848 68),Z6046,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2608,(R (R Z7201 u64 64) u128 128),Z2608,Z2608⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3682,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z947,Z5110,Z947,Z947⟩,⟨(R u102 Z1957 102),(R Z6130 u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2668,(R (R Z7286 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z175,Z3875,Z175,Z175⟩,⟨(R u87 Z1165 87),Z5390,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2145,Z6418,Z2145,Z2145⟩,⟨(R u117 Z2780 117),Z7536,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z440,(R (R Z4326 u91 91) u103 103),Z440,Z440⟩,⟨(R Z1339 u94 94),(R Z5546 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2290 u106 106),(R (R Z6686 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),(R Z7757 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4574 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u1 Z1663 1),Z5798,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z6998 u94 94),Z2459,Z2459⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z5157,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1978,Z6210,Z1978,Z1978⟩,⟨Z2695,Z7367,Z2695,Z2695⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4129 u91 91),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5423 u91 91),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2212,(R (R Z6490 u64 64) u128 128),Z2212,Z2212⟩,⟨(R Z2880 u64 64),Z7615,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4354 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1409,Z5568,Z1409,Z1409⟩,⟨Z2332,(R (R Z6747 u64 64) u128 128),Z2332,Z2332⟩,⟨(R u121 Z3028 121),Z7791,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4636,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u102 Z1750 102),Z5843,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2489,Z7077,Z2489,Z2489⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),Z5180,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2052 u38 38),Z6278,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2722 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4160,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R (R Z5470 u91 91) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,(R Z6550 u94 94),Z2234,Z2234⟩,⟨(R u57 Z2920 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4400,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1470 u61 61),(R Z5728 u103 103),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z6845 u94 94),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨Z3102,(R (R Z7839 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z840 65),Z4694,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u103 103),Z6002,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7169 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3828,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1114,Z5331,Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2743 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4275 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,(R Z5495 u91 91),Z1302,Z1302⟩,⟨Z2255,Z6638,Z2255,Z2255⟩,⟨(R u121 Z2940 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4531 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,(R Z5764 u106 106),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6916 u64 64) u128 128),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z899,(R Z5088 u91 91),Z899,Z899⟩,⟨(R u68 Z1857 68),(R Z6062 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2613,(R (R Z7226 u64 64) u128 128),Z2613,Z2613⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R Z5140 u103 103),Z970,Z970⟩,⟨(R u102 Z1964 102),Z6154,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2673,(R (R Z7292 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z182 1),Z3879,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1172 87),Z5398,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2154,Z6434,Z2154,Z2154⟩,⟨(R u117 Z2786 117),(R (R Z7560 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4334 u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1346,Z5552,Z1346,Z1346⟩,⟨(R Z2294 u106 106),(R (R Z6697 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7763 u94 94),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4580 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1694 65),Z5811,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2467,(R (R Z7015 u64 64) u128 128),Z2467,Z2467⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z5162,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1988,Z6226,Z1988,Z1988⟩,⟨Z2703,(R (R Z7387 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u78 Z268 78),Z4134,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1212 87),(R Z5427 u91 91),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2219,Z6501,Z2219,Z2219⟩,⟨Z2892,(R (R Z7631 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z554 4),(R Z4378 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1419 u32 32),Z5577,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2344,Z6781,Z2344,Z2344⟩,⟨(R Z3073 u64 64),(R (R Z7807 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z758,Z4652,Z758,Z758⟩,⟨Z1773,Z5863,Z1773,Z1773⟩,⟨Z2498,(R (R Z7094 u64 64) u128 128),Z2498,Z2498⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5313 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z2068 102),Z6298,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2728 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4168,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R Z5476 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2238,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2238,Z2238⟩,⟨(R u57 Z2928 57),(R (R Z7684 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4404,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1484,(R Z5738 u103 103),Z1484,Z1484⟩,⟨(R u63 Z2404 63),Z6866,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7845 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4710,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),Z6018,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,Z7179,Z2582,Z2582⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,Z5336,Z1125,Z1125⟩,⟨(R u57 Z2102 57),(R Z6362 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2748 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4288,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,(R Z5503 u91 91),Z1313,Z1313⟩,⟨Z2264,(R (R Z6650 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u121 Z2944 121),(R (R Z7732 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4542 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5770 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6931 u64 64) u128 128),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3323⟩,⟨⟨Z908,(R Z5094 u91 91),Z908,Z908⟩,⟨(R u68 Z1863 68),Z6086,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2639,(R Z7248 u94 94),Z2639,Z2639⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z5145 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1968 102),Z6170,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2680,(R (R Z7306 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z212 65),Z3883,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1178 87),Z5404,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2162,Z6450,Z2162,Z2162⟩,⟨(R u53 Z2809 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z493,(R Z4342 u91 91),Z493,Z493⟩,⟨Z1363,Z5556,Z1363,Z1363⟩,⟨Z2302,(R (R Z6708 u64 64) u128 128),Z2302,Z2302⟩,⟨(R u57 Z3003 57),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4599,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1706,Z5820,Z1706,Z1706⟩,⟨(R Z2477 u64 64),Z7027,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3746,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),Z5168,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2002,Z6234,Z2002,Z2002⟩,⟨Z2710,(R (R Z7397 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z281,(R Z4149 u106 106),Z281,Z281⟩,⟨(R u96 Z1219 96),(R (R Z5456 u91 91) u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2223,Z6514,Z2223,Z2223⟩,⟨(R Z2907 u128 128),(R (R (R Z7651 u64 64) u94 94) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4384 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1433 96),(R (R Z5713 u103 103) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2348,(R (R Z6792 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3086,(R (R Z7817 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4660,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1789,Z5966,Z1789,Z1789⟩,⟨(R Z2504 u128 128),(R Z7129 u94 94),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3799,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R Z5319 u91 91),Z1087,Z1087⟩,⟨Z2073,Z6314,Z2073,Z2073⟩,⟨(R u53 Z2735 53),(R Z7450 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4176,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R Z5482 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R (R Z6597 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 Z2932 121),(R Z7694 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4412,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1497 u94 94),(R Z5753 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2409 63),(R (R Z6883 u64 64) u128 128),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7851 u64 64) u128 128),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z882,(R Z5077 u103 103),Z882,Z882⟩,⟨(R u4 Z1834 4),Z6030,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2601,(R Z7192 u94 94),Z2601,Z2601⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3859,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1156 87),(R Z5375 u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u121 Z2126 121),Z6382,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2752 117),(R (R Z7487 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4294,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R Z5536 u103 103),Z1328,Z1328⟩,⟨Z2273,Z6662,Z2273,Z2273⟩,⟨(R u57 Z2948 57),(R Z7745 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4556 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1640 96),(R Z5776 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6942,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3341⟩,⟨⟨Z915,(R Z5098 u91 91),Z915,Z915⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z6100 u64 64) u128 128),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2659,Z7262,Z2659,Z2659⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31061 ok31061)
