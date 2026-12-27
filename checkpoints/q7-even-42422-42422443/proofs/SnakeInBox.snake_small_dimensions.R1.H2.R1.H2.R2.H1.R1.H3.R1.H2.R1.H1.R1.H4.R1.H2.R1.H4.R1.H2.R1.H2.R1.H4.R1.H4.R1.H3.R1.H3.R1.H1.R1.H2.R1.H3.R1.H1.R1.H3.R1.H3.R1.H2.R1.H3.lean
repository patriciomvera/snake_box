import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35571 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 7231862348601457147924) (lf 90117)) (node (lf 12148088997) (lf 954875276826345500) (lf 12148088997) (lf 12148088997)) (node (lf 15638143177) (lf 131948912164910) (lf 15638143177) (lf 15638143177)) (node (lf 8523751535) (lf 9372026969911710318676) (lf 8523751535) (lf 8523751535))) (node (node (lf 1006739467) (lf 837764097751072812) (lf 7305793441184017317910) (lf 1006739467)) (node (lf 1062944631225090188) (lf 86869472034846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 1135006070466002996) (lf 14698586323) (lf 14698586323)) (node (lf 16980549845) (lf 972867686110003236) (lf 16980549845) (lf 16980549845))) (node (node (lf 1543675923) (lf 1035940071326973957) (lf 8560081975002093977638) (lf 1543675923)) (node (lf 31339772796951) (lf 9298140884738121613342) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441764553) (lf 1080983764853276726) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293449) (lf 7674512144379207122956) (lf 3293449) (lf 3293449))) (node (node (lf 12550660235) (lf 918821190502694940) (lf 7674737351848366751806) (lf 12550660235)) (node (lf 12416589985) (lf 1144008871808450604) (lf 12416589985) (lf 12416589985)) (node (lf 131407277777063) (lf 7896161338824648720460) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 675618013457858574) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3416479) (lf 990893083023835156) (lf 1597575)) (node (lf 2751782949) (lf 963886874261880860) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531337228) (lf 1035947767908483118) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510992464) (lf 1135024762164019286) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 42333143965709) (lf 116557158711342) (lf 7231916398394055458848) (lf 42333143965709)) (node (lf 62125695688749) (lf 954849988058726430) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623764) (lf 981883682867068980) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783975) (lf 1130517868027969592) (lf 17114783975) (lf 17114783975))) (node (node (lf 83418980732527781374738436) (lf 138547391594574) (lf 990910676418101286) (lf 83418980732527781374738436)) (node (lf 11511025036863824265240) (lf 981879282806931500) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103053717709) (lf 7896125300132025040954) (lf 139103053717709) (lf 139103053717709)) (node (lf 3211543) (lf 7674566187574735667212) (lf 3211543) (lf 3211543))) (node (node (lf 1279055281669775372) (lf 981879282806915100) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 97926090784102505085681668) (lf 9298194935630231552044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196226605859799080) (lf 1035940072535146572) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3342663) (lf 8560009904213916385294) (lf 3342663) (lf 3342663)))) (node (node (node (lf 122887) (lf 102258473926661) (lf 6125039690877872898070) (lf 122887)) (node (lf 15637749925) (lf 1135026961187029020) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 98961281433652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174948529) (lf 1144046255204139120) (lf 16174948529) (lf 16174948529))) (node (node (lf 81605370651179753903570950) (lf 954862085975212084) (lf 120957016965152) (lf 81605370651179753903570950)) (node (lf 3959857203) (lf 9371783745845017919518) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406036) (lf 1144016568389681206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089211) (lf 936853182742134846) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546408279848181766) (lf 117656804851798) (lf 990896383437815856) (lf 84023517546408279848181766)) (node (lf 33539064504349) (lf 9371756731943835041836) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523571287) (lf 8043735281518988918842) (lf 8523571287) (lf 8523571287)) (node (lf 3260709) (lf 990888684440387596) (lf 3260709) (lf 3260709))) (node (node (lf 10671546511) (lf 98959670804508) (lf 10671546511) (lf 10671546511)) (node (lf 56630687948871) (lf 1135006070465789998) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 117655797940302) (lf 811051) (lf 811051)) (node (lf 3211609) (lf 855761998687207438) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187975) (lf 837756401169678366) (lf 7674638250666331865110) (lf 1187975)) (node (lf 33538393350181) (lf 7822194193255813709854) (lf 33538393350181) (lf 33538393350181)) (node (lf 7583965261) (lf 9297996781644673400884) (lf 7583965261) (lf 7583965261)) (node (lf 2007219) (lf 1130517865746268182) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 139646903238710) (lf 792723698397610020) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 1144001175227056158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 138546787237942) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114718399) (lf 6124958620587021942796) (lf 17114718399) (lf 17114718399))) (node (node (lf 3825475609) (lf 1135039056419192944) (lf 990896383974686776) (lf 3825475609)) (node (lf 34638307647519) (lf 8855274919476792344620) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906709669) (lf 8855473085556978401338) (lf 15906709669) (lf 15906709669)) (node (lf 3178801) (lf 8560172032700990390284) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 126450682740764) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 981886979388424238) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 1144052852273938510) (lf 7584194637) (lf 7584194637)) (node (lf 3424615) (lf 6789077440436839301140) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 747678906030800916) (lf 286731)) (node (lf 56628540153895) (lf 1080976068271767580) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 981901273039798318) (lf 13758980291) (lf 13758980291)) (node (lf 7449927759) (lf 8486484176279750525014) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597722763) (lf 981879285692973100) (lf 738678303845810208) (lf 9597722763)) (node (lf 34637904994343) (lf 6862999530218191224862) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 8486457135990288580660) (lf 14430134467) (lf 14430134467)) (node (lf 16443416757) (lf 138003474595878) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013707411) (lf 1144026464464650316) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 31339772698647) (lf 9298194927933650157598) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374647448) (lf 1080990361923141686) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260685) (lf 6789077436038792790028) (lf 3260685) (lf 3260685))) (node (node (lf 14698373259) (lf 981871586225405980) (lf 1044956072580546622) (lf 14698373259)) (node (lf 104465954111648) (lf 954857687056285740) (lf 104465954111648) (lf 104465954111648)) (node (lf 131407143297191) (lf 9298113888429124780108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162431) (lf 990874390923231246) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3539325) (lf 972858889278554132) (lf 1335443)) (node (lf 3288670245) (lf 116556286296092) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849541) (lf 1144034160575987758) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312604388730732592) (lf 9298194960918998990938) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81000834017446539126980612) (lf 131950321729582) (lf 8560081971703559094304) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 1080950779504148510) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311307530437) (lf 9298239976024551850036) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528305946681) (lf 107758783856700) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 117110136283283) (lf 981901275925528660) (lf 7969822198936891752496) (lf 117110136283283)) (node (lf 12416622745) (lf 1135001672419229740) (lf 12416622745) (lf 12416622745)) (node (lf 138553297895628) (lf 918836586618650682) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326231) (lf 738667308729532428) (lf 3326231) (lf 3326231))) (node (node (lf 34636831121431) (lf 1135001672419213340) (lf 34636831121431) (lf 34636831121431)) (node (lf 112713432342723) (lf 1135001672419835948) (lf 112713432342723) (lf 112713432342723)) (node (lf 132506789404841) (lf 1144026463994839116) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457357) (lf 747675607495917582) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 119855827861532) (lf 7010483406417541988374) (lf 1171591)) (node (lf 1400875) (lf 1135033558256893980) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1035926877187260468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 76972458213388) (lf 958547) (lf 958547))) (node (node (lf 711647915559436422) (lf 98964972961844) (lf 990896382364074016) (lf 711647915559436422)) (node (lf 12148170899) (lf 8043699237328807100446) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 981896874993221686) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 138003474841668) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 711652314142883974) (lf 119855693889626) (lf 7674737344151785357360) (lf 711652314142883974)) (node (lf 68723570860061) (lf 954857684640120876) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523538511) (lf 9298113878533520130106) (lf 8523538511) (lf 8523538511)) (node (lf 3227943) (lf 7674674273965792755724) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 981883680853491740) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 5234933806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056429) (lf 1080983764853276750) (lf 2056429) (lf 2056429)) (node (lf 3391835) (lf 7231979438893234110478) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1187973) (lf 1035914784774340638) (lf 7674674279463350894614) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 9297933719155262193694) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131955422757064) (lf 7896125296833490157620) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056403) (lf 828750299010629664) (lf 2056403) (lf 2056403))) (node (node (lf 9731956877) (lf 954865384510095418) (lf 7674674287159932289060) (lf 9731956877)) (node (lf 101716973740181) (lf 954849990474891294) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 1035944469373550646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072817) (lf 7305550241306580729868) (lf 2072817) (lf 2072817))) (node (node (lf 10805780631) (lf 138547525812344) (lf 936853181466918972) (lf 10805780631)) (node (lf 11732412989545260630046) (lf 918828887218683948) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 134156258181316) (lf 1080966173204283450) (lf 134156258181316) (lf 134156258181316)) (node (lf 3391797) (lf 5534689832924518449166) (lf 3391797) (lf 3391797))) (node (node (lf 12013887651) (lf 139646432886812) (lf 12013887651) (lf 12013887651)) (node (lf 5973352521) (lf 1135009369000722478) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 963886876543598676) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 6051252713483388846100) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 6789194534027151147028) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 116553870327836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 1135023662652096558) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 9371927891819419615318) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171595) (lf 1135001673023848492) (lf 7231871362397781671968) (lf 1171595)) (node (lf 25841409253391) (lf 8486313008707584557086) (lf 25841409253391) (lf 25841409253391)) (node (lf 8043744303020015894674) (lf 9371900851529957670964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 936845486160740400) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 126450682937349) (lf 120957419618342) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 9372026940224896368670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 131949449314358) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7969669056758351577100) (lf 3260687) (lf 3260687))) (node (node (lf 119859250970762) (lf 1134993975837704220) (lf 8560262135479863541828) (lf 119859250970762)) (node (lf 13356277955) (lf 8855401020266358947884) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 8855401037858544992332) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195205) (lf 6789122473134578204686) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106501) (lf 3441023) (lf 7674701299961603538964) (lf 106501)) (node (lf 7046832169) (lf 1035945568885194780) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 1144040757645852718) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194289) (lf 1135026961187274842) (lf 16175194289) (lf 16175194289))) (node (node (lf 774698310208405636) (lf 8053440519) (lf 7969822190140798730272) (lf 774698310208405636)) (node (lf 11879686289) (lf 7527109338470707314718) (lf 11879686289) (lf 11879686289)) (node (lf 134705007239381) (lf 9372080995515052818484) (lf 134705007239381) (lf 134705007239381)) (node (lf 13872496543863466033208) (lf 114355853721660) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7822230218758660702340) (lf 1080980467727859796) (lf 882802288551755824) (lf 7822230218758660702340)) (node (lf 11585104751533025091634) (lf 7527082324569524437036) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 745503) (lf 963872580610670650) (lf 745503) (lf 745503)) (node (lf 3490077) (lf 747674507984289804) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 5234868252) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 837768490630152238) (lf 13758931139) (lf 13758931139)) (node (lf 909421) (lf 1035944469373550670) (lf 909421) (lf 909421)) (node (lf 3260753) (lf 7969741115451901263886) (lf 3260753) (lf 3260753)))) (node (node (node (lf 204817) (lf 9060679708) (lf 990879889018322966) (lf 204817)) (node (lf 11611234467) (lf 138546787581980) (lf 11611234467) (lf 11611234467)) (node (lf 5436465167) (lf 1144013269854765108) (lf 5436465167) (lf 5436465167)) (node (lf 974899) (lf 1130491477332590612) (lf 974899) (lf 974899))) (node (node (lf 86871016292486) (lf 9060335670) (lf 8560172043696106668064) (lf 86871016292486)) (node (lf 1482805) (lf 9371864810638310735902) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1135019264605519926) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 120960238510160) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1253401) (lf 1080990361923141637) (lf 1044956071641022512) (lf 1253401)) (node (lf 68723570745373) (lf 1080958476085542956) (lf 68723570745373) (lf 68723570745373)) (node (lf 729169) (lf 963872582892437562) (lf 729169) (lf 729169)) (node (lf 3391789) (lf 936825693676208140) (lf 3391789) (lf 3391789))) (node (node (lf 2214830097) (lf 1135006070465789980) (lf 2214830097) (lf 2214830097)) (node (lf 963880284776317062) (lf 126450682740782) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958091) (lf 1080990361923141710) (lf 1958091) (lf 1958091)) (node (lf 3318163) (lf 990896381156114446) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253521) (lf 1134993976576671774) (lf 891795194289553430) (lf 1253521)) (node (lf 97318390292621) (lf 837756396002197534) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955422724240) (lf 918833288083767348) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007157) (lf 1130512368859136032) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 102263507845178) (lf 936838887815741476) (lf 10805715085)) (node (lf 134702591025301) (lf 8486466131094915432478) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 1144030862041055286) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 5903624713299868942348) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 1144052852743716988) (lf 972885277557686332) (lf 12416393365)) (node (lf 17114325151) (lf 8855355984270085161004) (lf 17114325151) (lf 17114325151)) (node (lf 134156257886372) (lf 1144016568390189114) (lf 134156257886372) (lf 134156257886372)) (node (lf 3424567) (lf 666610814203101198) (lf 3424567) (lf 3424567))) (node (node (lf 10773096719422698307588) (lf 963872580610506780) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399367) (lf 981896874993221678) (lf 14027399367) (lf 14027399367)) (node (lf 2072813) (lf 8855419056655101018196) (lf 2072813) (lf 2072813)) (node (lf 3506539) (lf 720657308266528788) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 990888684977258516) (lf 1597573)) (node (lf 1035920284480454790) (lf 131948912164892) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 1080981565829988398) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654084813030) (lf 9371981935014948159574) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1663115) (lf 9060139054) (lf 8560036935707285307424) (lf 1663115)) (node (lf 91277957943850287122169870) (lf 9371756724247253647390) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972254741) (lf 9298122882434240004148) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 138003474677808) (lf 8523800631) (lf 8523800631))) (node (node (lf 29139004497941) (lf 131948912164871) (lf 990896382766727206) (lf 29139004497941)) (node (lf 66524279136309) (lf 810742494416715820) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020867820241098) (lf 139646433427510) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277077) (lf 6789122472035066576908) (lf 3277077) (lf 3277077))) (node (node (lf 33537319477269) (lf 837764092583575580) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161600707) (lf 8486484153190006341676) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 8486484170782192386124) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342661) (lf 7305631307199385174030) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155205) (lf 86870478536732) (lf 7674728321559367811092) (lf 1155205)) (node (lf 12416524455) (lf 1144031961552699420) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 138546787581998) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177905) (lf 9298240003512342544486) (lf 16175177905) (lf 16175177905))) (node (node (lf 918828891648401540) (lf 139647037456430) (lf 882793492458733600) (lf 918828891648401540)) (node (lf 16174686353) (lf 8486340030305348829214) (lf 16174686353) (lf 16174686353)) (node (lf 121510330671253) (lf 1035930175722176566) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040507) (lf 138003205521468) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 1035945568885194759) (lf 120958090706992) (lf 47832447049751)) (node (lf 12819325107) (lf 8043591158634331406380) (lf 12819325107) (lf 12819325107)) (node (lf 1040463) (lf 102262635085882) (lf 1040463) (lf 1040463)) (node (lf 3277089) (lf 990883186882166796) (lf 3277089) (lf 3277089))) (node (node (lf 4228112399) (lf 131948911902748) (lf 4228112399) (lf 4228112399)) (node (lf 14295834821) (lf 981883680853491758) (lf 14295834821) (lf 14295834821)) (node (lf 909411) (lf 1144030862041055310) (lf 909411) (lf 909411)) (node (lf 3424597) (lf 7674638246268285353998) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598041) (lf 774706006386376734) (lf 747680005542428694) (lf 598041)) (node (lf 12550758539) (lf 6641602572536254922782) (lf 12550758539) (lf 12550758539)) (node (lf 5436465229) (lf 8043618184630142189620) (lf 5436465229) (lf 5436465229)) (node (lf 111830139851395718072385586) (lf 1130517865612050452) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473615) (lf 131950321729590) (lf 990906277968871456) (lf 3288473615)) (node (lf 64325255864341) (lf 1035914782559551518) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 119852807864374) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 5460875833932270125068) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 1135033558995271782) (lf 972878680487854136) (lf 5972893719)) (node (lf 69823216705591) (lf 837764093925867564) (lf 69823216705591) (lf 69823216705591)) (node (lf 193519952724000) (lf 8855419042361449857082) (lf 193519952724000) (lf 193519952724000)) (node (lf 3522861) (lf 7674701295563557027852) (lf 3522861) (lf 3522861))) (node (node (lf 88521290481808) (lf 5234933788) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 139646432886830) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 1135039055815114830) (lf 1663147) (lf 1663147)) (node (lf 3490145) (lf 7969930266636251168782) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646745) (lf 1144001175831429150) (lf 7674701301061115166742) (lf 1646745)) (node (lf 792728653582860428) (lf 963857187447619614) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 981883680853704756) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 138003474546720) (lf 8389566549) (lf 8389566549))) (node (node (lf 14027071633) (lf 1144016568994218042) (lf 7969930278730879074340) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 9371909846634584522782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901717) (lf 117655797940278) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 6789068428839538032652) (lf 3178761) (lf 3178761))) (node (node (lf 14564139161) (lf 86864505847836) (lf 120960238354492) (lf 14564139161)) (node (lf 12819308705) (lf 981879282807193644) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563847118798886) (lf 981896874993238092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 5903633721598635327502) (lf 3277113) (lf 3277113))) (node (node (lf 11611185315) (lf 102262634922012) (lf 11611185315) (lf 11611185315)) (node (lf 14564270277) (lf 116553870327854) (lf 14564270277) (lf 14564270277)) (node (lf 16980484269) (lf 9298194957620464107604) (lf 16980484269) (lf 16980484269)) (node (lf 3408241) (lf 990879888884105236) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90119) (lf 3359091) (lf 7674584206371291693076) (lf 90119)) (node (lf 12148121765) (lf 963882476215304220) (lf 12148121765) (lf 12148121765)) (node (lf 5302231115) (lf 8053702702) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 1135023662652391508) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 918828890909671468) (lf 990906277297782806) (lf 2885787659)) (node (lf 1062946280693858444) (lf 1134993975837835294) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 1144013269854961716) (lf 14295916739) (lf 14295916739)) (node (lf 16980549813) (lf 91266109374502) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570224147) (lf 1080976069681348684) (lf 828753594928267302) (lf 5570224147)) (node (lf 34638441930791) (lf 9371927861033094037534) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441764505) (lf 119854821228598) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326217) (lf 990873291277369356) (lf 3326217) (lf 3326217))) (node (node (lf 14698143883) (lf 86866653331484) (lf 7969930293024530235454) (lf 14698143883)) (node (lf 1515697) (lf 7896161321232462676012) (lf 1515697) (lf 1515697)) (node (lf 135805324288199) (lf 8486457149184428113996) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473723) (lf 7010438366023221690382) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3441021) (lf 855765297222090772) (lf 1204363)) (node (lf 3288670247) (lf 981901273039798300) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 1080983764853276718) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510992432) (lf 1144031961552978006) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 42334217805837) (lf 119855693643822) (lf 7674638256163890004000) (lf 42334217805837)) (node (lf 62125695688745) (lf 963857187447685150) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308434414017740820) (lf 9371927873127721943092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783959) (lf 972878681226281016) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980840614172431630340) (lf 138547525812302) (lf 1044956070969933862) (lf 83418980840614172431630340)) (node (lf 94300641405253634983526424) (lf 1035922479140683820) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 121510666338508) (lf 8043699252721969889338) (lf 121510666338508) (lf 121510666338508)) (node (lf 3227927) (lf 7969714092754625363980) (lf 3227927) (lf 3227927))) (node (node (lf 1279055281468375052) (lf 1035922479140667420) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11953832472922519257092) (lf 9371981911925203976236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175145191) (lf 9371981929517390020684) (lf 16175145191) (lf 16175145191)) (node (lf 3375437) (lf 6493992582353198022670) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 102258473926663) (lf 6493974572352735019030) (lf 188423)) (node (lf 12416589993) (lf 1144034160575987740) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 954862082686631988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 9372081028500401651824) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81605370723237347941498886) (lf 981883683739484212) (lf 1044923081459990560) (lf 81605370723237347941498886)) (node (lf 3959873587) (lf 918821190637289502) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 112155421147190) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056411) (lf 1130517868430622782) (lf 2056411) (lf 2056411))) (node (node (lf 118207768879251) (lf 1135024762902249558) (lf 7674728336952530599984) (lf 118207768879251)) (node (lf 68723570860085) (lf 837764092583657516) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107619359) (lf 8486457139288823463994) (lf 6107619359) (lf 6107619359)) (node (lf 3309861) (lf 828739301277106188) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 837768490630152220) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 1144013269854748718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 1135024762163740750) (lf 614443) (lf 614443)) (node (lf 3293529) (lf 936826793187835918) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1253511) (lf 86870478929950) (lf 7969786155846221561878) (lf 1253511)) (node (lf 26941055082509) (lf 8486276979910565527582) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 9371783757939645825076) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056439) (lf 120956346195990) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 139647037456438) (lf 7674638258362913259556) (lf 3288604689)) (node (lf 93091568007182266614972436) (lf 8043735266125826129950) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108004270019068102) (lf 139646433083446) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1148555360443678910) (lf 6493893502061884063756) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5972959257) (lf 1144046255673950320) (lf 7969930289725995352120) (lf 5972959257)) (node (lf 69823216672815) (lf 837764096744439852) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443580613) (lf 1035930176930496570) (lf 16443580613) (lf 16443580613)) (node (lf 3244337) (lf 7969930265536739541004) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 131948911968284) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 1035930175722176558) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 8043744303011894837332) (lf 7584194605) (lf 7584194605)) (node (lf 3457383) (lf 675621311992741908) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 7010510426915794632724) (lf 548875)) (node (lf 30239724199971) (lf 112158239719452) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698520779) (lf 1035944469373550638) (lf 14698520779) (lf 14698520779)) (node (lf 7449927727) (lf 8855419057754612645974) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155211) (lf 981879285827190828) (lf 6494001599448057430048) (lf 1155211)) (node (lf 26941189316623) (lf 7527082316872943042590) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 8855392017465150701620) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 96763667513392) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1144026463994478599) (lf 855775192826740774) (lf 14161191059)) (node (lf 65424767508503) (lf 9371981904228622581790) (lf 65424767508503) (lf 65424767508503)) (node (lf 977398781112287384) (lf 126451891093558) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162383) (lf 675616913946230796) (lf 3162383) (lf 3162383))) (node (node (lf 102265185779850) (lf 1035914782559158300) (lf 7674737355146901635140) (lf 102265185779850)) (node (lf 1597507) (lf 9371900847131911159852) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996358) (lf 9371900864724097204300) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3350935) (lf 8559964868217642598414) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3359103) (lf 120956211658772) (lf 1597587)) (node (lf 3825541157) (lf 1135023662652096540) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 1080990361923141678) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194345) (lf 1080983765390327898) (lf 16175194345) (lf 16175194345))) (node (node (lf 81000834017453136398098436) (lf 131950455947310) (lf 828750296393383968) (lf 81000834017453136398098436)) (node (lf 11216124826914660876304) (lf 86869472100382) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311307530389) (lf 9372026952319524274228) (lf 119311307530389) (lf 119311307530389)) (node (lf 66527500640313) (lf 138001863180348) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117110136316053) (lf 981901276059746388) (lf 990893084902883376) (lf 117110136316053)) (node (lf 101716906541208) (lf 1144008871808188460) (lf 101716906541208) (lf 101716906541208)) (node (lf 745559) (lf 9298077849736501100602) (lf 745559) (lf 745559)) (node (lf 3375389) (lf 7674584201973245181964) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 1144008871808172060) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 1144008871808794668) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175145161) (lf 9372081008709192351820) (lf 16175145161) (lf 16175145161)) (node (lf 3490125) (lf 7231871352502177021966) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 126452897726492) (lf 7231844335302459260950) (lf 1237127)) (node (lf 3154485291) (lf 1144040757645852700) (lf 3154485291) (lf 3154485291)) (node (lf 5436465227) (lf 1080962874132054068) (lf 5436465227) (lf 5436465227)) (node (lf 958515) (lf 78071969841166) (lf 958515) (lf 958515))) (node (node (lf 711647915559436422) (lf 1144013270325116980) (lf 8560145022098342395936) (lf 711647915559436422)) (node (lf 12550824099) (lf 8855355976573503766558) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 1035940071326974006) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050675347516) (lf 1130517868967493702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963853893275631750) (lf 1144034161046044762) (lf 7969930285327948841008) (lf 963853893275631750)) (node (lf 33538661785629) (lf 963864884029079596) (lf 33538661785629) (lf 33538661785629)) (node (lf 5839118367) (lf 9371900854828492554298) (lf 5839118367) (lf 5839118367)) (node (lf 3260711) (lf 7969822179145682452492) (lf 3260711) (lf 3260711))) (node (node (lf 2214846493) (lf 1035926877187244060) (lf 2214846493) (lf 2214846493)) (node (lf 118210990497987) (lf 116553870131246) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941707) (lf 119854821228622) (lf 1941707) (lf 1941707)) (node (lf 3440987) (lf 7305766415188206534670) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1253509) (lf 1080950780913909790) (lf 7969822184643240591382) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 9371720695450234617886) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912656949392) (lf 8043699249423435006004) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056371) (lf 87967574491168) (lf 2056371) (lf 2056371))) (node (node (lf 10805715087) (lf 981886982274367546) (lf 990893084097576996) (lf 10805715087)) (node (lf 99517816152213) (lf 9298113863140357341214) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 1080980466318344246) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17047716080) (lf 7674485122781442850828) (lf 17047716080) (lf 17047716080))) (node (node (lf 12416393367) (lf 139646903238776) (lf 972881979022753852) (lf 12416393367)) (node (lf 11732696719070564040734) (lf 7822338316140471222316) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 134156258181284) (lf 9298239979323086733370) (lf 134156258181284) (lf 134156258181284)) (node (lf 3424565) (lf 5903624714399380570126) (lf 3424565) (lf 3424565))) (node (node (lf 801734203301724323) (lf 918836583665713180) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7047094345) (lf 1144016568389681198) (lf 7047094345) (lf 7047094345)) (node (lf 1974509) (lf 9298122900026426048596) (lf 1974509) (lf 1974509)) (node (lf 3391851) (lf 6125039689778361270292) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 792714902304587796) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 117653516173340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1144030862041055278) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 8855473100950141190230) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 1144008872278605868) (lf 7674593220167616217120) (lf 11476787339)) (node (lf 34637770743823) (lf 8855247890182446678046) (lf 34637770743823) (lf 34637770743823)) (node (lf 1744981) (lf 8486466143189543338036) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 936845487771353136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1466515) (lf 126450682937351) (lf 1044926379994873894) (lf 1466515)) (node (lf 93696104730989123407757334) (lf 1134993975838441502) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558312547387064394) (lf 1135039055815114806) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293455) (lf 6051252709085342334988) (lf 3293455) (lf 3293455))) (node (node (lf 119859250872458) (lf 1144001175226662940) (lf 990906280519008326) (lf 119859250872458)) (node (lf 13624713411) (lf 963864886311043116) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 963882478497087564) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 720654009731645454) (lf 3227973) (lf 3227973)))) (node (node (node (lf 172037) (lf 3473791) (lf 7969849205141493235732) (lf 172037)) (node (lf 7046897705) (lf 1080981565829988380) (lf 7046897705) (lf 7046897705)) (node (lf 130306960662733) (lf 131949449314350) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175177961) (lf 1144034160576233562) (lf 16175177961) (lf 16175177961))) (node (node (lf 918813498284261508) (lf 138547391594542) (lf 990893083829141536) (lf 918813498284261508)) (node (lf 16174686381) (lf 837756397344473118) (lf 16174686381) (lf 16174686381)) (node (lf 121510599237781) (lf 918836583665713206) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872496543862660726840) (lf 114357464334396) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 954862087049461892) (lf 116557159006292) (lf 891809487940714544) (lf 954862087049461892)) (node (lf 11585104751533025091626) (lf 810742496161595436) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 712783) (lf 981886979388588090) (lf 712783) (lf 712783)) (node (lf 3522845) (lf 7010510422517748121612) (lf 3522845) (lf 3522845))) (node (node (lf 34636696838159) (lf 117653515911196) (lf 34636696838159) (lf 34636696838159)) (node (lf 14295802051) (lf 98961281417262) (lf 14295802051) (lf 14295802051)) (node (lf 893027) (lf 1080980466318344270) (lf 893027) (lf 893027)) (node (lf 3342673) (lf 990883187016384526) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335889) (lf 138547391594524) (lf 8560009908611962896406) (lf 335889)) (node (lf 12550774955) (lf 139646433427484) (lf 12550774955) (lf 12550774955)) (node (lf 5302181903) (lf 837768491972378676) (lf 5302181903) (lf 5302181903)) (node (lf 811091) (lf 81370504724500) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 116553870131205) (lf 7674737335355692335136) (lf 1187857)) (node (lf 33538930286629) (lf 954849988058923038) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839052823) (lf 1144026463994478646) (lf 5839052823) (lf 5839052823)) (node (lf 16980549853) (lf 138003474939984) (lf 16980549853) (lf 16980549853))) (node (node (lf 1677910037) (lf 126451891093509) (lf 855785088431390776) (lf 1677910037)) (node (lf 1564735) (lf 1135001672419295276) (lf 1564735) (lf 1564735)) (node (lf 729121) (lf 9298122885732774887482) (lf 729121) (lf 729121)) (node (lf 3440941) (lf 972854491232043020) (lf 3440941) (lf 3440941))) (node (node (lf 10625473221738958618640) (lf 1144013269854748700) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035937878814244998) (lf 131948911968302) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958059) (lf 126451891093582) (lf 1958059) (lf 1958059)) (node (lf 3408225) (lf 7305793436785970806798) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384593) (lf 1144001175226662917) (lf 936831191234347030) (lf 1384593)) (node (lf 95119232770189) (lf 918821190502826014) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823225868432) (lf 9371864822732938641460) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389599349) (lf 936836690067718176) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456909) (lf 102262634921991) (lf 972867685371576356) (lf 11879456909)) (node (lf 828761849185206420) (lf 8855401012569777553438) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426882133) (lf 981902372551442486) (lf 66526426882133) (lf 66526426882133)) (node (lf 3416479) (lf 6051198665889813790732) (lf 3416479) (lf 3416479))) (node (node (lf 14563877013) (lf 1144052852273938439) (lf 936857579513495612) (lf 14563877013)) (node (lf 140200551866527) (lf 918828890037256236) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 9372080998813587701818) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 7010429358823966933006) (lf 3522871) (lf 3522871))) (node (node (lf 10773132748219717271556) (lf 981886979388424220) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564270279) (lf 1080976068271767598) (lf 14564270279) (lf 14564270279)) (node (lf 1941709) (lf 981901275053113428) (lf 1941709) (lf 1941709)) (node (lf 3539307) (lf 7010483405318030360596) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 828743699323617300) (lf 1138823)) (node (lf 126455112851590) (lf 8053702684) (lf 126455112851590) (lf 126455112851590)) (node (lf 12249124497688531386436) (lf 117655797940270) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974385) (lf 1080981566367072342) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 102263507337262) (lf 6789194540624220913696) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 837756396002263070) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327403610133) (lf 9371909858729212428340) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798679) (lf 101161714024504) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 131950455947342) (lf 7969930279830390702118) (lf 46731190542357)) (node (lf 66524279136297) (lf 94561624244268) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733455565) (lf 1144052852273938486) (lf 121510733455565) (lf 121510733455565)) (node (lf 3293461) (lf 720652910220017676) (lf 3293461) (lf 3293461))) (node (node (lf 33537319477261) (lf 918828887084204060) (lf 33537319477261) (lf 33537319477261)) (node (lf 945866985711370435) (lf 8855419034664868462636) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 66527500755017) (lf 8855419052257054507084) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162439) (lf 7674566188674247294990) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 94566925828124) (lf 7969930269934786052116) (lf 1220741)) (node (lf 15637749927) (lf 1035947767908483100) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 139646433427502) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145169) (lf 9372026979807314968678) (lf 16175145169) (lf 16175145169))) (node (node (lf 43432789811215) (lf 98964972421172) (lf 891800691847692320) (lf 43432789811215)) (node (lf 1080961228892078224) (lf 8855274911780210950174) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 134705007206549) (lf 1080966172666970166) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007707) (lf 14764761148) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 1035945571099918422) (lf 1044931877553012784) (lf 84022336846697872777953286)) (node (lf 12819325099) (lf 8855247897879028072492) (lf 12819325099) (lf 12819325099)) (node (lf 647199) (lf 1135009369000886330) (lf 647199) (lf 647199)) (node (lf 3424547) (lf 792710504258076684) (lf 3424547) (lf 3424547))) (node (node (lf 10805829783) (lf 8053440540) (lf 10805829783) (lf 10805829783)) (node (lf 14295867589) (lf 1035926877187244078) (lf 14295867589) (lf 14295867589)) (node (lf 909387) (lf 981902372551442510) (lf 909387) (lf 909387)) (node (lf 3473749) (lf 7969786151448175050766) (lf 3473749) (lf 3473749)))) (node (node (node (lf 598057) (lf 86870478667806) (lf 7674593214670058078230) (lf 598057)) (node (lf 837764100167843978) (lf 774706000950558750) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62127843434573) (lf 8486340042399976734772) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 120956211978260) (lf 2023669) (lf 2023669))) (node (node (lf 5435957263) (lf 8926462006) (lf 8560226086891635212320) (lf 5435957263)) (node (lf 33538661720085) (lf 1080950779504345118) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 126450682937398) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529086) (lf 5534662810227242549260) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797333) (lf 1144040757645852677) (lf 120958627577912) (lf 2214797333)) (node (lf 34638576082975) (lf 7896044227642150830124) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 981886981401952314) (lf 843875) (lf 843875)) (node (lf 3359023) (lf 990896381021896716) (lf 3359023) (lf 3359023))) (node (node (lf 2617548835) (lf 116553870131228) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 918836583665713198) (lf 4899528773) (lf 4899528773)) (node (lf 1126030764565676202) (lf 1144046255204073550) (lf 1126030764565676202) (lf 1126030764565676202)) (node (lf 3514795) (lf 990906276760911886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646761) (lf 94566925844524) (lf 7969849206241004863510) (lf 1646761)) (node (lf 1062946280693907620) (lf 981871586225537054) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933443) (lf 1035926877187457076) (lf 5704933443) (lf 5704933443)) (node (lf 8389566517) (lf 90166597746724) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027202705) (lf 112159112151116) (lf 6789194543922755797030) (lf 14027202705)) (node (lf 1098977826827436180) (lf 8486484145493424947230) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901705) (lf 1135024762163740726) (lf 8120901705) (lf 8120901705)) (node (lf 3211529) (lf 666609714691473420) (lf 3211529) (lf 3211529))) (node (node (lf 7969822190145161576596) (lf 810734797835190300) (lf 1044949469739221052) (lf 7969822190145161576596)) (node (lf 1564857) (lf 1080958476085739564) (lf 1564857) (lf 1564857)) (node (lf 108203214782563297027211302) (lf 112158239735884) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 6124994650483552600078) (lf 3309881) (lf 3309881))) (node (node (lf 12148056227) (lf 1135009369000722460) (lf 12148056227) (lf 12148056227)) (node (lf 15638012101) (lf 117653516173358) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 9371981933915436531796) (lf 15906480301) (lf 15906480301)) (node (lf 3441009) (lf 8560009907512451268628) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548871) (lf 3391859) (lf 990882087907393556) (lf 548871)) (node (lf 6641602578041397330052) (lf 981896874993221660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 138546787237934) (lf 6107537483) (lf 6107537483)) (node (lf 7584210991) (lf 1144030862041350228) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 94566926106668) (lf 6125057710773940551712) (lf 5033271307)) (node (lf 26941189349415) (lf 1144001175226794014) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916691) (lf 7896161325630509187124) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 936839988602601510) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 112159112495180) (lf 7674674288259443916838) (lf 10134659219)) (node (lf 34638441930775) (lf 8855473070163815612446) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311374647496) (lf 1135026961187029046) (lf 119311374647496) (lf 119311374647496)) (node (lf 3195149) (lf 8559955859918876213260) (lf 3195149) (lf 3195149))) (node (node (lf 14698373279) (lf 954849988058529820) (lf 990906279982137406) (lf 14698373279)) (node (lf 1515681) (lf 8043735273822407524396) (lf 1515681) (lf 1515681)) (node (lf 135805324288167) (lf 8855392030659290234956) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506491) (lf 7674521152677973508110) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3473789) (lf 882786895388966932) (lf 1335435)) (node (lf 3825541159) (lf 1035944469373550620) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301387) (lf 119854821228590) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488510795824) (lf 9372081014206750490710) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 80999653353768227677749252) (lf 126452763508782) (lf 7969786161343779700768) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 981871586225602590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486509076) (lf 9298194940028278063156) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577781975) (lf 138003474743352) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371656237060) (lf 139646903238734) (lf 828759092486406192) (lf 83418980840616371656237060)) (node (lf 11511308765289616048152) (lf 1080958476085477420) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553297944788) (lf 8486421110491804434490) (lf 138553297944788) (lf 138553297944788)) (node (lf 3277079) (lf 990879888347234316) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1080958476085461020) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 9298239971626505338924) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257865) (lf 9372026965513663807564) (lf 15638257865) (lf 15638257865)) (node (lf 3391821) (lf 738668408241160206) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 102263641554972) (lf 6789122477532624715798) (lf 319495)) (node (lf 15637815465) (lf 1080990361923141660) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 963869282075590708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 1144052852273938552) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590043142) (lf 1035926879268028468) (lf 7674701306558673305632) (lf 81605370723245044590043142)) (node (lf 12550840499) (lf 7822338308443889827870) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 954875276826345526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056379) (lf 138003474792510) (lf 2056379) (lf 2056379))) (node (node (lf 118208171548823) (lf 1144031962157006934) (lf 990899681972748336) (lf 118208171548823)) (node (lf 33539064438813) (lf 918828887084285996) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523571279) (lf 8855392020763685584954) (lf 8523571279) (lf 8523571279)) (node (lf 3326245) (lf 7010591487311040937996) (lf 3326245) (lf 3326245))) (node (node (lf 12819095695) (lf 918833285130780700) (lf 12819095695) (lf 12819095695)) (node (lf 98531217785703672605851654) (lf 102258474139694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 1144031961552699470) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342681) (lf 972855590743670798) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384583) (lf 963857190736281630) (lf 990888685111476246) (lf 1384583)) (node (lf 33538393350157) (lf 8855211861385427648542) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178579145) (lf 918833285265195060) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 138003474464790) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 102263507501114) (lf 7969786163542802956324) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 8486457123895660675102) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 972895731106496662) (lf 963886874261880886) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089213) (lf 639588116927201292) (lf 2089213) (lf 2089213))) (node (node (lf 5973155865) (lf 1144046255808168048) (lf 990906279579484216) (lf 5973155865)) (node (lf 69823216672799) (lf 9297996777246626889772) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443580581) (lf 9298194943326812946490) (lf 16443580581) (lf 16443580581)) (node (lf 3309873) (lf 990906276626694156) (lf 3309873) (lf 3309873))) (node (node (lf 11476983971) (lf 8053506076) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 1080966172666970158) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 8486466160781729382484) (lf 8389501005) (lf 8389501005)) (node (lf 3539303) (lf 7010438369321756573716) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 7674593213570546450452) (lf 286739)) (node (lf 56628540203047) (lf 1135019264605519900) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 1080980466318344238) (lf 13758980235) (lf 13758980235)) (node (lf 8523735119) (lf 981902374564741206) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476770955) (lf 1080958477495304236) (lf 6789149504627947126816) (lf 11476770955)) (node (lf 34637904994319) (lf 810734799580200990) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569923) (lf 954862085102796852) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 96765278126128) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237139) (lf 1144026464598868044) (lf 936839987327369254) (lf 1237139)) (node (lf 34638307581975) (lf 1080950780041494558) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311374549144) (lf 1135033558256894006) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211535) (lf 7010438364923710062604) (lf 3211535) (lf 3211535))) (node (node (lf 119857371824266) (lf 1080950779503951900) (lf 7969930296323065118788) (lf 119857371824266)) (node (lf 4765294659) (lf 8043744281021662281772) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365787996326) (lf 8043744298613848326220) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3547567) (lf 6125039686479826386958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1044916484390223892) (lf 1597603)) (node (lf 7046766629) (lf 1144030862041055260) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 126451891093550) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192074449) (lf 9298239996915272777818) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552835723) (lf 8053440517) (lf 7010591498306157215776) (lf 112711552835723)) (node (lf 11879686313) (lf 1134993975837900830) (lf 11879686313) (lf 11879686313)) (node (lf 121510330785989) (lf 1135006070466347060) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872496543863466164312) (lf 108858295500860) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 810731505810817156) (lf 1035944469373550597) (lf 8560118009296671146032) (lf 810731505810817156)) (node (lf 1531963) (lf 810742494550982700) (lf 1531963) (lf 1531963)) (node (lf 745551) (lf 9371864826031473524794) (lf 745551) (lf 745551)) (node (lf 3391773) (lf 7969732107153134878732) (lf 3391773) (lf 3391773))) (node (node (lf 34636831121423) (lf 3624255516) (lf 34636831121423) (lf 34636831121423)) (node (lf 13490495683) (lf 9372080991117006307372) (lf 13490495683) (lf 13490495683)) (node (lf 16175145129) (lf 963886874261880910) (lf 16175145129) (lf 16175145129)) (node (lf 3457359) (lf 7305658328797149446158) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1368199) (lf 131950321729564) (lf 7674566193072293806102) (lf 1368199)) (node (lf 3959791659) (lf 1135039055815114780) (lf 3959791659) (lf 3959791659)) (node (lf 5436465223) (lf 98964100005940) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 936826794463068174) (lf 974947) (lf 974947))) (node (node (lf 79174434898054) (lf 102258474139653) (lf 7674728328156437577760) (lf 79174434898054)) (node (lf 12550824083) (lf 918821193455861790) (lf 12550824083) (lf 12550824083)) (node (lf 5973401671) (lf 1080976068271767606) (lf 5973401671) (lf 5973401671)) (node (lf 1711436586065756220) (lf 972891875365814352) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963857191877664902) (lf 1144034160575987719) (lf 990906279042613296) (lf 963857191877664902)) (node (lf 68723570810925) (lf 981879282806997036) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523538463) (lf 8486466146488078221370) (lf 8523538463) (lf 8523538463)) (node (lf 3309863) (lf 855760899175579660) (lf 3309863) (lf 3309863))) (node (node (lf 2214846481) (lf 1080962874132037660) (lf 2214846481) (lf 2214846481)) (node (lf 127008023060679) (lf 117653515976750) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 1135026961187029070) (lf 1941675) (lf 1941675)) (node (lf 3473755) (lf 7674701296663068655630) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384581) (lf 86870479274014) (lf 990893083158052886) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 810734797835321374) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080978823225868432) (lf 8486421107193269551156) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1728691) (lf 137999447195680) (lf 1728691) (lf 1728691))) (node (node (lf 11879456911) (lf 1080966174076698682) (lf 8560118002699601379364) (lf 11879456911)) (node (lf 101716973625493) (lf 9371900839435329765406) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 116556286296118) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 7969633027961332547596) (lf 3162371) (lf 3162371))) (node (node (lf 14563877015) (lf 139647037456504) (lf 120959030247484) (lf 14563877015)) (node (lf 12819325087) (lf 7896125292435443646508) (lf 12819325087) (lf 12819325087)) (node (lf 129757942939812) (lf 9372026955618059157562) (lf 129757942939812) (lf 129757942939812)) (node (lf 3522869) (lf 6124985643284297842702) (lf 3522869) (lf 3522869))) (node (node (lf 1351717) (lf 102259816349724) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 112155421147182) (lf 7047159881) (lf 7047159881)) (node (lf 16175177933) (lf 9371909876321398472788) (lf 16175177933) (lf 16175177933)) (node (lf 3441003) (lf 6493974571253223391252) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 7010555462912068419604) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 119852807864348) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 981902372551442478) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114734831) (lf 1035945570093285462) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624270987) (lf 1144008872412823596) (lf 7969741125347505913888) (lf 13624270987)) (node (lf 34637770711055) (lf 810734802398773278) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369429) (lf 8855401024664405458996) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 1130517867491098672) (lf 8523800679) (lf 8523800679))) (node (node (lf 1728659) (lf 126452897726542) (lf 7674701309857208188966) (lf 1728659)) (node (lf 93696104730988573316399126) (lf 1144001175227400222) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853203) (lf 1144046255204073526) (lf 14832853203) (lf 14832853203)) (node (lf 3178773) (lf 6125039685380314759180) (lf 3178773) (lf 3178773))) (node (node (lf 981886983952547978) (lf 810742494416699420) (lf 990910679236673616) (lf 981886983952547978)) (node (lf 14161584323) (lf 9298122878036193493036) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 9298122895628379537484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260741) (lf 7010483402019495477262) (lf 3260741) (lf 3260741)))) (node (node (node (lf 303109) (lf 3506559) (lf 990896381558767636) (lf 303109)) (node (lf 11342766245) (lf 117655797940252) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 1135039055815114798) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057856721) (lf 9372081016405773746266) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7527046280383705464964) (lf 138547525812270) (lf 8560118000500578123808) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 7896044219945569435678) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 102259816349750) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496542763149099064) (lf 138002668585020) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 954862087250813060) (lf 1135023663256404052) (lf 936845484885508144) (lf 954862087250813060)) (node (lf 11585104750433446281258) (lf 7822230229749414133804) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1040471) (lf 1035930175722340410) (lf 1040471) (lf 1040471)) (node (lf 3211553) (lf 7674593209172499939340) (lf 3211553) (lf 3211553))) (node (node (lf 2080563215) (lf 119852807602204) (lf 2080563215) (lf 2080563215)) (node (lf 117111747322053) (lf 954862082686615598) (lf 117111747322053) (lf 117111747322053)) (node (lf 893003) (lf 116556286296142) (lf 893003) (lf 893003)) (node (lf 3375445) (lf 792711603769704462) (lf 3375445) (lf 3375445)))) (node (node (node (lf 598033) (lf 138547525812252) (lf 6789140491931134230550) (lf 598033)) (node (lf 11611234443) (lf 1144052852273938460) (lf 11611234443) (lf 11611234443)) (node (lf 100949364581849158054887438) (lf 7822257255745224917044) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811059) (lf 1130511268542185492) (lf 811059) (lf 811059))) (node (node (lf 1140973581) (lf 116557158711350) (lf 7969885240535582031904) (lf 1140973581)) (node (lf 33538930286613) (lf 963857187447881758) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 116553870327862) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980484317) (lf 1130531063778312272) (lf 16980484317) (lf 16980484317))) (node (node (lf 2214797335) (lf 1135033558256893957) (lf 882806686598266936) (lf 2214797335)) (node (lf 34638576148527) (lf 1144008871808253996) (lf 34638576148527) (lf 34638576148527)) (node (lf 663585) (lf 9371909862027747311674) (lf 663585) (lf 663585)) (node (lf 3457325) (lf 120955674787852) (lf 3457325) (lf 3457325))) (node (node (lf 10805829785) (lf 102258474139676) (lf 10805829785) (lf 10805829785)) (node (lf 8486466154191170060422) (lf 8053506094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 1135033558256894030) (lf 2056395) (lf 2056395)) (node (lf 3440993) (lf 7674728318260832927758) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1646737) (lf 1144001175697211422) (lf 972859988790181910) (lf 1646737)) (node (lf 97318390243469) (lf 86866653462558) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 954862082686828596) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 1130517866417356832) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940557) (lf 1135009369605242938) (lf 120957285400612) (lf 14026940557)) (node (lf 1098979476296319140) (lf 963857189729648670) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973401673) (lf 1035945568885194806) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 6124985642184786214924) (lf 3514795) (lf 3514795))) (node (node (lf 12416458905) (lf 1144052852877934716) (lf 972886377069330492) (lf 12416458905)) (node (lf 139650796044446) (lf 9298077842039919706156) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731273252903) (lf 954875276826361932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178809) (lf 7674512145478718750734) (lf 3178809) (lf 3178809))) (node (node (lf 99517145063587) (lf 1035930175722176540) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638012103) (lf 112158239719470) (lf 15638012103) (lf 15638012103)) (node (lf 1941677) (lf 9298140914424935563348) (lf 1941677) (lf 1941677)) (node (lf 3285391) (lf 7674566191972782178324) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 7010591491709087449108) (lf 1204359)) (node (lf 126455045701766) (lf 138546787237916) (lf 126455045701766) (lf 126455045701766)) (node (lf 12248998395249496195084) (lf 1135024762163740718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129722499121) (lf 9298239994716249522262) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 24740957888523) (lf 112159112134702) (lf 792721499374354464) (lf 24740957888523)) (node (lf 1450033) (lf 918821190502891550) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 8486484157588052852788) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798647) (lf 882806688678707256) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 8926462030) (lf 990906278371524646) (lf 46732801187861)) (node (lf 66524279136281) (lf 837764092583591980) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766869) (lf 918836583800078394) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326229) (lf 7010483400919983849484) (lf 3326229) (lf 3326229))) (node (node (lf 33537050976269) (lf 94563234840604) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 981879284820557868) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 981896877006602316) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 7969714093854136991758) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 9060073500) (lf 990906277163565076) (lf 1351813)) (node (lf 11879653541) (lf 1080983764853276700) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 1144052852273938478) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145137) (lf 1135033558257041510) (lf 16175145137) (lf 16175145137))) (node (node (lf 43433863667727) (lf 918833288956182580) (lf 936836688792485920) (lf 43433863667727)) (node (lf 1466419) (lf 837756400163045406) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 102262634922038) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007675) (lf 16846127164) (lf 1007675) (lf 1007675))) (node (node (lf 84023517438318590189256710) (lf 1080981567373705302) (lf 7674701315354766327856) (lf 84023517438318590189256710)) (node (lf 1126004372998078634) (lf 810742498980167724) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1040415) (lf 1144016568389845050) (lf 1040415) (lf 1040415)) (node (lf 3195173) (lf 7674638245168773726220) (lf 3195173) (lf 3195173))) (node (node (lf 10805829775) (lf 138546786975772) (lf 10805829775) (lf 10805829775)) (node (lf 7822338331541218279556) (lf 1080962874132037678) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909355) (lf 1035945568885194830) (lf 909355) (lf 909355)) (node (lf 3490133) (lf 990888684574605326) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605869320014184452) (lf 810734803271188510) (lf 990883187553255446) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 6862963501421172195358) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 8855274923874838855732) (lf 5436465225) (lf 5436465225)) (node (lf 2056437) (lf 1130491477466808342) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 138547391594550) (lf 990910676015448096) (lf 2214731789)) (node (lf 64324987297813) (lf 86869472296990) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 131948912164918) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783983) (lf 5903597691702104670220) (lf 17114783983) (lf 17114783983))) (node (node (lf 3825410069) (lf 1144040758115811430) (lf 7674701319752812838968) (lf 3825410069)) (node (lf 69823216705583) (lf 8043618180232095678508) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 9298140900131284402234) (lf 811075) (lf 811075)) (node (lf 3440943) (lf 7674728317161321299980) (lf 3440943) (lf 3440943))) (node (node (lf 87650737709102135901454371) (lf 117653515976732) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5436416071) (lf 102259816349742) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 138546787582030) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 8560226076996030562318) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7379454317793767374980) (lf 94566925910060) (lf 990896381692985366) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 1035914782559289374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 1080962874132250676) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 936838889090973732) (lf 7852433461) (lf 7852433461))) (node (node (lf 7674638256168252850316) (lf 954875280114745420) (lf 792724797909237798) (lf 7674638256168252850316)) (node (lf 1098979476296204436) (lf 8855419026968287068190) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901657) (lf 1144031961552699446) (lf 8120901657) (lf 8120901657)) (node (lf 3227913) (lf 7010429357724455305228) (lf 3227913) (lf 3227913))) (node (node (lf 12550660243) (lf 86865042718748) (lf 120960775290940) (lf 12550660243)) (node (lf 1564849) (lf 94566053691436) (lf 1564849) (lf 1564849)) (node (lf 135805726957799) (lf 1135019264605536332) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359035) (lf 6493929531958414721038) (lf 3359035) (lf 3359035))) (node (node (lf 99517413531813) (lf 1144016568389681180) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564335817) (lf 119852807864366) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 1080980466855444564) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 6493992585651732906004) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155659) (lf 3424627) (lf 6494001592850987663380) (lf 155659)) (node (lf 1368103) (lf 1035940071326973980) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 139646433083438) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 9372081013107238862932) (lf 8523735143) (lf 8523735143))) (node (node (lf 5033287691) (lf 954857687928700972) (lf 6789140497428692369440) (lf 5033287691)) (node (lf 26941189349391) (lf 810734797969588254) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698602707) (lf 8043735278220454035508) (lf 14698602707) (lf 14698602707)) (node (lf 2007221) (lf 1130517866820010022) (lf 2007221) (lf 2007221))) (node (node (lf 1220755) (lf 1135019265209892940) (lf 990893084231794726) (lf 1220755)) (node (lf 65425170178103) (lf 1035914783767707678) (lf 65425170178103) (lf 65425170178103)) (node (lf 977398781112287384) (lf 1144034160575987766) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244301) (lf 5903633720499123699724) (lf 3244301) (lf 3244301))) (node (node (lf 14698373267) (lf 963857187447488540) (lf 990910678028714046) (lf 14698373267)) (node (lf 1450145) (lf 8486457131592242069548) (lf 1450145) (lf 1450145)) (node (lf 128108608413863) (lf 954875279242330188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 7969669057857863204878) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3506557) (lf 936830091722719252) (lf 1597579)) (node (lf 7046766631) (lf 1080980466318344220) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 1135026961187029038) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488242360368) (lf 1035947769116541018) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81000833945388945089052676) (lf 126452897726510) (lf 990888685782564896) (lf 81000833945388945089052676)) (node (lf 11216124826914795126824) (lf 1035914782559354910) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510599237843) (lf 9371981916323250487348) (lf 121510599237843) (lf 121510599237843)) (node (lf 139654554501334) (lf 104460248924220) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 99516071190675) (lf 139647037456462) (lf 7674674293757002055728) (lf 99516071190675)) (node (lf 12416622761) (lf 94566053429292) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944780) (lf 8855355991966666555450) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293463) (lf 8560009903114404757516) (lf 3293463) (lf 3293463))) (node (node (lf 18144022421519) (lf 94566053412892) (lf 18144022421519) (lf 18144022421519)) (node (lf 11953868503918762827780) (lf 9372026947921477763116) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 132506789404873) (lf 1135019264605880396) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440973) (lf 7674584203072756809742) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 9060335644) (lf 720658407778156566) (lf 581639)) (node (lf 15637881001) (lf 126451891093532) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 981883680853508148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 16845135932) (lf 958563) (lf 958563))) (node (node (lf 81605370723245044522893318) (lf 1080962875541815348) (lf 7969849211738563002400) (lf 81605370723245044522893318)) (node (lf 12148170915) (lf 7896125284738862252062) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 963882476215304246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2072701) (lf 1130517868833275972) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 1080983766262743130) (lf 8560172052492199690288) (lf 118208171532435)) (node (lf 68723570860077) (lf 94563234922540) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107553823) (lf 954865383637680186) (lf 6107553823) (lf 6107553823)) (node (lf 3211559) (lf 7231952416195958210572) (lf 3211559) (lf 3211559))) (node (node (lf 855771900802154638) (lf 98961281417244) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 98531217821732469624815622) (lf 112155286749230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 1035947767908483150) (lf 1958125) (lf 1958125)) (node (lf 3359067) (lf 120955809005582) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646727) (lf 981871589245796382) (lf 828744798835245078) (lf 1646727)) (node (lf 33538124849165) (lf 774706005379743774) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579089) (lf 7822338320538517733428) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 1130500274231050272) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 102263641718842) (lf 7010591500505180471332) (lf 5436219409)) (node (lf 101716973740197) (lf 8855392005370522796062) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 981901273039798326) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089201) (lf 7010402336126691033100) (lf 2089201) (lf 2089201))) (node (node (lf 10268893333) (lf 138547391594616) (lf 990910677626060856) (lf 10268893333)) (node (lf 69823216607263) (lf 9371783753541599313964) (lf 69823216607263) (lf 69823216607263)) (node (lf 15637979301) (lf 9371981919621785370682) (lf 15637979301) (lf 15637979301)) (node (lf 3326257) (lf 8560226075896518934540) (lf 3326257) (lf 3326257))) (node (node (lf 12013854883) (lf 138546787041308) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 102262634922030) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 8855401042256591503444) (lf 8389500973) (lf 8389500973)) (node (lf 3309929) (lf 7674521155976508391444) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 990883187419037716) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1144026463994478620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 116556286296110) (lf 14698504387) (lf 14698504387)) (node (lf 8523735087) (lf 9298140915524447191126) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 94566926450732) (lf 747685503100567584) (lf 13624254603)) (node (lf 34637770743847) (lf 7822230222052832739358) (lf 34637770743847) (lf 34637770743847)) (node (lf 14698569875) (lf 9298113875234985246772) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 138000520937520) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 117656804573262) (lf 972868784883204134) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 9298239963929923944478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311240331416) (lf 1144040757645852726) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244303) (lf 7674521151578461880332) (lf 3244303) (lf 3244303))) (node (node (lf 119859250970770) (lf 86869471903772) (lf 8560226106682844512324) (lf 119859250970770)) (node (lf 5033746499) (lf 8486466138791496826924) (lf 5033746499) (lf 5033746499)) (node (lf 1108013067185733798) (lf 8486466156383682871372) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3178821) (lf 6493974567954688507918) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7305766418486741418004) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 981902372551442460) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 1135033558256893998) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194321) (lf 9372026973210245202010) (lf 16175194321) (lf 16175194321))) (node (node (lf 112711552868493) (lf 8926461998) (lf 7674674284960909033504) (lf 112711552868493)) (node (lf 132503030833321) (lf 1144001175226859550) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510599237829) (lf 1144013269855305780) (lf 121510599237829) (lf 121510599237829)) (node (lf 13872496543863466164280) (lf 138001997414460) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 954846693886673028) (lf 1035944471454072916) (lf 855780690384879664) (lf 954846693886673028)) (node (lf 94905178124558541550665770) (lf 6862999537914772619308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1040475) (lf 954865381221711930) (lf 1040475) (lf 1040475)) (node (lf 3440925) (lf 6789149493632830849036) (lf 3440925) (lf 3440925))) (node (node (lf 2214846479) (lf 102258474074140) (lf 2214846479) (lf 2214846479)) (node (lf 117111747289283) (lf 98959670804526) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080992019110232232) (lf 981901273039798350) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244369) (lf 7674593210272011567118) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 131950455947292) (lf 7969714098252183502870) (lf 1630343)) (node (lf 3959808043) (lf 1144046255204073500) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1135006070465806388) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 138003474399246) (lf 974931) (lf 974931))) (node (node (lf 86871083442310) (lf 8926117942) (lf 7969876233336327274528) (lf 86871083442310)) (node (lf 837768498751226002) (lf 9298077834343338311710) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973401623) (lf 112158239719478) (lf 5973401623) (lf 5973401623)) (node (lf 1711436586065690684) (lf 1130522267685158992) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 963857191810515078) (lf 1144034161180262490) (lf 8560226095687728234544) (lf 963857191810515078)) (node (lf 68723570810909) (lf 1035922479140749356) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523472927) (lf 8855401027962940342330) (lf 8523472927) (lf 8523472927)) (node (lf 3375405) (lf 882782497342455820) (lf 3375405) (lf 3375405))) (node (node (lf 2214830105) (lf 98964099989532) (lf 2214830105) (lf 2214830105)) (node (lf 127008023044291) (lf 119852807667758) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056431) (lf 1144034160575987790) (lf 2056431) (lf 2056431)) (node (lf 3539291) (lf 7969849201842958352398) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646725) (lf 1134993976442454046) (lf 855766396733718550) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 86865042849822) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131955422757008) (lf 8855355988668131672116) (lf 131955422757008) (lf 131955422757008)) (node (lf 1126035163149123762) (lf 1130511269347491872) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 14026940559) (lf 1080966174210916410) (lf 855774093315112996) (lf 14026940559)) (node (lf 134702591025317) (lf 8043744273325080887326) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1135023662652096566) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 990869992742436876) (lf 3195139) (lf 3195139))) (node (node (lf 10805780629) (lf 1144052852273938437) (lf 936856480001851452) (lf 10805780629)) (node (lf 17114325179) (lf 8043699245025388494892) (lf 17114325179) (lf 17114325179)) (node (lf 134155989450916) (lf 1135009369001230394) (lf 134155989450916) (lf 134155989450916)) (node (lf 3359031) (lf 6493920524759159963662) (lf 3359031) (lf 3359031))) (node (node (lf 88253503491431971867082756) (lf 954865381221548060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 963882476215304238) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 8486484175180238897236) (lf 16175177901) (lf 16175177901)) (node (lf 3457387) (lf 6789122476433113088020) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 7674638249566820237332) (lf 1335429)) (node (lf 92370185240710) (lf 126450682937372) (lf 92370185240710) (lf 92370185240710)) (node (lf 42336231399437) (lf 1035945568885194798) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 9298194958719975735382) (lf 17114718439) (lf 17114718439))) (node (node (lf 1400971) (lf 98964972404782) (lf 990883188224344096) (lf 1400971)) (node (lf 91277957943850287122169894) (lf 9297969747952281223198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 46734814781461) (lf 963869284357554228) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800663) (lf 972874283179769904) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 131950321729614) (lf 7969849215037097885734) (lf 1220629)) (node (lf 1515577) (lf 9372080983420424912926) (lf 1515577) (lf 1515577)) (node (lf 14832853195) (lf 138546787582006) (lf 14832853195) (lf 14832853195)) (node (lf 3195157) (lf 6493974566855176880140) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 94561624227868) (lf 8560262142076933308496) (lf 18143888187405)) (node (lf 13624729795) (lf 9371909854331165917228) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 9371909871923351961676) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293509) (lf 7231844330904412749838) (lf 3293509) (lf 3293509)))) (node (node (node (lf 565253) (lf 3539327) (lf 7305793440084505690132) (lf 565253)) (node (lf 11879653543) (lf 1135024762163740700) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 1144046255204073518) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177937) (lf 1080990362460094566) (lf 16175177937) (lf 16175177937))) (node (node (lf 918828891447050372) (lf 139646903238702) (lf 855771894291857440) (lf 918828891447050372)) (node (lf 16174686377) (lf 8043618172535514284062) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771093) (lf 954865381221548086) (lf 134704738771093) (lf 134704738771093)) (node (lf 1024123) (lf 118753900298300) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 1144030862645379156) (lf 972874282441343024) (lf 1237015)) (node (lf 11585104751532957909034) (lf 7896017206044386557996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 712735) (lf 1080966172667134010) (lf 712735) (lf 712735)) (node (lf 3244321) (lf 7969741114352389636108) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 126450682675228) (lf 4228112407) (lf 4228112407)) (node (lf 13758963909) (lf 963869282075574318) (lf 13758963909) (lf 13758963909)) (node (lf 892971) (lf 1135023662652096590) (lf 892971) (lf 892971)) (node (lf 3391829) (lf 7010555459613533536270) (lf 3391829) (lf 3391829)))) (node (node (node (lf 335897) (lf 139647037456412) (lf 738672806287671318) (lf 335897)) (node (lf 12550758563) (lf 774706000413687838) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 7896044232040197341236) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 936830092997951508) (lf 679987) (lf 679987))) (node (node (lf 2214731791) (lf 119852807667717) (lf 7969930276531855818784) (lf 2214731791)) (node (lf 31339638464533) (lf 981871586225799198) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 117653516173366) (lf 119311441748119) (lf 119311441748119)) (node (lf 1139548161054703836) (lf 120960775381080) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825410071) (lf 1135033558861054054) (lf 936849882932019256) (lf 3825410071)) (node (lf 34638576148511) (lf 7527109346167288709164) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973352481) (lf 8486484160886587736122) (lf 5973352481) (lf 5973352481)) (node (lf 3506477) (lf 1044912086343712780) (lf 3506477) (lf 3506477))) (node (node (lf 10805829777) (lf 112155286749212) (lf 10805829777) (lf 10805829777)) (node (lf 1035945575462789254) (lf 138546787041326) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056363) (lf 131949449314382) (lf 2056363) (lf 2056363)) (node (lf 3473761) (lf 990900779202691086) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1384601) (lf 1144001175226662919) (lf 120956345876502) (lf 1384601)) (node (lf 130303739076749) (lf 954849988058660894) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 963869282075787316) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 1130522264463933472) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879587985) (lf 1135009369739460666) (lf 7674701308757696561188) (lf 11879587985)) (node (lf 1098979476296319124) (lf 9298122870339612098590) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901719) (lf 1080981565829988406) (lf 8120901719) (lf 8120901719)) (node (lf 3383707) (lf 6493920523659648335884) (lf 3383707) (lf 3383707))) (node (node (lf 14563942553) (lf 774706000279355420) (lf 972891874627551292) (lf 14563942553)) (node (lf 12819308721) (lf 9371864818334892130348) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563847118798918) (lf 963882476215320652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227961) (lf 990873291411587086) (lf 3227961) (lf 3227961))) (node (node (lf 99517413499043) (lf 1080966172666970140) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 1144026463994478638) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 9371927890719907987540) (lf 16980484301) (lf 16980484301)) (node (lf 3375473) (lf 7969714097152671875092) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 7674674278363839266836) (lf 1335431)) (node (lf 1384489) (lf 139646433083420) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 1144031961552699438) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454063665) (lf 9372026971011221946454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 24740957921293) (lf 8926117934) (lf 7010555469509138186272) (lf 24740957921293)) (node (lf 26941189365777) (lf 86866653528094) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544182333624451366932) (lf 8855419039062914973748) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986667575) (lf 936849884207251512) (lf 7986667575) (lf 7986667575))) (node (node (lf 83417800140907063963435012) (lf 9060679758) (lf 8560226090190170095654) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 963864884029014060) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766861) (lf 7822338323837052616762) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162391) (lf 7231844329804901122060) (lf 3162391) (lf 3162391))) (node (node (lf 1279055281669775380) (lf 954857684640038940) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 46734412161093) (lf 9371927868729675431980) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757367775272) (lf 9371927886321861476428) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3260743) (lf 990879888481452046) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1613957) (lf 9060139036) (lf 990910675210141716) (lf 1613957)) (node (lf 12416524453) (lf 119854821228572) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 837768490630168628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789224625) (lf 1144040757646000230) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 81604190059559036492267526) (lf 98964972617780) (lf 972865486348320800) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 9297996769550045495326) (lf 3691421747) (lf 3691421747)) (node (lf 8117540287063797563540) (lf 1135009369000722486) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072827) (lf 127550328954940) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546404981246148614) (lf 117655797940229) (lf 7969849220534656024624) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 9297969755648862617644) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107619407) (lf 7896161328929044070458) (lf 6107619407) (lf 6107619407)) (node (lf 3227941) (lf 7969786150348663422988) (lf 3227941) (lf 3227941))) (node (node (lf 12819112095) (lf 139646432821276) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 98964099989550) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 1080981565829988430) (lf 811083) (lf 811083)) (node (lf 3539285) (lf 828740400788733966) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1106053) (lf 86870478733342) (lf 792716001816215574) (lf 1106053)) (node (lf 26941055131661) (lf 774706002561171486) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965263) (lf 837768494790950964) (lf 7583965263) (lf 7583965263)) (node (lf 2007251) (lf 82470016352278) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 138547525812278) (lf 6789194542823244169252) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 1134993975838097438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 8053702710) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783935) (lf 6051171644292049518604) (lf 17114783935) (lf 17114783935))) (node (node (lf 5972893717) (lf 1144040758250029158) (lf 7969849224932702535736) (lf 5972893717)) (node (lf 69823216705567) (lf 8486340038001930223660) (lf 69823216705567) (lf 69823216705567)) (node (lf 811043) (lf 9371927876426256826426) (lf 811043) (lf 811043)) (node (lf 3457327) (lf 7969876222341210996748) (lf 3457327) (lf 3457327))) (node (node (lf 11208532131) (lf 119852807667740) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 954865381221548078) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 139646433427534) (lf 8389533805) (lf 8389533805)) (node (lf 3408231) (lf 5903633724897170210836) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138699) (lf 837764097616855084) (lf 8560145016600784257046) (lf 1138699)) (node (lf 1062946280693907596) (lf 1080950779504082974) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 98964100202548) (lf 14430150867) (lf 14430150867)) (node (lf 2072821) (lf 936838890701586468) (lf 2072821) (lf 2072821))) (node (node (lf 1204243) (lf 981896878013235276) (lf 990888686185218086) (lf 1204243)) (node (lf 31339772796967) (lf 981871588239163422) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048106303450790821912) (lf 1035947767908483126) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260681) (lf 7231790286609372577804) (lf 3260681) (lf 3260681))) (node (node (lf 14698143891) (lf 837756396002066460) (lf 1044953867785797692) (lf 14698143891)) (node (lf 1564833) (lf 1135001672419491884) (lf 1564833) (lf 1564833)) (node (lf 131407277777095) (lf 1144026463994495052) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 6789077437138304417806) (lf 3391803) (lf 3391803))) (node (node (lf 11611218085) (lf 112155421147164) (lf 11611218085) (lf 11611218085)) (node (lf 15638077641) (lf 126450682937390) (lf 15638077641) (lf 15638077641)) (node (lf 7584211047) (lf 9298239993616737894484) (lf 7584211047) (lf 7584211047)) (node (lf 3482023) (lf 7010501419716539875348) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p35571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17120eec73b03b90176381805c8df71c0402e46f98df60172378c6f900b9004637880108ddf1bbc008432f8d7a0cba19bc6bd066d0cc635e8330866b1af419a46cf8d6e1b3a8d2c6b72349144e35d8512a537013c94d52038096480a92ac04924a9487e026921ea54b08d410b519f8d7e467a17ec04f05f9053e025814ea3ff1b148ff51f3812e47ca8f3c03b23cd478e11d91e2a3d700ec8f54219809a086210ec04d04390f5602783d487a7013c1e943d1809e0f421ebc04f07ad1b8e36086e28437013410d45198d8614628cdc6c3233502de01c80b6816700e40594133807604ca097c03b025d04b601d812c819b012406640d1809203420a5c04b02950536025814c819f012406740cb8092032a05ac039016902e601c80b8826300ec0984149809605228dac03b0269081601e8204877b00fc1de433d8d8a0cf2376c6b723691b5e35f86d681931bb400840958192024c04a85daa547096412b866f25431224245802ea53f43f4892830920bd4a763038578a5370e5c1e95299809e139294bc5390a6a370a94ac47f09854a4e29c852f1b994a467ad9035032e4322947c3f307f20e6a946c01b003a06328e7c6b7239d4a2e2ad860b0d3a08342bc477d85660a0a328c6b70ca11bde37b877c8d971adc36552098566094c13e47558ffe1d52366c6b70d9946be12791ae8ca31b2c90486508f5b1ffc3d651cfa39e1df226ac4d50cdd4a26167866ea50f1af41278355065d4a163af87828eb720b43ad52838c261632940c6070aed1bf640586fd00b91ebe3d7805ca4ff136c0e3471f90321c7a402c821100a196239bc7370e4549f63e0871790361c5a93dcb4106862d9a93cc7650fa21c4a93bc101027949ce360927324eb14ac296852f1b8949ce36186c124e349c470885331b9d49c629a85391b75480e0b681488e0b480c382526f86c62fa2931ccbf24c6346a3b8c8130ee1201e40988070cb11da641087688e172064385473790161cda936c7e30f0549ae1aa8d1aa4d3206c382526782ee03dc03e526586b2498e1ae8bd6a4c303e403e525f873a127292ec7b509411ebe37e880b0f5d1cfe405873ea4b703bc03e419182f201f20c7c1910046063a263c2b9056e01f225fc4bf0cbe131a92cc399072212f2909c2cd059610328e6c6bd23991e1e3c687868fc71ffc3f1482b8d7a0d6490946db8d7a0b0c1ab832e8ca320ac3be86b90db619441975257a386207292ac0ed01950f061e08576a4a7198416584bd075e00ba928c5e901464702927d03503324322926c35122d9492e1fd807c991b083414d47398e721bfe37f805c8eef202c3bb477b848216ba3a7c7d10ef51bde37b874e8fdf1fbc2e2481f8cf23232379c6f3103d492622d8624a48f0eec21f47c7905a1f1a922c6e5195d1f6603a807903b11bd637a87d8829f04340a752438db21baa284c317053a0e22282c50500f21422920c483090a00ba91fc6c506e61b8a91ed2090eb513ae3fb862489cb13ac33284e4a477183c35c869906c61b6a91cc6b90d2a181c36d457b8ab615ea91bc23b046a15aa3f4c6f70fd21712368c6d10b8a207441687e88f9320843e452358132061c207802e881b1034204802ea46700ac0c652318fc220c23d4c7ff0f5148be2f1845b0806028c20f522d8c4648ae40f88210ff148a68d087f6a44f17ec8f752258c02488e35c86daa44319fc2f8856aa43f079c10e521d8bea47ba90dc2a10c494866904882a8fc3204c3f0521784960a8414b52158ba6173c19e47eb8fd61712909c2c3065d484612782c3066d483e2ef86c98d6e1b22906c5c72419466e240919aa41b19fc2b5520b890e13b2904c82d10391d7e3ff875e842f013410b46ff8fea1bfa17ec39107a50bce179866105f9481e0268237042d481638b920390361cd2900c0dd03a5042608581090cdd47fe162833ca3fb199c33684e2a1ab47f486a83dd21ad42d685a909b046642a285ac22f046242d28fec3df07d2434a8fdc03b02e201f28f1c58707ea478a8fcc68705ed47de8f785db0d8606528fac237046a09ea8f8d1f121a20f8c86d51f38676079412d51f187d60f9c86651ef8d8a094c2ed51ed82f210048f65085844608a484251e3809a478a8f6c04d047201f28f5c107025947a61178320a3cf041c0b8812ca3cb102c2ed51e3843200b41ea51e187e211c28efc63b08e5477602783f500f9476e36086a10cdd476608382ed0259475e05880b30bf609ea8eac37b0706427a058c03901611cf640d873c870308d48e9437986f20e0489751d3809a077c10c51d1809a08dc10d40018016000c000805d07861be43cdc8190f35473e37b881d0da1473619a86570a25472e1ff807ca3934724368881d0dee1df4401832f0b8219628e4c5b30b6e1964197880710261e028e3c7ab0b8a1bd43f851c582fe060c01751c3905a1df28d5d1ab1c7511be35c82c30d320cdc8d986da88d311a403a846ea3831164201841ea36317a48d851bf8bf209fa8dec2c505f546ee1d8802ea373080c8dbc3bb0ae146d633d85e7069a1b2a8d9c82f0eff20843bf51b1814609ba8d7c2c1065d46b61fd85ae86ef09ec1bb82f4a35714e46e851a98d72183c12586db234f171441787eb90421faa8d2c6730bca1b2a8d1c2c306694686416882aa33f1a0436b519d814606828cdc51d0a314666127824d164d) (ReplayFast.packedGroup 6 0x1a0c36b4437884e10dc2ed432382be0404268813e80a3014402986ab06454fc6217846aa7df0b2419553ed858e0caa9f5c43108d54fa6089866ea7cf00ac1e853e5820204829f1c2eb02594f8625a812ea7bf136c0a546358d0a18d42b853dd820e04ba9edc3d30b4611c29ecc08b01654f5e04b818ca7ab0f4c2d1846ca7a70c240ed8212a7a301c423553cf823e4e1409e53cd859200ba9e5c63b08e14f26259812ea78f29d429c8a84a78b11c49e1c0710a194f0604480e901954efe3268655277b488c8d9d1b3065d4eee04693b981ea02ca916d22d0d914ede0ed81f2a49700fc9254e55806600dc72a53b5890e139a9d9d1770aaa42fa9d8c6892482130a9d7c5b124454eb635d86b91c654eae39d880ca753154475a53a781b2035c85153a581ca036c7c753a38df64e863e885a0a73f4e74657867d1c094e7633a867719214e6e96686cca4634a8427347fd8d2a48e491887fca733199c33684e6a72f1ee4418539583b607ba9c9c03f0072110a9c8c351271f179c367538d82e646d29c5c4f1023a4e2623b84a0829b05a40a6538781d6033a9c2c7170e414e0e045818ca70307b48d8537f8ed60b829bec11d05c14dee22c8d90a6f319cc36653778cf24ae29bac0bd1f994dce6fe8de709f2386a6fec4f709e237f29b8d2a306794dbe2f286cea6db0afc188536b84964cc29b4cd3708b2349a9b3c1ed073a15c29b2c6890cdd4d8e08e8a4ea6c30d0c401535f8cf21b329aec68f100d4d6e2db8334a6b316dc3654b718bca2dc29abc20305f54d56637845918f94d4e16292a323fd4d4633d929ca5771a1c95d534f850210e42b8534d8d4a19ba9a5c5f326931a1c2b453478bce1b229a2c69d0d2638da615c60f18554b6633d92d886ef080c1bb833ca687179c1a88268a683059c0a4533f840615aa5b8c5e716e14cf6918928aa6771a942c6533987d61eba99bc5930b1946e634291b8a66b0d3c33d86cca6671ee43585331817a184414c532f8ce619e46fe47398e72074a996c07b00ee143a995c39109854ca6339929ca64f176413f532585860cc2991c16d02994c861b0835717c94c7e0788442a63b4c7465483411ad54c761a7834918b94c6e11c821aa63301cc03b81d8a62f164c2b54b3b96760d3c1a58ba4967732a41a88b3aa62b0cec2ed531388fe1302988c3af09794c3e0388472a61b0b1417b530b8d461b8a984c16902914c1e10193058bea15c2554caa90a763372981c0710a1d4c061b792f6a5ff13140bb83f90a194bf6129833ca5f70b1433752f9849a0cd23d7c7af08c5024e04980d0a5ef094c8ff52f584ae096492052f3811a02c2978c1f704f54bbe39881a0872b0e541de52ed804a0b3a975c82f25d31bcc36452e38b16163c2e3923725c6085a973c4810979486690c86caa5cb078c10252e383be15aa970c39107a14b7e30b86a107e610042c552dd8476085a96dc3370492176a96cc34f0d954b5e33c929ca5ab0e843c5805c87830f04969c6ad25a31ec440652cf8be60edc2b452af8be24aba966c6f3101d48262019208a59704340b58148a59305e428752c7848e16ba962c7650df54b0e0b8812ca583024406852bf8776130c084812ca57b1bec3b282a8a577080c17a52b98bce1b2a404c233044a202295bc6ef0e194ad609f92b38e3e1bc2958c6850ad14abe33f8568a48f17cc923525581224952956c10d03154aae28d92a989021462953c2c1066d46760e5919ca53b179436452818be61a141dd8568a4ef093c1a486cb24a7495c199521781de033a908c0f903b1482635b824f06921b428ecc2b1055a01f28ebc10d0291475633a84f90d59473637d8765055547262438518a35f13dc35651a3849e0cda416c2450b5d20863f587de903713cc3564819859a494a409c6b7239102560248094902310148e6480b8072475a1e0c69b078111be1ac846e9013156c94e48038d7a46ba3ffc04324ed1ff62ad92808efb17bc3be47f58bde48223f9c605242d1fc61aa9210826b00e409a47ef870a47523eec17123b10cce35e8332823f00cc08f45778ab615da0f8c03503e107ce01a81f283df00d40f743a3806e0e8a1d0c03707410e9601b83a4815300c405440a580620292053c031014d02ae01880aa827f010c09f413d808604f20a0c043028104ee021813a824700cc09140bf808202fa061c0410185030602080c0818f010406340c580820312108c0450421084e0228212841f01141074125806604921d3c037074d08560228214824300cc09047db8d7a468a1e2c04707890f1e02383c68787011c1e143c9808e0f222bcc55b0af11d4641087508e5b208439647a590421e923dbc8210f6d1cee416873a8f6320b43ee476f905a1dba3cac7f50f291d2e3fa874a8e831fd43a047098fea1c22388c7f50e211e7e3fa87b08f271fd43cf478d90161e4a3a4c80b0e911c8e40587228ee71e343b9476d8f1a1db23acc78d0eb11cce3c687328f7b1f6c3de47ab8fb61eaa398c7db0e611fb63ff87ee8fcf1ffc3fe41dd902607723dcc81310211dae409876a8f33204c3dc478b8f161e623e2c78b0f891ece3c587b28f431e2c3d047d18fa21f9a3b2c7d10ec91d363e8874c8e871f443a146ef90361bba3c8c81b0f21032640c80c88f1320643c446599012196239dc8030cb117163f985c48e071fc42e247018fda)) (q (ReplayFast.packedGroup 6 0x562489b84d12b16086487e822121c2159c898838d2b1e404c24c83a50f1e1e6c38f83c704120c8aac7c1710655562e10f9589226e168c2d2832b00e205d4ac5909cab1b0694ab4956eab17155c2389134ab1305e41955517878e545c1d25587843e561689d82272afd560e2c38218a9cb55b4a728553226d56062ab913507e20f42abfc21721f955f60bc957b88021432abcd4b9040955de21c80b2aaeb05e4200850aa4c3007400a83f724c155ce07880b2aae3047c90281d2aadf032c7da556d870a4272ab5c21f0e3e1e6c07f802909a204fc1e485730412086487e5569834e559e086905eaacb124c24c83bd2261558e1c883ef0779141e1fc8506aac31aacaafc385224955761ee83c2aab7091c03e5559883244e42579130aa171d3c39354fb82a6542ca7d555787e60f42aaac1a5034e4f047da5553821a052aaa8c08901d202caaa7c4d30785553612091dcaa9704140a5487590f221d403e554987fa1432aa3c2250442449417690e0aa8b022c4055543820e4f229fdc04727f5550600a801d00f954fe0f182ceaa7b004c00d807caa77042409742ef85de0b9c337553980e201d4286847f0a1d54de1fe80f908d554d640287df0af554ce21c84af077954c6023838d25a9477e1ff91de826304c417482f10cdd54be0d594d6aa5b023404785daa96b08d4a5a552b889e0302a94c07300f602d401383bca9f300cca7c55278066057c1f494f8aa4b071406753e1820e4f82a91c081083202a2a90c0e90161547e23f84ecaa3b00e4078807caa370ff4239551987b60e341e183a12a2f1e443ce541587b201d43c79415082602caa8ac4d10279544e13180a8aa2308ac1828320a79305cc9e4550f84424edaa86c247047e15aaa85d38502415426238846b2a0f17b422352e187de4b828e5c0fb239554161ff846d08260e8aa81c03707ca1bfaa80c3f7085e12e41de54ff896653caa7ec15329f7040409d54f98dfe1c6409054f78dfe1aac3bc8324a9eb05cc259850ea9e7059c082812ea9e310d405954ef8df21c5c09254ed886a11a2a75c61f239953a600d80610165539e04480cca9cb05e4a71c3f30a1d5386392813ca9bf05bc8da54dd820e04ca270c16709c1536e38580bea9b3008c05954d782aa04f2a6ac7950e49534e011812ca9a30cd4a67c5c30a254f161fe93c4a99b01743c583a6a9970fdc07a843108e54b1696282a4a99303d423554c789664e32a62c825103a1f9c8e1935b0c41530e1ff863f298303ec23854bf8cfe1b5aa5ec6010d1a488a99fc687267d52eea5a94b98bea15a29efc16d27bd1386082812c89bf137c270866ea96f04140b3814aa96b077c10254b381e602c2a58c29521f952be1658257067952b62c892dd0b1552ae2b882410ad12fb6230845f17d952a62f983b10ae1529e2fd8280a94b05cc8f554a381e603ec221531f81f24c7aa50c5ed08ca0ea4221549f8c820e22a4ec5390a7a29d2a4dc699244551f6a3e945da8ba26faa4cc6a526a5525e3529364a92b130c21c84c0a6cb11fc9b2547da8fa1b9c4dc547f83663e4aa3ed47d136a51fc29589b2a9271b24966d2cd0d5952463dc94898aee1ab41df84ef09c551fe4dd9489136e16542ff89b128ba26fca2686e5137a177c22f947ea91351744df86a32911523e0148216a91b51a4310548b8d4252261b794128783180c2ad85950781521e96686b0a90b1ec440e5483904a1f9c310548180e20522a3fc62124561b22a3ec9b1030a14ec4bc547b890e138aa3cc5f504fd51de290919ea8eb14748cf547390621ee435653cd84a209549e654718f0e20dc91151b78d0a46daa37c769101d51b691185bd065d51ae3b587b9100e0b8424a86b0a8d31ee43fd5465a72e488aa26d4652899519e1ce841aa8cb517437289bea8c718042f084610c415186126832ea89b51344de545f8b260a74311545d8a7226c2a2dc27b05020ac405951b98bf646e2a2cc3af07350dde1bb85df28aa0d24364867317cd515e33382f4a8ab177c367544f858a46f417a8171025d0dde2ef86cf0d920d44338867306ee513aa29c5670985514610185f504f50dde1628b2704a617d41bb544f8ce619ec5df544d8ce626eaa25c4b905e520063ac8800a8930a0c13f81f704aa00baa23c3490d9d511633d83430d95510e2ef867b0d914cfe2fa933ea8832f7c5e5c35917954d4e3629352a87f19e436447e5a51608343f28773062950f60148023028648c2a1dc295041d04460a5810f8222043c3375439896650c2a1bc499286b040409144498b8e174422144418892172c220443d887a10b42ed543387b60e340909405074150c60b7812ea85f17d42b5542d834a4f02a15c16b04720caaa14c30d0aea084aa13c1a50195509601880e10de1508e2bf83d287ab160c26c83d4a8430374018804302021be438b941ca83f05d4075924aa83b065c090541b880215c42f585aea8331a1c2b854178f421ca2a0ac499071a0e82a09c6170dc550462d7940f80ee1432a06c0fb08e5502e07a8470801b04ec006820ea8130fd41eb52ab88164aaaa03c5c70ba211125c1d40709f213dc5c15407971213c45c954058f161c72a01c1770a195006a00852b0a662ff2a00cc150a5a2fea9ffc07b00e611c29fec10d240548b62ef922ca7f70f8437e53f98b96176413d53f7864e0e229fac5f927e7) (q (ReplayFast.packedGroup 6 0x3ed4a0f85572139027e249800f0176438480991390802027c82f816d0a1d027e0a98401006603fc9ca909d01ba027c08f82d72592449204fc0430802042c07f802b0e2a1c6438f86ff013e4fbc89983db07ba44c489a811b885e0ef204fd395213a142c264952e801f02ec8709013001e124c08d811d013e07bc79d9139021a0454089905f282a31c489b939582ee143a638d415008600cc085802900563a3c24c9565226210bc89a856301c20fa433786f90e7a543cac841ef8046007407880b3024644dc24c95852261048e2008580813f046c2498033021603fc011802b213a065c79d9139021a07bc82f8043282a555404f91372a6644c4091913507c61bfc392954729ad048e07a84352776202a04fc4992aca10e4898400f817643848098033021603fc01194d5021a417c0a9800f213a065c79d9139022a044caaa809f226e048c89981ef18e20fa41f29135226210bc9dc4c7182a6010c019810b01fe00ac37f872529ae1324ac041ef81a603949ec84352269048e02183df2a2a1c940e886fe813f4274aaa8153008600cc08580ff004600aca999131013e44cc1ed8123016601c406986ff0e4a143426494d682470f6c20984352a62039489a409f9d1e054c07f802b07aa19bc258850f27de05e439091250e2e0b5c091400fa0265354086905f02a602ec870803302163a3c08a81132aba3cec89c800f2a82034c07c9135013e44dc287850d09625564257866f226213641f195312265027e07c913501a6054c0218033021603fc1f486ff0e32048c16b955e801f404c05d94d5021a417caae8f3b2272054c02190e10066042c07f802902ee05d489b912505e60b5c09187190e82027c0f79395001e43f4141958322650a0e1ef9504813f042c04f80a30dfe540c1f49131226a10bc27d8c7084f309e42e68282aabb054c870810b01fe008c00e80292a3a03c4058817504ba449416b81230e321d049ca957ea9ab559ca0ac401226e057c1fd913107ea44cc1c683ff226a0f6403a80ff00461344a0a879b0e3e5574a8a844f29a902ee05d9566a86f1374abe541d8052011c02291332b0643f29edc4990a1e44da8efc4db07a102ee80980bb2266159c89891df07ca44dc07f83e3226a0fd49ea909d283a0fd401593da873f02041cf541d83560f8c89a805502a603bc07a8fb51e7602041cf870d0e420304299952e873f065c02a92690e2e029c1cf941ca7ab05dc07c9540a3bf02ec899856722620fd48098153008600cc085801d005200ac8ef83d527aa01c406986f10dfa1c7c383943723c64274a8e80f901d63cec89a8fb52a4609741029453859247e2a1bc023003a00540148e8f2afa4a84177832aa7ab054c02180330216005401591dd27de1c949ea86fea7df05dc84e817923c703fc09b81ab2a5e04ec26491e3253d4f560bb909d07ea03949ed9134a3bf02ec899856722620fd4809913709324fbc9ea912528a612641fa815301fe00ac8ef83a70f1e1e443c5871f0f821c74a1b83d1099204fc18c84fea3bf008c20980b31e7610648ef9134a8a712640a980430066042c07f801d01a60174a7c878b074e514c84e81971e7603d4a11c55722694f56014820502a6010c019810b27aa01743c583a70826508ca47c0710655514e038951d01f23cec20c9134a847054c0858023002a477405981751e76508484e53d587ea00540158e8f01a647740ba909d01ba039479d913504e6508c21b93d4a7df159480980bb2266159c898849902a6010c019810b0046005416882c9040650dc17b87190f2a1bfc1d380d30826477405a81751e76037484e53b18046007400a8029276102ee809948f27de44dc05d9452aad7038489a40bb89a2054c0218033021603fc011838d09320e943c787910f361c7c05d86f8aa0b1344021810b01fe008c38a87190f361c7c37f80bb8786545406980bb29ab0694ab753efa91e4fbc80984010ace44c4a6a9504aa8f132428254d5826e007400a802901a6535403e5505871a10040a980430066042c014805d0f160e94249850f026e53560bc8217253d523e1ed9452a7df404c0a9803327de44dc2b3913109a60e342008043021603fc00e8015027e1c8439287910dfe034c03e8177213a039489a863b2a09505ea0b83c6a7df4fbca29c567226150560a980430216008c1ff83fb226a44c4a1294151e754fbe24c838d064653541d2410b8216449410f8225291e43f22c0c1772a3908262c082188217561c00e80150052008c0859241043e00ac74793ef2026082489983f52b0643f411090e12a8e1a2417783d528a5551eac4856528a54fbe094958e8413007400a80290046042c920821f022e0824168958927de539634284c2a7df087c1fd9589226e0cac0388175213a155c89a91390c7610bc2394209822e042c249810d20be016c02b821f01fe048c38a871f041244c49f791372ad614eca8a53ef82f2158cac493ef0ace0bea104c0ff00ae042c24981230e321e5402d838d0749042e086905f29ca44cc10482d10592561c08590132b260bec2b391312a8e0e3402d8057286e126438c87950749564e3438208aa8f44dc0bc82f18802143a085d58704120b2410f80291d1e042c17895470cde564687e85850431562e0de93c0ab0f00a4ac35585887244e2104c21f00525614a729133021a417c02d821f0052) (ReplayFast.packedGroup 6 0x44cc74783e307d244c489b856307aa19ba000c10d001e44ec000913707da027c809810b01fe417c0218051017644c424c94f9099e048438a871f07da0f243ff86ab039a55b489240bb80a2417c0009137013e404c07f83010176427419181210aae1c5489a871f0a161ffa191c32307ee508a191d139005655942179422860300ac26484d122660fbc1e840bb804602ec79d80f10e5102ee191913307de014482f8043001e44ec000913707da027c8098033021603fc0158301224a05d4aa080d301d61be4a7c8fb524d202ea180d13307de0fb4019810b01fe00ac7468e8b0d560f2424d84952aca0c0489a830b885e44e2180c04301c2509437d871f0fa204fc2cf85a106020c2418585ff2a690f26090927d09fd0c8e028905f0086003c89d8001226e0fb404f9013021603fc011802b07920f7c19187210e3e1c5c09091392aee3ceca12913507ee10bcab243df8052085c1ef47c1a25e0c1489243dfa0be43f494f830d06f10f261f68033021603fc015807501a603c407593fb29f23cec7da8707017755940408413014d014682f8043001e44ec000913707da027c8098033021600a4028913309a20f7c84e87c1226202ec06980eb01f21bc47da91350f36113c1e485752afd1f06000913709a2003c89d83ed013e404c24c838d074a1e443e0956109fd02ee007913b000244dc1f6809f2026042c01580bb226a49841fb8175224a1aac89c842f2aca11cc27f861b27421f0a141c431016502ee007913b000244dc04f9013004602ec1418f3b0e5355dc89c4283801e44ec000913700860fb404f810b01fe00a4a12871f027e085c14140bb80860fb40858023227255dc79d94250e3e02ec3ff43df87be44da028c001226e01441f88551226902ee0d281d880a3417c021800f2276000489b83ed013e404c019810b0046007400a802927ce13241ef909d24621a9410c80bb0e4e1c94394874f0dfe1f14069807d02ea0a0c89280510d56047427f40bb813e404c05d87fe87bf008c3ca9422817706940d581b5213a4e1c7da4001817644d40008555213902ee01180bb023703bc06640bb800202ec899809f001e44ec84e8fb501ae55a4020802b0046404c3ca83f3021644e41ef83e7226212bc08d43df80661ce20a1c61b08d102ee000909d0176034c06e80d707be3cea05dc001213a02ec89a850b0046404c3ca81428a1706942854795832e3cec89c874181ea53c2285c0232ad23ed40f7c0ef0195050e023810b001e44ec1f0809f202600cc0008739213902eeab380470216003c89d83e1013e404c0198001213a0394378871f01fe134ca974001828644cc086905f0086003c89d80bb226a0fac0bb809f202600cc08584d3089a00041fc9131071a0f0c3cd87a10de2509439480db1e761ffca168fb48003113426980430216007400a951d00fa3cec06980eb284a00047da870b036a54aa0a1c10d20be010c007913b017644d41f58177013e042c00e801507e6547403e8f3b01a603aca128fb50e1602040da8451018102ee1fe93d4813f404c0ae912502b655b2007d013003a027c007815b02be42740919136801f027c00780bb21c2404c07f801d002a050c89b8401024642740f7807d0a1a03a42648fb52ad2142c3ff95668a171c8438b8121074f124c28741ef821603fc0148179224a0b5c08f87190e82085c9db90fc8287027c007901301fe00ac0a181210e321e540f784132b0a44c41f283a687bf539c7da428382d205d494f41efa026003ca0e809f0056050ca6c810b01fe034c07a95272269050e2498499226244e41fd84390779027e809800f283a3cec04f81ef050644dc0af91e301fe048432d810b005631c40a1850b29f20f7c38dc3d12265142eaa0913702be037406a909d1f6a05a4285871b2265478e08580ff07b20ffcab594f88287132479d809f001e03fc80981ef050644dc0af81210e2a1c7c32f865b18e255040a1905f027a04fc27481a50052033cac18fb5253e55a40ba909c98e303fc0af81210e32507408580d32a06158c8984283a83a042c07f801d002a10042b19131021a417c0a981210e2a1c7c141807d0a1a034c26494f907c644d49ea952f21390a0e0a9810b02ee4fbc84e913307b650820f7d0131d1e07bc0a9815f02ba417c89b9125286e043a0f7cf3b013e003c80980ff003a005401581210506034c06e80e101aa427489a8fb507fe4f5403e913702d21c6c89981ef0a151c6e82f87150e3e03fc01194272a29142e00e8015005650f41e842839e76027c00780ff2026507405d90e10216008c00e8015005200ac74794f907b20a0c209850b07ca0f7c8989133077a49040f793e88a17404c05d90e1001e3cec04f82830826507407f810b29f20f6409087150e3e00ac89b850b22620ef425791388a170f6407f802b1d1e0f6c1f19133226a0f549ea810f213a417c8f1952f099255f2141d41d01fe042ca7c83d902421c6c3a787190e12008c00e801500563a3c053800b01023ed408681150226417c3378283226e0f5489983dd226a03bc03e8179224a0b5ca88912f038a032a141c0ff021653e41ec8121006600ac141913303df160c1e9409fa83a003c05d90e1202600cc08580ff003a00ac249809f226e057c24c913122720fec1de8413085e44d407083e90dfe1be438c9269023e029c16b8081224a)))) (q (q (ReplayFast.packedGroup 6 0xb41d887cc903719d440d55cd8c065732ae9c08b0325409685c8197204953463e391c329a1206e348881a9003200431255d1901e0e743db849cab9f04fc0c955cd88b61882ae5c7810a2616fc403545b840656dc013945aab9304dc27653378ebe1f9c14b8623040e4cda008c7430021571e2c9933eab8b185c350858cab8713cc25055c18d7a1f2c3e788070f0e170419b546b8cea51aaadfcfa1036a414a1c9c5f5260e0e4cadb55bd807a00e413c55bb840e163220ac4150c4956d6a0c95b50ad556e6013802b03153ede0d78fb6ab6f4c1c99f95b587f60ef2ad9c02b03294d5e3439356a3cb17b48f255b18d4a4a0aad7c0a30bd209b205ac0f3016956b68158f55032e4302ad5c5e90fd956a682781b51f39569e7c981b5208d56960ce90c0ab473e7c0da9050ab4306ac0d78f809eff3dfc82281b51f213dfe0d581af1efd567e783819d2b3b3f7c0da8f6a9e0f3b740da8f06ab3705c49ee52498c064922accc20d2ab920462c9843b8d0e2042215c42b0876176aacbc7e70c493c160cc819b1e0956562028512ab2754b405955918332066c77c558fa8b6022c14043938726176aac6c0f30171561e3028622ab0b17cc8f248118be615a4408856aab0707ec0175467a8ce15a2ac0c7cd2abe0ef2919c027246555fe02783cf005d55f607a83de8f631ec43fb557788f2144aab7c04b0092071aab6d5630ad255ae1fa920ca6c74d8c655556981f6501aab3d13b296a16142b55565a3fa480c27655618b5e15aa906d4ab0b5e15a2104d4b504124832aafc7cd00f60fec102856aaabb1a3c2ff85950af24b4435755598bc609b2aaac441088a00fc206554f8d7611e440251bb8ad646b42b8481183f646ea3e6c571295608122e2c4050b8a1fb43c387cd1021551e3f487f6a8af196ca2b52f184a24bc2a9ac3170d5d54ce2c98622aa6316f4911552f8d1a1a64676552b882200baa93c48d081e1462a91c02d07325092a90c5ef2a2b094c13d551387ea0f42a88c02500520632a82c02504a2516aa7dc08b016d53c61b193d5272e52f23acc7591051486690c9222a88b511492b9360a9cf0b0419f9460a7ab0c6434986aea6e309149ea534f8d8a4dc295fc685257d4c563629314903319b440c51a78d72469a975c5df25d51a6e2f9934e873f056c1cf413182e204c21e0c69b07814a8e36292a2a8531a64a14541f8d0e507aa6dc07127b94e861f693a0a87b01aca1e542182aa50829a0c1052681504620094108fcb1a743f253bf8b724efaa13c2c3284d509630b9424a9371804a4d45738a3e15caa6bc0df2a25082611d8208a9ab036ca9141dd8abe07729f4c16d27d152fe0bb9548a76304a49d853e182e64f82a53c2472b11528611d9582a8ef0fe4a995471881252829d3c0db274d4e9607393a490131a544044b718bbe2dc23ffc1530ffd1fc635e87f0826b05bc09a47dd80761f72154c0d90552536c3b049afa8fa26ba044c0892a4150ee0b793dc81d303a4a7354138d42504a983c687260d50de2fb9476a85b0fc494d42fd87de0bf2a14c35928e220aaa13c24d06b20cbaa12c6a12959469e2ad91a724714bae975949aa2670b248995423832e406aa0fc203260e10e4a53541d8f0e20a4366541b8b6216dc9de54159a2635ac1aa8c348323090c0c853fb847a08129f7c65b04721614a0d53e989ba052a9f3c30b07794f9607a80b88c6b0ffc31a92c6a7b71a142b753d5898e16ba2c7c6a50b1d4f0e014814aa7734d2410253b7844e076c0f840c38016030a9d0c23302ca1bf21d0c5ef0c85001601b878d0dfa00141d052fb81e60f7a952c0f5086a4f6293ec08b27b202c49138192a4c3171c2e9827aa39709148e551e38132025c2ed51df885e12bcab1463f81f6091431f82baa36f03e4239428381ea0a0a89dd237043144ce163802ea263077c95250fd81de11aa747c4690a421baa746c187005d31c636292fa8f8b100c20d47c3a45618923cac3f107a51d3e2a1872995f22b8429f8b028a87150c6e285471c21150e2a585431b9d1c6e25f84bd0d1247aa38ac07527850a6630282988df3185c5ff45a18ab617fc3f44573881617dc28c865f0dad158e2f894be8a1747fc34185cd0dad13fe0fc81ea8937196c33382f6892b03c41efc08b01610f56127846e8793171c37143798c26190a191c10129f50c061f1838d089a553a10ac15327c9042e2f5856a801f00ac8ef4001aace003c000807b099201dc085850d226d04fe08a93e88217003c264800100f600ac268871a818f17cc8db400f81fe04fc8928157000201cc007909d00ee07640d2813d0e4a1c44393874f0e9a0c8c7da807b021600ac0839013037e44bc182832105ae438411a90fd28760a5400480c7042a114c1804323801e4274000807700e606f40ec413f801e42741bc8001047243f411f90e103b6091c89d807b021600ac186813f0e4e1d341099429060315cc1e99132827f03fc09f815306010c2e2f9856a8603041c80941cd84e6176a007c043000201cc08580230056055408a8113020e404c01981cd226a039400786ff0e4a56343ff41cd820e404c0aa80ff0046142c3ca94d70e421c5c09084930602073489843018926000403b807b27b50736000807b00560c2c1de40bb886e02ca04fc03707c61bfa000c107000101461f9807c801f0f641f583dd2276) (ReplayFast.packedGroup 6 0x13e44e285390c1a1a4c5bd933f0b26300435693972c194c9623085590336107a4e2c4f90cea0d64349867f0be258c49df94bd106620c441a87a90f72580492f86f50d5a0c642c98569073a4c94b668199138a271caf0c5e12bc15b3627c85390ab231962308c64a64b0d64a5e882f0efe4c929dfc6e9277e5b341a095fcad9b14e463e53bf8d260b0c9de93bf1779183627c86750dd20d64349824d0c1a1a0cb1885f10a725b3430094bd285220c41a287b92c02497c3568117062e164c2ca82f70cce4b8c50b56cd8a720934b66834514315b3627c867506b21b6434982c32c5a50a43dc960124be181c3568117062e46acb64c59305ee199c97155fd8a722862306c24d04ba1ba41ac860d0c0257f4a1485392d99183612e96c90c195b364e3834516655b2e095807cad930cfc1a289ccad8f1a9417e56c589ca139c32d86a52d870bf426155cb8a7a2a32a13c6530a2518369df83590d261834417877f284e14e4599460da97a488c3068c7c905719d416195ca8b7b0b0c1ac941b0d9616f441556c186323202b5fc34117815af6adc83d2a91f01cca475531aa620cda2c5c5a70d4a184c1e6858aa79b4f34a2856bba2664aea1eac60f07a95956950840d2caa00ba9b5c2a126d55abe2f9840d2d5e00bab5cc25328f15ade35284e6abef121c36186a5269a57dc27145098bfe1422b5ac23f2d670cacb58c0712d015abe1d8843eac1f19d4b0756ad86965aae12582a12b5d494e1a492532c914db618c936cad5317acac1c6872b055566127834501460a8419786f72ab120aea0d92188b7b20742de91c3105559aeb3595eeac7f1b0cb1f934cad1f19d4b4755c18d0e5704aef85f30a515a9e12791cead4b080c983843904f15a8e35292e2ad430d14ad755cb863204741a082e0ab831b0c9a691e30592062aa67c2c30d765704ae594cea39f473c19755bb8c2e1a84add53938bda4e4aae1c6752b855a7e2e39407088e0fdc238569d8ba61b8aabbc5d30d8a48fc351813f27ad1f1e2df87c72aed5a6e03882baad330b1417d8107289d5a5e98c8388ad2b1f2423c85130b7e553a20ac5e1054210541355693870647e2b48c0a328f90ea623283a9087d5a3e18c82bf069e4df2b46c6a529595a2e0ba81d8a49b0d8c926537fa6fe208ab06c3632c5d13ce27986752c195a2618c9598aa6b1ee4a9a52e38ad2558c97155fdabfa52f2b1fd6772bef0b1c1e791c4a69b121c9a653bf86320d64161868d0d7a58b49df95f6a35b4c1cadb933f040646b40138073048a58fab43d4ad0cce515c9ab8329025d5a161a29426ad070934a145681828a0754b15567f8052062ab3ec5950d261f843dc95f106061abab3dc1ed04dd59e641288230fc61ee4af383032be159de352848709da138c2c5814505e14d663bf86f326b20cbab3ac5950fe249b494552e9a5d2203ab39c34d24314bae30092eaace3093c3f454cfa99e0cda9bbc24d068e4ddc92b832eacdf102c28f91c8ab57100cad5566dab8e4a2ab35d3fd09d959a610695f0ab830d5c16195c0accf16542bb5665a3c6064a40dc67508ee206a401c35b1005583e23b960eacc7022cab956018f721e6433a84a52c021ab2b06c73b0f6a2034b06566186ce488ab18c5f72c614976348925ca77b0d74307824f2779597e8f1818aa4bb19d423b84f30e76497274bc2a11d2d597698585d12391596e0d78fc0abfb20bc3bf94e68fd3184420187e8880f101cafe56598ba609fab2bc5eb0ad14ebe9d786c8acab55fcb29c3b1073554aea93952b0a3159462f7827eabaf156caeb564f8c0e15eab26c2c12c97093c19a564986921b32b23c40b2391591633a847709e61a44b21ceb7100d14262ca95e70a12188a9bbc34726ed589e1a19626aac30814aaf9560ac830d6ca22563f816609e2b1ec6a30cdd577e36186a323921044aef5583ab6a560ab1dc4870386139ab1cc03d00760bea8d3c607234d58de3079218ac6b199c3715633841a15eab18c51f0dad58be3079222ac5b1e04418946ca77f17049df562b838e58a604880ccac4f5074401562587f2143ab11c65f09d9588627384e509120f4ab0fc55b080e575ab0ec5a30c8548fe351923ea72701bc01f803900d254249c9561b9fa241f40d390c8a62f07b433f9316ab2f117c3019596a5674acc09e55cfa3c6573ab0cd57f2959585e22f9194a757185c2c5481b8d224eac40d51c7a38e1f12adac03f007a15c2ac1d5832b6958461ce9610ac2b1a8c2715613aa360ff4981409581d60252a33c59328cd497e33a87990f721ad435885930c9e497c2b455c388ee570ab08c79909394d762ad935cac1f13ccb06c81b2c17580424e56098eda20a2409c2c30cf2204ab03d1330cdd204e23b8812ac0b17cc221560387d61bf2b00c593073a15a2affc4030fd948262f28611241157f630887ec90271a7c4094b4fa8262d3a3a5c04d009e164213ec5d904f9083e107874b0e4957eeafb88230d9957de34995f6abf3101420f55f7857e51aa638c68718e157d65ce8e272be708343f955f18bfe16543478578abdf1a8ca3d55ed8bea15b22ddc5bb083d57ae99f8c5aabd300cc01b84a2abcf165434786aeabcb17cc2b655e38f62188a944c02b005a4a22af0c45b0f89577e09f818aabbb184c1d046598f7a1962aedc55b0c121fb2aecc4870cdd575e30487e8abab)) (q (ReplayFast.packedGroup 6 0x4b6c234890b068a028ca7d8f50921756d4243889517461a94afb963f25c60bc42bf814509d9004604e87f312960bdcb378493121617c496d8b7700222fda96dd45b2b6e46b42e983cf2ced252e17b894b1cc70d5461b494b85ee02743f984f928de32ac34196311b4a1b0c249869305861af473185f12692376c22c894b0f725b44b00894d0ca6125c5d392db049a17f42f491c78806471a4a5cda50f4e252c928824928b62e9a9a4cda50f061e043aa87b924be58044a68317022e2e9c179824d068a4e028e7c4590f89398e8e485cb0dad396e5d1933f194d38a63f396e4931351a4b72439387262254ac147f3813a0bdc3f98a4f14aa177ca1f881d23861fc44df494d8bea19d424994ac8fe7124c349966f149e283c2f084610cfe17c43e38a4b2d46164c8ea88150fce5b9450f47c78bfe1654a46409d813a1b9c196818f131225343e3809d0cea5b4c72d87f306aa309c61096792c911fce33a86930586398c12792d10fe638a2731c675184e30841a4859526b2203c8ea4e5b9c5a308c4e4c3492c9226d692b928693131b9404e494d8f8e28f43e3809d129a26241ab84f90cea1a4c16186e514824ddc2ef969513421b24b6b89c8929b5b4c4da92d11475252e3c083368fe70d242ef91ce8f8f02743738479013a19d434982c3299e1fcc3e386e52a9e5b023f9c6930cea11e4a6784f9013a132424982c30d7a1b9429287f32d2a4d24b66855b1dae262c96f850f02a205cc0b68e5b279e398a3f9c693013a19d423c94cf0dca553c4c8409d85ee5a1c5218675013a1ba471a83492c9220748e192871851027604e86ea88f748bc6e7426d85860d5c198409d85ee5a1c7178493013a082e2918562813b0bdcb438a4309f251bc651894f129625342fb867f0dae2e1c5cf8c2900230d142f1824d09f251bc3498355250e0a843c187810eaa1d7cb68826d04d21fcc23e847b013a082c008546f8cea1a4c18c882b28de1ac2b72c60308be1882b6fc5ff0c415a1e33a82f70d260b0cb4387c72db55a1eb6f82f70dd25a1ab71c35517855b7e24996df0a465b862b186eaadbf1bac34982c30bee5aee35e84792da21f2c289867f0b7e5aeab6ec52d1bb55b6e2968a1eadb3164cb5147c788f21af4b248823103a1f1c40356d7a67e208cb6ac5930f724752b69c37128254b4634985952cd24b448ea56d18be219fc27c86750f321ee4b0556cf873a164c95756cd900e1cec41187b50d924d1c24e85df073a2a4c9838a64a69319d434984790d7a0b0c351837128261b8c2e384f92d2a5b342ad85b30d92208c3cc87b90a5a12748ea8c7b073a164c9a456cd88f2201c39d88230f6a14b43649347093a177c1ce8c7d260e2deab65cb090b2a2c3ab60c52d15bd553e351837128261b8c2e3954f0ab614b46ea554f89f219d434982c30d7a553cb5d880f0d0e1ac429696c0ad7713e423c86752a9e58b2a46d48d23a95a56349831906864e6e9cd86b0a99f0d5ca6756878a5a3782943c2c3250d5a16b4a880eac5b1cec40787b52c17582c8ea53cf82024f3ab0ec24f065d49262f09248a5b7145c96d54ad84064cfc983945b235a54142c995630ba61abca56831728ad583627b8de2abff094410b55318d0a52e2a54c66709cd486e22f921aa8cf118490d545f88be18925c1c2a10b6f11842f0862488df17845ba42f785ee11bc29c83d5180916c6309961c88df0b0c1ac86930ce62e0c2d885b708dd2e0e5c186c8a89714bc9cb53af901e203437991a1275d507e30d86ea802300d4008950ea7ab4cfca2f94508d131a2425e84c1076a5b2a975c67325d54f362f295fea77f543419553178cde04fc1674b83903a46848e1953085ef14bc17b492988c2519c310460d8cee4f520fbc1f72a090bde1ac8b83297a20cc3f387a90c0224a4340943705ee183450285e108c218842c985f10ad20e743e28a148c1b0d645c194bd105e1dfcb4288330fce1ea44948681286e0bdc2f885632b6a4c5c3068b6f18d623fc9df460d8c020d6416185e108c218842c98569073a183420d53bfa60e4efc1d984b907064f349ab53bf8ac6466e101944b260d24ae22c8dc8925314bc1ac93bf297a20bc3bf919b05ee288c494892b2d0a2e14a0f868327ea2e1c291541fa62e321a9dfc52f23360bdc3748df0a3370bdc2978b8323364e5e29c8a14a33713e433a869306b252f441887b90d620c643568593105e1dfc29796850a7231e499f8b7897071ba45c14b87a83e080cb52825529520e0cb5d4b6b8a5e2daa5c1c52f05ee2dae29c8dc885ef0bdc5b4c51d233e172c8cd4a01a192066c7ad42f78ae60d645b494bd10661f9c3d4860105ee1ba433f85f116d628042f084610c42164c2b4839d0f8a28425b5c5f10cfe0d64a5e882f0efe4c5c9df939706b252f4417877f2d0a20d437a88330fce1ea430082c316d6178423086210b2616542b48b87073a4b8c20d86a50b862e0c4e29428a77f1fc45da53178be20d6434982c3063219dc1a0962d0ed61ee416f931727a94e5e8d6945b2b6e080c98385d304a200ac1c8968696d30bdc37483d5181927162f093250c1b170c19b42f789f219d41ac86930c1a271434196310be214e49cb94bd106620c441a87a90f72580492f86f50d5a045c18b85930b2a0bdc99f85690cce2da41ce92e30bc211844d18559032e10829cbc6e90cea) (q (ReplayFast.packedGroup 6 0x1d4cb4a881b104620743cc87b9100e470c24e86ad0b820e742c985eb0ad21a1c4e983490669206e94e9649141d16fe00882f70dd23892279c09d002219d424982f70d260b0c35e85ed09f216fc3a996950a0a13ccb2483492c8a208a279c67513a61a1c279855b0b66292ca1f85a3104658442b447538ea616fc17b87849023184c321952d056652ca3c2c5331bc11d4e374809c8b7f13e404e80110cea124c17b869305861af451c85050dd23894b2483492c86208a04ec6eb0b7e11dc00882f709f228e4a378c9b0d26387c04e87531b2e1a1c2f084610f8e386424985050be21e143dc925f2c02475418b81172d911e1670f8d9708c21e1423491768f0b1f543d38781058627141aa8c1e8ea71bac341c51f0bee4fca2dfc67505ee1a4c16186bd0b7e201c3a988230d0516fe27c80110926141417b86930b6616fc2dc8ed70dd61b543698eb70f0a5b443d387fb103624a4507834516ee2044a378c72902319d4249881090371e1400884930a0a13e43758ed71d6e1b5433a82f70d26293ca37834519562e9c408d4ad2ba24c1a3c2c0110926141427c86eb1dae3adc36986d510220bdc28f95b50a56253c521946f068a328c5c38b9e8ea7204427c867505ee1a4c16186bd100e201439d881b0ea6203c3da85930d62127418c839d114e32c43c285f311571a1c41548a78d261af4161867f0be220aa408c4f90022124c28282f70d260b0c70f8a3928de326c37586bd09f21a1c2f896d127e61e9c3ea88111c22147c6cb85e1105616fc9928eb6905713e433a88052c5920462f896ba8f0b390c52a8dab196217844a68687175a15bc12680a3068a59ea341c6c92c92177c527462786ae0cda18ec7990f72583a04ec47908ee3842008c0110dce0272103d29b2391027618e86c7013a004433a8493065a081c1a49649104620743b591c310564a1c13686270c2e5b4cae08a6c8c4f081c18e83490cea592440e91c304da4a1c411876b10561ee4008809d0d8e124c349862723aa164c2ca87db14fa22944538bbb049a05fc0c1843b235a2c8a313c4930d2629fc45588a9177a0dc4b2e852923aa05fc0c18810840f004404e86a3063a121c361867509261a4c16184f92d2a189c30b96d328260dec1a993770d06177ca1f88230ee21ee48ea85930b1a4eac1039131079a0c5409b84e70a1e01dc0b9821705e60794ac295630ada17d4599853b14b11a0e00886272da6185c33a831d09f25a5404e86c709260cb4ae089cc8c4f0c7434986270bbe50fc411881d0f72470c8ea85950fe226da313c675063a13e4b4a82c3148a26e44e683550fe24ddc3c189a50fc659b21e7c35514fd0c7600886e70022027418e8493065a0f3c31386172da613e4a3795c1190214ec54b4627879e004404e86a3090e1a4c31386830f0a17fc2ca91d5102a1f8c2bb83bf2cd51e1627c831d185e2c243f881cb0f0a1bd42ac845f1ba91a0e161832d186a505471c8b0f049e08343f8860b0f061e043af8771053606d418a4627879e004404e831d09261a4c1b8930b2cba174c2fe852909f205fc0c1946f0d06189c5e086dba5a23292313c6930db6165496891d5180a205422f87e70f8e189c2f1829d28a22ca236dc693185e25644ab894b0fe11a0e1968c35282a38e46ec824f041a1fc43c1875f0fc60a6c229857a879f1b9400843938be256d218ec0110dca0c744c8853b14390c7637386e52da629344de92d114910a9e0518b8080231a0c1e7867505ee13e4a37801119620d24b24881d23864a1c5e14011802213e434183cf013a19d424982f70d260b0c35e86db0a52242c1a49649104a208c40e87a90f72470c358826d250e0c7418d82a7072625ce5358ae124a22b421c9c6c3092647240c1817f2a4e172c2ec85d1066a09341c942a78c36121c264825d0bde0acc97895bd22723aec15388070ec611f4391813d20ee012c086952a9217027400883cf09261a0c36d852905ee36ac6f0890b175a09341a292510f4625be8e187da92170acc10193f923911b6e341867505ee1a4c16186db06925924411881d0f72470c8ea92872b8e0cd41268b2a8db700442f6841309f21a0c1e7861b013a0bdc34982c312e225cc4b7897512162eb412683450d0e262458b81cb0db61e043c287b924be1bd439891d5063a0c6c2ac81a10a76038499c4989830605fc19a894b88765b543c0490b80220274159840b2d4a4722341c68305ee264c29d8a1e8d070f3c008809d0cea0bdc34984f90d062954b4a89d28fe7168c2b646838926215c52a818302fe1a0c29495272d511a0e2f588570d0e56d433a840b087647242c991d5101e1bcc9a38b8713550f3e37480118dd6252c3f9809d09260bdc34984f928de59bc008890b0bc211843e3867f0be20f3c54c8ca703961a9497185591312320a1e7c5f10cfe11842f08469079e4b6c1a280a322ee1a0c05c930380ea4c0a96dca6b17462e040e586a525c615644c4c5931c521f5a1e7d45b2b6e080c8d695050ba60f3cb46490b802202743f9894b0d260bdc27c946f2cde2b4463981cb1afe117c2ac87d50fa61ee43bf894d04da0d145bb4011813a1fcc4a5869305ee13e4a37966f0926004463985e108c21f1c653867f0be21a949718593190626248ea46839ea2584c7a94011813a1fcc4a5869305ee59bc24986830022178423087c70be2) (ReplayFast.packedGroup 6 0x14cc6e656c9957614ec69b56c186de4bdc5bf56bba3ea086ab4ac01115515a1eb438cfaad1b344c0088d6aad0f00446a94e299c5220928d7c691235d59c635e9670acf7078412d56798a5a14c457054898d1e5222b3bc0111a0d59b60088ce2acd75b7471756618a5a36e2b27c52d19c5151e6ed85471621592655c80111a1d591668a80111ad9590e19481d5071158fe51c962d8a66287ab0fcd730022346ab0bc1bd270d584e1c182f2ac2314ec6e755fb8dce3612af8c6e7155140965fb836119a52f1e1b28bc69e9f40947a755eb85ee335aaeac5390a6a34c2ae8c5391969572629c8d36ab8314e45ee55a58a6a14e456a558599b20bdc6995583903a468454f923b14e955c629c8cd8aab714e42978d32aa9f183cb3054f983a2067aa67cd5d05ee3412672c2f719c952b669782f719a9523617b8cdaa8df0bdc668543d86ce0d8c4be53f9868a2d4a9f9c2f713cd4f3e29c8dc0a75714e429e8adca72714e450d53898a72337a9c0c4f127114dde719852d1bbd0cce1ad8332a6b344e47e3828b22214d365ea835917cd4d2e07993d8a693092c3f553398af60c541df95c8a64b0d64681429985420a6296dca6726022af294dc53b1bbd49b62968dd6a40b056cab845bd8d3216f28f2c5df287d359e22185289acb00cc01b84a49ac70dbcb4e91fe9ac31a3c2ef85952925355e2ef95f1290a1b226a6c9f30022277a6a1c76b05c934d604892ac9a4b02440c54ab992522ae429d8d3499730accb284c5b87fe556a5f1c6e908d124a64948d4d0a6634d2494c9291ace14e469a49298dce24a25afc6850ad5201615f867d100927d6245819292530dc469a8d610dca24a42968d5692532d7c6928d650d4634d420185e108be1b8c2e391e52cba27d42948be30ff2358c99488250f521a144944be38f4a1bcc3e29251266a0e7462d4b5f96be177c3728d6496bf1b946b28be31a6a117c6b191e50ce61b2441288230fce1dac31286210542164c5af95eb2502350c4fa968f1971316e5af930718b547968f28d610c0a2f8a8f2cbe30c1e1b9c6b351ad804a00a40c9474983ca085a006c7230e9200328c3c081017d459e337813f0a2a064a890c16f23d53b5e2968c829d47102c9c94e97a3c60632740c55122ad16ee2dd86209c3357e42aa81a08207040c9ae4ca58fce1e0a617d20502492c8e1a389b50d95291608094f8875310241d449c58d76587a4c4c6792c9125661f383a292af065cad2494d8be657524a5c6c323c9242e031943c8b6317ac2d848ab8d864d32453c6952c9d201e20092c686630c9c19847dbac5603b40e347cf86820d145a047cba50e49b4b34475386ae2a122e0c5d10a3116fe1fe846a89e71a849d544758f961f3c40387870b820cd2198c24105e5027619f8bac802311d42df84f308ee0274008867506621b9c64a85df0d9220748e187f1176d11d62df84f30ca619d435e8319068657ea198c5bf0d8e13cc23a809d0022124c373850509f2229c45585290b7e13cc23b809d002219d434982c3065a1d4cb248349104620743dc91c323aa1fc419887db0b260d4c12694131832165499f8b8e8ea719d451985df0d92208c34385f30f721d4c8ea8595146122ae24986e70a32102c23491950aaa43741bf83852876504c8c3916705e60c0c1c09120914f13e400884930a0a16fc36384f308ee11e42928a2f069245f22dfc5bf09f200442798477013a1b9464c946f146d206e0f2821c8b7f13cc23b801108f202743728e0f092611d428284f90dce16fc2948e1d065a1a1c2f987531c2e4b4460e47538d82185c350941323c604fc1b8818a8b7f146470e840b1b8611a4b0b44f3813a004433a84930d260b0c27986c70ea6141427c96951036156c2d9855d0abe3b5c36485291046104c3cc87b9093a475435883e70b260c6c1d187970e8607cc74085bf06923ada2dfc5bf1395206e33a86bd100e208cb2486c90bbe1b9c4e647538cea1a4c16184f30d8e0044249850509f21d4c2d98ed70d9214a441187990f7212748ea839d0b264d2a3a9c6750d7a201c41186c90bba22aa279c09d002219d424984f30ab61d4c28284f90dca206c4539413194a51bc524475389e616cc2ad809d002219d424986930a0a13e476b86e50dce14a44a5890b23aa205440787e70f6e127429b839d260e1d4ca098e392dca3752485c5f30d0e1b942ad8593267e242c5d08a49068a3ada4a5ce171c3a1a1c2f9890b0b26475440a87e72dca370a485c6a127564b842b444f3813a004433a84930d260b0c35e8805101e141427c91d50d620c64279890b0a6e1b9454b8371282632942ca86e71951242e372881a89e702743738693013a1af41618675100a0044249850509f2203c35891d50b261cec3da84f30dca14dc24e839d0d0e20ac2b785f30b7e0e0429496cb22420dc4181918689e71b9427986e71c3913ce35e84f909e5229e1b8837b1d4614dc18c8a9690371a4c16186bd19320c64358880f100a156c7518e1706f6504a3a9c37106fa1d4c5418e9714d11d4e1b88537161d16fe30b86a122621632279c6750d0e201439d882b101e1ed42e386b10d5a128418b85930b2a045c1798e17040207ec35082170b190276008867505ee13cc23b8a39013a59241a4881d23864a1c60f409d89e611dc2df809c89e7027433a82f70d260b0c35e84f309f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c01d8039007a5d0c17b91bd10fe1df44765743807200f4619877d111d51ae01e803f0be615c2311c6010c4529160218a449d3b14e446742e18ed60c6415f946b05c2126474e574189861204293573f86320afc16f52b580864ad2a84c539117d25260348039007e01bc48e85451292146c205950908815cf629c892091874aac461573b807a00fc34297398bd615c2b9bc6e712c1421e84382db21555cd632d866509895cce33684c2a8430f9ca1053b78d464ed26b0c68f0b2a47524acc3d309d9230e465852f1185153627c8d60872719fc1c945498a9a21942a488628a9b15342a7890e8e7f037c13193b70e8a1cfc3c5870712b2002c05457318c3e0fac95e54d380e601dca6980b0ae5f4e34343953a8e6f1cdc0e95525895612dc337550fa7e629428c5d18b13d909c613892f2a317462c29c89fca82f14b44f6518b935e1a1437389f713f227bc4f6853b12fe5b4c55c92d113a91f4622984512315167e0b781d88427505c3ff41db83b60154029874d0e861f44109950f0632167a107c20f02751c16076952481571c14055572d848e492a4f8c9dd05ee27c2b95c24723f52116422885105ee20fa154c081055129160a98a448e271d34389572982ee0762b93c0f103b15c960dd81d8ae471904a06572182e65522b8fc4b30a495c761fe94f4ae370714960571988b20302b8bc1c1019d5c5607d864108e148ae311922b2a255c4e0e19340ae2349ec6588c630692274a93dd27b069e0d046b9527b94aa0d0c4fe409da4f635cc04e8cb0ac3f5c2c4d54e07ac3e381ab71d6e318c55c3e6698d8b1b520044696570dae162eb44d5834916cd5c2eb858d7306a227f2b85c347068a295293dd27b069a0d1c631570980ea119405952d385820d0c16f4579a5a615e287ac2d505ae43d2b83d3032e030ff42385363a6c63802b1cca53195e047470253538d0e58e49a956c981ba056c0cb81d2ad030ff4287525b87fa496ab04c72502810c2e2c9830aab9313e4358537fa6fe1b2aab9c5e50ce61654a41929caacb063c0c58481004a54aaaa6c6731ac15216a4288f90a72239aa82c6a3090e2c42a42c06300ce143428786a308fe2c429adc6170d421d2a9a4d52723894d161a7951285cb0d3c99a960905c94ade2f39348a4db00f4aa6400f87e6003c9ef50339e6a3d2411cc239042d2cee29a852f1c1524a68988278862717d40fc950485230a4418989289623012c02784ec925324a4588853915b52c4629e8929962214ec6ed48ef8cce5592189c185062515ee29c8916876f4adc0604313852257246b6429185220dc4b64836f05230edc47782910a760c4c3728dd8862724a4148853b14321a8c2438313266a31c463e43138d8e0a44494853b1432072c600930b0ba6171c0c492c1062615ec955926d1f2a55cc1c38fc123fe09fc59d457b9b6615ec9368f951f9e40be3ec93948af713e4b80431392520a4429d8c012616174c0da81b910461dc429d94131ba215ec61991ff18fa2aa4106831906252c362a890c48af71a74554429192524c2c2fe85d32cba4b04351848728262c1456d8a7f131a156c817851d25562c3c2348acb0d6e40cc2299345104a1f8c9e682910af61a3c5865345a66a31c4549503388b226348ff8a93069e3f0a817c98d14fe4b04817903315ce263437291ff161e2a4ca6e834f023a3dc2819cadb28262c1414a84530dca47fc6198b0f15261a3c99a94850af540be56d92c1268a114c2288ae7131a47fc6198a9329ba13e408e902f206640c41f8930308e14d16573898d23fe2a4ca6e811d1ee549b61b08aa8925324a429d853315e524a656d85371b7d23beb6483b7830a34dc0c289f7282624a4619868f11de23b493685330c12353cb2e930b0dca2f9428b85c71ad619cc9a28d450a5232ec10683b72bde0efc2bd87df0fc61bcc40a934726be47545b095c726390ede98196810a1e0bc41db83fd251e15b422191c503f20f7a9a2cc3317ca24a49558d270bca4ca441287a90fc6473c1ce8cbb2516164c958526d830a121c6a785331a6d40d6184821280a3013c0284e4181d638dea4783889c5738ac1b28363150138ae5ea83671555386e70d8aff0a7a38ca70dc52f0a622c526ebc51f0dd535a6b188661067934468b68f5b033a40d2619cc331ad249b47158185268930ce6198e410a72375a619cdd71c3630cc6eb86110d46344416183550fe21e0c3c087e30ee238dca098371268b4d6c6eb533983864ff271bd26d1c56121c71b9345041a4ce2b82c5d12e070dc498557018a76375a9adc53b1619386e2998e1a8f430bf427240c380ba1bf43d0870f01860f12942c60b25094b669ad92d8ace7179cb3956ff8bce0d4436556fd832e3d32b7dc5f928e95be608e903eac0f178430282a1100256ba8d9c34923660cca2dac6870d861044b034421903a1b3a199c24f0665107621085b5083946ce3c388290d9d194632896f90c9646cab7cd2230c8a1942b7bc3592935544e2ef86caa8db1a64a3643978b2216341cb9512adeb1d5441286cea50b0d54943820d250a0a5ab79c5df28895bc63439131042e08e417a56ef881e0e6ab76c2c526ae4aec8dc959aabb31b0caec56ebadba1b2ab74c4f909e2388ab73c091038d526634382c52c725262b6ed2570669460e2aa9182adaf185c55c56d58a5614cc66c56cd8a56) (ReplayFast.packedGroup 6 0x22a42c9827d104a1f9cb72889e84fb00541a391a5115d01be009803d007e1774a0c406d807a00fc00994190bd600543398c3280d7542400940399f1e0a5484540199ede401c14a9014802b004ca84806b0726006448388b311ea093c46e8039250e1e0c3aa95bd11220054ad78852802b0e4c03595bd11220e4c459801512e20a84b9b4039872623d40358039007a09e4448834510a501ae009857b053a0e4c00c89071166004c448950911ea2374429806984960d14ad786f7250d0066009868728d5005e7d0828b2131004e00988c300d200e401f806f08e2006400b89030be6110c205852d128d005e00c801310ba0e4c0358967120a19ec2ef8017007501ae00c806900de230c238801300d600f401f806d050a09f42c98287113a117c9ed856d0a1e23f42fa84f90576220c150914a850f0064142801704f90a16034806f118611c4009839300d600f42ef85e3120e2244063845f050e24d428784f921f109f642e867700320e4c01d96e50ff61ee430688dc807738a436440199186004c42e83931242245c47d891d0cf6177c36488230f72005c30688ce802f164c170401390ba230c1c9803d007e004c490889f122e19ec2f2860508c24a7400b8825110a1f9c31085932bd9005e009889f1186245c30283931242179442e867b0d6e01a4037841308da00e401f806d04ba092c1a682a105763cf48a18e91082e1b42009c27d0032230c00988a908b6180c1c988b30bca217400b806d26a220943f386210b26230200cc8c3002622a422d8603114a0e4c4599573115d004e142845900d2230c0368019057601bc209846d0026033442e803900760a843d6826305263baa01dc5e9049601a4461806d00320aec308840300de104c236885d072600ec01e8e93202e438c74882dd05b61facad587f9104a18943658960850b00644618393111a0a144484293807600e400b803d1e023cac79e82d7051640ca00cc29308aa0d4c228806900de230c209846d04fa004c0668039003200fca0983d30fa210642268ee888ab11544618293072625842f2885d288a23b4228827d002601a4066836f007200fc7e484191dcd0a4e461845510ba01a4037841308da004c066803b0f5a0a4c7ba82db1f850a4e22a87ad11860e4c4b085e510ba19ec35b806900de104c23680bd10d62134149886f0fd22074364486f90ba00ec72b82db1d612136461839312c21794034806f082611b413e885d288a23b41b9884d069e45a23d6c8c3072625842f2885d0cf61adc308806900de104c236827d0026033401e8e7d1f4e02f4435929d104a20749e69671052623b41b990f688ab01a403788c3082611b413e8013019a0e4c01e845b050a0a1c73e8e7f1f4e02f4437845506e243da22ac5e1051a0a4c92487e90fed0a1e42e803b007200f41438279204e0e0c169901e850f217416d82d722ae00e401e838304f10a162f0885d0d6e19ec364845b0bc21844201806900de230c209846d04fa004c066801700da209440e87ad0fce18943108593050e115472683bf0fd213cc14282191f5d0a1e22d85e1002e01b4143828b0fd2085c742427d90ba230c1c9801500d201bc4b88963124a19ec2ef847108be09f4484929d104a1f9c45f96e484fb0e4c00a89710bbe22dc3028039007a00fc90788250fce189414e82a1112617ec13e48c58bb2110a45fc015116e00f401f859305c215b448485f524920a8444948bb8bbe590244bc3552889217644b885d0a7622fa44bc0151196232446188c7112e01a400b806d00de11c445f845f2da6086446285af0b2a447c10688ba9187005446186e712d5230e01c803d0efa005446186e711260e4c00a8971069a22dc035801700da085c470832b0632440c106933312b9230e00a86e71195230610b95c4917b093c94248a3823a13e481f47d18fa23f542268fd28b8b1aec2e248a18586556200ac393002a5cf2444c03d007e56d42b785dd2a65221e16d82d71e851fd616093bc8fe7145c0c9457b807600f4b0995bc85c300f401f95e484fb09f42214015802a186c363924280bf0d4436740158af61fcc2f282e1111200543fa973b26c224cc4508887069a1a34307921906c6235200ac7f30826017c00a801300325cecb544889807200f43be47f58cf64d823f9c2e1117a23043f9973b11f91fce3f98887110a239444447f38fe623a447288a306ba230c01c803d0fe923a601c803d11420d743fa88e88fe75d1c01e803f2e7622842b687f30b2624bc91c88330fc64a2c46a48e58a363a8a460c2e1007a2392444c545111122f6170803d117a2304472c931018e240a451c89f0a8a228a460d73b118119461a38650918723942a288ea91831a1ca3588fc917b0b8474e803d007e230445e86ed104620743dc91a10c1a48ec2c993db114123064998949120922f636c88c1118622f29b0d73b11810b861708e9ca66717ac3f942e185c222a461982f7247623b441895090ed6231cb47884c85c31a6435c9361115e0bdc44d88af0cf201ac01c803d007e01b43fa887b2a120cac44b86ed069a0c6441182e12665542601d803d237b1a1c8de47f3807a00fc3f95361a6c248ec41786f32a1219e49a39742a6c348ec417877f06c61a649b09744ae8f17b42f78882ae8b20bc37986ed007200f4ba288f10fea223aba2c8310f7219e418c95c8ae87)) (q (ReplayFast.packedGroup 6 0x147c05386e5141e19fc2f886e9149e294c23084f9030a264c4f4876f8cfa0afc18c869324be1ac43ea880d0ab21dbc0d881ab062116ee945947c814f2da463986e5161611842f085bb1922061460980a7145a181465381ed0f762e2a585c6e910030cb414845bb96d21b9463984610bc216ec65781851876294c0538605194e07b45d587bb8146092c150880104d516ee3728c730b76178423087c713a6292c33f8185058a264c4558537147116ee2dd8185194d16ee63986e508c213e42dd8b410f7615640e5818515311eee3eb87a924a2320a2ddcc7316d21b942f084610f8e13e43748687030a0b142b186d51956028c2dd87bb0fae20542ac81cb1616583c4558af88b7717843d487e7083a5b3c2dd4cab97162e9c5a08bab14d611842f082c509f21f1c0e5855917461f5445587990f72583c5cb4ca78ac61b4c36a8c7316d21b943748413122232446558caf273e314454c84610bc213e43e386930396156465387d50f321ee4b0786ad2db2326a639cb690dca15cc6398d8b0d0e061416286e915a22fdc6d28cd31b524b446d188ab0a6e365a053c187014d3d7e28e93f49e8f01e49874f2b8bc21184b6f4c2b8c0e180461544ff84a213fa778d6e306b20d8c5d84ee9848608fc13c470f85c20b1c10b43bd877a1a14260420f88620ef205dc0f504e654b405d40bf8062037c37f400d8066056c07186f0801308c4b9840078446003438780bf000e0024107450782e612d42834edf87e243f2751c4f92c153a761ff84728b0b16141c04e938bca0d44b7a91b09d23075c0ea807c9d1b0a84ac34e85876604a40174d6581f6530c967847092b710241cd4955805600b41cd8921025d254e01880371ec23d1c3558f5e92a317cc36285db244e09644a6802e8cb300c401a803700664014779843920010b9633d82e488ef224433e84770cb124b6045818a88db0fdc236464ba4ae544a324c0310066192432581a2920303cc15d433386920cca397c95b12021b944aa464b8e5e11e43cc95e88c93192c32480310066068ca68872a922317d412982032dda563a480c911006224b448085e523821ea4412932912a524b64a98e8512a219cc2ef8911241e209441187e70f325b942c99281125a13e46b24e858dce256e4ad8539122139fe10d821d00f600b41e940138026496a2dac0130b69014600980509cfb004cab24e5780264d22344c0130d11393600996549c83004cb0c4e29802657da713c0132d5d2e1e0098b869aaf004c8e24c5b802654aa4b8c0132afd10ee009843a92d7004c899496980263a320c8c0130321259e009937092c7004c8e54961802651224aec01325e925260099230928f004c9a7493580264a82499c013254524c600991d8925f004c90944c78026131a40cc013103124960099234881b004c20649218026490248ec01323d9245e00991dc805f004c017407d802601f2484c6c50d86063a483c0130bde5122482cf41229a10648a2490384ca098476f48fd96b22dfc1a4899c91f709fc12a8253031523de9a6836306ba32f247ac6c12c7923c60a281c691df1c54a8d48ed8c2e086209dc157027523ae21881ff2a5123a60768e4091cf1a8c6b1479384521e4a388c1770e2123960b9972e91c30b149a948dd8d6e4ada46dc66d11dd21be04b886e8da319a436848d98cf64b4a46ac1692e490e5e2e88396919f19ec9a248cb8ce6355a002c1530009232616282e0918f03548c343a98bda0ea2461c68726190bee34382fa91830acca9044158b8610523e3c68f0f8d22fe2e8969e916f196cab348b38bea516a457c67729e122a6078927c914b13e4b06489f8cfa4df2203c67b2c4d047e35d8406814f1a1ca27400b802610041229266800b040408f40038832001438380a70006002c01e489d84ea4bea060c1b502a6040426980c129c1226e1a8834d13a5224e1a4826c912319f49c5488f8d4a1d2a441c88310f321e429d8926911b06b40d9904c911323dc46f82f712d1221617b885e910714e429e886290ff0bdc473487d8816491a43dc16302c21ac2437c01304ae3a32435c10d2902033a17cc68705f1217629c852d1605214e0098c5a8f27098ca6b800903e11c463ec850c878705cca92972e81831c443c980c100160f0a426c38d07b60e9241dc6c5058a525a40fc07500e616ba34ac68d0d2a389a3f4c6730cf237ca3e8c6730cf6207a3d6c3fd2e451bde01980311de11b460b984ab2e5d15ee3dc87710d260c64306830f0b2656ea252d50b0281127e146828b223111567de8fb305123f4220bc5e304960a841344393867e093416096dc85eb009c015819285c31a1c17a42dd81220a4e9558192850f1a1c16482fa827b056409e42858d0e5a62140c4a50c92127a13ec37b25f901b67c8908d0516426a035c30529f900fe3748e00807b00dc20c83e325a900562e385d30501004e035806d11e201ac036889b007e004c983887f007a50642f588ed05421814343856f0b260054037c673245901b6009803f260e004c01e803f283209f400a80130d0e01b4a35887d1106223c0378349107501be9439257234901b60378015068e09f414287f9050e0a4c9438787105201b436542938bd62362143c0130d0e18141508888850b00543bf86f3250e1b2c33988da84fb004c343803d007e5064a35856f260e17742f5889d10f6) (q (ReplayFast.packedGroup 6 0x1764343890d0a4600bc4ae8c71076615a4a55839b0b061d761fa85ae8e9f11646ed45f78c1658ca251c6e52cf2128c05386e51b3e158c05386e50412328c61486e91c5e178423082c516061afc36a85f7242a0df41bd837f1186041c521818d0396022c1478b9f0542028c78b45f7960617dc2ec91ff06f6478c461869b820e06322fbcc290c0a0d848f78b9f054218943fb875b26d6373a2bec6752b91128e25186e50afa14b4570457d8a62128ea1b86e50bee08240538e331bee2c0c65184f90dd230a45218e2f06c2072c61486870cea24445cf82a104961fbc46181170c9e1d749988dce8413029c372867f0be208241b684a3286e16cc2be85311cd238ca2becaed162a20ac4c944a384120db405386e50afa128c2d9cd070a622aba2bec6e5014e08241b68e1a89471b9405386e904120db41bd837f09460c642b1857d2cf2290c58181cb1d1e42ba2bec5f10cfe59e46fb8b0309f21dba251c4a30a8f118422f8d7e8947151c7174307986611846d4428f84a646fa104c67f0dd217c416880a70dca52bc18394371b46082414e8383070e15f497e82b118e60af465393d903da16cc1478f6f0e020c6434d8f432206454c8558197061a128c27090668e0334542308cd28d370b4418c869b0e023d1478c830d03323c242708ef88e0306740cd8fef215a138418690448d373cbc0cd908c851f19dc34d8701148627a45278a0f28fa1aec20283190bc21814882915d1d3e189414795468e031c0418c8d071a2a334c5ec86bb080a178430286250ff21f243d295952bf2194c0cd87eb218a0a3c84947019e92066c85745b3a81a019c2d9469b9d6645a47588f51221a127485e8d071a2a334c4f48bd9080a17840cb8605051e350c380457d85a20c1c10483830be250dca57867f0dd21b94aaf940d0afa013442b889511c63bf477a457da95e17c433f82d12abe0c1c10486e927f615ac41687cd0766158c25680a70dca1afc2be866f059a00bc8f181810afe236c3a7457da95e17c433f82d12abe0c1c10486e927f615ac41687cd0766029c37286bf0afa1a948f1802f02fa1d3a104c5f1060e50dca57867f0dd20b4405386e50412094c12c87cd2abe0ecc3b6867f295e17c465394fb0d36205c3da817d0f791a6ea7d94af1dfa2ddc7b7802f069605f47b042098be20c1ca1b94af0cfe1ba416880a70dca1afc19e82cd0d3646fc3e6955f07661db440b8efd005e478c0c0820916ee3dbc1a58f609edf293c2308a0e96ef2e9c2308b769ec33d846d28cd315a23e445fb4f6181463cec7a68f310512118461b4efd921a11844b24817a95e17c433f82d1102e00bc026806310ae225447193bf1deb0d2c24e481785a252bc2f886bf23c6060410487b50f7b1ef41a58a43149e283ca3e87bf880a1eda3decf61173d1ed689a9169221a3d441448b2b2d222fda3b6cf4708e64efc07c83888d374f64b318e368b673d1c4b1940d07724aba24ed15722d20c0c8864307a95e158c33f86e90be20b4405386e5273e148ca6e849d1c664eb46198e0514a658e423c85b307060e1c68c830704a61a6c6538275094619f46b28ddf0e76117c181901e8e773fcc0cd8efc8cfb3fac0cd8ef48947408c80d830320110c1e15f82d10f9a2eac1ce834b0946408c729901b0f6a0c1c39d45b38dca029c24e8e331c0a11e4168963914a619fc9d6896d29ba158c291939f295e17c433e85b31a3119f6a57867f0dd2158c2f886bf1f6516ce15f82d10f9a2eac1ce84390696128c8118e5320263bec3da87bf0e76098c3b6830705bd127616886e5273e52bc33f85f11cd23dbc23c84f90b661f341ce849d0f7a205c33e89e91f7b0c6434986b08cfb13e433e45b39ede13e42d98e690ac6029c29186e505a24e7c33f85f104a64bf48df82bd087215a42c98fbd0cfa27a27dec6932d0a183233ec11d0a5a19f46714f6fa95e16cc2b180a70a4619fc37485f10dca1afc6788e01126e28b47b78fb384a64bf48df866d059a24bc056843d087200bc2b4839b1f4f15fcab54f6f926e52bc2b185f10cfe0b443e6894d171610a41a58f6f067a0b34017818115da304c7c8c361054244ba7b7c9370ba625447b78c129cd3029c33f85f10dca39a27b7c2a1000116ce05385f10cfe1b942d98e699bee290c683882b89f2047433e45b3870e0e0c14e86e50cfe1ba42f885b32cc116e60ce8f188b6713e4b2784790d760b4415f83190d2619f4415925f26c616cc2dc8e690ff6155431246298bc211843144f618a6229aa6d1c6e5014e4dda655c6050c4131ce2fc8253286e563a585d2511bb51ede2f186bb0496181415086250ff21f24a1387ea814f158c28e86e50f6e147c05386e91c0a33c418c818515da33c46098361145a072c6c58e0108c22c2c1bd837f08d242ba585cc1315da362c7008461031236e4068846926e91eee12596068f6f147c05386e50f760474585867f0be236a427c8cd30cfb19f415f83190d261eda585c0a70a3a1eec5858c73023a147c16886e50dd230cc23094dd030a2c540e58c3b06c232ac234903099570dfc2348ff4994f48dc10b4c738dca3462585c7bb0cfe13e4053811d0cfa2c2c15f83190d2617c43dbc6b1101e1edc3b4828126ce0b8a585c6e90dca3454053867d023a13e42f8864f0faa11842ac81cb030a1b94557464f8f32580432784a08f77) (ReplayFast.packedGroup 6 0xfa421c45f1985210601f85630a3a202629786f18dca4e5c52140078516001a20dc7291f6a3b8c1338fa28183114c060438f85ee293a18ac01114210a7e2968a1a852f14bc51741ddadb6290a043c2c5010e27ec0ee86e913ed077616289d513f21a4c04389fb1e12198437289fd200220c43cc87b90be20774341943713e6350c4f741dd858a27e44ea8693010e27ec78486670dca27f48008fd30b264cfc4cc85e3255e0e742b185f10b2a2ae441987a90cc227ac97184610836147420289f282070ebc0174087858a3c244ea8f6f13fa400441786f310661f9c4d7900713ee021c2c985a31c7e2ae2043c2c50cc20b1c7b789fd1e12275480088330fce20bc37989af200e27dc2f58ca70c1e20c43b887e30ebe1a6435b88411086199c15e9283267e042c55c899903da156c106928b114e179c12581dd23520c54187829705360f841c7880902ae0a7c04393a30de203243398102a00f183c2ef91e513de401c2c99281267e27aca338998a00f3a34a318999237227aa800c6992c5e26ba7b7c2c51ede27b41b8853b12fd3dbe4d782c50cce2754a0986e31572185410689f7119627e2784c2c506a63c244ea8f6f13ee26bc1b189fd0dca27eca0989f915723fce10688ca9fa720cc41887e70f72518c8ea89eb286e27ba7b7cf09058a1b9c4fe8f458a7227b2784cf090cce0d4c373866d0dca3d147b794130dc617f47e989d913ca278c4f086730bbe165434796e50ff61f84a484fd386aa51344dc89b1137626dc2ef85952cfa1fecb724f6f9f920d547b74fc993b214cc4ee4fb387ea0bf49064fa5a84a096c01383d09f2310342214f6f936214cc4d9403b8bbe00ea7b0c52b0a6628527a2c9e706aa26f2797c39d239e287a784cf0906b20d544df4f1981ae3f0a784cefd13d121f628d887c9dfb14e44ec4ef58dce2632772cee506b60d5c4d64ee592f20d544be4ed783265bbc01742e985d2479a759c59529113a8e2f087e70f52106cb6786209d3f1034913485382ea03e44294e698bea176a328c24d0ca139368e191a105860d64a364e3fa67a48ea71dc47f0a02130a70fc1072705004e0248012818303540604e1b83c2081270cc43927b1371607a83f727d5368e1ff93ca9a8711e433a8ea299a744c411d870e99472aa418c8c328b7b01dcb4d45b58b6a16f210cc1e7043131cea7d80fc986f0d544f44c319f36424c14590a2972f05740b08fde971b2e5c297853517192e5e5cf852b172d2f2e1aa835d19a516f62de8b66978b0a8445e4baf83aa05ea5d1c0ed00f92ddeb738192963b0d745e54b0b809a08ec03e4af98fce3caa577c13f0cde4bb40c948a18c0a180c2ff8bfe8e77316459c8c6b188e2ee44508c9e80d30a8403445798af23c7485b819d1fe515e62bc81990e752b5e6738def170a37c4af98c0892bf118422c8a18929f0d8c4d749039de230fa454c07500f60aea415d3691043118422f8d1c902f098c7a9472992063e941318ee48b8b0d142e245438e5214f42a147298e5214d42978aee8fdf1fbc5d78367150d1fbe1b1836514d916f658e8363168516d62da85bc8f931edc660836715351efe5f58a7106ca2f123decbaf16360cfc5e2475386b21d4a3dbc35d06aa0d6c55747b58d320c3a305c7310c151e8e29d85371b891dbe3b68ae10a662be23b6c53d2b491c0e93a92708d7714e4297853d15ad18fea9e95410325182e05185e91c31171612685e90b8916f65aa8355165516d61ae8359163516ce33d83430b7916961a087f48b4343bc8a982d72045160e28b818c8af35bf481144cb83d2176a251c48711e9034606880cf004a01cc10b447b881e16d2183c2fd2c29082634887e10f724d742bb84cb0d59029e1a58b66807f08242c186e9007e029c3728d071a2a2f64678943719a61c0468c85e1080a181435d852b19fa20ec687855b0b2a18843fc87eb049624445aa4209807e029c3728d07092608241b6803f014e1b942d94209807e160c3728bd911c61ba416280a7295e0cf497e92150a161b542ec825916aa08242d9828502fa080421d85a50b5e159c3b742099a2a334c38087be807f082405386e50af2128c01f830708260db405386e50dd2142c8ff92f70a46092423d8e2f186e293c5d385a11c7620ec2958e1e8b4317a420286bb0ab6182c38187ab161511ee12485e108f630a4595947d0d761014230852b0146307cafc883b0f461684618447b8bc20924302847b173e14ac35d8405172e20ec5d1855b104259a223dc6050bc20a8431f8a4308c218943fc87a508f518fe20284610f6d0c1e209836d014e1b9431f86e925ee2eac719830718661efc61d463f8412491201fc2090dca00fc657803f09460db40be94af014e1b9416286e90a1647fc97b92150daa176412c8bab1b5225b46198c3b0bc60a84a1b8605050a080421d85a50b2638fcaf1928a807f160c374803e8b07029c37282090af33b5c651403f8d26128c1b694af014e1b94162850b23fe4bdc90a86d50bb209640be8583286e0a14100863f0eda259461b803f1c7610ec33a84f90c1608342c985788c7f16944a7888f0a5625122d2c02f1c9a10ec1d885a50f7a18fc3da964300f91ed603881d701de1ed23dec443011222a41ef80710f6b052c0e3476d8eda00bc21d83b10b5e1dbe40f83ff07be110a3b6c93711724b444af458384b2)))) (q (q (ReplayFast.packedGroup 6 0x173e36085cf0b921afc1c181790dd6190c75a840103322eda5e3c6c30d7e154c2aa8ae91d9e5c7c72c4bb78a1a143c264849316771ffc9c28214966f05b42864ae98aaa3b4a56bc6c10d7e08bc1198e951daa18f43754a9da4e62b5c57484c9153a1b0c35f8ebd27523ae426d8eaf089a149c2928413092612bca8c8eaa95af1b0435f86eb0cd62cec334866316222b5c1c38b37070a47e436085d70b9e172436286bf0c862edca8e824104f6027436186c517112ede33591f90d861b042eb85c90d8a1afc13f809d171314bc29c8b83ab0a372a59dcae9070e4d0459b8ad70cd2198c58883850d8219ac2e785c90d7e075c270807d05c2090459d4b378d82173c2e486bf166e2cee32186ea966f19a4331840107ea138a574cb370cc619a427684e707e62b5c36186c10bae17542e785c90d7e0e1c57485250a4e014425784430dd6190c2d4926d07a6009c4054b378cc619a427684e707e62b5c2648a9d070e0dfc1c28b37167612d42874b3b9cca3a947628e991d92010c0ab822f036e0c14073809f2c112cde334866309ce0e1c27683f315ae1b0432e86bf0dd6143c26285b18b620bf2574c6c30baa172435f85250a4e12bc98f4ad78cd2198c0b4817709cd2b26298961095430d641ae8bce953b1b0c36086c50d7e2a8429685391abe38d454e8a4295431b0c3628aa10a5e3364699835906fe3b0a550c6c10d8a34f435f8de1143e2a761a48eb49517154473b4a778d0e0bac33740b584ea02d2539c04500823e32530ca6114e608c4111910894e7298487d8227225929861128233045e44024a6c1df240d236e16a82db21cd2136a02884c915f543c4fd47b582da014220ac2332c050b8e06980b3086a0c2406b80e501c603a47dc92071f5d01ae0a9830500d6542c190420b807e158c105851f05c61aea188c67f0be255ac95742e38ac6082c28f82e30dca0c44033804b009e018c28784e50e050c461b6817d0ac6082c28f8a110cfe1ba42f88311081a3a7c97e81810cda00bcb2983b11f4e4aba188c17d129a2de2105c2e30ac61ba4196841506220a4410544ad859a236a20ac1850a450c4620a8311007e298433f85f1095a2a745458acd063252f427c925f10610c4601f85f10cfe0b8c18888af095b14f401f4415807e105453084ad10662b22256c03f0c021f9c25687b50b6d22be5508a77151e2ba418c88af0cee56642c996a315c9298629e853914ea0d8c54f48ff8d2a2a741b18a728d2b0d9c5e344ad8fce1ea423094632d9e107220ac2e30dd200fc256835306da1a5447f8601082a54bc912883310621f9c3b88ad714c22b146628c671b0204e49b64a618fce18042f084611d4618942018bf9054214f45304ad79712361c5c18c0e882b105429a853d15e91056300867f0be21a34a5e84f90cea20cc418925f0c9e1d543f387990f725b44b0791d50ca6164c91081ed15ae31a45db8b370bc210548d44ad786320b545a58417179923fe196829116751a56256836d007e23fc34a4ac9a97a4eaa47fc67f067222ac35d4695895a0db41a982e30ac61ba42f886e5007e1b1419c833b0d2a30aca97922310661d7c47f852f15ad23fe28b86190bb51a56615867f0a5e23fc3af883324461a2caec869491ff30ac33f832d11fe57643459223106620c441a87a90fce1ee437a8ac917e230cca3184610b264abc1ce841d0a7a263c0518a6697e31ee433f85f109f219d4b68864f092e0a442308d610ab2107429e819713152b26564857d17e235846518c6e97e331b418c8cca959330cc5b98da1199e57cc5fa48ff985614bc34a922310621ee447f857d1592328c64f4ac99ac214f457d48ff9a0630ccafa8c24908336c466a8db52cd22fe241bcc330fc3118422f8d7a895b0b8c2b184ad0a4515de35284e8895b52bc171803f065a06142f8867f095a15dc91082052a1a5a5a2bbc6e90b260a443f0857727551f8629c95ca8aef14e429e949d115e2a7a256c5f10cfe560401587cd2ac6557c37485bd0a1e0524272876c86231db401f420b84160b8e01f83110c02229ca1b85630a3a0b8c6238c6b177248ec23088331d46100c63c42e3807e0c4430088a7108250dc2b1851d05c6340c6ce8c252476178423088330f521d543f396ad28c618945ce8593053a4abc147839d01361072171c311114e2104a1b85630a3a00fc25682e30b2a15dc5f88bcf1e5651a430645778b2a19dc34686011c7e332479587fb0ff21fdc3f087b90ea246842bb91af0d5a5ab4a5e83bf19e613bc5a6835323fa4bf2171c6771b32308467f846106320afc457923b0b2620cc4189221255e1ea43b581ed073a0b7c171819d083912b618888a70ac6147401f84ad255e164c41b88af2ae112b601f88a70ac6147425688378a722ff2256c563114e147401f84ad0ee714e491d8cd8895b00fc2b1851d286e229c188853d073a20cc25685350ee512b62b184ad07660e7418888a70a3a284442094370cfe1b14352866f059a20dc47f8ac916f3060401748378fce1d543d4803f0c02178423095e12d5a189420e8b790f6b0a7404d828e8ee71ea46c695e11b750c4645385630a3a1ba4372803f193e30cc6808677057e1a3418c8c2306c648ec41888370ee61ee43da83110c1a1ac48d581370b2613bc27b92af1c1612b4b5b47b5863208343da4a11a95e0db4a8848a78a5e) (ReplayFast.packedGroup 6 0x504c1b8837d0bea23ea7f3d70108853f867fa8f57833a3c82782cf051eae065c8164f018332066c7804f8d873212bc30d8f6da82254c2781c341069e32fa743c07b281d2e8e2fa920c930309145d140ab8156480225bca5113f20d0c4e7449f893e1152254c46113010f46144828d1f19030672890171f723cf48a480c120c10f0eae28f0307a10e66360861b073212dc25a85f52a6252ac2b884010b5e1a840b9810927c60f0a1ccc6850bea3db425492df0d42185c286839900ee1644aff913104f512a67b6861b0d0a5044940933f2a620c4c25483f9280614340bc8e8707113db630d85f50d0a1c54b80838707060df415694131da650448dd83bb267e09d40fc8f6d12ae44ec7e4c6b51d723f227efd09d0c3e42f27eec5cb264d3c962e396589e0700b410b49579e06255c7fc4f03ab5a066c0cc8f0292af255c7924f2786e6071a653d0c31ff606747934719994e1c627eac16d02211ad630d895f08be27fa359c3f307ad191635986450d693bbe0cb8eee9fa7554c0e34faf8d0a50ba7d6d0e1224a0b5c8094fa788be337a7d1c45f19c1350e6a190608f831f0482f4fa1a0ce454c1869102839b09dc0e643e1a04e45cc8bd90731f863d441f080c09f0b29741a18a689efb2ea41a18b628fcb0d543f24f7b8066056c39c4f6f805e24841cd4f6d82da55ec286807b07f24f0c2bac6852af1030e76a8e7921b630c485790d31f363d745fc9093006605741f0857501853c662aa8e6f9cde3fa47f782d31fe13b8e78c8ee3204e0b5c8784f6782da554a7aecf9b08a6434a78ccee305aa0b4c8014f0f836206bc7e6446f8bbe178c2374eff8bbe520c775c67b2a253b8e874901f05b6455a76ac047008a01047d6477b88021dea769c68528265cd426286e308fe171ca088568824b00cc01b80311dfd037e09280de9d9f06a40d38fcc98430f741f190808e331c647ef81571fdd2dd6632882117da0b04150824f08c230845ba86772dd5319622f8c649b33087c10d8a60979f01140219040824b038c6cc40df9b32039c06f8f208007124c8f88bcf024a187c8668f21209a037c0014ecb804e56ca764c61f1a65049685a8d99024a426a5e7d1f1215243447939053179e000a763c1ab20e5399ea09868527b615c4a0885c72615187630e8dba98d7399c6354ec5847e0caa761cfa120a606cc8654ae995d23f7275cceb922ba41e418491149d733ae4834830320b53ae6182830d22093ad6182830d220d39d65fc8ff52146436c1188e749a6734cc7cd4b31806600dc81c461d8c3a20845f682a108c22dd4b208b309d5f08bc111908c9d5722a42de850c9ce3010c738488d9f0a223483c4c6d81c631b2750c0e51e3139e673c8ff497f32fe46364e958d46504c74a4ca782b6329a74ac2fd09d9399e0d78e669d0f1b041b786df262d2fe60738bf8948b08c4114822f1d2a43b2001d0b50926291400181571fde12cc85940038926291430d800308d23fd425990d89ca33a1c72841259e2e428482191f1024a428a74ac21f29762982743c3e307d6451a73ccfed0c3e3fea73bc03507ce533273ad1f1148a4132738c04500823dea72ec0431cb908de026823700f939b6736905505b6419a737d08705aa0b5c8444e6d85aa0b5c82b4e6783563df2730c37b22620bca72ec0411ef12a2e5228a8b00823e12545c03329dd08ce1198a8a8e3305740ad815320891c261f183a4824b055c00140a582c2049438c8709153a02940408fdd1faa3e141199420953b3d9c7ae8a9d1e1d2e8e0248ba29cb308948454e51a29e0f9c8a14a9d84662a726e7c75317b136860fe832705e5090e11e824305e536666cc80dd01ca3cf26cccf1701c2428a46fc8df1f1e035478b4d819b0236846cc4dbb88c2117c5614cc999923e6a6d0c0e101b63b726cccf2101aa3e6a6c0c0dd01ca035c7754d43a24e0c1489e4d33836a4132664c88d2189329e0b081551fc131be2ba8bfe98db4e9c9d28fb898d73e3c0da904291bf037406b8ee2916b22d446f83d512e931a62ef86732455319e16382c912d625c41cd4c2f9fea3f9c0d38f7498432dcc22d8b7c972f055c5cb4bf981b23e6a1f7c04f07de01f25f8cf0f04ca41ca0e9c15b03a52f3e07180e721b52f1e06c80df1db90e6697083d107321312574c1a7035a41fa56bc15b185e5b2254ec3e714892a2e1f694f68f3f0a241468f6c8b9f03d423942e38d7e1b0c54e82e31cea2a2c73c85250a4e124c25984af0826394473783e30b9e397456b8ae90a6214b43cf4ae995ae2a741718e751cf22a2c36186bf0a4a12cc72885cf1cba12bc73783e30a4e104c2498ae90a7a14e43cfc7ff2a321c94738879f009e0fcc93986c10d7e140c375861b098e118c0738e6695d31b0c36086c50d7e290c6af8e35069239b22e7c5cf15af132493945cf953a0b8c73a8e7915161b0c35f8525095e39bc293841309262b5c29685ce95af2a741718e7515161b0c3608ad71c22136c738844d1b9d2b5e54e82e31cea39e454586c30d7e14942578e6f0a4e104c24985390b9f546473884db24e50c8e29a852b14850b8e2aa8ae90aa63b3c36186bf0a4a12bc76385270baa1724221841309262f1c362818f011606940c9802901fe043473085cf1d422b5c17181991d690b8e021815b006650cc10a83231d961c6417183090dfe3a1c1f394a11da9)) (q (ReplayFast.packedGroup 6 0x2b2e565845915b541566ac83591a0125662c68958a0a711442268f98a09b17442e38445089212bc2924fdb9fb6568a3e1c5df0f8651523a9c75306c61efa109c3dd0425319e63388aa8bab17242ea8442a08325c4a8f503f943e286c4f682f713b140e67bc828b208140ce2579624a0635b2c589502d8e6a5b22810c2a116cd40564c1853d143d4046339921890bb217435d8ae0a00f5684ad34ed3a6363b4a3d1c53d0f451d4e1aa87528fe702643f94e8d8bc63a32802c5df2dc9088611093d2a003054ca1a4e7581e239d2107c3f7041d3ff6204965290d7070443546d18cca1b427fcc605266d038606b9718807b038401e454d8cea1532004c0e700113fb633d937e9fd717fcab94e418d4a39025c3c687170d38a63438e2886bf0d9c1af87be9fb706ac0d78f8895931aec5644fb79f6e427a7ead48f07bd3f260e3956f021a00ba7dcc9a713320bdc4cb4fad81f211c27d2c65b2c450a96a7184ec818b036406292790549161e2c38e7e9f1713b47abc3f307a53cce26e81c6985330a45fec5390a5e2ff2614cc290a5a301a78bc5970df93c4e1848fea9e0b3c1450f852f14293c16296853914853bde182830320b923de1458f32898b013c017892107221312422c8f7108a35c41aa8d18908b23dc61d4623908a215a191d2252452188a14bc297064628e214bc323052d3b6613082651e253b4e898821d058e0b82167d53f059e07a413d4ec7a5f6255a755d02b20420b4c8024e9794e21d4c5374e7d804a07944054e79820e064a73ad4d92861399e200920c95d32ba48c94ccb81f25c02636c931296530be200882c97f343d40354399873256fa5e3d54d15b1237e83081b51f711ef63de88de96eb2dd4acf95a696eb56840cd8199035e3b62574c4531fb52b5e1fe844091ab23547d64a9d9c36176a545c96b05f51246a918490948b0b2c0174905931e26144be801112fd23be54b8a59068e2a2246ad00120220b4c7fe48c58bfe181453e47bd81c62f1a36ec5fb04fd16466368bf88433453410c80d91fb5158606c8006895709d4af642198432453224fc22f0e71115624f8455200e4502253c1a9035a3e021f0d05103663e7a1e1d139202a429a061c3c301863bdc0cd90128787427478b819d1fd90e660d781ab1f150e5ea9392328433420c8b2911d1fb6079e0ab8ff88187065c0cc8f3a8183173446240038a0a000c1cc871507bd000e30d93c503ce1a1c00180c10966129c2578e8701864d6c8ed941305920b1c1bd83c3081a0bcc2b084428187186c46a80028183000c30d87152e020eec22040038b22079c3608003095612cc0b981290a1a019c06186670dba1b7c73e833d0b9a0302061c00302e61434033859103ce04a42598d631cf90306a578c5b1d2d000e0f383990d82000c96f86a10c2e3a1c286817923f2230c17982c7282639841e18fa5072e15842ed40038d66186c47785910e22079c16884930e2a5044482800302f20e0c28683d906f64c8c06186b50f7a033c06f8e7501822ba4617815b04622a2a061c61d019e29141f080a59e023d5c73c4003920a186ca088e870e2a1acc47785910e22079c1688493073247e499182191d56033c06f80c30d6a1ef400180c107c23dfc6178a9d04ca0292061ca610c3a29141f08f01018529166dd861f18d524162c881e7095e0fe4286806302f2230c8fc82c91cf916462c892df0d42079c38a940315ad16462c8861b11ab5044940459183ce16440b984b50d0e55ec46a82ed0add23561b8861b073223542c8837102e6143403387151d0e0144abd84b3096a12ac30d88ef03ce0e1caa584f30c36399c5ba8381148a2fb4482918922a20a248914a45a23a45348c282892801241630d88370c3e1654482914120ca44ac1828cca8b2306940f3861b0b221b941b894132ade1acca088a45094e12bc2938b758d0e2dd42b74a458c36079c2c888ef05a2124c4ab86b5148a3c248fc81790a1a0fe47694b75a56207ec2e5839b1aad2b5e1b886870d821b8c7ea8f6c948b40c48628ad71eb116460bb9403070a0dfcabd83f923f2199c1e492b083cf52941cc81e70b2229145ba8ca79d0e56225bad2ab0c36063c1b788d4948b3d9c1b885910e2a58aa30ecf05194d16460f381772af64a02237d09d0356417a0f3cb7506f62dd436f86e108de1c5430d88ef07321b941b8837d06de4c8c067861d03ce1ef47bf8c2f1a663b1c16a89d113860d1c4ca41e78e2a033c9918e870c36255c25884a7095e56e4aab8a4528221644a1281e723b5291627983e10182086c7808a45018518766dd861d18d52dd674395890c3611bc1cc88d59d560e223dec9870a66260a237c7150c3623bc1cc8177070a0dfc1c3957b0dca235438a940325be0fe4743817700a21c448168527030a585c10d8fc908de0f8475c80c10f7a3c0c1508b2c88df11bc30d883718ca2fb44158677049e0d041608b752dd64a7c7d1502d8c363b4a777ceef1eed3f7e7ef90c2820710340818f6ea03f43648bc819b1ec940560cd8f40a00f0a5487f500392d647e2800cfad05b60b5486f4ffba95e00ba7fcc309000d3e360b993dc9edb1b84b1542f9858e0be21ccc3990a090f0e96f83c309e50e661cc861b095e3e3430b8f6c9f1b0e6438a8f8d27b210b425884af0d8207349824fe9a3de573a7c6c39909621b047c686a1027e) (q (ReplayFast.packedGroup 6 0x73c2aa808301521f0c77f870705463c5a5d8d0e1069e0d245d8522b85160312630d25b2456318292dc34b06820d3c5b24cb183a24b1244dccb111360d3c5a044cd899a134c83a5249834a0df40e281c306f63f1c83b915b2272079c88851a99e86508c8554e118b2a46a2185c1ed06151a5e33b96888c8f1a5c3234cf38ce619ec64b4c159c2233cc60a52458ce6483a679d23b19e52dce9c7937926de2dca658ccb106962eb25bfcc8106962dfa71bc351069e2ce22e2c4e123d601c4b154475856238da202c4050b8a0d1423a5243868a5a0a920c01119b948fe5b982f7168948e65be82f7168d38ceb3b8e32a46f37cc17b8ce6a46b0bdc62046478d1a1a6467c44758c8e11d2918d1311f5d1f2e7018c1119de37e43e58dfe9bd73884b438deaa45f49946b9522b86820d1459f46558cca130a0b5c6730d5904460b581108ca719e43398d468c9b20748e1964a8a2757ac6e044758ca6193432a84750a25486662782f71959484e5eb82f7187148266bd82f719854806346962ea3fb00445ec51cb8582472a8f7cddf2cda36e28f6cc0718060bdc5e451759a722f747f98cb4a0e345d42679070a3bb52346e94ce599ca37a28eccd9305ee331a22dc3590d32116a8e7c2f719b9116e161834908410dde41786f306ed108672684208143177c201845b249248bc20f80a125891086a0d8420a397047492e51c5869e0d2462951c1869e0d2462c51ab8d0a595a2bdc2bf0af546a6b3487b11d190bfeaf382ff041146962ca860c92bb47fc4ae8c70a3271ec431051898f06185c7fc45fb8bf60734221518789064c428bec3af018145960c28702a2930db48a4515d86da4bda634d30709724d5a23ac6bd08e910fe2ca8c6888571384261408f817202c47f4843d085617b4047843ea2a3156c904514f8ce64b349bc514d884a422a8a4d2f70415451e33381108f0f1e1c4149454a28b395c95485d903d5450e95593d883cf03640f35141904e026c977513d8d86172c2e8840b2b2544ee6d684f91b8129de53b82789df700cc0188efaa26736d427b8dac9e532d8c27b8b5a910f3bec4438f28a07b351c27b8d3e9b7740f48b282d522f12b2e6dd8acaa25b230c7659002a2571a1409f45ad8b5a16ac03e439587ee0e527c2c5cb0ba2190a477cf8511dd41962f69064a24f0fec58547c986c21f22891c28904464b1288fc43505c610f288ecf25074144562e685d30c8502d605a8275004a4fea7ccc04700823e6209dc30502753e167c2833f069a2afa884c253197139e60458e789f13087422a43e19f120f84b0d51078c720e22774c3891dd20caa879c67b05825baa835c15920d53fa607a8fe927c941ae0b290449b9f373c8528f9d2162413c0f39094902f05840aa906a84c309848798817226d3ec614682891f61440678491f89fd34bcc21b43bd877a1c0a7a5cf251fd102ae06e80aa9dcb27ec4e8833f135126964fb8a4d068e2692700c0792201257e35a895e88cf3b9423343bd877a43424f8ce0118650ef61de8f4b0ae611a24d7c9f11469119e4d7943d08cd441652a889b135544060388470a1ff0d0469d4d659aca11a287dd27b18c60d2465850f9a63a2734526834313ed43961ff940a9f7703d49ec4f4b877a1baa042c5470e9d020e04280830fd9099e7a58f1106123cda130c2611e7e099c8724f2da2b2443c184907484c309941308f2c9b9f373c07180d71f75373e85280d91f391efe6e787bea1e335546f68cfd0022388a119c1650465123e0ab904e88cf264c1b089e8877b0ef40c2876e877b0ef486841e9acf6096c0f482e0877b43c41de846508ce17b420586c32a4e1464317863b2116197c24791e3005e09440f083df27ce541a878c3bd21964f7436186370c5e478c8788957207e14e480550f78a72284a878d709299143be1fb83f1073507d60fa82e0a1db176ca96967aa1d300446864e079c0e39121ded2ab0779439e1a88b2ea18b0d1c7dc43bd877a43424e1c347069a270a6d3cd2b28de369a5fbc9fb17ee29421dec4812a4e146431d841121961c6c1fb83bd0d0a042c86291eaa1c70bdc55c50e1937a5afc5f450df9e8e47aa86ec26321114366b748ded1c0b13dc2788e04a18345f42a990c0a1a745f4860855722f1434686885530aaa4652868d0dd0aa24362866c46708ca01f2865c07927a143160fd8e84a16b08f49dc50ad84a200ba3b7c7a30edd427e083965e855f04a4095802f055e4bc2845c62f21153806b228e00a11b2c545608aaf00222bb2805d08d14a5319e343848718cd35ce61e926b1ae50e3e1c78c329ddf175422495ce9dc3119c07e438f93ee0e3c4f14da5a5223b8414a8da49dc33bbc7cf4da59e72403c0cb909697ef4fcc52a495f92be28223a7c74f1b4923de47b8289051a3b8247bc8f71dcd1e7e3cf900b05163dca5e5cbf7179634b2846d08d145942662f987cca11b27f400889e8888b111431785daa11718dc2ed4fd18bce3f42843c40107fa190a7e8c24d2dd53e267c481a9034e3f427c4d07d035a3e2271ace31299e38d2841c3fd21f92b5e1fc8ad6a1030d6c203507f8c2a48fa15ad61d065e093452b42af855e0ad403e5079a0f214c429d8dc8a0f32bf42968adaa0d3356461192871a014196a03864285530a34154505d804a59fa44fc2bf113d415e160819f0e561ccc8e1882925b1) (ReplayFast.packedGroup 6 0x2f0605082d906e20c1c35181330dca14945e08c9312ad2f0605082d906e20c1c5e086e50a4a051c35181330dc61744ab78c850302255ca578935005e389c877940a990b14940c9808b12ad0c1e34280a106e25ac418391eb2da6597435186e30b8e32248198e670ad10c1e16c8c8501420dc4ab796b12da647ac1838957011603a40e3927f028e064c5088103192753ec23a93d8991311fcb619614990b1b9429380a108fe1a8c1b886e30ba60b64ab796b12da63214508817d03020cf408191eb0cc20bf4261800f24fe23a4b154c85814211fc35186c10d0a2bba5dccbb90a5a2eca63bcf93216e0a548474c4781160cf40c944cba3c604fc8b38e410fe6132a5e0d4130d4658ac03a93032c4127d627094c709cd242e35184e7276e27d2099d1b502664e344854bbf8aa6154485e42d981421a8c16c96d306e21b94b5881d7070e311c5dd8bbf090e06ec63b4bbf8a4a06f422a821d177b52bc8d64bbb97822ecc5de8bbf17761f4401d4c4786e20284b5881d70376311a640d1c51901311e050847f0d461b8c2e985c72a3e311c2738e95067a014433094aa85b30dfc0dd82d8801340a48b5910f22fe44dc01981191f62011400442d9870a028437286a30dc6174c2e3941305b20cf4330866d09ce3a5427683f3241903168ab91531f7e4494146845101890b660eb80a12d62504c3518697188e537c16c8525090e31de9db8c6589da3126996805085b3456c8b6907720560c1408e82d919d233b466a8ceb007633ba623c6a30dc61744a0986c108fe547c27383f307a64a2425891c905e90c1e23f8307097d00f685c90bd1e362f3c01e44c189021302622d4b11f6910f6632935484e303cc138843c800f3efc833800722052a7612085f3153924ae4958d9a95f342f42a890be91473a048ac47859f46344a050c7850141147e2968e0a841338342968dc08143028410486e50e05082605086e50a3e0824711851f04124f3a28fc20901422be428f8c8518ee14e401f8c448a3f02843728af90a0a08240508c471b5a36fc0c28d3122760d04624917708c235dc28f94dd114531267008469236a147c4514c4795f2141410480a11892311c22f851f29ba228c6f34c4995f2141410480a11892147ca6e8185114634fc6728dec98932be42348c490a724362624c2090a0a45dc1a081850a723552623c45f26f52be65b480a09273322455c8011189123666438c590022311a448c52d193d082629982088f0b1ba405046bd9a3e0bdc662420981421b9410446b98f72358223bcd371a5e2ae45ee92d11969082610484770b3b4aac38144778142082437487032df61474a7d853508ed151e9048d1c88ef11a46bf8ddb1702151c0518f64841308242ce84770e0516766418c7f246a314a23bc0a108ee147ca6e85130a0a5be429a8db888ef11dc050451389e244ca23bc4770a6a35fa23bc6e908d2141423b8ddb1bfa30cc6d98d370d720d0475b91ca88ef118429a8d3d1c0a0d048bb4209814214d401f40a18a2602841048c7719325b4c6498c9719e600ec3738c948077165401d4209814208242998c80841314cc050851304121b9c63e4209ada631ec7818c7e8143144c1048477014216742968e0e8b3b0dc437394131c3a385c7108595030a33ec6f5860d2556205457c8d948143144c10484770a5a028227ec6e7186502861b880a109fa1b9c70544fd8dce33dc99a88230f721dac61981851a9e0d3c33d8fbd063218349b988d90b264aac0f68d911f5e17948708b9081430d3c301845f1dfe0284706859528263822050c34f0c06117c77f94130142165467c8185069e180c22f8eff0b2a3544467881d23864a1c60d40a19c2a33d41a7860308be3bfc2ce8185157224e439787c30462233c40e91c310461ee441287e70f5219ec7de8011250e13f46f280a12556363a23bcdc306e211dc3738dbe88ef37041a7937910461ee4a098dbd0b2a183466b42098a66144c3c282090a563732104c371030a1b9ca098d3b1bb237546ee86bd0582156c34785ff0b2a19dc23b82091b6e1fec9558f2b1af91e16289867b266a208c3dc8ce30f0a1b9c6ef4785a66a208c3cc88910f72000c6bc8c9b0a4e1e126bcd33510461e644488371282635e49558db5226655346d84d7986e2504c99a88230f3222443dc867b1af213dc7de954d19b535e62ef9335104a1f9c1a7891f1b6a35ec6e98d3921c23cac5be85932a623ebc0fc83b31aad338e99a88230f7219ec0c2852b1b9613dc7de8cd8993714ac6d78dcb0d2213dc0b58c1f8b264a023c2c52b0c3611a46bc8dcb08c213dc8ca45138a261e1463b853919351e1628985330a6a320a289c7850a26370c29c8e248a271e148b28c1f0a72144c6984c1f9aaa307c1609335103a470c1a7964a8f0b14d43c2853519c5377e61984f71f7a3372671c5330cf64cd441187b91bbe13dc7de8ce2a1c309348794c5f85421f0a62bc6032435312e98e8c5d177a43846254c4d986631345df8c5718bd439e1a490e1a50e495c9bc4bc59ade2ea46198c391a2e2f1471e4f0389ee55326a4ccbf25a2352234bc34f21f20d048708f031ade1a5c55c4f178cee3ef262bc3490f0e4a1a622cc57002231122d2cb5d0b4a2c82648c34921cd029e3e780a68547484c5f440a99922004462840838ab6177c99a88270e6220940cf94f90346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fb4291932d177610a42aa821707f21bdc5e78eaf034616bcab0861d04ba0faca7541a38aaa1a947a581a3040a39ba5f6d43701092eee8d68523265a030477791bf0d4a55825dcc0070712070c050892b09ca0bd43e58b3d29ba47ac23f8079026a27d2495c7cb119a1b5400380a1007e0db40be838925861fd40618b3d02f2529c819861d116e187c297892a967b23cc3fa47cb8f96028446686d504161b4c35f82f52ba651dc089848b0cde1a9473387cb119a082c17a9477255d234e73788d28f97028459e84e5119a082c3e582fd06212cf60e180a1000e233410580e916212cd62a890a49623071c0a395d292e30db4ab781c72dce022497e8a110cce252232ec65d1772465c1f3918c8dfb523c1ef82532a890aee97e82ba86d30a241818368808b1bf41d1804500823eaa32ec3e917751726b32865d0cc619a42e44903a1ae1aac86d48d9a14a1aac85447cb89ca013c3528b5c88ef318492d8c90826b1a941e940ad82c641aa053c7cb208d001e04181d7070e1bac36a86d3014e001c21a85cf27761d049f294cb1d3a01ec13d80252af1001e05380830dd60dfc05089030a4610b40038a1102fa06ec045849525fa489c333866d0c3225c427640078376028404186eb0d7e029c1bf81d707be1b4c4818523015a064c09f86a5070a0e1c24581bd0b1210b421c8135034a097429186190bf6001c23b88d391a62c4429688d888ef3b8c1a08476800f000416c800703452c46657852f19412bbe29c852f2b092a864f8845f12b747bc69e4903a86e598a053c0830dd6082c05348b78182110c19e892f0cce19b4588473b8d4a4102053c1bb2242020c37586d303ae0284053846d0e761c023e6c8451de213e4621473b87fa4e52380d1e109c91b6e5f689f088db11fca1b951b08da130a053c1bb037a020c37586d30daa1afc1bf8387070a075c0ea80a1014e46fc79295cf0d4a1b6c2918aa1018240cc27246db84f20e0404186eb034a50dc04282d91d72235c1a095d11981029e8d680830dd61b4c36a81d5014e40cc3e64589a35a08743528aee814f46b40dd81bd01061bac36986d50d7e0e1c1c280a1034a139405385890db6169616c85510f85162610e86a50b12132a053c0a1070a0dfc0dd91ad037a020c37586d30daa1afc1c381a508fe50dc577868b116e1c0448180a70e762be459e40a7814e0d2c29785a48e030b643808c0a8db71b6c59a834512b52cf62978c62966b2cbc59a8b3d00222cb2481c9030b692a868df8279018207fc1f74903868a0d2c4814085810a10f2380c7010a5e2a84691846120a9302e2a8916a97970c647d0470197961c042308e631ad92fb6297905495f30d041a28af896bb022c5ae4bc182ba05847fb4bbb87c60fac8c84bb987ca0fb48c747c38f8644da183c307217d2d768d68949028e064a2e4caef09c61724284495b92b6318a479c8f30aaa1544791819d1fed2ce602180411f012be65a0852f1671256e2978c5891e72be42ab93b282bf23cc7f8815f217d24e602280411f5123ce0b1815b2051236e70093ff085e0cac1c494c100ce0fc4017893512b5068e0d188d291af314429c8c408347117c0d148d3990614bc63c48cd81061baa41bc0ef23c11fd61388f011fc10b668ab9073226a0b647e14085906e0214415868d06821fd417b88b197da2f4a2dcc5b91fdd0b4e737819903363be41698ef291230194031832a8fa34ffc19547cb9fc6065c785447788ee1f2a36dc34b0682029c2978b5c88ef1b6c22f84768f9727c42978d588f87456483a8fc503ce443a3c2cf1b21ba427236dcc3308be34e218fc8db1ffe0b4c80e40079ce2039c0038649108a0c7c1ec84fb07c64e548b846499f8241bc0f3910a863f08bc422831f06321b6c46988cd0c92235a36dd2c5224604661468fa8800f406c7d08119000d078e0f1909884e3409c13890bc8d73427484290b9211239dc861469783be39f22cbc2410409142617a83d307e20bf47774307a052065c7a942d983ce4432138c1971ea1020e373808281af39c438c90ab20363efc8d49067220600cc06b92a5087209c43ff915722aa449439283e304461bfa041d6d30dca020c18382d9030a14242cb893917761a5c62792d1191d1a5e3e8854d007631d216cd6d31772068c16c8697189e1b6c64746978fa2483c41287e30d2e1534b348c428d2f31ec2968c9c8b2f313465645099952312c61942d998fe14b465041a3912231f2041c0a10d460dc437185fd0dca5b4c16c830702662f04243965d030a14a434b8c950b2e020c35c92a50d2e32540d185090f9604740088785204d1ae637286a302661a5c64a85790346142416087cb2c960d543c086b91a1914266a48ab8834719dc99a85df104a208c40e87e70f72470c284964d1571020e20985fd0106026c0d193351c0635bc68b811d06aa408a0d1c81d104e470c398964d034604746a340838af23bec0418d6f06aa345a041c6b7266a20748e1964d157245d46a388f308be04743e182a10105165e2cb86770b324cd441288230fc61dac3dc8eb317a25a3c605459998222f5c0088be88b2f30e46078bd5185a300c4588be7115a4cd42ef811d057e117ca6290f31fda415c3e185990b2e09340b08cb0992b30cc6428c95266a208c40e876b238659346a2968f19753256b468dfe990b2f94606801117a5) (ReplayFast.packedGroup 6 0x37c77d80c3034a0e248d481c3038a2e5c59c82d9013e4af42aa87251fe21ffc81c4085977e0c1a022c073026a145c00385ed008a18ec221808501af159c3be408580e6028409a80070dd2061423b80450c5618ec4a592ab03061b0c26481a504b607945df83070db60bc41c48145038a035a022c007026a01cc28b8085008a10bc88e404584ba001c2f692ab0826060c0c286e90c36020c092844308ca030c30e877d197208c40f0811b0f7a0aac3b1878d02be143c03181511aae44c41c5804507ce2cf47a7415f830a001c374861b010644c459e8231024a3d3c0af893907ce4732042c0070bda028409a92ab082601cc28b8183030a1ba430d81a508ee030c30e8efb046211b421780df0c86184c17e8bbf060e4cb436d93032066086c0668151028a3b5416c855507d60212236c0a1000e1ba40c2847703063d3c1f385ed0886119406182311df64aac20981850d86186c08d87bd08da4cb42878151028a2ce484591cd257a59ec3a4872905161c8c7988197201111b61838553211659ec12d81e50e4501ce05080070dd24a9403984390a5212bc2d8846d09c901ce09a851701421b0c00386e900e614a4a7d86f709621f4431581cd2e711f4600394fb0bde4ac237bc48709861bf4236c1c3192501ce9528135030605fc0508185090e1b0c00386e9010613240d292ab0bda01cc99686db26060e241ef83530386071412e86f70b2618ac178894b00c60944aff8ed71c820efc3e880d781ae0b642aa909d211e11b482346f78c3620446cc821b167a39c42c8871905b215548f8909d16223fc2039c135254a02840c1817f030a1b0c00386e900e6164c315894b0dee094472092dd0d720dec12396b28d73001c3748083014206941c483530386071427286b9077e1f4687d87fd15720d041a492188def069404483df08ee01d40308071291e1f440e191f30d7101ce00385ed0dd2028488a881101d201cc13d91310dee0decb5a46f7800e1ba404181a50712070c59e86b98d724eca039c1a507be11dc03a807300c201c4a4793b30fa2086c0e186b98aa20b621eec0410ded04d600386e90142149423f83dd09c2531c8f591e700f20e241b682f509ca04d427343dd800e1ba429286b9095e149c2f684b10142140457c836d0a0607141ee8ee1295618fa1eec0070dd2149c57c81c506da0bd48d6837b03861c6405085250d72140428184af0c36020c26481a5254a574c2c8801d15d218ac96e8bb904ba02bc03e821f048216a432c83d3167a39c400083dd05b12ee68d6808b0a4e096c88f4b83a502149259ed0fb0a72234a588c03323992be635c8389294e2ba600386e90e7f149494085268e47423c844873f1e350f7615591cd0ec60f741f18c210e461ffc81b492b8bda3e1422147afa4c648bc6b9923b17d11bde14692bc8d73028400386e90a4a11fcb6280070dd2149c20985250926186c04180a1028a07040e18389065650ac10f8247047e56c43d78ee9119a057c18386b90aa610bc17e86f72179233644d92930a5e38da35cc7bd02be24e418385530d711ebe2148b108def3e643de86f721aa02160d187ae800f001c05080852392172c04188cd03760754375919f0dae1bf4a718fa4919b001c05080852392172c466892b294a255c8cf93032279252629c8cdc9257591c369c46921a10216042800703aa233428e86d305e240cc95746d3810a001c05088cd2cde06ec27286d30a3a121c27386a50daa55b246dc1571fc50c4618386ab2351021646d8311000e233428e94dd014259bc0c280832606546c04287f491b7001c05088cd06221474a6e966f08d22cf21f6c3ed07ce433a46bcef111ad0c4618880070106375cb3148d3a38a43fc64047d198da0e223e5c551218d0c46050800701061bacb37851d06224c0c9ec4311800e020c375851d01420614b3794fb0da61b540bf93d919260ac40e182cf09ca22acab183108e8340ac8ad8bf920ed1c06272804f1291173e0df81bb0b9e139a37ec65b0cbe139a2e7c66d0916311a003c00701065b8226ac36d071205e421444cb89b21352169c2d315d111b60f38f92887b3e7c84b90512166079c85344299d8a1bf2169c44d08a23f5a0d1d0531eb9001e04180a103461bac36982d301f6001ca1b90df08d9001e0d197070346028416980fb0e0202840d180830dd6001c169837d0a4610bcab7814512c64aba169c1a301063a3c0d19707000e02840d180830dd61b4c36a843d0b9e0dec0e184e507e2148c217842529ba46b417a84290d7e4ffc1e986a5099615fc7a5957911a6154c183826105a62be459745cf81420e24a4785cf23c2139436dd32d2b11173e1c480a1028a1f4221ec0a10346001c1b68a1102fa060446d8468885310d42e787412996148c7a38023025a38ea0d1c007010623343e58429298e1fd421e8bed0f9610a400381a306fa10f4a6385790fea020c36d845f154214bc5c1443d919a001c3e58429298e1fd40d1837d2ade0e0c36a80a1142205f40c08935005e24ac8a493fb1e3210f2495c8b720660e440a284ed0cce4bf42de4429800e1f2c0d1837d08522cf4270810716ed10a646680070f96068c59e91eb229216f20d1c7cb119a1b4c36a80070346479c3fa88f302f24efa0d1c92b235a1f2c00380df119a1b4c36a86bf010602841c481c31772531c3fa80c30e32)) (q (ReplayFast.packedGroup 6 0x4cc4fa40018002001c1be83870566020c2e28ec681433fec0c940838002001c31e838705664bec189861d07060df42bc956f0dd218e432086310106028420a81850a2e11dc42283110fb6051426390330a02359a20ac2b325f655bc29385250fb6051c0a284c70b1614041da88b70b910c4e000837d070e1712128cfa1060a0c0c82c40c5a49e45b2000c0070dd2000405080c523920614003861b034a0c4c20a837908520dfc0de8fdd08ee0942214c0010626028400380c512ae1056b2384e129ba47aca5290cb09ca1bf42d892e68627028400080c52c8e53a472b831329f50aa675a8ef720d909461548d10818b0004003861b010602840d28415018a0de4128836d085206f48848d11119a0aa2214c00101421054062895686f30e144ab42518106001c06280a10002105430d81a506f20dfc0de8d1104a20aa68ad91391f8e3d5411782a886f30284000841512ad03160508379018a0db42168389085213540a28970885b0db40ea81d70376125497e82530cce19b463285ce818b022c8d682f5018a0e141bd842b81d23f22062d1ad06f20004041842b06fe06f4062932d042e0b3a062c42b037a0dfc05095d30916051c00e808300021bf40628589059d10ae1bc8083235a00041c4825121824924996821686f30284000837908560db4045838511223f5426a8c9310324bf2215c41502fa0db423f808b14220e240dd849525fa198433384c509d90de605095d3028e0de41c2837b291e58aa1bcc0a12ba6051c000841506f210ac2808493085a0284ae98147003a000420a8083034a0e240de951d043e2cf48b682cf22621d02216c0830142132412881a522b640ac83b92490ffe44c439090f50e2e4002215c6fd2625105627094dd294a0e8623f84e50dfa139cb6384bc86f3140c5d74369a5ba577410e42a3854630f2128d0fb0a5e0942167c455185109468e08e34826b46a4ac88134826711fc09942359fc640247b881e7202504d62dc90aa818b1b143318b5c810b19b427440458bda10bc1bc82fc801311fc2744001800e0284374804503aa075c00080090a4e14a424380850c5618cc11d8b0b224e245c843947b09ca196c2154085800e1ba40048527014201140008517030605fc0dd9121030a1b0c2948085018a422c0f2825b0e760942062c0450142001c00080090dd206ec294808503aa4474a5a93db206616c42724009808a06ec003804503aa075c00085ed01420024315823b1616245c84384e480130114003800103aa021402680a1001210bc8668235000e17b42b640098bda190c4958613018900060048045000e1ba40008527037602840c280070c56057c31d859306fe0e143748083034a06f459e80df05b221142a888d70cee2f2c93186cd10461ee4356868d01af1a3c6874001808a06ec0038045010a002431d80a10c56057c06b863306fe0e140ea86e9010606940de80c5088622dc20587f308ee000409a80de82bf1a942c5874b0b523a4206bc77d1972159c06040098142001c02280852b6244840de81bb01ae1ba4293852904a20e141bf8083030a069423b80df090e0754062815f11ae0b642a880090962595a128c48703aa44740afd537018a1bf426140d7808a0e141bf81bb037a001c05095b1010a07543748083034a0314495846501ae2e0c0c292ab0a1e1f0c06f87cd108a2f2c27c8cf10a72335209acc2902330a2408c40d7800e1ba404180d7030a2cf206bc007010a1ba40418b3d22122332062d0330f41021602281d7000e4f641ef808b254a17b40628085222a0e8440591f50c26474a062c007008a06f41bf81d707be4f6421685ed0376026c1c281c90dd2020c0d280c50c56035c09a81a10e561ccc8d08829059e037e8a98649225d035e36281cd2a29031602281bd037639c41c2837f000e075c1ef825d1c324a94890809b03921ba430d8083014213240d28a6102be068416c80c50e561ccc06b91a11052094406f864905561d8c3b08789059e0cb41b49113201200cc20a42cf8f5e4de442242519ca21f0482f90131f6a040401980db2569057e003804503ae4f643748083167a06145c1415da21644bc1458fc0826b020c59e40df81b2039c7e140d782ba236a04fcbbf2765021634b92dc80e7196472a81cc808b001c05081350d86121c0c28517008a531ca6e91eb23ce12ec4fa84b900ee1a9403985930c5618ec31985db0e921ae2039d657000d011609a8517000e1ba403980450a52037c04280d7095e12c405085010a06001c319863b030605fc0c286c30dd2186c04184c9294e1df465c82cf03c2132c7b79485116a0d2404f8f4e81af021400380df0dd201142948073026a028424380d7000e130c2b2877c810b001c06f863b0dd201142948073026a02840c2861b099211dc04284af0a0614047a794a7013f030c0d283892352070c0e2822f01fa2c2c16c83e3013d021600386e9030a11dc04240df800e1ba4022852901be057c257953082bf001c0af80df0dd201142948073026a145c05084870d86422c12886f70e461b6c2724723809e0e446ab46f78142130c37e86db828a070c774415f81be001c039911c81bf001c09a851701be1ba4022815f0a5111b67989009032e423a0afc0070c6e06140c186c3211659ec5af40df826a061402280070dd214a40398477010a12c42579656813f) (q (ReplayFast.packedGroup 6 0x326e34e85f6948b044c522818a99331a34a3994bc992f1a4c8a74c95a2ae15548554c93917a291a648ced304a1317e4618728966b155459a49b598be4c1a366c9b50d9925ae343896b0cdd321689b85532139320e1a489b5288d320612683470f0e0cba63dc68704aa31ec1e84c7f810e4d9263dc109200531e62f9920c8f93177c339947d241e20943f187c913ba59a45184c7586a22f2a3e4cb2d0a5613dc51e8a3b0b2a1f22596ca3f0a5628d254acf5b1e820a2479c49c5835e3dc22ffcb2d068e313a275c5ff08be271427549cf939e000454a853b18fd31b699690332af122366648ecf1119265603a807900f62652630c3f128150d7e1af87b698bf0ecc1e84c5981d6167a626c6810ad2082c25c88c29897024480349bfa792139a087d309029a1a8c087484d937e137499146fb8bbe19cc1a496a687d31b64a0f4149a682514c0a44131820a04c40a54121909a04820b2c3e902ca1bea623c2ed296931160ef92dc8e6f1cdc3ff4c37800225e2616c2d1000104c626e84d7026130861ff8b0a982304340dd9308981704fcae94bef9f7226aa564d3e909ae19ba42ecac910b92de62aa855322c52db612582a11ff12cf63028595232659a2572caab041a2a02198c401066201f2563cb0700222b924cac1490b6111de23b89949407321461949bf821e480a4deca9f0f5f00ec55347598f5e1ffa134c5e725721d6413449bb80964a624dcc911041526de2f095cc887f17fc21f49ad940626e46ca89bd136e06146908349135a365c1b889bb0dce504c3668d911b26363c41285df0bfe55342ca87e70aa218824dbca03137236544db8d21069236344de852f1b2e0dc437394131b2636446c78cc726f216542ff954d05861544a6249b79b1a280c4de800106da4bdc5f78b6d0a5e365c37394131b26331c4db8d90937b2b1c29d8d76937726e46ca86731b2526e63728d97135b14f42978ac71b1a06144d649b79c22363a4d8c3630d3258da4d6d1d91a411f5e75187d692f3517417fc9ad12f21b9c37283711376504c17f49ad8d4626b4a0986e3136e26c430a89b90dca26ec01d89bc935b0dc44bcc9790a7626c244cc04d135a094444c49ad82320e1406f499996f22cf2389c713118d0dde1bb899887a30954856403987a200e24cac9951dc91f2633994928f7f1efc4df8c3713f91efe4a789d506ba26b23dbc7bf0f6e1f245604bf99a0a38c40088d5c97db52dc8fc4bbf977e30ea5e7c011150d2f2e3028c5e978348dc6a04afd95fa27aa5abd23f16ad2efe60991fd17d526ce048811a862b276418a89ec85ff26f44dc89b3136e0bfc4d644cd899a41c25ddcabf16262bac0088aac977311fcb0a4baf80222d52053c0a70af12e5e8e78d3693b7276c5144b8393561bb44e943c78d0e07ecb9c438d871a0f1a5bfc3612be525c63648971265d2bfe2ef85e514112bf64eb82f71415253e1ac894e95f72bec57e82ff15fd2de61a4835116c527d61bd91f8869719f41a58a688cfb000433e40a7836e029a4e1c9f50af126661b2949a932b270c4cc834313292d76a578b78967b35bc1a28ba893df0d4453548cb825605ea050c36d0302028217fc673241e208c3dc86b70bfe165417f88ca800f198433380072529276e4ed82f713dd2ce62ff9666966756a40d781ab1f0d2be6400838e8dfb09c457c861c86bf1b641af461f873231ac30f8f0f0df902961be80c30c3a187c052827096230b148de91f9047e0dec13e91ff295e17349dc4af98c3e030a574d4132d7927d60d881b90ff925c690786790ce628a23fec7fd1f25255634686ae92731edc54d4369a40e0da2305c3450c150086013802083c719840f147c9834a1f22313c2c30c4d035e34680d68f5705945e0460b8f56182a010c02112a919462f3865091b703ec1fe819091af05e400948cd880253d2324c3fd0c9122de12082e0916b498c917926e912314d429c890e839b07348764829821a24b240cc22f1cb1205e374852890232b743a58a9e901714141de47fd9ed6067476e47d1831e4f5c8ff47cd89f240f217cd13105f2085a260c48125fe13023e0d03d09e213e46a847afa70a400201dc67300751d8615b90cc8e972acc17b8ae0852b0a545e443cf879e4c845544749a2620be496e47418d0e451a399c5d30bae173484f472b986613dc57943cf95520f3c55d4729acf60be412d47238966141238bc4b9085e14a235cc1610d71129625291e88a27144c89d47018cd6044cb32434b86962a5a37eccc90c3e3b0a37bcaab09ee2a8a36dcbd509ee2f3235cc15702ca413a358c6b10d261a6458a46b195561a34557469796fe0d3c1a88b328cfb0d3c1a88a58865701e403d832a8cb3328c549423b84761d2232ac34f06922a22324c4352991123e6d38daa815b02b440b848f2161173e083892c8b93196c32a45c581e25a2a25ec807097916e61288aa88233046462245b188fe547c02884e68b131a34a3286b08adb19f40ce8f1483a338cc6af41cf83a2073c95940d78d26035a27dc4312ac513a60df8181295e0cf4333870084a309447d0906f0612442a26ac6fd18923e92262c47f0dfa4cac27244bd87765392232c45f11a510b629c852f1b9510a65ce82a1184910568108bea862741ec7e7915f222e079c89f4311a3da2f720afc071228504ce309815f2675020e27d91cc800f) (ReplayFast.packedGroup 6 0x216e643834f0d8e12a46fb800106de2b8c6048ce706c214948b644a980022b8c60483670c1e321c6f9820b1bea12a442d43c1ada637bc37288a50dce37d43398de31be20f046d7485b91b62e12248c2c50d0e1b141b786a123b6216c09f849091c3565c41248db99ce26e46fa88db190e288c2928001069e2b8c470853d1bed2386571836f22da0d8460448dba60237dc6fa85251446236c6a08ce711c214f457148e186da000497b8c09249a2e1246dc34919ce1a641ac82c31c9a506c40e94468c2b043401744a98cee1a34b3942df93060b7c29c899285bf1b944c886e7131a263c2ef86730d921b9c4c689790c0a0b7c1b788250fc6263c4be96692826262a16fc8250fce1b944c886e7131a177c16f897f06860d1c4bd8977260e080c48283bb11c212a4310432f85860cba16fc8db0c2a0d4c372899105be25dc2f3836f131e25fc4bc897d0ce60b0cb5348db85be25dc37289910d461a844c78987131619cc95c88230f7246bc2ca8ef48c2b260c372899105be25dc3718615131a25e422f8bca85bf236c98082df12f523862c98fae85bf1b944c8867b0dce26344c7897d1dd61a4c15f831910461dac3dc82df0c1a15f40f685931f5e261246dc6e5132225fc373898d131e177c33986cb103a470c4bc928712f9234628290d08037006c52248b9803626d2453c01b12d5228600d8c7a8663006c19843d180360f4244cc01b16b9225600d88da8143006c050476180361d82429c01b10a5202e00d880a9123006c748488f80362572445c01b228916b600d85ac9113006c89642af80360aba442c01b18cd0ef600d83bc9107006c86648818036555243fc01b200521e600d8a8a90eb006c7b741038036040a438c01b1d3d21be00d8ed690db006c742486980365cb2433c01b12a1219600d886e90c7006c483458180361602005c01b0015218600d972a88f7006c23d485f8036395a42dc01b29311a2600d868890b3006c71448578036389a42ac01b170d214600d8d56909f006c62d443b803610ea424c01b12d1064600d8190908f006c4b341238036048a41cc01b12c5204e00d88e08e77006c4b0463f8036492a311c01b128d163e00d89348a97006c4994549803624c2285c01b125d131e00d84c6881b006c49241d9803610320c6c01b1241021600d91fa805f006c017407d803601f2033c33b129501962aa914a80c7154c8c14061803612e40948f90809f46142aa90c8809b1a1c36086a309464d94292404b8dca5b4c000804b009a30146708ddd2cea3844b608d3a809b012c02685df00c6553427b804f0d460182031cc0319be320c69c40618bbe2284339854d0d92209441187e30f72210423f8eb2809b00040c288e7009a013e5fd8dc11fe6335a026cf030a56372a025c0011baa2ffc66d85df19062ae40c288e71b8e14ac6de40498586320200fc5e316d9007659a90a28037006c37280488037007400d801f0096250c299892280974d6c00d88471282006c9ad88470a66247a024c01b112225142998926803f0214375401d8036021449e85331235006e00e801b009a54140c9804d2a0a007c024804b1e4e4a32026c18d010a018c030804f009a019403386eb03b2142c43688750a92218442f854b06a652f442d88330fc61f9cb3488690b1e164c74689b910b1152e0c6850b010a1bac436806300ca018403388750a92218442f81d90a9621a42ca8e3f10b5152e44785d323fe082a2a4c18d1109142e04286eb003e007400d956f06da064c5b4884e83b302144b285391235007e042801f03b2541437541d9803e188c031806103b20004343808500ca019c0df863f23fe55dc375401f9376018c042801d0036007c025806500ce143c5b4873b0b5e018c311806103b2000400e806500ce06fc31f850b279240cc588418d809e012c2a484e5034a4a3441c81a5031915260d2806300ce4a342869505034a220a0c6c549124e152c4a24085831a0e140c6837f10921b9c311806300c206340ec800110260d241a8885125ee23e4042889090a31b9c44a8881030a14bc445481380c6018402581d9034a01241c38898810b2124031862300c2063402581d9000206940248385070e22641a48351290a220404292ba831b006c00e881310a20632409c855102614e4431891f11a2061443f48558a7a204a425c6a718e1204e373862300c60194030806710aa21d40e58813121a013c024892708d6212a42ad56f06a61b9c428818511f2188c4248813121a17944b6867324ee22e2428c06100c6019403388549027018c030806500ce214440988558c7e0db4ab748138dce102c428892710aa1b9c8e489450c4621240c288f9069255bc9548353126e204c47148558a36213c299894490a31b9c43c483d83563e5241cc1a50a2220e441e484f80c6013c02580670a1e1392424c6e90dce21244ba884f030a4a4a427c97510e2153c49148498dd21b9c4448974908f211c49d803b121d211e27b85332a9a2452042c04f0096199c042483d8a6e243a41cc53b10ce541429988648c4720f442a88390dca188a41cc84710720614424883d114e2152425c4591eb9211e41e8855108e00fa41fc317118520f641f8839107a215c423c54f108d20fe41e88570a5e21240c28622907b20f4373884e907b20f4428935b10963fcc41f4c9f8c06517a64ec6852625)))) (q (q (ReplayFast.packedGroup 6 0xdfc74d8141060a3a9a006cc11001a39ac2aa85531d623adc1fe8b36801b048472980ff1cd6089c754855d0ab613240a381450aaa154c7588eb727be3ab402383db071a1e743cd879107460e9420984930f5a0bc47458ebf04620032090ce6b0aa63adca7f8eba81ff39ac07f85531d6d03fe9a08e530aaa3ac40b082271d52015c0b683fd24064c8c26d80ff1d5a0e9c09047458aaa39aa113c2271d6e05b48198eba848b477c75d41d382c2074a113cc1102c7154c7354161832e39249528eba82b34b84756413187ca04c20aac55f05ae07ca0a9c2450c7d04c62ae84990749016611182271d16002c75f405780ae39ac0aa8e5f02b6394c08281611d36058c75b805902a2391c2ae855b296e04c49ef84c9092612d475695171d51015e02c80570aba304472f815302ae394c74d943b0fda124c3a2878b02b20e9475b84b51d511fb62af91210fba0b440f98e7a8fd73f940da8f728fd341bc0da8fc08fbf1f7c0d581af1e1a4f047c147dfa0923c740da93c11f291aee1c291f88d3b11fc27384ed0a020f4a25dc47f09764d0408489be8ce357bc086899507a5189635085f786de223a25fc6872cae07ec43642ff840e247ca0f425fae8212fa103c897124e097c35d820717720efc48f891b112e104c30d846905fe25e4523855b14a21adc20186030bc2279434e85f70fbe14ec37987eb11ba0b7ca21824f0fd1081e35d86a3123e246c44b825f0826186c23482ff12f2291c28185010a5a28fc312951f040e12cc4f28e7f041a403482d853b176d189628085030c364ce4985965d0b8e40cc258920c85ff11fc2f087ed09de1404312855b0b2a1a3cae687fb0fee1ee40b586ad0ce219dc47a89d1010e59c417f46258c06178430d8a49265220943d487e70f8a18944bc839d05421a145d189a28fdb11fc35185e11772139c1df87ed14924ca440e853b0a5a0b7c4bc8a3b124a06142a98ab91d9a59c23f6c68f0fd924965248a3b265206140dd881d157239ccb3846bb8c36225c29986ba8fd327e44d387e9139d1fb62f0859516721ec4ae6425f923e104c2948925123e294449288971236104c30d846914521adc20186030bc24b5c76888250f521f9c3f6841f0c4a092412f809b053a51e44d34925923e225c48d85e1124a24bc3e3852d124e28ea492c91b112e247c492892f94563fac5128927a82614ec1b882de924b247c48d84130c3611a427c91950a0a4c0c8bc86a3090e4724b2e93d908f6172c2ec836f06fa09fc23b491f8dca245644b85f10a7200fc80594751e0922869c98a52912f286c48a903f122a287c34688a1112e287448d85e1123e2674191897912470a8431287f723420614491491f912e26e450e4915912e1b9450e48a1912e2874300891e912f286c48d8feb142e245450f86170d424ca441287e70bc2504c4bc835306f60dbc302801f13da0c544ec899d112e22844e349158db23c1429e891505bd248eaa782de92431b0434381bb021d247e3728a1e9237104c35a4915830a40fa406d5351045191e4d78a390c8e1b9c5194647901a28d44d78a390c8e148c5094647946e177c1b88a1308be14b451794130c8e28c44d687c725562882406c6e5101922660be889891434c1c10193d50766515c2eb88a0901b26bc51c46bb8a4628cc22f8a350c8f0dc43729413146e3fac51845238a760b7a242c3a109c2327220ac4151ad911162968b8088471114211906487831214166866e86470c8c291803f0a5e0f02291c03f0d76245430d8323007e1b941b6817d113252bc013867f0be2158c10582c5242a148c21d85930c8e14bc29a842d23aa20348d08c150b1e39047d98ffc8c8f1a2c4098646922b00fc3748b6a8ee7060421d4681800228f2191c03f0a5e2454a1b86e90646366c51e868110661ea49288dc88d0300fc37483230ee6308a191c915137217c4a1b8681007e18042f18323184a10a46ce8a3f049616dc23080a30ff21e943a8841d26ce09aa191c03f0d1a00fc3728539185224544dc9437041653ec2b185f10d020a841918593189a15ac1c2838305da030c3784323922a0a842f1803f06460d8c66c4915937200fc48d8b2106c6245248dd4370dd21b6410589b9173a2dbc5cd94bd10662e343f3883b28c616545cc491593722d32487c2911ab124362998d38920f504c55c4905ab822fac48389052b822faa482cbe7121a2f944828bdf0a9a2ae4b698a710a762f72482c90f120a2f82487c90f25562f6a487cbe7121a2f942308feb15722f7429c8beb2da614ec538490dab821b9c5f549078dca2fa2482c52d17b923e60c4884891c7329464f48db827e24b2452c687267e080c8dd824504f1216e5bc90b10aa242ba35ec5511f3912a635e8d8b0dca36246c384a91aea00ec6c196d30a762b1235ec5391ae912a635e95fb09511af66c38d85158a1b9c6c586bd0a5e124235ec1850d791fa61b992f6895314f46c5449199ce12446fb84a91bea1b9c6f88c090bbe0f046a08c83144512a63728df709232f041e0ca2311b637cc60484910dd237c467383c11bee0d8ca5e88330fce2e142f182a1193e36ba248c3c11bee302467383631be637d43f4920111b620bc5c286f32dfd0f066f984a90d0e302436c836f260247fc01f849119ce2e1440d95771bea37bc1a8820d22160d841e08ae2895312a442d803f1be9) (ReplayFast.packedGroup 6 0xd245d640d3836e06e47c040c981920d241a28ba481932d841a88d6a816b2fe424840ab9abe02162968d3c810301ec280868880bb198c33484e680b74464154907d0612458202cc4011615015e0ec960480ab0b2417040539cca3a947278e9903ce3a22023c1790a1900de4f089e9132e181c328403597062952006c61b27fd002e30d8f46800b3aec005800d00aa39ac07c80051d520fdc9f8400d801a397c01b8e530202011c75b8053027a1c842ae855f001a397c01b8e53020200d402186ef000a3aa400583f71b8a39240408ebb1c9610bc87e40478016011c72580051d52420c2178eba808f003472f8035006e394c08080471c92016475680d508a6015a02cc0051d5209140054057808602040da8058808f00147548057000a3aa4005820f004e002c00282831d5100de0028ea9006e12d40b99681001500de00580051d523adc0238ebb2a0200aca188162806b001475480331ca600dc0028ea9001600cc72980351cf600c4724805b1d6e03d4218855b0e5e0fdc0068e5f09f623ac1ca85671d5a02142bb8ebf09a23a6c355893e80b703d41fb8173096a23ac03e400b9d621d1402e8eb7000a3aa40058057895e3aea005c0051d52003472f800b0992134c0ac400b801a397c0028ea900ba3adc03f8e53020200cc021855f0aba02ac3ff87210e4a1bbc0058141000a3aa402e8eb700fe394c01983f91d62003472f804300ae1604ac5821f1c96036c37f400b800a3aa40068e5f1d62017475b807f1ca602ac05a8ead2ac6104c3ff872124d21c9c3a1855f00b60fac75f800b0ace3a2c73d81f10f26097424a8e48816b15742ad82128157003472f81b5024101fe25a943a80bb154475840598abe15741db4053800a3aa40068e5f099213440ac4047800a3aa401bc4b91d7500162ae8005006e3adc1f2813107460e9472984130926011c75884191c9239d42ab8e6a808f001401b8eb70aba0f941d18413074a124c75d8be30a5100de002855d00a63ac41fe80371cd6011c1d183a50826124c8db88171d75011e0298eb107fa00dc735817701f201f410f80471ca60f9c1ed80ff1d7e3ab43a3885324da1cf474d81551cf500de01b8055801a06ac72f4037808e394c0298eb102c20ff40068e5f006e3a6c0bc8bb6806f3aec2ae800500b2392401b841307460f6c75683e71d7e014c758842501ba011c7298161001a397c08080571c8e5b2490280ab0e6a0b4416b825d073e39ec54e8e4b0c5a20da01bc0dd00a63ac40068e5f008e394c080803700aa0f6c7568edf1c960e7c816405980a61924758405582c2003472f804300ae127c3d68e8a80a7157400283e307461064724841300a6598c73540538aba00141f183a3083239240238e530e12124c01b8413001a397c08080430abe1574aa88e4b034e4c0c059807f0dde1c340704047808e3afc2ae800507ce014a023c55d000a011c029c3a509263e32023c40102e6157c02d83e307b63ac475688391d16011c73580ff01f21d1c03e926d0e7a39ec0f981f105a2097413194d31c91011e0068e5f0356011c72580ef1b45011e0b988391d1610040068e5f008e21845858e9b03ce3a0a023c55f0ab603d472485871d060a2c3898210800b00dc0068e5f0f2e1e3c3c8874d0e161cd40238e6b000a0f6402d805507ca0f8c1f383db1d6e3ac475f8ead00a63a2c02e8e5300b203bc07a8e4b1c92069c463828b0b0e3a0a02ec00d1cbe010c2af855d0202074c06481a5034e01fc0f78e4a80b3003472f855f0ab605cc4308b0b1d3640d47414053800a0f9c75f83e329863ac2002c0591d6e001472995431d75001601b878b008e39ac06980591d6e1e3c38f879b001a397c02180570abe15742ad8101019201fc3ff84c9000a017407680f71c963a2c0408e4901e6014c74d889503223ac41f98ead089e0f12029c22b044a39ec4a68e82800b011c735878b0e3a1e5c3a1800d1cbe014c07180dd01ca3a2c7248eb102c222540028e9b05a23aec0aa8435016a39ea076c00d1cbe034c3ff84c90086015c02e80f71d1603b43828ea681db03b40068e5f29fa040409d830d1d363a0c48e91311d7e08b473d40f79c8e08bc111823104523a6c7418ebf1cf6529c0ef85652aea1614173818d0cdd034e0068e5f0086015c0d381a91c963a9c3828e8b01c60174111823104523a0c75f8c451cf501660b180478f2e1d3407f80470926016475b84992876394a02cc7970e9a03fc3c687070f161e3c01b800d1cbe010c02b855f0aba05d475881db01a603dc07580f100ba3a2c7258e4900b208bc11494d501023a0c74d8e7b04ba032462381011ca5076e0ba8eb102ee1e5c3a680ff0f1e1e6c01b800d1cbe076c1808eac83b71e2c3cb800d1cbe010c02b855b07e6014410f805d01b6039c7258e8b130208dc0c8823d1d7e3a0c74d81db1cf505d60bb87970e9a03fc02384932d0103fe0068e5f0ab60f941f183e707b63adc7588ebf1d5a05dc07c8c2110a649b47418e9b044239ea023c78f006e003472f80430abe15740238e530202032407f81419c920204090d6171c9503fe023878b0e3a003472f8e53042a00dc021900105a2000402b958b092a392cb9381751d360b5c73d82751d1608bc06c805c808f041c0238eb728723aea023c78f0e3e003472f84cf02de003472f80570aa23ac49088385034a)) (q (ReplayFast.packedGroup 6 0x84093868723ae0b142a586a50b9a004c11f863b04ae1e8458842578d0e0bb42b5423fa422527a093c36d04b2095c2c785d9113243bc0be812701f211ac31d8772824f0db412c82570b1e176444c90ef058a0614b7880210dd2131c9fb888300fa149c07782ce81770ecc9dc4021865201dc16288c305c2049c86586370c5e1b1405d863b0c821a1c11f86d7051e008211fc6370c5e1b1405d863b0c82442411f93b908761c5c12c8422847f07844a58a108043453421782572771004e1fe82c5083247e40bc82fb047e01f400986870d8a5a04a9c850d0996008421285d904b2095c218884910b910c61d9839a884b0b148fc837b23fd10861ed8199033a3c1a20cc01307fa0b1434381732e3a5c849f08021072e21741e388f88813176412c825710e9046e12388b680430f942874013858a1a1c362836d23fe22642ec8259002605cc9f080210236132ca5f8fd280270db41fe82c50d0e47e417d8179047e01f400980f90a1a3ccc31141a982e60ef20a5c02f0296137c0d440db81b60e3a1fbc2ff141d0f9623f88f487c731c4adc88a687c300041574113a3f2230c08985eb04590f7688082ae8673186c70042e58eb230b459d42db88a211347e542a7854e35fa13bd0f521d60b6c8ad4221a6b208840cc8f9f212e0a2c8534221a032403c1458f768247047417240f182465ae407882532cc6551413b807703fa4484b93836d030a4bf411086610cda0ce4a4a852484ef5ae407882532a8a598c045837f295e4bdc97e86610cda0b34285921d005e0ec47fe95790afe18ac3ae4123ad7203c412995452d72048c13b817706fe52bc97b92fd0cc20ce481992b118d9048e120812286730b1407882530672562caa297272262115461b4267815a373c3e1819b04ce3cfc7888eed0ac23cda1e6cf2506de0f321edd59d035e06ac7b443cdac6a4bf21e2c5ed088507460e88490878352bc82e43b7895a0cf21d2cac71571076e90381da80c70e1c15980631d8e190415c90d102e6131c0b18f8c80c71ba4031863d0e7d018e031818500021b0c0bf83a4874f140c28084c6874b0e0c1d240638d860edc37483a700c60e1c15982b70a2e49541c186310c7219048f185db18be386c11582710aaa1ff4737845115190ede15c82b325e65634318911e874f0acc97d83a70d7e1b0c48485250a4e000425c812b0ec217521d2c37d05660e1c883863107490e9e1c39543020e018c15983830c6218f431c86e90c82027c8f1822b074a0b14170843b097e14a21d2d1e303d21fcc2ed406386fa0e1c0d29255074e4d04aa18b3305664bec03182d1039639747838031070618f43208f7f073236041194063834a0e941d386e92682550ca6e92ab0dce069492a82b3070e072c320809f1a661a5c44d806308b21a521d3c1a505664bec92a837d070e270a1d2c1a507471b9c42e439f90be2dda031c45700c61f2a1cac063161a431a1c6c38d1b9214ac6df438d8a66147a1afcafd141d0d6608385cf11f50a4e890943b020e1254b31808b25ee0a4a1a5d281077617cc92390e5088d0c2618481e2863f117c4ce41e3a556078a186c9f9068e29420f1c1e306031bc452041e3a72e290c3608a3f134219cc1808a2f08fe1a8c186881d23860c7c0f1847f18e24d944f982bd1e12518218fc347069a27cc63882ae861b1bb495c82af068e31fa180c301147a28fc33989a10bc6285418f946906190c063738f04806b146c180803514861b9c28d8035134214845208a3f0ce64d1c41287e70bce28f450a831f983e5b92186cc1f235d00d61a58301061a00d418f89ab14a619cc9a388250fc625e44f4962d147220ec5258c1f25150d2e186832d006a021c18f851b0a421b9c026862506de223c345852b165a1f24519403586020d2c1578521006a294c41187b92502164c30689e8869714b42958a1308fe078e34283bb018e078c47a431f8a4214b450e430d8a420c345288521061a0c0452a89fb13ce0c7c37396d312f22934b3a8a48863f14c416f430da82e0c241a3829f12f219cc366852d13b10c26296899c8603146ca2542d786b20b0c34c8420855f271c157853913a50abe37286e713a2273c4e689c70a7600ec16f96d313950aa650682ff14990a8e071849e850740e48214263891a0e6a122c8b51ae506460b08190846f226c88240c981922692116c9092cbd058e3428162845700041a542298cee5cfa113c1a506bd043e360810e844b000432a42219ad20c8a10fc58527dd0856204945884271b141e04211838234d2107c179206507ce3358740839f072c0e740d981b20f72092c5ef055d01ce039812483e3076443340bb81763fa20f7d0ab208e0c2484741db87c2016c16f8da514dd069e0ed86c7034e0d341a18b4283b72d4c65f833f189d074e1a48ab9196a00ec65d41a98b1e0e6a0d3c5ff187d06464ea89e7068e265a0bac9d513820d0c4f34163877216b4b2b416182c20d249fc416196860d4465f4159920a0d24151415588fe14041e6857681ab03544cc82f70a7234ec1a88b588283587c09ec539207d04ee0c283228263322c0088c5c82431d4c3db405b8552016a047d2f3011d03fe97e8189003503de1b383611a3103d6330973281e70c7c2d040ed8fd21fac0ce80e59dce06d478640e1a682514c98440dd97ee4314b0f40db85fe2bf206ad70b16ce) (q (ReplayFast.packedGroup 6 0xc742c98bd90ff632aa0aacded0a6636e208ec6e5007e01a45b3811d175e2e2a08ec6e516d22e7c37284448173021406f84610dca00fc0348001023a29ac05c853116d22e7a08ec0010dca00fc0aa908d00d200fc04286e50bf205540e880a9010a072c23086e500d204742ac853b09f236e208ec3410fa61dfc396964d033e047460941d1a73a00042308d4b18c62b0427c811d0396156433f864f0fa905562fc8001007e51d40c740df8dca037c5d3413398d2466c16483831172514206fc6e5007e17e44f894752cd502e60008b6717162d0453587cf09f204740e5819f0ab21cb43e940b38a3a27c2042c6e5007e0214b8780850be251d40fa4085a86e02cc01f8d2d010a15cc6af4085807e0212059c573016600fc296895a816738cc24840698dca01a445040ab8bc62a0462b8adc80d31b9421180ab01be01a405980b9139e1ba461986e502662b340aa8a670c021ac491288330fce16dc1508a8082ab1ac40aa9224826702ac06f86e9186601a405c89cf030a04cc2fc8f5f043a081c4e781f71866061410e81d117aa093c0bf818303fa174c45941fd986614d467c85e11c82342c0fe91a683a3273c0c281d1043b34a466783d517e9081e65e890502aa48ea0fec40319bd0746b7b815590661f9cae394628267061405580df0dd230cc0348601026611840aa919903a214e491c41d18c020d143dd942917a905563008cbd16c6241434c82a12c5e48a42db41339a52333c9218b5681571b9405580691c56061442240ab80d214bc03493250155037e05c89cf0d060c8c5c480698dca02e44e780690d064dda034c6e5007e2114372803f1ae2346416186e9186636a423085e10172273c61d860500d2468c5d587830fce571c31040b38dca02ca05cc2d100021b9405993ab162902ce29e929a81570c8c6ad408d940a0bfc51e407f80fe00041f0808d01563c140c2966f016502ae046807f0002037c03f808d015600041f080b392f240fc5fb87bf0a72101c4fe40ab80020614782408d80fe0f84000837f070e075c37394130dca4c2c4bc85c70ba6023405580cd016609fc05c8185295e149c7c440b985522bfc33d84770d9620748e1964d13ee081c4f540ab8dce023423486a30dca0dfca09807f07c200041c281bb03aa009c01280230d3a04b42948dbb043a1ad402d89e2811b01fc000897906fe06ec0ea81d7017202ac04640b986fe4c2c2e986e50dce06ec1c3818501e212542748ccb209902ae351837f26161b94a0986e703760e1c0eb8027004a1a744288525117e03a47c4408d8d46504c360890b011a0bd40c9869d09aa04fa046c6a32556121c632407f870a0dfc0dd81d503ae1a1c03f86c126161a8c2e3808d08fe16c474a94aa811b1a1ca9d91f90cda13b462484e680ff07540e4807f0dd2023409d80ab0d0602e40aa81d1271204cc29c854682671a1c2f084610a72335465a87c7026647720e8c0b91a325c3c550895b19e2100c30184f90fae15620aac1c900fe1ba4046813b017202ac341846905a20e141bf84c903760e1c0ea81d7034a055422f8d431d7214e4152900b2e1e0f7c0fe81d116ce028c5f88f59089a3d220e8c01103a22e2a0fec1fd1ae10a9603f80ab090e02341c281bb070e17e4978844f042d07f652981a517560f7c0e8c34501460b3a0aac6e9027602e4341846912b6151c2308eb902aa34e4b7b88350dea156427788591da5055623085e10d0e0bdc69787c7157204ce2f8885905e25a8a05ccc3313e214e45cb40ab811a01fc09d8b8912b614b40e8408d80fe2da4191807f015650dc37486bf03760e1c0eb85f9017202cc046959304f607f430c8155112102e61c3820304f102ae03f943702662da40eb80b9054a07d421682d1070a0dfc26481bb070e069405182cf068a02aa167cf4d1e163d0c2268f3a854b01fc5b48b8883eb35fc2968d9e826701fca1b80df8dd204ec06dc38f01b60fda03fc3850376075403f943b23f2199c33682a509cd01fe06f837f177a06f4375838503760e1c099866728ae1a948fc83810526041c0fa85ed03b201fcaa1806109ca004c17a879480ff0e8403f844683eb149c167413381be11fc63882f5037607540eb85b10dd61a1c34e81330b5244c40854141858e07d206fc487070a06ec0c183311122037c8fc887f0cce103c94784e681bf1bac19888910b160e1c0de837f1da606141c281bb03aa075c0d2829328761404272891707e2447406f846b02c2169206fc7bf0282037a198c1bb070a121c22786eb03aa075c24c847b09ce14648199543066246aa24cc1bb070a121c22786eb03aa075c010945688d70354128444fa8764cb4a5491f8889b0c140ab84a4886b00ec5e84431971210646148355015510b62228b9e884b1094aad8d5e884b14bc0424423885a4dda20ccb892c9e341a0f9c1f317d90a3e2aa85511fed09f631586330bb508061e5807c804308040b1807c80271b9c0108013070a230c8b280f880271b9c010827d293e0db42a1827d293e1b9c0098021077a18dc3178517262909f6373801300420ef431b863b0dd20b14194827d06f60c9c44191ff295e149c432852901762d7a12bca6b14b60d8c52b423f817600ba093c329064e01f207cc0f90b3d008637382c5024e47fc01080130d8a0db48eb863b06f6422c17091312b6250b427241278676) (ReplayFast.packedGroup 6 0xfc6e644fd807e38b227dc03f1c7113c601f8a9689d300fc59f44d5807e14a2269c03f1af9134601f8ace899f00fc66844bf807e34aa254c03f1651129601f8b94893f00fc5344499807e2d9224bc03f174111ae01f8df888cb00fc6db444f8aa6446a222c8db12ad110e839916903663f0a21bc6c3027e312c0c5442d9a7a14cc6aa4341834a0d0220fcc2f100e0e2220ec03f08ca43e220ac03f0a4d06a60b781a880b305dc02c4407925a270a198c5370661101601f941e86631a7c33c84f123ca208c3cc87b92702045c1988a811e2e15f441f8a6c866313240c29400826301a427e40a981520f84544853b18a502a64e780a907c20044198853b188102a61f08c55066200fc6218c5506ae273c20280a90586323c3738131176a1bec157440587c2101429e8a88880b0f8429e8330815302a4631427784ee3aaa119cf7f04662cca1d2c3a5154d100e54c834d14d50fee1bd888887ef18c431c91e287d3244453543d587aa2d5429c8b4687ab1b9c5a88b4707d20f542968b4c87ab2c6c01f899716a6177c0c28b43288e20741ea8b4925562d1420186b7049e575c1b88b4e87ab00fc1ea868716a6177ca1f8533103a2c6c5a591c30a5a2d340c284a31686064415e964a87d32d1c29d8a5a87ab00044cb43a1807e38f48748ab8810b27fc17f8a1880cb156c042401d803a154c03240df81be266a084c1092a7e19ba1c7c20d15710d7e1678c32868314ec80a4335acba2342199c3d125e50b6e16d8fcd08a64602198c9cf179e2a3a191cdc11b5a34c40088cd6863b0a9455442cf85fe282a152cabb00222b9a143cd590022124213fc6c7283d09be1a782de815707e427f8661285d01a61378b1505be01a45898aab04fe273c1a788cf104a1f8c1438abd06de504c58380ab25fa487c5408ae519362b7496084531f5102ae16f827f00d22c4c4e788cf104a1f9c0558a66850f01a458985df050d09fe0348b1305be09bc58a8aab0bbe09fc55e828799062a0213fc069162609d4980836f1ac6299c54094130d4631d45838ed300061544572910e84eb0d441a492da84df01a41f44141804a0504093817310fd09ae1c380f084af09d4480421da48234da0a0c07d024e0502099c5550265082e0c188a6840f1a1caef415d8692192c1994119823205720fecc330096286a0fbc45500b62f220facfb7037206c47c741d180e2475a0aac4371f7504ee01f86ea820b041456494b68267154c7ec408f8bda01d41fa862b07f609f41cd844307a2023a08ec03f0a4e00d429240b9845a0cec8f185830bb502ce0cc9016807f02e401f8001016500fe01f811d0db204cc29c8810826714f401f411d841602e637480b9065a0c8c1488069007e02e4191813b0d0e58c4300811d026623fc25494bd09f219d4418858919321e6418b85931186045c140839d255d04ce05c83230276047405986872c6200fc36c80690bc214f414281ed226204cc3fc87f70ea24684a5e835323fe4bdca7d824904ae028c960826b11ee4f1a099c03f027614e429e86010b6e29d448882a114bd04765b48322817302e45b480b3017204cc034803f0dd21a0c08e82910a72055455c85951ac220543f394630a8d055601f853901721a0c2a38069007e02e434180b30dd204cc14885350a7232d429e86870db21184234874b1a6221642f885632d4601fc98188cd27b21fd2099c069007e1ba4341811d09f20bdc29c8133198600fc300806905ee1a342f084610f8e158c0aa922506a607443d387d50ff61564a3185b70392164c14e9221255e4cfc1c4839d29f60bb4107841d03360c1a0e8c5f100d200fc343868d0f72497cb0091d5062e045c2c991f90cce4b8c66d41558be2118401f860100d21a1c3468833106220bc41a87a91d465b44b00877f0dea170c32b84970ab20cd40cd841c826701a48e7803e823b14e4a5640db963a51041b18cb6817301a4577803e816700fc05c80b3055e1a0c40440b3817202cc2b983228167036c05c9437007e01a4059852f1a99036e05c897901b6462cb1840db807e183c034868d06ba093c911882f0efe4a9a05cc6e90172036c08e899a81b7036c05c8a090bc601a401f89790c1e1a34191895f1245047605c803f0db226e41af40df8612267a06dc03f0db21ba406d40b98dd200fc36c89152bf902ce4ed803e810b116430491c6807f00fc37286e9149e1b9401f8915010900fe37480850dca00fc35f80b90bd2028c06f8d6d068a093408e86d5016638bc0c7860b080a00043ab85fd04de59940f68107050d02ce06f811d007e1b94059411d817200fc37280df1ada0d1412e8085082604749f2874f22f1047605c803f0dca037c6b68345010a028c7aa40df8ac60214209846901be021423080b9014609743728413007e53ec7a88f3d068a105206fc6d5010a118405c80a304ba1b94209803f00d20a741c383832b1a1fd47a48f512a860d147b184f90d56352ca3a8461014617a431487f90f4a1d44afc841f1abe170cb5040b98172047406f813327e9037e0428413017204742fc81f701be11842f086e5007e01a40aa81d119e222ccadb85d304aa00ac6098e41167a37ea0e8c7c7116656dc2e9825500563904b244155810a02e408e85f90d0e037c23085e10dca00fc034815503a200446aa831d267e1fec2c98cab120907463438cfd267e))))) (q (q (q (ReplayFast.packedGroup 6 0x178c30d8813053209d40c280012da607f451f84eb148d0a664e7829928260f5a14cc24b0542178c64f80bd0ff21fdc379875b0dda0cc414c43d78bc6286c3038cdf1ba60d44367923d16fd0cc61b08562849b2f54126890512f2016c2b080490c360f5c1048331181e223c000853704e90f5e02d861b1026300c000853b04e909365ea85610bc609341a38979288e25bc40e43bf8a660822024c6c106a60dc41b7837d06fe186c13a804905420efc2fe89f906a20f5a1dfc2a10c3609d41df860b068a0f5e0e5909c877f0a842f191b3068e22ec1578c8508de0c76343884c809315845ea80491209082651a831d077e0614104431d877e00043008d510692306c18e881d23864a1c67c43bf95ea14ec6e0438180b6358a18ec601069226249c8936f1bd22e4c8dc89ac860f1b9c12cd413261609d412c82978c6e14cc312427580d230ca12cc25915e22bcc01d8ad484b313dc2998bc715b503061a482de80cb0c74619405b80ca14dc12c805b00ca03042958aa484b3096402d80650d42061413a82970c322a9caa695f0852f14dc03242758a6e2aaa12cc05b00ca1a8c27b82591a06061429b86f684b313dc29f8cde818301940c296d4816f028c267405b80b60dbc14b80650d4202dc3738397018252bc47c40c18a6e14ac57d40b786de1b9c02d866704d20a5c03286a10d460cf40a7881b016e03041c282510a6e08ac16f40c18a6e0b7c060867d04a2329ca4791e725e60c1a060c4f700d21caa05bc05b0cce0dbc33286a10dce09d419e82590d4602dc060846884eb0cf412c88650a4a105434d8401097a4a0205bc66700b64b041b7833d04b21a8c0a786e704d20a5c03286a10cca00ac06080b709aa0e0420483d704ea1f6416f895f11190e061d584b911865a4c1c280fd024d09d635983d70fb214dc04f827506a213dc532954d14c50306015843b28123ff202dc66704d20dbc03286a10d4606147b0800123fe52bc44c817d04b2016c292841502060ebc1eb807507e24bcc060405b86de1a8403281851ec200048ff85d911323b4c351866500b60e14023832921a226cc7e9405b8d46230ca5b805a808f4a3c02342978dce0a5a185c53705bd0b4e1b992f700010a5e0328297030a1a7a14bc66704d2019435085370ab217fc2b9849f1c22188a134c36f25f9019614b86a10d46199c1b792fd0dce01941ea8b93171e2e447f98b1e80cb0a5c37386a10d46196c169939106a220943aa87e700ca384c60b96ab082e0c2c746406588220a5c1699391104a1f9c35180650b2a00ec7468bfa80cb0a5c208867305a61b9c9c888270e6220943f1875506a2179c1b786b70d421a8c332865b19ee30641258c9b25160efc2c9806503da0e048d88269135a0a747fe811911324b02032c56b0ade17342f9839d23fe26b40328001233a2b52208c29705a61b9c9c888250fc61d541a886a10d46196c67c8e151866306cb55928b082e0c2e18589ac85a71a8c51a86a10d4628c435189dd0dce1a8c4bc8e1114650a5e351866706de4bf425286a10a8e192c30086330dce38442a142198cde52e4972856e83ef0d8c48241df83be34b429c8d1c83bf077c558853b1a39077e48284bf19661b9c693882b0bbe34a4b698b3d1571050664182de80b31c5402c81df00061b9c0a08a3283bf52fc02c86d1070e05bc391957b02763e1428c8296828314cc50c405986fe1c8ca5f8507070e0164149844080b30dfcb9496170002016428286d10966146420781290ba2172c208802f0282421c23d81bb034a0e14a5f945703be02ee10c805b08aa22c202cc505037a52fc000812902de1b445de8059070a31c407891ff0142515c2e68e872af602ea02cc4b305ea0e14aab82d303760bd4aab800103ee016476984f30e0506d60da883c854f14ec29e82a68803063c3e88107118505e6200817900f90c362929495082900fe01f830c82b300fc0ac4161807e0582115c03f04551bc601f970c84bf00fc12f40dd807e03720c8c03f032102d601f80b4834f00fc0d34175807e05d2154c03f0551035601f80d4809b00fc02646ef807e2fda375c03f133111de01f84768dd300fc5dd4237807e08da372c03f2e21123e01f848e8daf00fc71a46d5807e22ba363c03f0e2d1afe01f8bb08b3300fc2cc46ab807e234a34fc03f2d991a5e01f889a8d1b00fc34b4689807e2f12341c03f11dd091601f82448cff00fc7034679807e43e2064c03f019119d601f9030896f00fc25b4669807e3df2331c03f11f9195e01f927a813b00fc04e4655807e5052327c03f252d192e01f8cfa8c9300fc6134637807e2bda319c03f183918b601f8d3a8c5300fc6e14625807e2b7a311c03f1505186601f8aac8c1700fc5284609807e2ea2303c03f1bb9180601f8e208bff00fc58945fd807e35ba2fcc03f1aa517c601f89a88bd300fc4f345d5807e27ea2e1c03f145516de01f8a488b6300fc50e45a5807e2932292c03f0a49168601f8b008b3f00fc6ae458b807e2baa2c4c03f162d161e01f8a548b0b00fc5eb4583807e33822c0c03f1a3515de01f8abe8ae700fc5844563807e345a2b0c03f1871157e01f8e448abb00fc6ea4559807e2c3a2abc03f1809152e01f8c3c8a8f00fc70b4543807e3872294c03f1a25149e01f8dd88a4300fc61a451f807e378228ec03f1c85143601f8bac89ff) (ReplayFast.packedGroup 6 0x43bca60449b80fe021a237c3d10db9024e62c971b24aa0244083818b0712479c04991fe88db3c842a88f22887f04ec031971b071110a628b885c84571a5c29e822a882f126c1f1437786ca0d845954121824224e41bb441191d203321aec35d0c1e3ee432886ee8813118422f84d287f72bcc21f8af087af40cc13143cd890e1b0c9fe8f3302da143c947820a80b30e1402c80bb010e230c1c381772806141474387112a9255ec1b683f307f20abc44c817d295e009c241928f0aea040c7c283a392be3b8a05dc1770e22000434380bb280655ec96740bb8e2202eca01850503ae05dc0b1813a81771b9c38881bb00020dc40eb85bf0d0e069402c8387070a500c2828e8707f20fcc17c80bb0982120428b8183073621fa05dc4152c2e02ea1bbc2271d2d0d3620491fe867f077c1a4848e86633e0482c828b20bd02de05b83d482e30dec85382ed0d0e05c4aa193dd097200742b786350c76504c09d401f803e162214bd10922ba4bdc0458e1f07f507ce1a38fd0803f07cc3f186e70ab2188c30c829703e61f9c37385590c461814350861728260d4c1b7801f0dd2127c18385a1255613442f084610c42164c91895c4852f15ccb3485fe83e71e0c14b857703e6188a14bc2970b420c1e29680c0852f20543738559052e162c1b794130bfe35842b9429780b6120463884f12556134437385590c4618141b794130bfe0a5c33a80c10ae619dca4487b1136d07ce3f8861881830c1c198861b018218940f9833f15ba4aac5618acb1fd6522c56c433f8c4a09fc19841f390ba0cc419f8625241e20943f180c106de2a7c0f98a7515b259a456e430786620d341838ae0869b0cc456980c106de2a7c0f98a7515b24b4456e433186620e8c56d4331869a0ddc5698adb067e18941988a8d0dce2b8416f834f25562b0c2f28a9f136229d2198c47f01821a1c16288f5153e2b8419f80c114ea48ec41786f306610dde56d86e715c2560c312833f01824d7c198826f15190d3656d86e70eda2b8219fc34d0c49030653a8a9f0c4a030419f834d8ce62b7219fcab30d9a1892060cab301821892198c625268e244452f430794ea189454f836325d62b720f9c617060d05a60b481f2865f0fe47f34315813a0bdc0d34087810e191a121c24304ae0bca092d33f260e080ca2885ab076609540928878861719e414f84b685330a6430540878616021c29a8a528617021c173962d05ee3bf2043c30b0dce0c542998a1906e2177c50d86730d2213dc04386cb10461ee435685952826285a18ac5330b610b9e4fc89ed0a463d144fe86e71e8a27f42ea89f72da6078e01d8ab8810f0a7c15786870662078c04389ed13e6128c17341e38662078c1978673053e0abc3438979062a128c15e8f09241e495c8d1431586620c54173c5330c8d078e173833103c60a7c8dc82ae862b0b9c50a92ab06290cc62968315053e0abca0b834705ce46e4184432f9a9a1242173c2ff05a6077c1a3899b0c360214339829f055e483c41287e72b8e4012169c61b05510a7e169834313da0b4c1a1829f15720b9c29c865685cf249c4f642d3853e16dc2ea82d306a61b5432b837105be17a44bc857b049e1e0431342d3853e16dca0986ee853f0b4414f82d10cee55744bc820d02e90a7e18c817485330a6416f854f0b610a6614c85d5030a0c042a285b085330bdc2f4426d93c61694619867315f206144fb8a190022289c1b8851b15fe28244af84690d923b0440e967112f10316062826d147e061430d82750a76286a136c29f018b101402fc61b018a09d414c826d03fa4c0413682d300be03140fe89cf069e186c13a8361053a072c078836f216d0b4e136805f0c36031413a81fd053a158c202930106de273c0e580f1069e0cba136c0c500be0b4c173861b04da09d2173c5df0c3646cc13a42d38c36031413a82998a76181a136c53b1a71017e2b0861b018a09d40fe829d04da017c98089cf079a072c99a834f228109b630d827517aa158448283490f0e09b2062c1fd000203142b085df22ba24146019447104a1f9cae396e4818b07f430d840505a60a642fe86070ac60d5422f80c500fe0efa062c29d00020dc41c4833106520cfc06280e904f20bb42bc40c580020a741a682ed018a1e7c2bc94ed033230c214cc40503fa0b4c000829d06e20a641c4832906620cfc1bb82e7069b49849858fd285cf0a7422a834905ce01341a6437783fa0b4c1a4829d06e203a4792930b069b2434104433f80020dc414e8389023203a413c82ed0af20a24236433186e20e24a09931a865f0a7485b828d05123e4c84780e912510a66202807f049b0824299804a83fb00fc30d81fd04ea14ec5be41fd807e18242ef89a7164e07f4214818516c6320c1ea41fd8a5a2df207bc1a51c5603dc61d405f987615841bb8bd4807f00fc2024049869a0cfc2fe403f80920cb412682a10bc6097430d805f0d4200fc1a281fd0d1100fe19689e5007e324a02fc049065a093412582a10bc6017c4f2803f14360d54471832e80bf012412685e3068a017c0fecc831f4e31d202fc049065a093412582a10bc6097430d85630d120d548c4832e8093093402481fd041214cc12582a10bc6186c50d86071a72017c02d88250eaa4d0c0f683310532000413a4331911e0a120fec1fd0bfa34e44fc845f18e907f6351824b0542)) (q (ReplayFast.packedGroup 6 0x15547ef8c331ba2149c34786732735012600396b1034a027ca09841f226a45ec85e916901c608c48bc95432066409c598916f02b60f9c024891901b23dec7e180e904e1012611880e3034a07f4025859512261ce200ac049216e06e47c940078d461b8c2e985c728261b0400a805100aa2ee463082fd00ca47fc19e800721a1019636086a30dc6171c2e9805508fe139c08695d32556450c9a5958f08ea0bbc1c4405588fe0154281838904f60bbc7624051802a1a8c37185d32826019420f932d00a247fc19e95890cc20e2444e942e80a30194981970101520cd400a86a300a2022ca0980ab032a3b2c0868f8a8157019400a9413083e1a8c074805101161b8c2e885d30b8e5ac40e3850f021a5aec94780ab005d02a603280150d4603a402886e30ba2504c29280a9028e5ac40e3850f079a0cac00080350711051e41495b91f1502a600a806526063864a09841f0d461b8c2e9833d0cc252e2032c0150d46014404586e30ba6139cb0a810d18c2027c86894f309aa14940578065295e06148ff92cb028e0e22032c08b0d461b0449696b100ca229c6d0820080cb000418580a880a319b4245848725fa574a00ac6a30dc6504c792801505620144013802500ca058424381630a4a22fc36941638d461b8c79281610cda4bf424382b12c52135c0e3818e82c3504c35186e31e4a00540288027004a019415885d10b8e05847ab84ed02da15241979413004e3d5c35186e30ba653cc26a8957011a00d41db41618d461b8ca09961502c6478417e844909a9019615686a30d8211fc02a961505fa0f4c1fa85750d0e4d941758c8880ab140c280854880a3504c35186e31e4a0e0c02a82b12c5200542e885c70db222940fc858f028e107c028816d02e6140c74a85690cc24bf40548285003e030413a83a500760192028c58f055a0ac42a48051251e185427641478b1e0ac41c186a30dc6171ca0984e72c2a04348f082fd005e0f2c416854917464ac40b3866125fa027c42d80a905aa04ae147903b0aa63fd202acf25056258a400a85d12d6215240fc8fc90b1e015208ec2e104c2154c0b88ed90f0901be13a82df003e0d3c1a4811d118a01bc2ca8a9112222ae208ecabb25ee2a4a07dc37d070e071c36c8037053a401c13a801f07f613341c180030b7103ce50081610de2095c0fb4055a51e0f2c2714035806e0df41c38063006a0614a57889902fa009c0798055082a149408e81d90206120c1d782b104d221c424f86610c2e11243598f6d296e0c3202ac37d006a05f444c94af006e01540ec812b01f64ffc24f866d057504ae1be8035295e05f402a8899004e215a02ac035030a00dc02a808481e70df401a817d113252bc0318185006e0e1c98588e709125ac41c185d1055e04b424f80f321a24a3c2a4850f27f604ac1d140f3882a149408e80f30a9100d601b829d05ce25e401a82a9010a0d7c57f86730d92209440e87e72386327c3f889e2811b0214043965d00ab14b4046403580c60df40438383006e5ac49858035028e015411e9569117d051e1c38063010e00dc1be87db006a53cca09930b0ba2171c1c196b112f21a8c2928515028e143c1789303206622a4255832e828f0b9c043803706fa0e1c27182fd294647841ca809f06aa44040ba4035810e0e1c1be87db028e4c2cb5894130d464aac23f81a7006a152428083b501e6138c3ca95d30891069e2e880370695058e01b838721a2138c07d91e08257009ca598035075e03ccb8a8440822721c420a40f388fe0f2c10a40dd82fa00dca6e812f22ba16f2031c0370275015602a82af236a09da01bc64106fa018c3738037070e03cc26a880b01ba0acc868804f0fb65ac41c1863d0c7253cc26383dd0f7e0fe413b94af216903ce320806306fa1b9c06e8979006e0acc07981130256051426383a911320b9c1ae900a8257037415c837d070e58aa089c0f301ba0df403186e705660adc15c8387023a102c97d83c50fb606140a29717207e1efc1f782da81e7037403186e7006e0acc1c380871016061408e40dd8c82018c1be838701e61b9c06e40f380c60df401b82df05660adc15c838705c63e3492a83f707820e0c3188113055e4fec1428277021a05b43da811d09aa00bc0ec83d6813b0e8423540498362596a01bc37d01e61b9c1d380370566018c1c389790706527c02482df013e08dc1b3839480933c140c2809f072a012404e831503ee069a079c03700c60e1c04386e70256058c1de82b306fa52bc9fd8063055e0ae41c3811d030a033c16f83830c8203cc73781ad0265058e095803705660df40318087295e4fec37382af02c603cc13b811d030a119a0b1c2b72b1104ae083806306fa00dc04391e7070e527c37382b3025a05cc0d4811d030a03762338394806f0acc03182b706fa0e0c31e8639006e021c36294af11860b141fb8107047e0b8201bc0370c7218f41c182b3056e0df436294af1026230c1fb8107047e515a01bc06312f218f431886e707060acc15b829d05ce04ac8fc82f922021bbc06e86670b1a00dc16b88bd149504ae15c812b02c6131a12bc245068e16d2024c04904ad0a161429006832f39bc443819713890a167bf82d507b5012602489ce84af19a44e7423d847a095a02ac38305e601541708285058e19b4a79837d070e0e7c427818e81e703cc17982ae893f) (q (ReplayFast.packedGroup 6 0x624206802f019209a490e86610c2e2e8c1cb83b307621352064c36f015e52bc206838100b61b142de93fb2d3a0cf433083c9018b176c2b8856b0c2e207c0a9406f86de02bca579207070602a41c08387053a016c36c800924664f5c92a833d0cc21b8ca0983d30b8e483441684ad0ad6000c0a780fb27f615240bd94dd09723f6c03740a9806a000405480dd118502be1b780af28260312057c0c926321f6400480f106de52bc1c280af0542016c37193871f5a23b4068849518220f5475c8119003223dc0ce831e81930dbc0649413018a038a080c395051a04cc35e8f9a81c74b2c1c440c981c6504c96080c5801202bc06283810542000406485f1133a00ec4d140e3815e002406280e3001202bc15086d91e4e030400f85330076504c578800714c5038e0718381282600241c4832b291e4b1c238861e81c7069496040d1a24202a4a1d40af81a202bc0d2800901c61f6498c836f070a0e04a5780f1270e3eb410b82052242237c08c88d5055e117c34640e381a202bc0d292c118d503460578c1106de069496081f4815f02bc06880090bbe01a433986c911c20302068c3810012177c302800107c219eca21922d104a1f9c64f8a1b0b2a5b4c50b40c986e6061402d86c504d209ac33082cb059a02040c0838908ea104411c811108aa3db408940af8db2007c1c08185000216c429683008157088c91540198f3e0062052c227024102860db81b480eb1b0c09f4065830a028202bc1a505c90156123817880a3120c10a4049881e098a021c37f0149010602181ce8013002402b813b0092010402880a9000214b450c405180a230cc339804900aa01945bd8cdd1a6e2c8c60040658a5a0022020c057027602040204049809200242968db280af0024288907880ab015c0284041801214441c6400980ea0024043805500a2010400480651a9e320c60c405580a2010403280550a66320c69b4075900202aa020c0ab100201d402885e5001230cc339806503be021c4e4804080eb01d495580ab8012382c2998dc88153016c2fb4075809200246f385331b65002603a90790012012403a849100ca01440548e2f0d3202ac5cd85e7015e20ec51e8c2b18460d446198363202102be03a86808157002403a915d0d0102a6004804900ea124423f86a318e21a02040c37100fe001a004c0751ab2002402883491479002603a8009103a470c51e80751ab201441a4906880eb019409d880100ea02041e780a9255602ac10384850cf211a41bd837f2e364ce40718c9481570204619869300ea200435186c309760144adc83cf015230cc955848708d202ac30b837f06f6032404f8c9509de1404057914f0b26256473080d101c7401c32c40c98cf2032406cc20305e502aeadc83cf015602a2057c4b1109902ae351869d267219c2054d2ab0d46504c23495b90d3a04349018c11072902061488051186619cc1b8965d00fe0b0c0f98081000e2c92040c051049e0d54929826c80eb01449978801009235146068355049e494c51340659a022aa40248ceb00ca4aac0c280512da630cc339805113c6333465d8cdd17a64544684406592923452004c049092201449b780091b35015e0048b7080ab14cc600404980aa012467b804900ca015c680404980ca015409d80491866124c00882911c160a1c473868080cb012409d8371282630cc27c80510d6e11e42968dd10ab61a3c0328c7d19ba20144078f1680cb04ec0248511071a1a8c29683711866204c10e405793c6012409d83712cba504c0c28c3300a200040e9804d19762f4c9af82bd0c990156619805500221324148838c80ab14cc66e4049827630cc02480550a625a544874049865a012202acc331552124c02884f9054a0dbc12c85d323fe2a4c32c8f1705be203c1a78769113d002600492ab07190026063928104820eec2f9868500aa00240fd883b0b5e1dec7d983ff2762040c04580568013015423f80c7250209041dd868500ca130c00486a50b5e01e48f54009877611fc3428065098613843629281257e084c337800900f20b2c63c857f03e10196362847f018e4a0412083bb0be61a1428085030ef601f4352866f0a164b94a5180af2d71015609d9281018e1a141dd805500ca1dec27786791866164c02896d3192e2aa2032c47f098604ec36086a30211015602a847f018e4a0412083bb0d0a16bc40f8e3b01020bac026813a80ab4aac09d96d3031d014602884fd0a5a149a028c0510ab214ec293405185220144290824f0a4e184419685290caa1fc43c1875f0fc65b4c27d820d1936114c14d40518a3a14e42934049852241e2020cbf314063064955852b1845003e00394130db2003c02492c1002a007c35b809f083e09d4339804108be2c1453f8a650496179c95c88250896576a020c09f099242f47e1917b1d420104229917922e6550c26d82fd1eae409c839916f1662009c0ad81010e6e0f9c13881cf296608c489a4049801e069404f804922f2550c81396b100a221ac074962920e609c403a8bb680a33f0c93f845322e5012604f9413083e0124435962926061a8c37185c708fe3a549584049801e027c93f85550345003e00792c1002a0302007c09f2826107c02483830fb621ac00791d100a215548b48fc3093a0a548864051a18642ec8478c7718dd012604f9413083e13bc1c483170092) (ReplayFast.packedGroup 6 0x1044848189255a20a404c8097039e06dc23b81b1a7fa027a0c4c041018e062407886e50a721aaa0c4c005200e0dec078843e82ab063c484865f0cca1454222414182aa4a942e04131814206c40dc8f788253031c3558041024714ec002411f8a761aaa07ac53b19b103262988004818f0b9c1578041018e0324002908112f1032607886ee818f021c0638487055e0b9c0208005019203d42c386a30c1625e433b829f06b6181440187830f021f8c3dc8eb30b6e15ec2f440f58082032e29e800481930abc173804101920012063c2af05ce010400280c7019322ec4bc40c78082001429883008183182c2f496750b6d01060608001006a0102060c00108ee0f841738343010e1bbc034c08101e101060008087008200041b880f109360e24007832b291e03d2020c0010dde0004173804107c216cc77e404187c219ec00082e713d21b344bc403b85ee126200fc2a1068a2412002c03b026200ec068800500821a0c00f867300d22a1c5448a59257220748e1928714d901a600f8673008200ec068806915360f5416081f280d3001401d8041003e01a406886830182241407882231fe65b5a060c0c1003e0d5452b83930dd9030615f801f0ce60304a0e82b481830c6415f869301a2007c4828a5d0dda208c3b8857b071e0c3a034c0d10d0603c41a9801f0ce60344a898823103a1ee48e180690c1a0afc2bd8595056a2ae2034ca9b29ce0f52020c03b01a2001400f80dd05be08940788069248a208c02080c128260d4c2bd8a9b2de629ba060c069003e491441187b90ed626f403480d1045218340f685930b2a50bc34283a48083007c0688a8715121b34536403b81922abc0028a99003e01042018a6b0dda208c3b5803b000a03240208aaf05be030400f80c9153229ac37688230ed6007c06480c715da5a3c58a40c185be007c00280c91532010453586ed104a1ea44b9404181922abc0028a990082007c33d80c905be0d3c060823d158103062028194808300140648aaf10ba07b454c82bf003e19ec02086c910461dac0648aaf000a2a6400f8b1504de08a2020c01f0bca2b4495582df02462bb201dc1ed04522c52002c1410076032400f823f15822c5435886730182208c3dc82390192050411f8ac1003e00ec58a8673000a030441187b90f321ac41628aaf11860b849a0913100820b7c97e89ef04a1030600f934707d101061bf80c9003e010416f835107d1010646181170312007c0648a85162a19cc4398877006e4a7c0f7887b01822bb427c95c3050215f48ea8f2d09420f9c18d930308fa0a8c02080cb066103060098129013e4f242aa9178800b007c0648141007608fc5608a8516060b7c1188a6b0bce0d441259391000a209408f80c08473004c01b831706f61abc11c91fe847f007c0648141162a19cc55782df069208f63668a84828303c401dc03b047a034400f85df01820b7c2998ab51546320c53c403b847a0344034801f0bbe0c1c01d86170446030422f860302822adc53d82df19062a920a0c6a301a21b042ef8687040e04fc92288250fce18842c995c51cc24d049e493b680770344034801f018208fc01d8140847f1ebc00f4141803e177c53e8141157108f613f801f8192007a11cc59303b1032629c80c08013032400440af815e002203dc61b00f5016e30d805a8103186c040400f8c36003a003c61b000d08c614b8008811b186c04642238c360962092c1250011021630d8084843b186c20e408f811e0022009c0130011085e13e8008842b0f14004402180420022109c61b0485019e0338008806f00dc004420d878e0022101c61b12e10116022800884030da400441fd925600220fcd651001107de30d8fac83eb16b400441f1a23a00220edcf850011076688a800883a73b8400441cfa11600220dbccb9001106d6b9c8008835b220c00441a98c3653020d3c61b0b79068e30d88a8832b2304004417990c600220bac61b103d042e085800882e3595c004416d8c3648320b3c94b0011058ea38800882c3186c403415b8efa00220a9d2830011051e2d18008827716a4004412d8b4e0022090c63b0011046e3178008822718ac00441118c260022084c5ef0011040e2f6800881ff17ac00440fb8c3611ca07ac61b08e103c6373800881c7190c00440dd8ce619ec4e740d18dce016a062c37707a902a6062897900020b14054807b0dce00dc1b692fd23fe004c0648c3b1656445444780af0ce65bfc2c9868b1019032600082c523fe00dc00991150236025c0be94af030a14942d58857112253ec1c4959b06f103160c28bfc815f0b1401b88c307120b840b781d7004102a6054863300f61b9c0c2854b0a821922054c07b20fe152c0c2852f0c9101ee02d813a80df14ec603405b80b60dbc03d806f0dc6504c1c08009015200240578a810a76300a057c6d9015e007c29d8556815f19cc90788230f7202bc5d991a50df102be01d853b14f902a62c28bc9086a2f5203dc06f070230da037c0af070602a41b794af070e016c362806f059a061c13492fb24aa041c086912b0a4a076a037c0af070602a41c0838706de00240378079115204b4134866100f6001c6b28003018a0ee407a40c58a4a434203dc2690cc217d41b7825300f601e4a5786c50312103407f91f7018a0eb430b95791f660122037c0af06de0e0c05494af00de)))) (q (q (ReplayFast.packedGroup 6 0x1cc41a78353182252bc0e496170066067c0628205092a39b40d9841a810f030400880d1000a02141a9838523fe4bdc46188c908020924062943b01f207b4749887d010d0306068807f22c902f60208004810f1a5481240858192152c1b085808023021407a801101e1021604380bd21ee021205ec5350109021e043852f0109021e043807f017a06144ef80c1055e021401989a10dda20748d0923b12f10306042869906da004401b8a3f129e0e2433993af047102f604286d90279027609296a509a9021e0658085802203c40ee8a530ce6027400a82e713d20b0c04295c703e62fba042ca53013a00544f48693010a021c28d8a0f2652208c3dc86730d5e0c5c05e919b17dd02f604e82e713d20b0c529867303e502765298085010e146c5079329104a1f8c3d485e5002202f404e89e9028e16ec52540bd810a294c043851b141e4ca441287a90bca164c04ec01101fe3cbc9584087943e58fc5298a2d09f219cc8058033030a26ac4bc8005268e092c30880bd104a208c3af87b9010e04a4157408792f21a1c16288ab13d2119c6468a4a810b021450f801114a619ccb238a0f0bca4a7422c88250f521f141ce853b000a061442f820d002902160438a39030a01a629b800480230214202805b010e0b9c00885df01be1a1c4bc80c1007e027433983e5057a3c24b538347061201a40c740c1880a016c17380870d4625e412780850022177c06f86872bb24aac15e8f09066e495c10140858182001429d80848183101400885df2da625e417f86b5059e275c59e8a068023047c173812d0b0e182c0608371031e17a400885c325560b4a060c12d0b0e25e408f82e728260302096c6d9080904a678b89e8823f016c07ac2990b0d037e03d801481bb0cec39940db802a1c04b32810723f1034e1bd804081930d9c1b28584818f027401f80c7019211fc35196d32e0615742ab85c70b2a034ca8f84e705fa0fcc342816c81a704dc2c182c30fc9031e2958628816b11940088582813b027429880b4813b02d401f80052da602742969245104a1f8c42080110a9a336a04ed6d300b602742cc96750a5a160a05ac03f0922004406380052da6124401f84f9016a553467f40b580b602d2063c03f0922004407a403f80b6063c0638dcb077e031c01f80811739031e063803f0a5a02045be40c78a56082200bc017215102e609d812d00f9028678381ab035e3b6a04ac66728ae566c17d409380ae3c4a046cfef00ae4112022c04503f9010609880a11f0606bc824403381a2024c1b6885d01262444068826b06da0df4b5c837b04a6034c20281952262042436293c1000a09740c3834100821dbc063848714e601b40a088190b2230c4046871907b631ac7ed8033239a02e41f58113073102369fe85510119024e135809301a2018c1c44093812a0014488948f07064b2c1c280cf2d7204c404940d3a9ba47ac0af8e1e818f072c002409581a2244412986c506da09ac44c817d25fa52bc23a86610cce19b42028195036e07fc9ec83b10432044c438408f834a1fbc6288361178502367ce909505164292027c10712ad00d602d8003011e025435186c1002a1a1c06391ad18160bd409f802f01220dc4a0986e3000e2ddc76985c709ae19bc0278493006a255c02584b508be111c0a1901e806b005476982e705fe25e406f803502320d1c060404f80b6005400186a30d8223944ab8f09011a25e40278ad703521152063c0032e0a023a04ac6a32392121c23d8014811f000c02d808f040e0052047c05b031d01ae03c81d703aa042401b80151b4247e4448866d059201ac7ee81f10e760fd431f839a80d7005417980791b422244078803702124bc4100807f017606ec13980e9012a091400a91f9059219b433381a50d0e0b44b318c0b08164aac0b3808f0222366405387c3069224147d88019225201ac83140a7908a13e406d90d8812b03a400a91f90cce069434383132cc6302c95590d90a72144a03cc01500f202542e291f9059224b204ac109002a00dc79281b70bae025403c800501e20e141bf80a501c203b203cc03702120d62037c5d714ed010e253807880830014a4e806e802b00541bf8129002a010400296170086026e06987e88087304400ac0430082031c002811f0029024e04d87de80f351fc8234015800a005469282112782041c053404386fa010406380050086173c41493c1200e31ac1ed8477006606641bd825d1fb639747bf8719254a08bc2c88d330d56087422e91cc8087010c1be80412b7241740c78909018e07bc03c81b112ae048428b80dd0b2e159404980970036459c36f840481bb031c1bd837d0082001413c8477032e072c3c28b2f09d203740ae8b1883df010496041b18082001409481898362401a049cf251cd101e6020800509c2401c23b85f506b1010e1be80411212031c0c481ef08ee024c03c80fb1e4a3f7402187331cd103ee00285cf105231ac1ed839903323b2203cc041031e01e449692a51f760454213851880f307bc23b818906fa088c02095b923d6041c03c807108de03ea111c37d03de11dc13c8093018e010400280c303961ff489886bf051615b2049c1890082031c9e08093242e010a0f7c18906fa010406381ef1a4a4f0408392170df907be0c48041018e001480384e11052010c0208005200e06e619c91d68313) (q (ReplayFast.packedGroup 6 0x5843fa804d001e022c07d866d05924fb40604007872a007404f8101003e24141a4858509520d5c0038fd30009024e2028015006a084407489b325820dc402594130fb658ac22f817507121fd4176959b09724f6a01ac09301d202fc01a8404817f024c05f90d1080a55f41b88007038e0ce4aa9409392ae041c202805b006a030c06582dd0125032e06180bf080a00d41b8895700021a1c0e3941321a2024ca5b91870f2a2ee2061c405006a016c0a1901f21a610241a48820817f001405f8957020e4d04202805b1a4a3f6a05fd3c1000a101402d88291fb502aeaea842c8153160429a864a812750ec9ee833921a101b619287791ce2540c2a990911f2e42840f3904a802f099c53080ad002e154c03640178f7a39c419287792a06154c850801707da02fc78f406180c22202031c01505a20014202803703960e2406e89092b7241742e781071a4a4d0401780a11cba1ef47ed809900624f2410b8062811b02140024087a556063a031c2330731016601b8a61028a054400082d11ce21ef430e80c303d204d412e91cd05561d8c3bb83250642166c8718e5a80af19741ec800525924cb42878505028a05ccb5880050022061400a818307b222448f8865d06fa0dc40e2887f05f23944a93803d05b206640ac900d05163dd201ec03d010e01fc02c403d810e010c03a84d50a2e550c24984b1095e015c38a9143080a3d9c38a8185002205fc0c186c3011a1c6401e8062811b0decb15403d802a00440468037034a115c39481d907a209743a4838b026a0e242aa8819038a00f43fe856d08a202aa046c21702e1018e01b80c280af021c02184d5095e550c28b8075080a015a024c4dd09b601240314057806e061400a8183110a1324249801100ea02a41c48ed3038a070c02b85550119015e01b84c9034a024c11a80570aaa411a049c03709920cfc0ac8459018a15540498282815300dc00884ef062e0dec05494fb0af216d4422824501ae19cca4393908153049400a4087808613540438487000a01d436184b301520e14042801501c2105c1bf808e815301d404384b30022121c002845727fa02a406593c10a7a0dec01c87b70af1032e0698004815300443618055087e005406580330455021e00280750f45019e008866306a20d1431640638d8614541054055800a004420b808b01222dd2021c06300ea01540548067000a0dd40a7804280cf018c03a80550152115c0198515000a146c28284050072019c088809f1096021a031c07500aa0014054851b08ae018c0198405007200dc033837b2e36044c065808711864d04aa194db09ca0f7c02240cb83120012031c075000a1b0c22b801506ea089c002839526060c74067804080ab1b0c28d80a700ea101420584570196085c0c1801100020614054805502261b0c205821700c6004400080cd01c50156aa1930300aa215439440e383060044000818508161b0c00e80df06f658ec0f480950ace17ea066c1830816070406680e92606085442c87a081bf04041888539177d032e0bf8183002210ec00040a7815201d422b80df014e018c00e40a788ae01d4054829d01be027c0c280110002146c202810301ee038c0888ed3014e0e541bd885b1b3203942a880ed080a039c008841306a203d415583eb0ece1ecc065846281ef01d420284570152039c06f809f030a0044000851b08161b0c2c982170476029c1ca837b10b6039407683490f8203d6117840505a200441a483510ca60aac3b1877723d20c94349816b275e215437840a7814e09141a489050512155484a40ed8c9e19fa072c6b929e61eaa06fc51b0a09030693f886e815301d428d80a901820614064c0c9019714cc29c90f08193256c29a8322818b160c1a48cb481830dfc05480750a3650ec00280852b72053400a808f070a21fa047c0050022022c048808e815301fc0028085002a146c054943b18224e6435d40a980fe05dc28d87d90a1d023e11380ec80eb115c078805b0152023c35192ab2c8e121c00a804d08be01d449084ed27320fcc9ca40758d4603c402d80150d0e01d400892ab01823e3402580150d0e00440028d25125a4ff4210843681831a8c078805b002a1a1c03a801125564ed4a79804b0256001449681cb08da067404f408f81e202a402d92ab08be0c8c0478068815303c4230884301e2118422f84d30fc2491440e91c300b62084008889300960012047c04b0021021e00882370a9e1a32042c37f0073034403181a500720e249658043a582010201cc38500661254608807b034a00640688011007247fc00984011186585c432943b22fa0a9c07240398022304400c91212c2e03b200cc353010e034400c8039000a4f04067921724aa02141c496b9018a179c20280d1010a0d4ca4780f723fe19cc0ec859325d20c5c1a980d1047219144aa868b0d2613e44478cf0807300641a994af010e02a444c81850022000403d82c523fe4bdcb7880370012004c044917d082a0f0c1449111152a066c84b401986a6021c0218005030201ec0e38353002200048ff85d9058a52bcb7892f70d0e05f405480870d8a00dc00483890072046419481990296006425c84548087021c1a981a50086475c96583890066069c01b404381a202140438043006603141a88010810f03440608385070e004498c8087000a02140479335104e) (ReplayFast.packedGroup 6 0x2c1ba808e802f0dfcb318015000600dc00795b91212002c011817900360014608801f0135003e001800f00fe03c400b859d2875005e00b8003002a01fc05d81bf01e206f40d28c11006e0e1417980412262094401040178006003c00a81bf03aa005c1498da1035a0b8c1c2806a802f000c0078103006e1b7479285d7006a041ca1d92ab2cc9003e0018015006e598c007810902b607e479285d7006a005c17680da801f000c03f80f1001e064437886eb05ee009c1a8853516b5009e29a85f8801f000c0df80f100fe598c6088385004e2dcc0078f431e9a3c2c18280a8801f123c00780a30c11009e00a83850392207441391c30e62067c0d0811723f20af401380a325f2077a013c00301e201fc00b8b8c803f000c078801e80431f0c08c86da802f3044001803701fe03c43618015002e009c0118183011602448f1873b000a1f6408883d306ea029404d811b05b6019a00bc0150d0e000c00b802b2b72549c0eb81d503ea10ec085802109a9005e36180150d0e000c005885103ae07540fd81f50215002e00a818b022a041c1c284168003000400a80d10071001e01c81c706f600e400180370f7a000416881a500161b0c0c180070786145caa180ad003a04840e786c703d2056c898826714c2154c84d88d900d9002e0838003006e46b40c98099012e1c0c001800b00ba139410b81cf21a2011420a400b8072000434381a50006550c005913125ba042a005c00300a610f40e78555203d001e083803900060004003800b2a864f84106885e801700e40e380012c762164272945700164724a1690d08017000c01b803900023b4c0c186c30a2e012c6cc800b2cf6073c020809e8017000c01b8039034a099c73880ad0f7a0004168825d02121cec1c8804d002e002a025c2170ace4c1c0f440078072060c3618003006e1ef400082d1034a00fc05683bd0a2a145c0258121042e334c07e885b03d2099c117825d000e0aac353876301721ddc4658321064a436417b87cc8097000c01b803f077a145c056803903061b0c3de800105a2069402581cf0d8e07a412e815b226239c41338a61009a082400b84f5115a4b12026c9530105012e0018037007e027c0f8804181aa064201fc0032a863e340b997212af6076c9544039806200e401f837b00c500fe0188039020e34949a080bc807300c401f8039002a24240aa837b00a900fe002803900824f042bc8031014900e60188211021a00141ba8406806324240028003006600e41bd833b00624d049fe886b1186012c21481cf0456027a018c0050072000c1bd8037009a016c01f95432e36000c7bf8c6b200e02843de8b33045e0994018819b055639743b18765274205941cc81211a6500fe002803906f600cc461843f007d016e002803906f600cc9e0805b118600fa02dc08b016201c4a7d8e1f25564f72026c00500725c6c7ed404b800a255c7ed808b03a202c201fc22b200d00ee000808d002900d600a8da10bae1764001825500f222441c2837f00d647e443f866d21dd007e378853900cd003e24780b7014600ec286400d8dae2e2400f400b801a002c482400d800603c430385390abd002e61d845b17a9001e03781f88007000c1bf800680071014001803f001a001c005824c801b000c0038405007e002c03482088017016c00a86a3090e24849da84ed00fe40bc2808ae88007101402d80150d0e001c005800300fe00143ec810f0069000e003800b070e0e14202805b002a0b4436c800302d2012c00684f722b241d48b59137060a055c8f487752c2e1e247e2828d06d50036003840500160e1402d801502d2012c001838705a2585ca09800f009a0034648821b02322f32026c8a322d244d422690728097016c0d287d9006b07dcb0b818f00ea110a005c035080a016c025800b0246013429980810bf2101404094130a8e59d4319404d880a0204299864a8017101402d80c5080a016c005862d016a01d4a0992ab0aba134c2f08b3d0aad012e202805b0692012c65a840500b624147f989068097012c2024035880a016c03380350097504c0254035880a016c0038067092a30440c8805f093200d422f838700b601ec03f804c80f7016c00287d903ee01ec09c85f90d462ba4905407b97e2418202fc40500b606441a29413092e59d4254404d8a6617e2025c40500b60d240f140358a5a167a00dc005010a005404880eb18b2006cb4591f8803f14b428f400b8c5a031c27f400780f600543438035080a024c0078007254a002c1b8941302860ce421784331fa60134351866d003e142427183fd02d9007e1b88fd3086610bca0981c7002a1a1c02495ef07e205b2005c035001e10140498007254a1b0400a8687000a063c28a804b06a61b841bd86df06fa04fc11685dd08661354005814918d601548038f7f00be007caa18a7709762ccc29b86a91e522c7c93b84a4809700140078093000e06e4020400f880a01d422f804b031d001e0498405000e003c05f40c1889e424a05fc0bf000a072c699934110521fd205fc09f10b600541b881c728260e241ca8ed3017e52dc10987f4817f0dc4a09808111e24bec0c886eb0346211c181890303363cd2007c007080a1b0400a80352a86000c3fa91f904261a8c045866d07120dc41f140078126101400a803506f60c9c19483832826001caa18003041e))) (q (ReplayFast.packedGroup 5 0x2c07880392e260714003400f801a000c0058015006e1a1c1c480f10072003c0fc801b003a041c1748017073e03cc8608ebd0209005e001803700160e2400a800d001e007417487dd03f203c420a85172a861b0c00b401d8006255c20a85170d86073c3fa803d11e5006e0018037001e07e400580f1235a1b0c00d857912ae145c0e785b5048a1fd41a8803d013d006e8d686c3002a0b1c0148025005a003c0058003006e03c401c838906524fdc343812f0fba12040f588a7003600749f0810b0242434200ec0030902146438d803f1e66087c46b81da8037003c00a82c7000600dc00583890fba46b436181f901e2145caa18017839e04742da8394801f002c001803701e200e400a838906521a1c04b800f005a00a416391ad03ca078443c812f111612e40da400f812e000c01b800b01e2003400a803907120ca4343800f00560bd4a9384d5002e071c7e9801b07661354343804904bd006e04b85d90bae0ba425c814a802f002c0018037012e0e2400b87dd0035005e0018097002e006e0ad825a802f002c0068003006e03c401c8097001e0bd424680152a4e00ac2ec85d707120bbc00b820f008e136443740178006002c00a80370af2084400680f105ea549c26a83890b9213141d5812701de091404f83490155003e428802f082a013a006c00f05ea00345de8003001603c401c8017011610aa00bc0030016005401b800d27ee0e2419481ad001e2ef40788103002e006c0838060803710c42bc40178a4a566c4ab400f8006002c00a8037001a4fdc1c48329035a03c401c840b2556566c00780e9019a255c05387f4801f002c01c8003006e00540e38fd3079a037c00e400d8006040c0058015006e03c401c81a503860714007800d0ba6176400b817f2556006c0038f8d025e566c0e6807700e202543878333276a549c05392a505b202ac1a480ec8037000c081800b01e200e40e2800f001a174c00b92ab012e17640e18015006e0dec17991f910fe07a413991310cce549c6d081d302c6010c03e87f502f60484217850502a601cc02c4017801e0dec06d400f8016000c0788039038a070c00a866b0d86005c4fa400d800603c400784190846003421290e71851005e0058e79000d003e005800301e200e40e28015006e102c955816702223b4c0078f8d039e434400e809f008603040ac828b026630c2007c00b000603c401c81c3038a00540b381111da639c4955840b0306069401b8217039e0dec53091f910fe1c64a93804305b21fd421c80571662003c9cc80c8801f002c00180370b224c0c1ef815904ba30c48e680b28017000c608800f121203c400b80872876) (q (ReplayFast.packedGroup 3 0x137c92c8391038e10540448214801f001c002800301a200c40be806506da0024009803723fe076400c838903020614508818d0bb2002c006832909ca0d3402881c118e621a2006c2c50d0e1b1426583b30699002e0028047072900160038005037e0232002c005000e00ec1c288c2800b001c001810702de04bc8908085000a0e140574007801a001c001801529f600dc00593d900e204949ee400b801a001ca7d8fbb000600dc084801525e2002c078803904025544007822110be30a2007c00d000e53ec0018037013a0052003c00300160054007800701e20dec01c800d003a255c20a818301b21ca2003c00f0006) (ReplayFast.packedGroup 1 0x11000a00040038033000e0b1434380050d8a000c01b80d10032004c0188185030205f4032836d14220e248ff8009031a1764005800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35571 : (runProg 6 (evenMask 217) (s35571,get4 s35571 0) p35571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6547 := (m.poolC false [29, 39] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h77 h78 h87 h91 h94 h96 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s35571 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,Z7087,(R u1 Z4 1)⟩,⟨(R u114 Z905 114),(R Z4839 u78 78),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u68 Z1864 68),(R (R Z5264 u87 87) u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2808 53),Z5785,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4136,Z7265,(R u1 Z176 1)⟩,⟨(R Z1127 u94 94),(R (R Z4934 u87 87) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),(R Z5371 u103 103),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2978 121),Z6381,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4493,Z7576,(R u1 Z389 1)⟩,⟨Z1344,Z5034,Z1344,Z1344⟩,⟨Z2270,(R Z5484 u91 91),Z2270,Z2270⟩,⟨Z3357,Z6742,Z3357,Z3357⟩⟩,⟨⟨(R u77 Z639 77),(R Z4739 u78 78),Z7776,(R u77 Z639 77)⟩,⟨(R u96 Z1649 96),(R Z5147 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2646,Z5663,Z2646,Z2646⟩,⟨Z3593,(R Z6907 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7124 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R Z4859 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1950 u46 46),(R Z5287 u87 87),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2880 u64 64),(R Z5814 u124 124),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z243,(R Z4214 u87 87),Z7426,Z243⟩,⟨Z1186,(R Z4956 u91 91),Z1186,Z1186⟩,⟨(R Z2159 u46 46),(R Z5394 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3036 121),Z6512,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z462,(R Z4546 u103 103),(R Z7623 u46 46),Z462⟩,⟨(R Z1415 u32 32),(R Z5065 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2391,Z5523,Z2391,Z2391⟩,⟨Z3424,Z6787,Z3424,Z3424⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z4760 u78 78),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1734,Z5185,Z1734,Z1734⟩,⟨(R Z2692 u50 50),(R Z5699 u124 124),(R Z2692 u50 50),(R Z2692 u50 50)⟩,⟨Z3651,Z6944,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3993 u78 78),Z7189,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4881 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,(R (R Z5316 u91 91) u103 103),Z1972,Z1972⟩,⟨(R u128 Z2905 128),(R Z5870 u124 124),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z303,Z4274,(R (R Z7449 u46 46) u94 94),Z303⟩,⟨(R u57 Z1242 57),Z4978,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2185,(R Z5430 u91 91),Z2185,Z2185⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6577,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z518,(R Z4612 u124 124),(R Z7656 u46 46),Z518⟩,⟨Z1506,Z5087,Z1506,Z1506⟩,⟨(R u47 Z2413 47),Z5543,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3493,(R Z6825 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4784 u78 78) u91 91),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1782,(R Z5206 u87 87),Z1782,Z1782⟩,⟨(R u53 Z2732 53),(R (R Z5722 u103 103) u124 124),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3726,(R Z6992 u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4068,Z7232,(R u68 Z160 68)⟩,⟨Z1087,Z4911,Z1087,Z1087⟩,⟨(R u48 Z2044 48),Z5338,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2934 121),Z6212,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4366 u91 91),(R Z7502 u94 94),(R u4 Z347 4)⟩,⟨Z1311,(R Z5011 u103 103),Z1311,Z1311⟩,⟨Z2235,(R (R Z5462 u91 91) u103 103),Z2235,Z2235⟩,⟨(R u128 Z3246 128),Z6718,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4714,(R Z7701 u46 46),(R u4 Z563 4)⟩,⟨Z1570,Z5111,Z1570,Z1570⟩,⟨(R u114 Z2599 114),Z5577,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3545,Z6861,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4808 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),(R Z5227 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),(R Z5752 u103 103),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3787,Z7042,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R Z7097 u94 94),(R u1 Z13 1)⟩,⟨Z926,(R Z4845 u78 78),Z926,Z926⟩,⟨(R u117 Z1903 117),(R Z5269 u87 87),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2818 53),Z5791,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4158,(R Z7401 u94 94),(R u65 Z202 65)⟩,⟨Z1134,Z4938,Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z5377,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2982 121),(R Z6436 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4510,Z7586,(R u65 Z421 65)⟩,⟨Z1349,Z5049,Z1349,Z1349⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5499 u91 91),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3376,Z6753,Z3376,Z3376⟩⟩,⟨⟨(R u77 Z645 77),(R Z4743 u78 78),(R Z7792 u46 46),(R u77 Z645 77)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5154 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2658,Z5670,Z2658,Z2658⟩,⟨Z3606,(R Z6913 u46 46),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7132 u94 94),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R (R Z4865 u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1955,(R Z5291 u87 87),Z1955,Z1955⟩,⟨(R Z2885 u64 64),Z5830,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z251,(R Z4238 u87 87),Z7432,Z251⟩,⟨(R Z1207 u32 32),(R Z4962 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2164,Z5413,Z2164,Z2164⟩,⟨Z3068,(R Z6537 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z476,Z4558,Z7638,Z476⟩,⟨(R u96 Z1432 96),(R Z5071 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z5529 u124 124),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3430,(R Z6796 u94 94),Z3430,Z3430⟩⟩,⟨⟨Z711,(R Z4766 u78 78),Z711,Z711⟩,⟨Z1739,(R Z5190 u124 124),Z1739,Z1739⟩,⟨Z2699,(R Z5706 u124 124),Z2699,Z2699⟩,⟨Z3675,(R Z6961 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4020 u78 78),Z7193,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4896 u78 78),Z1023,Z1023⟩,⟨Z1976,(R Z5322 u91 91),Z1976,Z1976⟩,⟨(R u57 Z2917 57),(R Z5989 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4302 u124 124),(R Z7457 u46 46),(R Z328 u87 87)⟩,⟨(R u121 Z1271 121),Z4994,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z5446 u91 91),Z2189,Z2189⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6616 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4638 u124 124),Z7667,(R Z540 u91 91)⟩,⟨Z1510,(R Z5092 u91 91),Z1510,Z1510⟩,⟨(R u47 Z2418 47),Z5549,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3501,Z6833,Z3501,Z3501⟩⟩,⟨⟨Z758,(R Z4791 u78 78),Z758,Z758⟩,⟨Z1790,(R (R (R Z5211 u87 87) u91 91) u103 103),Z1790,Z1790⟩,⟨(R u117 Z2739 117),(R Z5728 u103 103),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3735,Z7001,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4104,Z7242,(R u68 Z164 68)⟩,⟨Z1098,Z4919,Z1098,Z1098⟩,⟨(R (R Z2077 u103 103) u112 112),Z5354,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2940 121),Z6305,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4382,Z7516,(R u68 Z361 68)⟩,⟨Z1317,(R Z5018 u124 124),Z1317,Z1317⟩,⟨Z2239,(R Z5468 u91 91),Z2239,Z2239⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6724,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4724 u124 124),(R Z7735 u94 94),(R u68 Z577 68)⟩,⟨(R Z1574 u32 32),(R Z5127 u103 103),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z5581 u124 124),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3564,Z6884,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4812 u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),(R Z5233 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),(R Z5758 u124 124),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3801,Z7068,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,Z7107,(R u1 Z18 1)⟩,⟨Z940,(R (R Z4849 u78 78) u103 103),Z940,Z940⟩,⟨(R u117 Z1917 117),(R Z5275 u87 87),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2822 53),Z5795,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4182,Z7415,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1141,Z4947,Z1141,Z1141⟩,⟨Z2131,Z5381,Z2131,Z2131⟩,⟨(R u57 Z3002 57),Z6469,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4533 u103 103),(R (R Z7593 u46 46) u94 94),(R u65 Z428 65)⟩,⟨Z1364,Z5053,Z1364,Z1364⟩,⟨Z2295,(R (R Z5503 u91 91) u124 124),Z2295,Z2295⟩,⟨Z3386,Z6759,Z3386,Z3386⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z4749 u78 78),Z7810,(R (R u77 Z649 77) u78 78)⟩,⟨(R u65 Z1689 65),Z5161,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2665 u113 113),Z5676,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3633,Z6935,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,Z7139,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4871 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,(R Z5306 u87 87),Z1963,Z1963⟩,⟨(R u128 Z2894 128),(R Z5835 u124 124),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4243 u87 87) u124 124),Z7439,(R Z275 u78 78)⟩,⟨(R u96 Z1222 96),Z4967,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2174,Z5417,Z2174,Z2174⟩,⟨(R Z3075 u64 64),(R Z6545 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z490,Z4574,(R Z7644 u94 94),Z490⟩,⟨(R Z1470 u13 13),Z5076,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z5533 u103 103),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3456,(R Z6808 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u47 Z715 47),(R (R (R Z4773 u78 78) u87 87) u103 103),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u114 Z1744 114),(R Z5194 u87 87),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2721 53),(R Z5712 u103 103),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3692,Z6966,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4040 u78 78) u124 124),(R Z7198 u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R (R Z4901 u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u47 Z1986 47),(R Z5326 u91 91),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2922 57),Z6112,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R (R Z4328 u91 91) u103 103),Z7466,(R (R Z333 u87 87) u103 103)⟩,⟨Z1288,Z5001,Z1288,Z1288⟩,⟨Z2198,(R Z5452 u91 91),Z2198,Z2198⟩,⟨(R Z3183 u46 46),(R Z6657 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z546,Z4693,(R Z7683 u46 46),Z546⟩,⟨Z1520,(R Z5098 u91 91),Z1520,Z1520⟩,⟨(R u48 (R u47 Z2459 47) 48),(R Z5556 u124 124),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3528,(R Z6842 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R u48 Z773 48),(R Z4797 u78 78),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1813 u103 103),(R (R Z5217 u87 87) u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2744 117),(R Z5743 u103 103),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3756,(R Z7005 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4116,(R Z7250 u94 94),(R u68 Z168 68)⟩,⟨Z1105,(R Z4923 u87 87),Z1105,Z1105⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5360 u124 124),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2946,Z6324,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z371 68),(R Z4410 u124 124),(R Z7525 u94 94),(R u68 Z371 68)⟩,⟨Z1330,Z5024,Z1330,Z1330⟩,⟨(R u48 Z2243 48),(R Z5472 u91 91),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3325,Z6733,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z586 68),Z4730,(R Z7743 u94 94),(R u68 Z586 68)⟩,⟨(R u96 Z1589 96),Z5134,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z5585 u124 124),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3575,(R Z6891 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R Z887 u50 50),(R Z4817 u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u68 Z1851 68),(R Z5250 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z5764,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,⟨Z3808,(R Z7072 u94 94),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7114 u46 46),(R u65 Z23 65)⟩,⟨(R Z967 u91 91),(R (R Z4855 u78 78) u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1937,(R Z5281 u87 87),Z1937,Z1937⟩,⟨(R (R Z2857 u87 87) u103 103),Z5810,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4196 u87 87) u91 91),Z7421,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1153,Z4951,Z1153,Z1153⟩,⟨Z2151,Z5388,Z2151,Z2151⟩,⟨(R u57 Z3012 57),(R Z6480 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z452,(R Z4539 u103 103),(R Z7601 u46 46),Z452⟩,⟨Z1398,(R Z5057 u87 87),Z1398,Z1398⟩,⟨(R Z2342 u111 111),(R (R Z5507 u91 91) u124 124),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3417,Z6782,Z3417,Z3417⟩⟩,⟨⟨Z664,(R Z4754 u78 78),Z664,Z664⟩,⟨(R u65 Z1700 65),Z5167,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,Z5682,Z2673,Z2673⟩,⟨Z3641,Z6939,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3976 u78 78),Z7146,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4875 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,(R (R Z5310 u87 87) u124 124),Z1968,Z1968⟩,⟨(R u128 Z2900 128),Z5864,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4252 u87 87),(R Z7445 u94 94),(R Z280 u78 78)⟩,⟨(R u96 Z1228 96),Z4974,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2180,(R Z5426 u91 91),Z2180,Z2180⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6552 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z512,Z4603,(R (R Z7648 u46 46) u94 94),Z512⟩,⟨(R u77 Z1485 77),Z5080,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R (R Z5539 u103 103) u124 124),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3472,(R Z6814 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4780 u78 78) u87 87),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u114 Z1752 114),(R Z5200 u87 87),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u53 Z2726 53),(R Z5716 u103 103),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3710,Z6976,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4052,(R Z7217 u94 94),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),Z4905,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 Z2032 48),Z5332,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2929 57),Z6148,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4354 u91 91),(R Z7475 u46 46),(R u4 Z340 4)⟩,⟨Z1304,(R Z5007 u103 103),Z1304,Z1304⟩,⟨Z2223,(R (R Z5456 u91 91) u103 103),Z2223,Z2223⟩,⟨Z3211,Z6713,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z555 4),Z4704,(R Z7692 u94 94),(R u4 Z555 4)⟩,⟨Z1566,(R Z5104 u103 103),Z1566,Z1566⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z5562,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3534,Z6850,Z3534,Z3534⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R Z4802 u78 78) u91 91) u103 103),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1818,(R (R Z5221 u87 87) u91 91),Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R Z5748 u103 103),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3762,Z7022,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4120,Z7259,(R u68 Z172 68)⟩,⟨(R Z1123 u94 94),(R Z4928 u87 87),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5365 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2952 57),(R Z6336 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4420,Z7552,(R u68 Z378 68)⟩,⟨Z1338,Z5028,Z1338,Z1338⟩,⟨(R u48 Z2254 48),(R (R Z5478 u91 91) u124 124),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3351,Z6737,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4734 u78 78) u87 87),(R (R Z7755 u46 46) u94 94),(R u68 Z592 68)⟩,⟨(R u96 Z1638 96),(R Z5140 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2635,(R Z5655 u103 103),Z2635,Z2635⟩,⟨Z3585,Z6902,Z3585,Z3585⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4823 u78 78) u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u68 Z1859 68),(R (R Z5258 u87 87) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2788 117),Z5781,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3827,(R Z7078 u46 46),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3833,Z7089,(R u1 Z8 1)⟩,⟨(R u114 Z908 114),(R Z4840 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u53 Z1874 53),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),(R Z5786 u124 124),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4142,(R Z7279 u46 46),(R u1 Z181 1)⟩,⟨(R Z1128 u94 94),(R Z4935 u87 87),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5372 u103 103),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2979 121),(R Z6409 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4498,(R Z7578 u94 94),(R u1 Z402 1)⟩,⟨Z1346,Z5035,Z1346,Z1346⟩,⟨Z2272,(R (R Z5485 u91 91) u124 124),Z2272,Z2272⟩,⟨Z3359,(R Z6744 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u77 Z640 77),(R (R Z4740 u78 78) u103 103),Z7782,(R u77 Z640 77)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5148,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2647,Z5667,Z2647,Z2647⟩,⟨Z3594,Z6908,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7128 u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4860 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1951,(R Z5288 u87 87),Z1951,Z1951⟩,⟨(R Z2881 u64 64),(R Z5815 u124 124),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z248,(R Z4222 u87 87),Z7428,Z248⟩,⟨Z1189,(R Z4957 u91 91),Z1189,Z1189⟩,⟨(R Z2161 u46 46),Z5396,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3037 121),Z6513,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z464,(R Z4548 u103 103),(R Z7628 u46 46),Z464⟩,⟨Z1418,(R Z5068 u87 87),Z1418,Z1418⟩,⟨(R (R Z2396 u78 78) u112 112),Z5524,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3425,Z6788,Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z4763 u78 78),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R Z1735 u50 50),Z5186,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2693 114),Z5701,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3671,Z6947,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3995 u78 78),Z7190,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4882 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R Z5317 u91 91),Z1973,Z1973⟩,⟨Z2908,Z5871,Z2908,Z2908⟩⟩,⟨⟨Z304,Z4282,(R Z7451 u94 94),Z304⟩,⟨(R u57 Z1248 57),(R Z4991 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,(R (R Z5443 u91 91) u103 103),Z2186,Z2186⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6580,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z523,Z4616,Z7661,Z523⟩,⟨Z1507,(R Z5088 u91 91),Z1507,Z1507⟩,⟨(R u47 Z2414 47),Z5546,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3495,(R Z6829 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u77 Z743 77),(R Z4785 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1787,(R Z5207 u87 87),Z1787,Z1787⟩,⟨(R u53 Z2735 53),(R Z5723 u103 103),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3730,(R Z6995 u94 94),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4080 u103 103),Z7233,(R u68 Z161 68)⟩,⟨Z1088,Z4916,Z1088,Z1088⟩,⟨Z2053,Z5339,Z2053,Z2053⟩,⟨(R u121 Z2935 121),(R Z6217 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4368 u91 91),Z7506,(R u4 Z351 4)⟩,⟨Z1312,Z5013,Z1312,Z1312⟩,⟨(R Z2236 u111 111),(R (R Z5463 u91 91) u103 103),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3263 u111 111),Z6719,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z564 4),Z4718,Z7718,(R u4 Z564 4)⟩,⟨Z1571,(R Z5112 u124 124),Z1571,Z1571⟩,⟨(R u114 Z2600 114),(R Z5578 u124 124),(R u114 Z2600 114),(R u114 Z2600 114)⟩,⟨Z3547,Z6869,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4809 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R Z5230 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),Z5753,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3789,(R Z7043 u94 94),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7098,(R u1 Z14 1)⟩,⟨Z928,(R (R Z4846 u78 78) u124 124),Z928,Z928⟩,⟨(R u117 Z1905 117),(R Z5272 u87 87),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2819 53),Z5792,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4160,Z7411,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1135,Z4940,Z1135,Z1135⟩,⟨(R u121 Z2125 121),Z5378,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,(R Z6453 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z422 65),Z4511,(R Z7588 u94 94),(R u65 Z422 65)⟩,⟨Z1351,Z5050,Z1351,Z1351⟩,⟨(R Z2292 u124 124),(R (R Z5500 u91 91) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3382,(R Z6754 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4746 u78 78),Z7797,(R (R u77 Z646 77) u78 78)⟩,⟨Z1659,Z5156,Z1659,Z1659⟩,⟨(R Z2660 u113 113),Z5671,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3613,Z6915,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R (R Z7133 u46 46) u94 94),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z4866 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,(R Z5303 u87 87),Z1957,Z1957⟩,⟨(R u128 Z2890 128),(R Z5832 u124 124),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z254,(R Z4240 u87 87),(R Z7434 u94 94),Z254⟩,⟨(R Z1208 u32 32),(R (R Z4963 u91 91) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2166,Z5414,Z2166,Z2166⟩,⟨Z3072,(R Z6540 u94 94),Z3072,Z3072⟩⟩,⟨⟨Z482,Z4560,(R Z7639 u46 46),Z482⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5072 u87 87),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u48 (R u47 Z2402 47) 48),Z5530,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3451,Z6800,Z3451,Z3451⟩⟩,⟨⟨(R u47 Z712 47),(R Z4767 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1740,(R Z5191 u124 124),Z1740,Z1740⟩,⟨(R u114 Z2704 114),Z5707,(R u114 Z2704 114),(R u114 Z2704 114)⟩,⟨Z3677,Z6963,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4032 u78 78),Z7194,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4897 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u47 Z1979 47),(R Z5323 u91 91),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u57 Z2918 57),(R Z6061 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z329 u103 103),Z4310,Z7459,(R Z329 u103 103)⟩,⟨(R u121 Z1279 121),Z4998,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,(R Z5449 u91 91),Z2191,Z2191⟩,⟨(R Z3180 u64 64),Z6632,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4646,Z7673,(R Z543 u91 91)⟩,⟨Z1517,(R Z5093 u91 91),Z1517,Z1517⟩,⟨(R u47 Z2419 47),Z5550,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3503,Z6834,Z3503,Z3503⟩⟩,⟨⟨(R u48 Z762 48),(R Z4794 u78 78),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1793,(R (R Z5212 u87 87) u91 91),Z1793,Z1793⟩,⟨(R u117 Z2740 117),(R (R Z5729 u103 103) u124 124),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3737,Z7002,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4106,Z7243,(R u68 Z165 68)⟩,⟨Z1099,Z4920,Z1099,Z1099⟩,⟨(R (R Z2078 u103 103) u112 112),Z5355,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2941 121),(R Z6309 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4390,(R Z7518 u46 46),(R u68 Z365 68)⟩,⟨Z1322,Z5019,Z1322,Z1322⟩,⟨(R Z2240 u111 111),(R Z5469 u91 91),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z6725,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4726 u124 124),(R Z7736 u94 94),(R u68 Z580 68)⟩,⟨(R Z1578 u32 32),Z5128,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z5582,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3566,Z6886,Z3566,Z3566⟩⟩,⟨⟨(R Z859 u113 113),(R Z4814 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u4 Z1837 4),(R Z5234 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z5759,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,⟨Z3803,Z7069,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7108 u94 94),(R u65 Z20 65)⟩,⟨Z941,(R (R Z4850 u78 78) u103 103),Z941,Z941⟩,⟨Z1924,(R Z5276 u87 87),Z1924,Z1924⟩,⟨(R u117 Z2833 117),Z5807,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4186,Z7417,(R u65 Z213 65)⟩,⟨Z1143,Z4948,Z1143,Z1143⟩,⟨Z2136,Z5385,Z2136,Z2136⟩,⟨(R u57 Z3003 57),Z6471,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4535 u103 103),(R Z7595 u94 94),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1366,(R Z5054 u124 124),Z1366,Z1366⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z5504 u91 91),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3388,Z6779,Z3388,Z3388⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z4750 u78 78),(R Z7819 u46 46),(R (R u77 Z650 77) u78 78)⟩,⟨(R u65 Z1692 65),(R Z5162 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z5677 u124 124),Z2666,Z2666⟩,⟨Z3635,(R Z6936 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,Z7140,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z4872 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1964,(R (R Z5307 u87 87) u124 124),Z1964,Z1964⟩,⟨(R u128 Z2896 128),(R Z5836 u124 124),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4246 u87 87),(R Z7440 u46 46),(R Z276 u78 78)⟩,⟨(R u96 Z1223 96),(R Z4968 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2175,(R Z5419 u91 91),Z2175,Z2175⟩,⟨(R Z3077 u64 64),(R Z6547 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4578 u124 124),(R Z7645 u94 94),(R Z491 u78 78)⟩,⟨(R Z1471 u13 13),(R Z5077 u103 103),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u48 (R u47 Z2406 47) 48),(R Z5534 u103 103),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3458,Z6809,Z3458,Z3458⟩⟩,⟨⟨Z722,(R (R Z4775 u78 78) u87 87),Z722,Z722⟩,⟨(R u114 Z1746 114),(R (R Z5197 u87 87) u103 103),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u53 Z2722 53),(R Z5713 u103 103),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3696,(R Z6967 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4042 u78 78),Z7200,(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R (R Z4902 u78 78) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u47 Z1995 47),(R Z5329 u103 103),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2926 57),(R Z6129 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z334,(R Z4329 u91 91),Z7468,Z334⟩,⟨Z1299,(R Z5002 u103 103),Z1299,Z1299⟩,⟨(R u47 Z2207 47),(R Z5453 u91 91),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u128 Z3196 128),(R Z6660 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4697 u124 124),(R Z7688 u94 94),(R u4 Z548 4)⟩,⟨Z1553,(R Z5100 u91 91),Z1553,Z1553⟩,⟨(R u48 (R u47 Z2461 47) 48),Z5557,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3530,(R Z6843 u94 94),Z3530,Z3530⟩⟩,⟨⟨(R Z779 u32 32),(R Z4798 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1814 u103 103),(R (R Z5218 u87 87) u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2745 117),(R (R Z5744 u103 103) u124 124),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3759,Z7009,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4117,(R Z7251 u94 94),(R u68 Z169 68)⟩,⟨Z1108,(R Z4925 u87 87),Z1108,Z1108⟩,⟨(R Z2082 u112 112),Z5362,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2947 57),Z6325,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4411 u124 124),(R Z7526 u94 94),(R u68 Z372 68)⟩,⟨(R Z1335 u94 94),Z5025,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2245,(R Z5473 u91 91),Z2245,Z2245⟩,⟨Z3331,Z6734,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z587 68),Z4731,(R Z7748 u94 94),(R u68 Z587 68)⟩,⟨Z1595,(R Z5135 u124 124),Z1595,Z1595⟩,⟨Z2613,Z5586,Z2613,Z2613⟩,⟨Z3579,Z6892,Z3579,Z3579⟩⟩,⟨⟨(R Z888 u50 50),(R Z4818 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u68 Z1853 68),(R Z5254 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z5765 u124 124),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,⟨Z3809,Z7073,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7118 u94 94),(R u65 Z24 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R (R Z4856 u78 78) u103 103) u124 124),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z1945 u46 46),(R (R Z5282 u87 87) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2859,(R Z5811 u124 124),Z2859,Z2859⟩⟩,⟨⟨Z228,(R Z4198 u87 87),Z7423,Z228⟩,⟨Z1155,(R Z4952 u91 91),Z1155,Z1155⟩,⟨Z2152,Z5389,Z2152,Z2152⟩,⟨(R u57 Z3013 57),(R Z6493 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z453,(R Z4540 u103 103),Z7618,Z453⟩,⟨Z1403,(R (R Z5058 u87 87) u91 91),Z1403,Z1403⟩,⟨Z2379,(R Z5508 u91 91),Z2379,Z2379⟩,⟨Z3418,(R Z6783 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z666,(R Z4756 u78 78),Z666,Z666⟩,⟨(R Z1706 u113 113),Z5168,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2674,Z5683,Z2674,Z2674⟩,⟨Z3642,Z6940,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3978 u78 78),Z7158,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4878 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1969,(R (R Z5311 u87 87) u124 124),Z1969,Z1969⟩,⟨(R u128 Z2902 128),Z5865,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z290,(R Z4254 u91 91),(R Z7446 u94 94),Z290⟩,⟨(R Z1231 u87 87),Z4975,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2181,(R Z5427 u91 91),Z2181,Z2181⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6553 u46 46) u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z514,Z4604,(R Z7650 u94 94),Z514⟩,⟨(R u77 Z1487 77),Z5084,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z5540 u103 103),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3481,(R Z6819 u94 94),Z3481,Z3481⟩⟩,⟨⟨(R u77 Z732 77),(R (R (R Z4781 u78 78) u87 87) u124 124),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u114 Z1755 114),(R Z5203 u87 87),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u53 Z2728 53),(R Z5717 u103 103),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3712,Z6977,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4056 u87 87),Z7221,(R u4 Z157 4)⟩,⟨(R Z1070 u87 87),(R Z4906 u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2033,Z5335,Z2033,Z2033⟩,⟨(R u121 Z2930 121),(R Z6153 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4358 u91 91) u124 124),Z7477,(R u4 Z341 4)⟩,⟨Z1305,(R Z5008 u103 103),Z1305,Z1305⟩,⟨Z2224,(R (R Z5459 u91 91) u103 103),Z2224,Z2224⟩,⟨(R Z3233 u64 64),Z6714,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4705,(R (R Z7693 u46 46) u94 94),(R u4 Z557 4)⟩,⟨Z1567,Z5106,Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5563 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3536,(R Z6852 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4803 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),(R Z5223 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z5749 u103 103),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,⟨Z3763,(R Z7023 u46 46),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4122 u87 87),Z7260,(R u68 Z173 68)⟩,⟨(R Z1124 u94 94),(R Z4929 u87 87),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5368 u103 103),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2953 57),(R Z6361 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4470 u103 103),Z7567,(R u68 Z379 68)⟩,⟨(R Z1339 u94 94),Z5031,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u48 Z2259 48),(R Z5479 u91 91),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3352,(R Z6738 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z595,(R Z4735 u78 78),(R Z7757 u94 94),Z595⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5144 u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2639,(R (R Z5660 u103 103) u124 124),Z2639,Z2639⟩,⟨Z3586,Z6904,Z3586,Z3586⟩⟩,⟨⟨(R u114 Z899 114),(R Z4824 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u68 Z1860 68),(R (R Z5259 u87 87) u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),Z5782,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3828,Z7080,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R Z7091 u46 46),(R u1 Z11 1)⟩,⟨Z911,(R Z4841 u78 78),Z911,Z911⟩,⟨(R u53 Z1879 53),(R (R Z5266 u87 87) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2810 53),(R Z5787 u124 124),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4146 u103 103),Z7398,(R u1 Z182 1)⟩,⟨Z1130,(R Z4936 u87 87),Z1130,Z1130⟩,⟨(R u121 Z2119 121),Z5373,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u114 Z2980 114) 121),Z6425,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4502 u124 124),Z7582,(R u65 Z415 65)⟩,⟨Z1347,Z5047,Z1347,Z1347⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5486 u91 91),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3373,Z6746,Z3373,Z3373⟩⟩,⟨⟨(R u77 Z641 77),(R Z4741 u78 78),(R Z7783 u46 46),(R u77 Z641 77)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5149,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2648,Z5668,Z2648,Z2648⟩,⟨Z3595,Z6911,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7129 u94 94),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z4863 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1952,(R (R Z5289 u87 87) u124 124),Z1952,Z1952⟩,⟨(R Z2883 u64 64),Z5816,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z249,(R Z4234 u87 87),Z7429,Z249⟩,⟨(R Z1203 u32 32),(R Z4958 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2162 u46 46),Z5410,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3039 121),(R Z6520 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z466,(R Z4550 u103 103),(R Z7633 u94 94),Z466⟩,⟨(R Z1420 u32 32),(R Z5069 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2397 u78 78) u112 112),Z5527,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3427,(R Z6789 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z705,(R Z4764 u78 78),Z705,Z705⟩,⟨(R Z1736 u50 50),Z5188,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2695 114),Z5704,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3672,(R Z6949 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3996 u78 78),Z7191,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4894 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,(R Z5318 u91 91),Z1974,Z1974⟩,⟨(R u57 Z2914 57),(R Z5872 u124 124),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z306,Z4294,Z7455,Z306⟩,⟨(R u121 Z1268 121),Z4992,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,(R Z5444 u91 91),Z2187,Z2187⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6588 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z526,Z4620,(R Z7663 u46 46),Z526⟩,⟨Z1508,(R Z5090 u91 91),Z1508,Z1508⟩,⟨(R u47 Z2415 47),Z5547,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3496,Z6830,Z3496,Z3496⟩⟩,⟨⟨(R u77 Z745 77),(R Z4787 u78 78),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1788,(R (R Z5208 u87 87) u91 91),Z1788,Z1788⟩,⟨(R u53 Z2736 53),(R Z5724 u103 103),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3732,(R Z6996 u94 94),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4088,(R Z7234 u46 46),(R u68 Z162 68)⟩,⟨Z1090,Z4917,Z1090,Z1090⟩,⟨Z2068,(R Z5352 u103 103),Z2068,Z2068⟩,⟨(R u121 Z2937 121),(R Z6220 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4378 u103 103),Z7507,(R u4 Z352 4)⟩,⟨Z1313,Z5016,Z1313,Z1313⟩,⟨(R Z2237 u111 111),(R Z5464 u91 91),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6721 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4720,(R Z7719 u46 46),(R u4 Z566 4)⟩,⟨Z1572,Z5113,Z1572,Z1572⟩,⟨(R u114 Z2601 114),Z5579,(R u114 Z2601 114),(R u114 Z2601 114)⟩,⟨Z3550,(R Z6870 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),(R Z5231 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),Z5756,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3792,Z7044,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7101,(R u1 Z15 1)⟩,⟨Z935,(R Z4847 u78 78),Z935,Z935⟩,⟨(R u117 Z1907 117),(R Z5273 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2820 53),(R Z5793 u124 124),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4174,Z7412,(R u65 Z207 65)⟩,⟨Z1137,(R Z4941 u103 103),Z1137,Z1137⟩,⟨(R u121 Z2126 121),(R Z5379 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3000 57),(R Z6455 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4512,(R Z7591 u94 94),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1358,(R Z5051 u124 124),Z1358,Z1358⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5501 u91 91),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3384,Z6755,Z3384,Z3384⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z4747 u78 78),Z7803,(R (R u77 Z647 77) u78 78)⟩,⟨(R u1 Z1663 1),Z5157,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u113 113),Z5672,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3620,Z6933,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z7135 u94 94),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z4867 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,(R (R Z5304 u87 87) u124 124),Z1959,Z1959⟩,⟨Z2891,Z5833,Z2891,Z2891⟩⟩,⟨⟨Z264,(R (R Z4241 u87 87) u124 124),Z7435,Z264⟩,⟨(R u96 Z1219 96),(R Z4964 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2167,(R Z5415 u124 124),Z2167,Z2167⟩,⟨(R Z3073 u64 64),(R Z6541 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4569,Z7641,(R Z487 u78 78)⟩,⟨Z1447,(R Z5073 u91 91),Z1447,Z1447⟩,⟨(R u48 (R u47 Z2403 47) 48),Z5531,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3452,Z6801,Z3452,Z3452⟩⟩,⟨⟨Z713,(R (R (R Z4769 u78 78) u87 87) u91 91),Z713,Z713⟩,⟨(R u114 Z1741 114),Z5192,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2705 114),(R Z5708 u103 103),(R u114 Z2705 114),(R u114 Z2705 114)⟩,⟨Z3684,Z6964,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4034 u78 78),Z7196,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4899 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z1982 47),(R (R Z5324 u91 91) u124 124),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2920 57),Z6077,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4313 u91 91),Z7462,(R (R Z330 u87 87) u103 103)⟩,⟨(R u121 Z1280 121),(R Z4999 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2194 47),(R Z5450 u91 91),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6653,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4647,(R Z7674 u46 46),(R Z544 u91 91)⟩,⟨Z1518,(R Z5094 u91 91),Z1518,Z1518⟩,⟨(R u47 Z2420 47),Z5554,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3505,(R Z6839 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u48 Z767 48),(R Z4795 u78 78),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1799,(R (R Z5213 u87 87) u91 91),Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R Z5730 u103 103),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3738,Z7003,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4112 u124 124),(R Z7244 u46 46),(R u68 Z166 68)⟩,⟨Z1100,(R Z4921 u87 87),Z1100,Z1100⟩,⟨(R Z2079 u103 103),Z5358,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2944 121),(R Z6312 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4406,Z7520,(R u68 Z366 68)⟩,⟨Z1328,Z5020,Z1328,Z1328⟩,⟨(R Z2241 u111 111),(R (R Z5470 u91 91) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3317,Z6726,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z581 68),(R Z4728 u124 124),(R (R Z7737 u46 46) u94 94),(R u68 Z581 68)⟩,⟨(R u96 Z1582 96),Z5129,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z5583,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3570,Z6888,Z3570,Z3570⟩⟩,⟨⟨Z864,(R (R Z4815 u78 78) u103 103),Z864,Z864⟩,⟨(R u4 Z1838 4),(R (R Z5247 u87 87) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2782 117),Z5760,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3805,Z7070,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z7109,(R u65 Z21 65)⟩,⟨Z942,(R (R Z4851 u78 78) u103 103),Z942,Z942⟩,⟨Z1928,(R Z5277 u87 87),Z1928,Z1928⟩,⟨(R u117 Z2834 117),(R Z5808 u124 124),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4188,Z7418,(R u65 Z214 65)⟩,⟨Z1146,(R Z4949 u124 124),Z1146,Z1146⟩,⟨Z2140,Z5386,Z2140,Z2140⟩,⟨(R u57 Z3010 57),Z6472,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4536 u103 103),Z7599,(R u77 (R u65 Z431 65) 77)⟩,⟨Z1367,(R Z5055 u124 124),Z1367,Z1367⟩,⟨(R u77 Z2328 77),(R Z5505 u91 91),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3412,Z6780,Z3412,Z3412⟩⟩,⟨⟨(R u77 Z651 77),(R Z4752 u78 78),(R Z7833 u46 46),(R u77 Z651 77)⟩,⟨(R u65 Z1694 65),Z5163,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z5678,Z2671,Z2671⟩,⟨Z3637,Z6937,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R Z7141 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4873 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,(R Z5308 u87 87),Z1965,Z1965⟩,⟨Z2897,Z5837,Z2897,Z2897⟩⟩,⟨⟨Z277,(R Z4248 u87 87),Z7442,Z277⟩,⟨Z1224,Z4970,Z1224,Z1224⟩,⟨Z2177,(R (R Z5420 u91 91) u103 103),Z2177,Z2177⟩,⟨(R Z3078 u64 64),(R Z6548 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),Z4582,(R Z7646 u94 94),(R Z492 u78 78)⟩,⟨(R Z1472 u13 13),Z5078,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z5537 u103 103),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3470,Z6812,Z3470,Z3470⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4776 u78 78) u87 87),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1749,(R Z5198 u87 87),Z1749,Z1749⟩,⟨(R u53 Z2724 53),(R (R Z5714 u103 103) u124 124),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3707,(R Z6972 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4044 u78 78),Z7204,(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R Z4903 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2000,Z5330,Z2000,Z2000⟩,⟨(R u57 Z2927 57),Z6140,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4330 u91 91),Z7469,(R u4 Z335 4)⟩,⟨Z1300,(R Z5003 u103 103),Z1300,Z1300⟩,⟨Z2217,(R (R Z5454 u91 91) u103 103),Z2217,Z2217⟩,⟨(R u128 Z3198 128),Z6668,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4701,(R Z7689 u94 94),(R u4 Z551 4)⟩,⟨Z1564,(R Z5101 u91 91),Z1564,Z1564⟩,⟨(R u48 (R u47 Z2463 47) 48),Z5558,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3531,(R (R Z6844 u46 46) u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4799 u78 78) u91 91),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1815,(R (R (R Z5219 u87 87) u91 91) u124 124),Z1815,Z1815⟩,⟨(R u117 Z2749 117),(R Z5745 u103 103),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3760,Z7010,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4118,(R Z7252 u94 94),(R u68 Z170 68)⟩,⟨Z1114,(R (R Z4926 u87 87) u103 103),Z1114,Z1114⟩,⟨Z2083,(R Z5363 u103 103),Z2083,Z2083⟩,⟨(R u57 Z2949 57),Z6328,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4414,(R (R Z7527 u46 46) u94 94),(R u68 Z373 68)⟩,⟨(R Z1336 u94 94),(R Z5026 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u48 Z2247 48),(R Z5476 u91 91),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3337,Z6735,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z589 68),Z4732,(R Z7749 u94 94),(R u68 Z589 68)⟩,⟨(R (R Z1605 u87 87) u91 91),Z5136,(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2623,(R Z5653 u103 103),Z2623,Z2623⟩,⟨Z3581,Z6895,Z3581,Z3581⟩⟩,⟨⟨Z892,(R Z4821 u78 78),Z892,Z892⟩,⟨(R u68 Z1854 68),(R (R Z5255 u87 87) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z5766,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,⟨Z3823,Z7076,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,Z7119,(R u65 Z25 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z4857 u78 78) u103 103),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z1946 u46 46),(R Z5283 u87 87),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2875,Z5812,Z2875,Z2875⟩⟩,⟨⟨Z236,(R Z4206 u87 87),(R Z7424 u94 94),Z236⟩,⟨Z1182,(R Z4954 u91 91),Z1182,Z1182⟩,⟨(R Z2157 u46 46),Z5392,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3014 57),Z6501,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z459,(R (R Z4542 u103 103) u124 124),(R Z7619 u46 46),Z459⟩,⟨Z1404,(R Z5059 u87 87),Z1404,Z1404⟩,⟨Z2380,(R Z5521 u103 103),Z2380,Z2380⟩,⟨Z3420,Z6784,Z3420,Z3420⟩⟩,⟨⟨Z669,(R (R Z4757 u78 78) u103 103),Z669,Z669⟩,⟨Z1712,(R Z5169 u124 124),Z1712,Z1712⟩,⟨Z2683,(R Z5684 u124 124),Z2683,Z2683⟩,⟨Z3644,Z6941,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3984 u78 78) u87 87),(R Z7159 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4879 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1970,(R Z5312 u87 87),Z1970,Z1970⟩,⟨(R u128 Z2903 128),(R Z5866 u124 124),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z301,Z4266,(R Z7447 u94 94),Z301⟩,⟨Z1235,(R Z4976 u124 124),Z1235,Z1235⟩,⟨Z2183,(R (R Z5428 u91 91) u124 124),Z2183,Z2183⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6556 u46 46) u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z515,Z4608,Z7654,Z515⟩,⟨(R Z1495 u94 94),(R Z5085 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 (R u47 Z2411 47) 48),(R Z5541 u103 103),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3489,Z6823,Z3489,Z3489⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4782 u78 78) u87 87),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1760,(R Z5204 u87 87),Z1760,Z1760⟩,⟨(R u53 Z2729 53),(R Z5720 u103 103),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3713,(R Z6978 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4058,(R Z7223 u46 46),(R u4 Z158 4)⟩,⟨Z1076,Z4907,Z1076,Z1076⟩,⟨(R u48 Z2035 48),Z5336,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2931 121),Z6176,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4362 u91 91),(R Z7479 u46 46),(R u4 Z345 4)⟩,⟨Z1308,(R (R Z5009 u103 103) u124 124),Z1308,Z1308⟩,⟨Z2225,(R (R Z5460 u91 91) u103 103),Z2225,Z2225⟩,⟨(R u128 Z3242 128),Z6716,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4706,Z7699,(R u4 Z560 4)⟩,⟨Z1568,Z5107,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5564,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3539,Z6857,Z3539,Z3539⟩⟩,⟨⟨Z833,(R (R Z4804 u78 78) u91 91),Z833,Z833⟩,⟨(R u4 Z1825 4),(R (R Z5224 u87 87) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,(R (R Z5750 u103 103) u124 124),Z2753,Z2753⟩,⟨Z3784,Z7025,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4130 u91 91),(R Z7261 u46 46),(R u68 Z174 68)⟩,⟨Z1125,(R Z4932 u87 87),Z1125,Z1125⟩,⟨(R u57 Z2093 57),(R Z5369 u103 103),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2956 57),Z6377,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z384,Z4474,(R Z7568 u94 94),Z384⟩,⟨(R Z1340 u94 94),Z5032,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u48 Z2261 48),(R Z5480 u91 91),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3353,Z6739,Z3353,Z3353⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4736 u78 78) u91 91),(R (R Z7759 u46 46) u94 94),(R u77 Z637 77)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5145 u103 103) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2644,(R Z5661 u103 103),Z2644,Z2644⟩,⟨Z3589,Z6905,Z3589,Z3589⟩⟩,⟨⟨Z901,(R Z4825 u78 78),Z901,Z901⟩,⟨(R u68 Z1862 68),(R (R Z5260 u87 87) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,(R Z5783 u124 124),Z2806,Z2806⟩,⟨Z3829,Z7083,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3837,Z7095,(R u1 Z12 1)⟩,⟨Z917,(R Z4844 u78 78),Z917,Z917⟩,⟨(R u53 Z1885 53),(R (R Z5267 u87 87) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),Z5788,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z188 1),Z4150,Z7400,(R u1 Z188 1)⟩,⟨Z1132,(R Z4937 u91 91),Z1132,Z1132⟩,⟨(R u121 Z2121 121),Z5374,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z6428,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4506,(R Z7584 u46 46),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1348,(R Z5048 u124 124),Z1348,Z1348⟩,⟨(R Z2290 u112 112),(R Z5487 u91 91),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3375,Z6749,Z3375,Z3375⟩⟩,⟨⟨(R u77 Z644 77),(R Z4742 u78 78),(R Z7787 u46 46),(R u77 Z644 77)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5152,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2649,(R Z5669 u124 124),Z2649,Z2649⟩,⟨Z3596,Z6912,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7131 u94 94),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z4864 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,(R Z5290 u87 87),Z1954,Z1954⟩,⟨(R Z2884 u64 64),(R Z5829 u124 124),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z250,(R Z4236 u87 87),(R Z7430 u46 46),Z250⟩,⟨(R Z1204 u32 32),(R Z4961 u91 91),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2163,Z5411,Z2163,Z2163⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6533 u94 94),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z469,(R Z4552 u103 103),Z7637,Z469⟩,⟨(R u96 Z1431 96),(R (R Z5070 u87 87) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2398 u78 78) u112 112),Z5528,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3428,Z6791,Z3428,Z3428⟩⟩,⟨⟨Z710,(R (R Z4765 u78 78) u124 124),Z710,Z710⟩,⟨(R Z1738 u50 50),Z5189,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2698,(R Z5705 u124 124),Z2698,Z2698⟩,⟨Z3674,Z6953,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4008 u78 78) u103 103),(R Z7192 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4895 u78 78) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,(R Z5319 u91 91),Z1975,Z1975⟩,⟨(R u57 Z2916 57),(R Z5914 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z307,Z4298,Z7456,Z307⟩,⟨(R u121 Z1270 121),Z4993,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,(R Z5445 u91 91),Z2188,Z2188⟩,⟨Z3158,Z6608,Z3158,Z3158⟩⟩,⟨⟨Z532,Z4634,Z7665,Z532⟩,⟨Z1509,(R (R Z5091 u91 91) u103 103),Z1509,Z1509⟩,⟨(R u47 Z2416 47),(R Z5548 u124 124),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3500,Z6831,Z3500,Z3500⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4788 u78 78) u103 103),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1789,(R (R Z5210 u87 87) u91 91),Z1789,Z1789⟩,⟨(R u117 Z2737 117),(R Z5727 u103 103),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3733,(R (R Z6997 u46 46) u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4092,(R Z7238 u94 94),(R u68 Z163 68)⟩,⟨Z1093,(R Z4918 u124 124),Z1093,Z1093⟩,⟨Z2072,Z5353,Z2072,Z2072⟩,⟨(R u121 Z2938 121),Z6304,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4380 u103 103),Z7513,(R u4 Z353 4)⟩,⟨Z1316,Z5017,Z1316,Z1316⟩,⟨(R Z2238 u111 111),(R Z5465 u91 91),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6722,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4722 u124 124),(R Z7723 u46 46),(R u68 Z574 68)⟩,⟨Z1573,Z5114,Z1573,Z1573⟩,⟨(R u114 Z2602 114),Z5580,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3551,Z6872,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4811 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R (R Z5232 u87 87) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),Z5757,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3799,Z7047,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7103 u46 46),(R u1 Z17 1)⟩,⟨Z938,(R Z4848 u78 78),Z938,Z938⟩,⟨(R u117 Z1914 117),(R (R Z5274 u87 87) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2821 53),Z5794,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4178 u124 124),(R Z7413 u94 94),(R u65 Z208 65)⟩,⟨Z1140,Z4942,Z1140,Z1140⟩,⟨(R u121 Z2128 121),Z5380,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3001 57),(R Z6456 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4520 u103 103),(R Z7592 u94 94),(R u65 Z427 65)⟩,⟨Z1363,Z5052,Z1363,Z1363⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5502 u91 91),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3385,Z6758,Z3385,Z3385⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z4748 u78 78) u124 124),Z7806,(R (R u77 Z648 77) u78 78)⟩,⟨(R u1 Z1672 1),Z5160,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u113 113),Z5675,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3632,Z6934,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,Z7138,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z4868 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,(R Z5305 u87 87),Z1961,Z1961⟩,⟨(R u128 Z2893 128),Z5834,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z270,(R (R Z4242 u87 87) u124 124),Z7438,Z270⟩,⟨Z1221,(R Z4965 u91 91),Z1221,Z1221⟩,⟨Z2173,(R Z5416 u124 124),Z2173,Z2173⟩,⟨(R Z3074 u64 64),(R Z6544 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4570,(R Z7643 u94 94),(R Z488 u78 78)⟩,⟨Z1469,Z5074,Z1469,Z1469⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z5532 u103 103),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3454,Z6807,Z3454,Z3454⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4770 u78 78) u87 87),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1743,(R (R Z5193 u87 87) u91 91),Z1743,Z1743⟩,⟨(R Z2717 u124 124),(R Z5709 u103 103),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3691,Z6965,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4036 u78 78),Z7197,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4900 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R Z5325 u91 91),Z1984,Z1984⟩,⟨(R u57 Z2921 57),(R Z6088 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R (R Z4326 u91 91) u103 103),Z7463,(R (R Z332 u87 87) u103 103)⟩,⟨(R Z1282 u91 91),Z5000,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2196 47),(R (R Z5451 u91 91) u124 124),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6656,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4648,Z7676,(R Z545 u91 91)⟩,⟨Z1519,(R Z5097 u91 91),Z1519,Z1519⟩,⟨(R u47 Z2421 47),Z5555,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3527,(R Z6840 u94 94),Z3527,Z3527⟩⟩,⟨⟨(R u48 Z771 48),(R (R Z4796 u78 78) u124 124),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1805,(R (R Z5214 u87 87) u91 91),Z1805,Z1805⟩,⟨(R u117 Z2743 117),(R Z5731 u103 103),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3741,Z7004,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4114,(R Z7248 u94 94),(R u68 Z167 68)⟩,⟨Z1101,(R (R Z4922 u87 87) u91 91),Z1101,Z1101⟩,⟨(R (R Z2080 u103 103) u112 112),Z5359,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z6320,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4408,(R Z7522 u94 94),(R u68 Z367 68)⟩,⟨Z1329,Z5021,Z1329,Z1329⟩,⟨Z2242,(R Z5471 u91 91),Z2242,Z2242⟩,⟨Z3319,(R Z6727 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z583 68),Z4729,(R Z7742 u94 94),(R u68 Z583 68)⟩,⟨(R u96 Z1583 96),Z5130,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z5584 u124 124),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3572,Z6889,Z3572,Z3572⟩⟩,⟨⟨Z885,(R Z4816 u78 78),Z885,Z885⟩,⟨(R u68 Z1848 68),(R Z5249 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2783 117),Z5763,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3806,Z7071,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,Z7112,(R u65 Z22 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4854 u78 78) u103 103),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1931,(R Z5280 u87 87),Z1931,Z1931⟩,⟨(R u117 Z2843 117),Z5809,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4190 u87 87),(R Z7419 u46 46),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1151,Z4950,Z1151,Z1151⟩,⟨Z2145,(R Z5387 u124 124),Z2145,Z2145⟩,⟨(R u57 Z3011 57),Z6473,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z440,(R Z4538 u103 103),Z7600,Z440⟩,⟨Z1394,Z5056,Z1394,Z1394⟩,⟨(R u77 Z2330 77),(R (R Z5506 u91 91) u124 124),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3413,Z6781,Z3413,Z3413⟩⟩,⟨⟨Z663,(R (R Z4753 u78 78) u91 91),Z7835,Z663⟩,⟨(R u65 Z1698 65),Z5164,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z5679,Z2672,Z2672⟩,⟨Z3639,Z6938,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,Z7145,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4874 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,(R Z5309 u87 87),Z1966,Z1966⟩,⟨(R u128 Z2899 128),(R Z5863 u124 124),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4250 u87 87),(R Z7444 u94 94),(R Z279 u78 78)⟩,⟨(R u96 Z1226 96),Z4971,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2178,(R Z5421 u91 91),Z2178,Z2178⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6549 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z493,Z4588,(R Z7647 u94 94),Z493⟩,⟨(R Z1473 u13 13),Z5079,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z5538 u103 103),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3471,Z6813,Z3471,Z3471⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4779 u78 78) u87 87),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u114 Z1750 114),(R Z5199 u87 87),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2725 53),(R Z5715 u103 103),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3708,Z6973,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4048 u78 78),(R Z7205 u94 94),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R Z4904 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,Z5331,Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z6145,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4337 u91 91),Z7474,(R u4 Z339 4)⟩,⟨Z1302,(R Z5004 u103 103),Z1302,Z1302⟩,⟨Z2219,(R (R Z5455 u91 91) u103 103),Z2219,Z2219⟩,⟨(R Z3209 u94 94),(R Z6673 u46 46),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u4 Z554 4),Z4702,(R Z7691 u94 94),(R u4 Z554 4)⟩,⟨Z1565,Z5103,Z1565,Z1565⟩,⟨(R u48 Z2472 48),Z5561,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3533,(R Z6846 u94 94),Z3533,Z3533⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4801 u78 78) u91 91),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1816 u103 103),(R (R Z5220 u87 87) u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2750 117),(R (R Z5747 u103 103) u124 124),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3761,(R Z7018 u46 46),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4119,(R (R Z7253 u46 46) u94 94),(R u68 Z171 68)⟩,⟨Z1121,(R Z4927 u87 87),Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R Z5364 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2950 57),Z6332,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4416,Z7533,(R u68 Z377 68)⟩,⟨(R Z1337 u94 94),Z5027,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u48 Z2248 48),(R Z5477 u91 91),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3341,Z6736,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z590 68),(R Z4733 u78 78),(R Z7754 u94 94),(R u68 Z590 68)⟩,⟨(R u96 Z1637 96),Z5137,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2634,(R Z5654 u103 103),Z2634,Z2634⟩,⟨Z3583,(R Z6897 u46 46),Z3583,Z3583⟩⟩,⟨⟨Z895,(R Z4822 u78 78),Z895,Z895⟩,⟨(R u68 Z1857 68),(R Z5257 u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2787 117),Z5767,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3826,Z7077,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,Z7122,(R u65 Z26 65)⟩,⟨Z970,(R (R Z4858 u78 78) u103 103),Z970,Z970⟩,⟨(R Z1948 u46 46),(R Z5284 u87 87),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2878,Z5813,Z2878,Z2878⟩⟩,⟨⟨Z242,(R (R Z4210 u87 87) u103 103),Z7425,Z242⟩,⟨Z1185,(R (R Z4955 u91 91) u103 103),Z1185,Z1185⟩,⟨(R Z2158 u46 46),Z5393,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3015 57),Z6509,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z461,(R (R Z4544 u103 103) u124 124),Z7621,Z461⟩,⟨Z1410,(R Z5064 u87 87),Z1410,Z1410⟩,⟨Z2382,Z5522,Z2382,Z2382⟩,⟨Z3422,Z6785,Z3422,Z3422⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R Z4758 u78 78),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1723,Z5171,Z1723,Z1723⟩,⟨(R Z2690 u50 50),Z5686,(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3647,(R Z6942 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3992 u78 78) u91 91),(R Z7163 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4880 u78 78) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,(R Z5313 u91 91),Z1971,Z1971⟩,⟨Z2904,(R Z5867 u124 124),Z2904,Z2904⟩⟩,⟨⟨Z302,(R Z4270 u103 103),(R Z7448 u94 94),Z302⟩,⟨(R u57 Z1239 57),Z4977,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2184,(R Z5429 u91 91),Z2184,Z2184⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6561 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z517,(R Z4609 u124 124),Z7655,Z517⟩,⟨Z1505,Z5086,Z1505,Z1505⟩,⟨(R u47 Z2412 47),Z5542,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3491,Z6824,Z3491,Z3491⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z4783 u78 78) u87 87),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1765,(R (R Z5205 u87 87) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2731 53),(R Z5721 u103 103),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3715,(R Z6982 u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4064 u91 91),(R Z7228 u94 94),(R u68 Z159 68)⟩,⟨Z1079,(R Z4910 u103 103),Z1079,Z1079⟩,⟨(R u48 Z2038 48),(R Z5337 u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2933 121),(R Z6193 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4364 u91 91),Z7501,(R u4 Z346 4)⟩,⟨Z1310,(R Z5010 u103 103),Z1310,Z1310⟩,⟨Z2230,(R (R (R Z5461 u91 91) u103 103) u124 124),Z2230,Z2230⟩,⟨(R u128 Z3244 128),Z6717,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4708,Z7700,(R u4 Z561 4)⟩,⟨Z1569,Z5110,Z1569,Z1569⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5565,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3540,Z6858,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4805 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R Z5225 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),(R (R Z5751 u103 103) u124 124),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3786,Z7038,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z175,Z4134,Z7263,Z175⟩,⟨(R Z1126 u94 94),(R Z4933 u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),(R (R Z5370 u103 103) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z6379,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z387,Z4484,(R Z7574 u46 46),Z387⟩,⟨Z1343,(R Z5033 u124 124),Z1343,Z1343⟩,⟨Z2266,(R Z5483 u91 91),Z2266,Z2266⟩,⟨Z3355,Z6740,Z3355,Z3355⟩⟩,⟨⟨(R u77 Z638 77),(R Z4737 u78 78),(R Z7761 u94 94),(R u77 Z638 77)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5146 u103 103),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2645,(R Z5662 u103 103),Z2645,Z2645⟩,⟨Z3591,Z6906,Z3591,Z3591⟩⟩,⟨⟨(R u114 Z903 114),(R (R Z4838 u78 78) u103 103),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u68 Z1863 68),(R (R Z5263 u87 87) u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2807 53),Z5784,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3830,Z7086,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35571 ok35571)
