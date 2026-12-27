import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s30056 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 1144016568389681180) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 9298276032309361573990) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 6936804516513626652694) (lf 1941675) (lf 1941675))) (node (node (lf 1384601) (lf 112159246352412) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 9371864819434403758126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 1022431474957811738) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 990888686185218086) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 136348368306230) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 963872580610506806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297584074776) (lf 16845865020) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436585663037500) (lf 127555966140476) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 33537319477269) (lf 1117018059967332359) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685025441) (lf 9371972912422530613306) (lf 12685025441) (lf 12685025441)) (node (lf 1876069) (lf 81373390077966) (lf 1876069) (lf 1876069)) (lf 3178789))) (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 1035951066443415580) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 1022425976460066828) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 127553416003606) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 139646432673797) (lf 1155085) (lf 1155085)) (node (lf 1369121227842846736) (lf 9298194936729743179822) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564237461) (lf 124809335013408) (lf 14564237461) (lf 14564237461)) (node (lf 2072821) (lf 990906278371524646) (lf 2072821) (lf 2072821))) (node (node (lf 47832447000599) (lf 1035930177937129530) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279119913) (lf 1117010363385823286) (lf 66524279119913) (lf 66524279119913)) (node (lf 23220338762) (lf 124809469624400) (lf 23220338762) (lf 23220338762)) (node (lf 140204511772910) (lf 14765555780) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 999887088542466190) (lf 139647037456496) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13758931139) (lf 9371954907919625748556) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 999895883829346318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424565))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 139646433361948) (lf 11745452195) (lf 11745452195)) (node (lf 14966988999) (lf 124809334865934) (lf 14966988999) (lf 14966988999)) (node (lf 1958119) (lf 14765211674) (lf 1958119) (lf 1958119))) (node (node (lf 1171595) (lf 1116988374160179246) (lf 1171595) (lf 1171595)) (node (lf 12148170899) (lf 8412553066105004310580) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1022413883576811558) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114800375) (lf 107763951239216) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825475609) (lf 1035940073407561804) (lf 3825475609) (lf 3825475609)) (node (lf 11584834534455804051498) (lf 1135033558256894006) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 17114587351) (lf 5903597691702104670220) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 2617548835) (lf 95665028186140) (lf 2617548835) (lf 2617548835)) (node (lf 14430036163) (lf 1117010363386036310) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243881) (lf 118756785979406) (lf 62129454243881) (lf 62129454243881)) (lf 3309885))) (node (node (node (lf 335889) (lf 3441023) (lf 335889) (lf 335889)) (node (lf 12684927117) (lf 1008901980485500974) (lf 12684927117) (lf 12684927117)) (node (lf 1071978770662473870) (lf 124809469132820) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 811091) (lf 108862389141536) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 1116991671687872519) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 9298167918430513791028) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 15235153968) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775325369) (lf 990906279579484216) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1946378259) (lf 1135024762902249558) (lf 1946378259) (lf 1946378259)) (node (lf 68723570810909) (lf 8265105217603160948794) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890961569) (lf 999895883695128588) (lf 123709890961569) (lf 123709890961569)) (lf 3162391)) (node (node (lf 125906229436579) (lf 112155286749212) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 1144037459111051360) (lf 13490512069) (lf 13490512069)) (node (lf 1117020815994978472) (lf 8560136008302017871892) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457357)))) (node (node (node (node (lf 155655) (lf 3473761) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 112157702848540) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 1144050653250650224) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958059) (lf 990895282181341206) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 125351036682245) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 9298122879135705120814) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728707) (lf 124809469181978) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 6936804525309719674918) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 138547525812278) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930775) (lf 102262098051126) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 16846143550) (lf 16711885015) (lf 16711885015)) (node (lf 139104127525053) (lf 122059078811710) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10478020867438799912972) (lf 126452897808486) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12617973920) (lf 9371981919621785370682) (lf 12617973920) (lf 12617973920)) (node (lf 107598678076771388835266596) (lf 84671925010446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 1144037459110920220) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 124809469067276) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 999895884634652698) (lf 1941733) (lf 1941733))) (node (node (lf 9887797112474236461060) (lf 810743599364210734) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879702697) (lf 1144009971320356910) (lf 11879702697) (lf 11879702697)) (node (lf 16443285653) (lf 15235022880) (lf 16443285653) (lf 16443285653)) (node (lf 2007221) (lf 122060555993126) (lf 2007221) (lf 2007221))) (node (node (lf 10256777044238889312262) (lf 1116994971095728186) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11511308765289616048152) (lf 1035951066443415606) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101305037) (lf 124809335472216) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 14765572166) (lf 3162371) (lf 3162371))) (node (node (lf 122056126677134) (lf 1135043454599921784) (lf 122056126677134) (lf 122056126677134)) (node (lf 15369609413) (lf 1144026463994773580) (lf 15369609413) (lf 15369609413)) (node (lf 128108608413863) (lf 990895281644470286) (lf 128108608413863) (lf 128108608413863)) (lf 3522871))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 11879669925) (lf 810743594062610478) (lf 11879669925) (lf 11879669925)) (node (lf 14966988943) (lf 16845488142) (lf 14966988943) (lf 14966988943)) (node (lf 1958063) (lf 90170691190816) (lf 1958063) (lf 1958063))) (node (node (lf 2214731791) (lf 1144009971924451374) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 9297996781644673400884) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713690646) (lf 1022425978204897318) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17114783959) (lf 114361021104176) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780631) (lf 1135019265209892940) (lf 10805780631) (lf 10805780631)) (node (lf 11584834533905444192282) (lf 139646433361974) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 193520556769360) (lf 78074720927756) (lf 193520556769360) (lf 193520556769360)) (lf 3260685)) (node (node (lf 11476983971) (lf 98959670804508) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 9372062999808240975958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 82473304375316) (lf 66528037642313) (lf 66528037642313)) (lf 3178821))) (node (node (node (lf 79791760605869320014184452) (lf 9060139013) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 846773498378748044) (lf 1135002771930923054) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62128917192777) (lf 1022408384944848918) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 14765260832) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 102258474139653) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 9150611980239078457396) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571222) (lf 1022425979412856888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136904835801273) (lf 14899675192) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3959644171) (lf 123154362925152) (lf 3959644171) (lf 3959644171)) (node (lf 16980091067) (lf 9298122885732774887482) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714764448) (lf 103363488743436) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293463)) (node (node (lf 8412526037914533249156) (lf 126450682740764) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399365) (lf 1035953266137808996) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 9932619796) (lf 892971) (lf 892971)) (lf 3490135)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 1008923970718318620) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 1022398488668962828) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056363) (lf 10066837526) (lf 2056363) (lf 2056363))) (node (node (lf 9597722763) (lf 8926396444) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082866342) (lf 9298167915131978907694) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832836819) (lf 1022408385615937568) (lf 14832836819) (lf 14832836819)) (node (lf 8389566565) (lf 846767993571999782) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182728842672787832836) (lf 918836587625283642) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 1008918473160097846) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 15235317828) (lf 136903762043033) (lf 136903762043033)) (node (lf 9335178535360133824700) (lf 14496235582) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805764239) (lf 1135033558861054054) (lf 10805764239) (lf 10805764239)) (node (lf 4765294659) (lf 9298276008120105762874) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 87970459942926) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309863))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 1135032458745249820) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 1022405085873045518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 990895282449776666) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 837765197262700590) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 837768490630168628) (lf 1466419) (lf 1466419)) (node (lf 1098997070428668052) (lf 1022420480512458788) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121147479) (lf 999900284157624368) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 1135009369739460666) (lf 1253401) (lf 1253401)) (node (lf 136901614280873) (lf 1144037459110920246) (lf 136901614280873) (lf 136901614280873)) (node (lf 138553499295948) (lf 15235530972) (lf 138553499295948) (lf 138553499295948)) (node (lf 3416479) (lf 14899871824) (lf 3416479) (lf 3416479))) (node (node (lf 1297089471455658008) (lf 810743593928343580) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12027664485213765386246) (lf 8486511197877514797142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8781695141208057757862) (lf 122055320649742) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309881))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 11476967565) (lf 8264952088618760306734) (lf 11476967565) (lf 11476967565)) (node (lf 16040845511) (lf 738671709393289236) (lf 16040845511) (lf 16040845511)) (node (lf 13577312605488510795824) (lf 96767761055776) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 837768495663366196) (lf 3288473613) (lf 3288473613)) (node (lf 64325524332597) (lf 9371864822732938641460) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804250415303) (lf 1044959919260631078) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 14899609648) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393365) (lf 1008923973201428566) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486450858) (lf 7896125300132025040954) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1585320401054597152) (lf 82472767504396) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260687)) (node (node (lf 55528894308389) (lf 1008905279020367900) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 9150612004428334268512) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915945) (lf 87970862596116) (lf 136904835915945) (lf 136904835915945)) (lf 3293509))) (node (node (node (lf 1646727) (lf 98959536390151) (lf 1646727) (lf 1646727)) (node (lf 1062952877562298508) (lf 8264979110216524578862) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12396716473473078722576) (lf 1022435872735952918) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007219) (lf 999895885305741348) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 117656670355510) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 9371981916323250487348) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 15235219512) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 12616974396) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102264984453258) (lf 1144037459580928096) (lf 102264984453258) (lf 102264984453258)) (node (lf 2072765) (lf 1008908578629353530) (lf 2072765) (lf 2072765)) (node (lf 827491) (lf 107761535320076) (lf 827491) (lf 827491)) (lf 3277083)) (node (node (lf 56628540203047) (lf 139646432886812) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 1117018059967430756) (lf 15638077641) (lf 15638077641)) (node (lf 811083) (lf 14765162516) (lf 811083) (lf 811083)) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1117010363385823260) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301387) (lf 1022407284762116108) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194661) (lf 999917874599100438) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403045515) (lf 136348502523932) (lf 10403045515) (lf 10403045515)) (node (lf 1071952929991475342) (lf 9150611976940543574062) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832836805) (lf 124805307678752) (lf 14832836805) (lf 14832836805)) (node (lf 16712114405) (lf 120957419634726) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147925139) (lf 1026922978682372154) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 1008923970718318646) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 1044959921408114758) (lf 16711885001) (lf 16711885001)) (node (lf 210015244697662) (lf 1818686) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 14966546583) (lf 138547391594608) (lf 14966546583) (lf 14966546583)) (node (lf 8338874188302428700867) (lf 9150548943038434689100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 999890386271125518) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178801))) (node (node (node (lf 303109) (lf 3424627) (lf 303109) (lf 303109)) (node (lf 1433771) (lf 1135033558256893980) (lf 1433771) (lf 1433771)) (node (lf 8707854109071898083468) (lf 1022418280012775438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 1044919782925123610) (lf 8523735143) (lf 8523735143))) (node (node (lf 1215997189231337478) (lf 1026916381478387758) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 3691405347) (lf 1144013269854765108) (lf 3691405347) (lf 3691405347)) (node (lf 48934106587207) (lf 1022435873675477028) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800631) (lf 103365904662576) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893719) (lf 1144016568994218042) (lf 5972893719) (lf 5972893719)) (node (lf 1116994424494424216) (lf 1135032458745249846) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1843423) (lf 1859806) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 1818844) (lf 3178761) (lf 3178761))) (node (node (lf 1319057) (lf 963865983540641820) (lf 1319057) (lf 1319057)) (node (lf 13490512067) (lf 9371954913417183887446) (lf 13490512067) (lf 13490512067)) (node (lf 62129454243941) (lf 990906276760911886) (lf 62129454243941) (lf 62129454243941)) (lf 3473723))) (node (node (node (lf 335879) (lf 3539325) (lf 335879) (lf 335879)) (node (lf 15906250917) (lf 9150395804158429397038) (lf 15906250917) (lf 15906250917)) (node (lf 999913480043151502) (lf 1022420479438716948) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 958515) (lf 103364830920736) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 1026919677798285319) (lf 5436219409) (lf 5436219409)) (node (lf 64325524299797) (lf 9298122882434240004148) (lf 64325524299797) (lf 64325524299797)) (node (lf 122609976631447) (lf 1022431476434206768) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643491687329514818043960) (lf 120958627594296) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14564139161) (lf 117656804786262) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 918836586081779770) (lf 1548349) (lf 1548349)) (node (lf 123710025179345) (lf 7674566187574735667212) (lf 123710025179345) (lf 123710025179345)) (lf 3227925)) (node (node (lf 10773348927599102173188) (lf 1116991671687872540) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7047028805) (lf 9298194964217533874272) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425576) (lf 999895884231999508) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3227975))) (node (node (node (lf 1646725) (lf 9060139036) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 9150422825756193669166) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432081) (lf 15234940950) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 114360215797796) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 126452763508790) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 9298276004821570879540) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769417) (lf 1022435875286089788) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089211) (lf 990910677894496316) (lf 2089211) (lf 2089211))) (node (node (lf 15944730714125) (lf 125353251962980) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216672815) (lf 8486529196882861523002) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 14765096972) (lf 1876195) (lf 1876195)) (lf 3178785)) (node (node (lf 127005338443943) (lf 1026922976333217820) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 9372081021903331885156) (lf 614467) (lf 614467)) (node (lf 1958125) (lf 6936723451720333836310) (lf 1958125) (lf 1958125)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 1035923583082487942) (lf 963882476215304220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663171) (lf 9372063008604333998182) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 990893083158052886) (lf 1958115) (lf 1958115))) (node (node (lf 1646745) (lf 117656804573212) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 8265105211006091182126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 712787) (lf 1022435873004388378) (lf 712787) (lf 712787)) (node (lf 1859763) (lf 999895885439959078) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 138546787041285) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1008908577555300406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900407449987383320) (lf 124808529051710) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 208915598835772) (lf 120959432949822) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 33537319477261) (lf 1135032459349426276) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416589985) (lf 1035930176393625658) (lf 12416589985) (lf 12416589985)) (node (lf 57731139018789) (lf 7305586271203111387150) (lf 57731139018789) (lf 57731139018789)) (lf 3195173))) (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 123152819290140) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 1022431474018287628) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 990879889286758426) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887580933094851559428) (lf 139646903238684) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 9371981913024715604014) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443449493) (lf 124809469231136) (lf 16443449493) (lf 16443449493)) (node (lf 16980549813) (lf 999913477626265638) (lf 16980549813) (lf 16980549813))) (node (node (lf 10256632912558071889926) (lf 102262098051077) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511025036863824265240) (lf 1135024762163740726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 23220338714) (lf 1044959922079203408) (lf 23220338714) (lf 23220338714)) (node (lf 140204511772894) (lf 127556503011396) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 122056529363094) (lf 1135043453861691397) (lf 122056529363094) (lf 122056529363094)) (node (lf 15369543875) (lf 1035940071998275660) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 96766553096206) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522869))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 1135043453861691420) (lf 12550791339) (lf 12550791339)) (node (lf 16040730823) (lf 1044959917650018318) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 14899429402) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433743) (lf 1135002772535476270) (lf 1433743) (lf 1433743)) (node (lf 12550824099) (lf 8486340042399976734772) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 1022418281623388198) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130791) (lf 108863462883376) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959257) (lf 112159112429644) (lf 5972959257) (lf 5972959257)) (node (lf 11584834534455804051482) (lf 1144040757645852726) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 2089183) (lf 6493893502061884063756) (lf 2089183) (lf 2089183)) (lf 3326217)) (node (node (lf 11208532131) (lf 1116988373152940060) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 1135024762163953750) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755017) (lf 14765113358) (lf 66527500755017) (lf 66527500755017)) (lf 3309887))) (node (node (node (lf 598033) (lf 3473791) (lf 598033) (lf 598033)) (node (lf 15906349221) (lf 1026916379263418414) (lf 15906349221) (lf 15906349221)) (node (lf 1712209) (lf 1044959918052671508) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 8560226086891635212320) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 1135006070465789957) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447603) (lf 9371954894725486215220) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116066455) (lf 16845766704) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 999913478834225208) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1946378251) (lf 1026943867054456837) (lf 1946378251) (lf 1946378251)) (node (lf 1423205656064065564) (lf 8486466146488078221370) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 123709890896033) (lf 96766418878476) (lf 123709890896033) (lf 123709890896033)) (lf 3211543)) (node (node (lf 12148088997) (lf 117653515976732) (lf 12148088997) (lf 12148088997)) (node (lf 14027399367) (lf 9298276029010826690656) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 103364025614356) (lf 909421) (lf 909421)) (lf 3244369)))) (node (node (node (node (lf 286727) (lf 3490145) (lf 286727) (lf 286727)) (node (lf 3288670247) (lf 1117004865827602460) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 1144052852273938544) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859787) (lf 103364159832086) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 125353251864604) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 9371909855430677545006) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 1044959918455324698) (lf 1728659) (lf 1728659)) (node (lf 8389599349) (lf 990893084231794726) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 139646903238710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1116994970222805046) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 127558583386174) (lf 14564384921) (lf 14564384921)) (node (lf 1139548161054703836) (lf 120960238354494) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805797015) (lf 1117019159478976517) (lf 10805797015) (lf 10805797015)) (node (lf 12617908384) (lf 1116994970223247418) (lf 12617908384) (lf 12617908384)) (node (lf 130307766132933) (lf 6493974567954688507918) (lf 130307766132933) (lf 130307766132933)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 1035953265466703900) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 1044959917515800588) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 96767358402586) (lf 16980484301) (lf 16980484301))) (node (node (lf 112709673787531) (lf 810743599498428462) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702673) (lf 9298276001523035996206) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854691524) (lf 1022408385884373028) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023543) (lf 14765309990) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 1116994971229945914) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 123152819290166) (lf 12416622761) (lf 12416622761)) (node (lf 16980386013) (lf 124809469689944) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 14899789894) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1144050653720461432) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 9298276018015710412876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 999902480899211278) (lf 135805189808295) (lf 135805189808295)) (lf 3178809))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 12685025451) (lf 6862999539014284247086) (lf 12685025451) (lf 12685025451)) (node (lf 16040730767) (lf 1022399588717477908) (lf 16040730767) (lf 16040730767)) (node (lf 62129454063665) (lf 999890387479085088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473615) (lf 98959670804485) (lf 3288473615) (lf 3288473615)) (node (lf 31339638579221) (lf 9371783757939645825076) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881991) (lf 1022431475763118118) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 999917876343930928) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 1144026463994478597) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 1135043453861691446) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556769312) (lf 7231790286609372577804) (lf 193520556769312) (lf 193520556769312)) (lf 3162383)) (node (node (lf 12013854883) (lf 837768490630152220) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 9372081014206750490710) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 990876590349172756) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195205))) (node (node (node (lf 1187975) (lf 136348368306183) (lf 1187975) (lf 1187975)) (node (lf 1062952877965000868) (lf 1144009971319881774) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62128917192721) (lf 1022418280549646358) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056437) (lf 14899478560) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 102263507337270) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995733) (lf 9371972909123995729972) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076770979996205891734) (lf 1022431476971077688) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521933528) (lf 127555697705016) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10404224881745549475850) (lf 1117015861816655968) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107381) (lf 9371909862027747311674) (lf 12685107381) (lf 12685107381)) (node (lf 1013431976714698912) (lf 120955674804236) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326231)) (node (node (lf 1368103) (lf 7516635164) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 9150621013826612281444) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 107762072190996) (lf 909411) (lf 909411)) (lf 3178841)))) (node (node (node (node (lf 548875) (lf 3359079) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 1026938369496236060) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 1022399588180606988) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1663147) (lf 990906277297782806) (lf 1663147) (lf 1663147))) (node (node (lf 10403029131) (lf 9060614172) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 9371954891426951331886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 1022413883174158368) (lf 14564352197) (lf 14564352197)) (node (lf 8389566517) (lf 990895283255083046) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836929063844724740) (lf 963872583899070522) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 1035940071326974006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 1022431477910601798) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 14899970110) (lf 2089087) (lf 2089087))) (node (node (lf 14966595735) (lf 1144040758250029158) (lf 14966595735) (lf 14966595735)) (node (lf 5570601027) (lf 9372062984415078187066) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229092) (lf 999889286759481358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440943))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144039658134208540) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1022407284896333838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 103364428267546) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 963865986695086126) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 1008905279020384308) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269451923604) (lf 1022424878559035428) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147447) (lf 8560118009296671146032) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910037) (lf 1144016568389681157) (lf 1677910037) (lf 1677910037)) (node (lf 136901614280857) (lf 1035953265466703926) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101321431) (lf 1859804) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 127557308317776) (lf 3514795) (lf 3514795))) (node (node (lf 1297089471455625232) (lf 95661135872028) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12027736542807803314182) (lf 1008923971792142422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076843046387410583718) (lf 9529966606) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 12684976269) (lf 8412526041208705155118) (lf 12684976269) (lf 12684976269)) (node (lf 14966907023) (lf 1022407285298987028) (lf 14966907023) (lf 14966907023)) (node (lf 974965) (lf 999900283083882528) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 918833288956182580) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 8265105214304626065460) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 15235072038) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 127555160834096) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877013) (lf 1008923973335646294) (lf 14563877013) (lf 14563877013)) (node (lf 1126003273486385306) (lf 8265060181606887161914) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123710025212121) (lf 990876589812301836) (lf 123710025212121) (lf 123710025212121)) (lf 3326223)) (node (node (lf 10773132748219717271556) (lf 1026919677798285340) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047028807) (lf 9298185957018279116896) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 7231862348601457147924) (lf 136904835899593) (lf 136904835899593)) (lf 3342661))) (node (node (node (lf 1187973) (lf 98965106622492) (lf 1187973) (lf 1187973)) (node (lf 1062952877964951692) (lf 8412553062806469427246) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 101553901350691461164236816) (lf 124809334931478) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056439) (lf 96768029491236) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 123154228576310) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1116991671688364084) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 124807186726972) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531562716496056) (lf 107764756545596) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888236565) (lf 1144037459715145824) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 9150593969139103825978) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 108861046964236) (lf 843875) (lf 843875)) (lf 3375389)) (node (node (lf 88858040197222780681601030) (lf 918836583665713180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 1144039658134306916) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 14899380244) (lf 811051) (lf 811051)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3539303) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 1135024762163740700) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 1022408384273760268) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 122060555862038) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 138546786828293) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 9371972905825460846638) (lf 1450033) (lf 1450033)) (node (lf 16443482329) (lf 1022425977802244128) (lf 16443482329) (lf 16443482329)) (node (lf 2040053) (lf 122056931262502) (lf 2040053) (lf 2040053))) (node (node (lf 12147957909) (lf 1035930175722176517) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136309) (lf 1026938369496236086) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711884953) (lf 15235334214) (lf 16711884953) (lf 16711884953)) (node (lf 210015244632126) (lf 15570108478) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14966546575) (lf 138547525812336) (lf 14966546575) (lf 14966546575)) (node (lf 1613893) (lf 9371909871923351961676) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 91268994875406) (lf 1892455) (lf 1892455)) (lf 3211569))) (node (node (node (lf 565253) (lf 3506547) (lf 565253) (lf 565253)) (node (lf 1400995) (lf 1144040757645852700) (lf 1400995) (lf 1400995)) (node (lf 14027415751) (lf 1022425976594284558) (lf 14027415751) (lf 14027415751)) (node (lf 7449927727) (lf 10335272986) (lf 7449927727) (lf 7449927727))) (node (node (lf 1215997189164187654) (lf 1035923580733145134) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 3691405331) (lf 7527109350565335220276) (lf 3691405331) (lf 3691405331)) (node (lf 48934106587159) (lf 124809469263908) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798679) (lf 120958090723376) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797333) (lf 963882479369502796) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 1144039658134208566) (lf 1531963) (lf 1531963)) (node (lf 17114603743) (lf 2056414) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 15571058792) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 1008901980485435420) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497987) (lf 9371972927815693402198) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500755045) (lf 999913476015652878) (lf 66527500755045) (lf 66527500755045)) (lf 3506491))) (node (node (node (lf 598023) (lf 3359103) (lf 598023) (lf 598023)) (node (lf 12685025421) (lf 9371756733043346669614) (lf 12685025421) (lf 12685025421)) (node (lf 1071971074081079438) (lf 1022425976996937748) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 974947) (lf 120957016981536) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 1035926879268028468) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 9371909858729212428340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 124809335144496) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543862660726840) (lf 122058139222072) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822190145161576596) (lf 1117010364258517078) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064504349) (lf 9150503897146556252218) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025179297) (lf 990879888347234316) (lf 123710025179297) (lf 123710025179297)) (lf 3277077)) (node (node (lf 11342749859) (lf 1135006070465789980) (lf 11342749859) (lf 11342749859)) (node (lf 5973352521) (lf 9371981940512506298464) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 96766955749396) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260743))) (node (node (node (lf 1253521) (lf 102258473926661) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 9297996778346138517550) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 1022405086678351898) (lf 15101206729) (lf 15101206729)) (node (lf 2056419) (lf 14765293604) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 126452897726518) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 9372062981116543303732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769369) (lf 124809469460540) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056379) (lf 118759872987196) (lf 2056379) (lf 2056379))) (node (node (lf 33537051025429) (lf 125353386180708) (lf 33537051025429) (lf 33537051025429)) (node (lf 1432179320012849198) (lf 1026922977138868282) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1892579) (lf 14899314700) (lf 1892579) (lf 1892579)) (lf 3211553)) (node (node (lf 127005338427555) (lf 102262098051100) (lf 127005338427555) (lf 127005338427555)) (node (lf 614411) (lf 1117019159479058534) (lf 614411) (lf 614411)) (node (lf 1941731) (lf 990883187553255446) (lf 1941731) (lf 1941731)) (lf 3473755))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 1008918473160097820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663115) (lf 9372081023002843512934) (lf 1663115) (lf 1663115)) (node (lf 2056431) (lf 101165136543766) (lf 2056431) (lf 2056431))) (node (node (lf 1646761) (lf 123151744991239) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 963865985285799982) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 680003) (lf 124809334964250) (lf 680003) (lf 680003)) (node (lf 1728691) (lf 8560081975002093977638) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 138547391594550) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796951) (lf 1026922976333217846) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272279) (lf 16846127166) (lf 15101272279) (lf 15101272279)) (node (lf 208915598770236) (lf 122058944577598) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 33537050976269) (lf 1144039658604183652) (lf 33537050976269) (lf 33537050976269)) (node (lf 103366442483872) (lf 9150620990736868098106) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076773038304280644) (lf 82472901722126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227941))) (node (node (node (lf 1335431) (lf 3457387) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 1117015860944044060) (lf 11879653541) (lf 11879653541)) (node (lf 130306960662733) (lf 1022435872064864268) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980484325) (lf 87971265249306) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000833945388945089052676) (lf 139646432673799) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369155862660448272) (lf 1116988373153480750) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14832672917) (lf 1044959918857977888) (lf 14832672917) (lf 14832672917)) (node (lf 2007269) (lf 999917875672842278) (lf 2007269) (lf 2007269))) (node (node (lf 10256777027746147745798) (lf 102263507779642) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94300641405253634983526424) (lf 1144031961552699446) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 23220273178) (lf 13959454800) (lf 23220273178) (lf 23220273178)) (node (lf 140204511707358) (lf 114362497499206) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 122056529363086) (lf 1135043454465704056) (lf 122056529363086) (lf 122056529363086)) (node (lf 13758963909) (lf 9371981929517390020684) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 999900281875922958) (lf 131407277777095) (lf 131407277777095)) (lf 3424567))) (node (node (node (lf 122887) (lf 3424633) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 1144050653250650140) (lf 12550758563) (lf 12550758563)) (node (lf 14027382927) (lf 9530269710) (lf 14027382927) (lf 14027382927)) (node (lf 2089199) (lf 127553684439066) (lf 2089199) (lf 2089199))) (node (node (lf 1187857) (lf 1135002772669693998) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 837768494254080052) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788950) (lf 1022420480646676518) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130775) (lf 990906279042613296) (lf 16712130775) (lf 16712130775))) (node (node (lf 5973155865) (lf 1117004866700378188) (lf 5973155865) (lf 5973155865)) (node (lf 11584834534455803985946) (lf 136347495825462) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1843297) (lf 7674485122781442850828) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 11476967587) (lf 1135002771930857500) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1144031961552912470) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 14899331086) (lf 66528037642341) (lf 66528037642341)) (lf 3350935))) (node (node (node (lf 335897) (lf 3506559) (lf 335897) (lf 335897)) (node (lf 15906152589) (lf 95665028251694) (lf 15906152589) (lf 15906152589)) (node (lf 62128917192781) (lf 15234924564) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 114359947362336) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 1135006071070359604) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 8486529193584326639668) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 1022420481854636088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238713) (lf 999917876880801848) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959660571) (lf 1026943869403299936) (lf 3959660571) (lf 3959660571)) (node (lf 12685107381) (lf 963872582355566650) (lf 12685107381) (lf 12685107381)) (node (lf 123709622460577) (lf 101164465455116) (lf 123709622460577) (lf 123709622460577)) (lf 3227927)) (node (node (lf 15369314469) (lf 123151745204252) (lf 15369314469) (lf 15369314469)) (node (lf 14564270279) (lf 9372063005305799114848) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 120956211675156) (lf 893027) (lf 893027)) (lf 3342673)))) (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 3825541159) (lf 1135019264605519900) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 9372081032898448162936) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 120956345892886) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 125353386082332) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 1008901981559586862) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 15234973722) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 8560118003799113007142) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220629) (lf 139647037456438) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 1135009369000722486) (lf 65424767508503) (lf 65424767508503)) (node (lf 136904298930391) (lf 1859646) (lf 136904298930391) (lf 136904298930391)) (node (lf 1139548161054703804) (lf 13959299134) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805797007) (lf 1117019160351539302) (lf 10805797007) (lf 10805797007)) (node (lf 12349472928) (lf 1135009369001164858) (lf 12349472928) (lf 12349472928)) (node (lf 134705812644005) (lf 7674566188674247294990) (lf 134705812644005) (lf 134705812644005)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 125351842578460) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 15234859020) (lf 130306960629901) (lf 130306960629901)) (node (lf 2072813) (lf 101165404979226) (lf 2072813) (lf 2072813))) (node (node (lf 13758472331) (lf 95666571755566) (lf 13758472331) (lf 13758472331)) (node (lf 1450153) (lf 9372062977818008420398) (lf 1450153) (lf 1450153)) (node (lf 990910679371776148) (lf 1022413883442593828) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523817079) (lf 14899527718) (lf 8523817079) (lf 8523817079))) (node (node (lf 14429642899) (lf 1135009369000722437) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 1117015860944044086) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 1044959922616074328) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260675) (lf 127556637229126) (lf 3260675) (lf 3260675))) (node (node (lf 1297054836503805968) (lf 1144052852743716988) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 103363622961166) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211577))) (node (node (node (lf 1171591) (lf 3375485) (lf 1171591) (lf 1171591)) (node (lf 11879669901) (lf 7527082325669036064814) (lf 11879669901) (lf 11879669901)) (node (lf 14966939847) (lf 1022401787740766228) (lf 14966939847) (lf 14966939847)) (node (lf 13577312605488510992464) (lf 7674638256163890004000) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 98964972421172) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 7896125296833490157620) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 1022435873809694758) (lf 135804653084887) (lf 135804653084887)) (node (lf 1144050661371723990) (lf 118759067680816) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14563877015) (lf 1144026464464650316) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648923) (lf 1144050653250650166) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520556703776) (lf 990873291277369356) (lf 193520556703776) (lf 193520556703776)) (lf 3211535)) (node (node (lf 8338730055520019054755) (lf 918833285130780700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 8486529217773582450784) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 84672327663636) (lf 136904835916005) (lf 136904835916005)) (lf 3227973))) (node (node (node (lf 1253511) (lf 95666571690012) (lf 1253511) (lf 1253511)) (node (lf 1062946280492531852) (lf 7527109347266800336942) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12396644407632368042000) (lf 1022425977131155478) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007267) (lf 127554087092256) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 102258474139655) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 1035926877858742324) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 1022435875017654328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521933496) (lf 120958896029756) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627475) (lf 1117015861950873696) (lf 12550627475) (lf 12550627475)) (node (lf 1548469) (lf 8412724206189379584058) (lf 1548469) (lf 1548469)) (node (lf 1013431976446263456) (lf 122055186432012) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162395)) (node (node (lf 56628003282983) (lf 136347495350300) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012101) (lf 9298194966416557129828) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 108861583835156) (lf 909387) (lf 909387)) (lf 3211609)))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 1035945568885194780) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 1022401787203895308) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224444023323630321834) (lf 999913476552523798) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476770955) (lf 136348368306204) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082866318) (lf 8486529190285791756334) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14564352149) (lf 1022418281220735008) (lf 14564352149) (lf 14564352149)) (node (lf 7852564533) (lf 8560136018197622521894) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836931263069331460) (lf 1008908580172857402) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93696104730989123407855638) (lf 1135019264605519926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 1022435875957178438) (lf 16711950553) (lf 16711950553)) (node (lf 210015244697710) (lf 127558113624126) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14966595727) (lf 136348368306288) (lf 14966595727) (lf 14966595727)) (node (lf 13356277955) (lf 9372080998813587701818) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 90169483231246) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457327))) (node (node (node (lf 106501) (lf 3359091) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 126451354222620) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 1022408384407977998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 120956614328346) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 1008901982968873006) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 98963563135028) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269854576788) (lf 1022425978070679588) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8523800679) (lf 101166881374256) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 1144016568860000314) (lf 2214797335) (lf 2214797335)) (node (lf 16711622825) (lf 125351842578486) (lf 16711622825) (lf 16711622825)) (node (lf 15101321431) (lf 2056412) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 14765719640) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164750401552) (lf 837765192095219740) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217821732469624815622) (lf 9150593984532266614870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 107761669537806) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803))) (node (node (node (lf 139271) (lf 3473789) (lf 139271) (lf 139271)) (node (lf 12685025445) (lf 8486313017503677579310) (lf 12685025445) (lf 12685025445)) (node (lf 16040648847) (lf 1022408384810631188) (lf 16040648847) (lf 16040648847)) (node (lf 958563) (lf 101165807632416) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 963869285229969460) (lf 3288604689) (lf 3288604689)) (node (lf 64325255864341) (lf 963869283820683316) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415255) (lf 1022418282294476848) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164280) (lf 846777889176649784) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416458905) (lf 1035945571099918422) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 8412634134196832010298) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025212113) (lf 84671790792716) (lf 123710025212113) (lf 123710025212113)) (lf 3178773)) (node (node (lf 10773348921001831055364) (lf 1035926877187244060) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416069) (lf 9371972933313251541088) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899561) (lf 90169885884436) (lf 136904835899561) (lf 136904835899561)) (lf 3162439))) (node (node (node (lf 1253509) (lf 3624108037) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 8486340039101441851438) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 124809469149206) (lf 14027432137) (lf 14027432137)) (node (lf 2023651) (lf 103365099356196) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 123154362794038) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 1135006070466281524) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 1022425979681292348) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121530463204868280) (lf 108864268189756) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18143888236557) (lf 1035953267547095140) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 9298167921729048674362) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 114358605185036) (lf 811075) (lf 811075)) (lf 3440925)) (node (node (lf 88859811084653856798556166) (lf 963872580610506780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996995) (lf 9298276031209849946212) (lf 5167996995) (lf 5167996995)) (node (lf 614443) (lf 127553281785876) (lf 614443) (lf 614443)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 1144031961552699420) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849485) (lf 1022418279878557708) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194637) (lf 14765178902) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 138546786828295) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688745) (lf 1035923579323858990) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832836757) (lf 1022431475360464928) (lf 14832836757) (lf 14832836757)) (node (lf 16712114357) (lf 11140579366) (lf 16712114357) (lf 16712114357))) (node (node (lf 810731505810817156) (lf 1035930177802911802) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136297) (lf 1035945568885194806) (lf 66524279136297) (lf 66524279136297)) (node (lf 9150593986187843141784) (lf 1022435876628267088) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884563640382) (lf 108864805060676) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14966513807) (lf 139646903238768) (lf 14966513807) (lf 14966513807)) (node (lf 11953832472922519257092) (lf 1008918474234003532) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 7674638246268285353998) (lf 57731273252903) (lf 57731273252903)) (lf 3244337))) (node (node (node (lf 1155205) (lf 3539315) (lf 1155205) (lf 1155205)) (node (lf 1532075) (lf 136347495825436) (lf 1532075) (lf 1532075)) (node (lf 14966989003) (lf 1022431474152505358) (lf 14966989003) (lf 14966989003)) (node (lf 8523735087) (lf 114359544709146) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745239183) (lf 95666438012974) (lf 11745239183) (lf 11745239183)) (node (lf 12550840499) (lf 7896044232040197341236) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 1044959919126413348) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 122057602351152) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410069) (lf 1026932871938015237) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 126451354222646) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587351) (lf 15571116136) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 15571075176) (lf 3227913) (lf 3227913))) (node (node (lf 1843361) (lf 1026916379263352860) (lf 1843361) (lf 1843361)) (node (lf 14430052551) (lf 1035945569556414550) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642343) (lf 114358739402766) (lf 66528037642343) (lf 66528037642343)) (lf 3522875))) (node (node (node (lf 139269) (lf 3383707) (lf 139269) (lf 139269)) (node (lf 15906349233) (lf 918829986595913774) (lf 15906349233) (lf 15906349233)) (node (lf 1071978771065159822) (lf 1022431474555158548) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 974931) (lf 10737926176) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 98964972896308) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 1008905280094470196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 124809469362224) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456473) (lf 12348538936) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 1135024762163740677) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9298077849736501100602) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025113761) (lf 87970325725196) (lf 123710025113761) (lf 123710025113761)) (lf 3293461)) (node (node (lf 12148056227) (lf 1144013269854748700) (lf 12148056227) (lf 12148056227)) (node (lf 7047094345) (lf 1117015860944175200) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 101165002326036) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293511))) (node (node (node (lf 1384593) (lf 102263641554972) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 9371783754641110941742) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206673) (lf 1022418280818081818) (lf 15101206673) (lf 15101206673)) (node (lf 2056403) (lf 14899511332) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 8926396470) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 9372080995515052818484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438467608) (lf 1044959920737026108) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 14765490236) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 1117018059967332357) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685090993) (lf 9150611983537613340730) (lf 12685090993) (lf 12685090993)) (node (lf 1859779) (lf 127552744914956) (lf 1859779) (lf 1859779)) (lf 3244321)) (node (node (lf 783718705347707014) (lf 1116994970222805020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679563) (lf 1135033558256975974) (lf 1679563) (lf 1679563)) (node (lf 2056429) (lf 91269531746326) (lf 2056429) (lf 2056429)) (lf 3490139))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1026932871938015260) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1135043453861691504) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 846759197478977558) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 123154362794012) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 9150548926545760272430) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761491) (lf 138003474497562) (lf 1761491) (lf 1761491)) (node (lf 9224480056518695862450) (lf 96768163708966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 138546787041287) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930791) (lf 1035930175722176566) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 15235530814) (lf 14564384969) (lf 14564384969)) (node (lf 1711436585663037500) (lf 120959567183934) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10478020865789331144716) (lf 1144039658738401380) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12617973936) (lf 9298194943326812946490) (lf 12617973936) (lf 12617973936)) (node (lf 107598678076773038304280612) (lf 999883789201260558) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260709))) (node (node (node (lf 1204363) (lf 3539307) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 1135030259721961500) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 124809334849548) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 91269800181786) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797105876965343236) (lf 139647037456412) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450159) (lf 1135002771931398190) (lf 1450159) (lf 1450159)) (node (lf 16443482261) (lf 10738229280) (lf 16443482261) (lf 16443482261)) (node (lf 16443547829) (lf 118758396592166) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517546404981246148614) (lf 102263641997370) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511308765289750265880) (lf 1026943867054456886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 190221015138330) (lf 15235416144) (lf 190221015138330) (lf 190221015138330)) (node (lf 1148555360443678942) (lf 122060556255302) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122056529330318) (lf 1135043453861691399) (lf 122056529330318) (lf 122056529330318)) (node (lf 125907840344261) (lf 1117004865827897420) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288167) (lf 101164599672846) (lf 135805324288167) (lf 135805324288167)) (lf 3473719))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 1144052852273938460) (lf 12550758539) (lf 12550758539)) (node (lf 16040845521) (lf 15234875406) (lf 16040845521) (lf 16040845521)) (node (lf 17114718383) (lf 6493992592248802672672) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973581) (lf 1144009971790233646) (lf 1140973581) (lf 1140973581)) (node (lf 837768498751226002) (lf 9150422829054728552500) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511405016791359471638) (lf 124805710331942) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783975) (lf 999913478297354288) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 1135019264605519877) (lf 10268893333) (lf 10268893333)) (node (lf 11584825526706189451290) (lf 138546787516470) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332287299617) (lf 999877191997177868) (lf 53332287299617) (lf 53332287299617)) (lf 3244301)) (node (node (lf 12013838499) (lf 1144009971319816220) (lf 12013838499) (lf 12013838499)) (node (lf 15503909063) (lf 9298276023513268551766) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227529) (lf 127552879132686) (lf 62129454227529) (lf 62129454227529)) (lf 3547567))) (node (node (node (lf 598057) (lf 3539327) (lf 598057) (lf 598057)) (node (lf 15906349197) (lf 1116988373153005614) (lf 15906349197) (lf 15906349197)) (node (lf 62127843418129) (lf 1022405086409916438) (lf 62127843418129) (lf 62127843418129)) (node (lf 13651122103079349665842) (lf 118757993938976) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14026940557) (lf 1144013270325116980) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 1026919678603984948) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 124806918291512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 14765457464) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959644179) (lf 1035951068658057312) (lf 3959644179) (lf 3959644179)) (node (lf 1548475) (lf 9150548933142830039098) (lf 1548475) (lf 1548475)) (node (lf 8302034753247350751392) (lf 990895281510252556) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277079)) (node (node (lf 15369412773) (lf 125351036895260) (lf 15369412773) (lf 15369412773)) (node (lf 15638012103) (lf 9372081019704308629600) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 122055723302932) (lf 893003) (lf 893003)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 1144026463994478620) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 1022395190134030348) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056395) (lf 122055857520662) (lf 2056395) (lf 2056395))) (node (node (lf 1812062219) (lf 126452897726492) (lf 1812062219) (lf 1812062219)) (node (lf 792729753094504590) (lf 9150593962542034059310) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14430134419) (lf 1022407286104293408) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 101166210285606) (lf 8121131061) (lf 8121131061))) (node (node (lf 83417800140907063963435012) (lf 918836587491065914) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307680295) (lf 1144016568389681206) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762043081) (lf 2056254) (lf 136903762043081) (lf 136903762043081)) (node (lf 1139548160517701820) (lf 120960775290942) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14966595739) (lf 1117019159478976519) (lf 14966595739) (lf 14966595739)) (node (lf 103366442483872) (lf 1144016568390123578) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108474179749) (lf 999887087736193038) (lf 128108474179749) (lf 128108474179749)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 1117018059967332380) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 1022399588314824718) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941709) (lf 846761396502233114) (lf 1941709) (lf 1941709))) (node (node (lf 13758505101) (lf 837765197128482862) (lf 13758505101) (lf 13758505101)) (node (lf 1450129) (lf 9372080992216517935150) (lf 1450129) (lf 1450129)) (node (lf 1098999269854691476) (lf 1022418281489170468) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147495) (lf 127554489745446) (lf 8121147495) (lf 8121147495))) (node (node (lf 963853893275631750) (lf 1135009369605242938) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622837) (lf 1135030259721961526) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 15235481688) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 14765654096) (lf 3293443) (lf 3293443))) (node (node (lf 10625756950164750401552) (lf 1144052852877934716) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687899719) (lf 9372081008709192351820) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 120955809021966) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277113))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 12684976293) (lf 7896017207143898185774) (lf 12684976293) (lf 12684976293)) (node (lf 13624729743) (lf 1022405086275698708) (lf 13624729743) (lf 13624729743)) (node (lf 13577312605488510992432) (lf 999895885037305888) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 837768490630152197) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 918833287546896436) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 124809469280294) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 14765391920) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 1144026463994478599) (lf 10805780629) (lf 10805780629)) (node (lf 103916399583387) (lf 1144052852273938486) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401054597152) (lf 81373255860236) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244303)) (node (node (lf 1351717) (lf 963869282075574300) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1026943867859796064) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 990879888884105236) (lf 136904835915977) (lf 136904835915977)) (lf 3260741))) (node (node (node (lf 1384583) (lf 98959536390149) (lf 1384583) (lf 1384583)) (node (lf 1062952877965000844) (lf 7896044228741662457902) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12396716465226405969936) (lf 1022431474689376278) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007251) (lf 91270471270436) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252850316) (lf 102263641554998) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447589) (lf 9150620987438333214772) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1044959920468590648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521802424) (lf 1044938474622795836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12550627467) (lf 1135030260460388448) (lf 12550627467) (lf 12550627467)) (node (lf 16980091061) (lf 8486511182484352008250) (lf 16980091061) (lf 16980091061)) (node (lf 1013430876934635680) (lf 9395748876) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195163)) (node (node (lf 56628540153895) (lf 138546787041308) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335817) (lf 9371981942711529554020) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 114359142055956) (lf 909355) (lf 909355)) (lf 3227993)))) (node (node (node (node (lf 548883) (lf 3424615) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 117655261069340) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531337228) (lf 1022405085738827788) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941613) (lf 114359276273686) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 136347495137287) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082833550) (lf 1026916380069101614) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832787605) (lf 1022420480244023328) (lf 14832787605) (lf 14832787605)) (node (lf 16980582645) (lf 103365233573926) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876947) (lf 1026922978548154426) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730988573316399126) (lf 1144026463994478646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272217) (lf 124809469542470) (lf 15101272217) (lf 15101272217)) (node (lf 1720444884563640382) (lf 1802302) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403111055) (lf 136348502524016) (lf 10403111055) (lf 10403111055)) (node (lf 14161600707) (lf 963882477960216652) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 990883187016384526) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522863))) (node (node (node (lf 172037) (lf 3391859) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 1117019159478976540) (lf 3959775267) (lf 3959775267)) (node (lf 8707854107422429315212) (lf 1022413881966198798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 122056125956122) (lf 7584210991) (lf 7584210991))) (node (node (lf 1215980696489771014) (lf 1008901983103090734) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3959873587) (lf 1135006070465806388) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1022431475628900388) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 999902483180912688) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410071) (lf 1144016568389681159) (lf 3825410071) (lf 3825410071)) (node (lf 16711622809) (lf 1117018059967332406) (lf 16711622809) (lf 16711622809)) (node (lf 17114603743) (lf 127558584352872) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 14899937368) (lf 3383707) (lf 3383707))) (node (node (lf 1319065) (lf 918829986595848220) (lf 1319065) (lf 1319065)) (node (lf 12027736550504451858438) (lf 9298167937122211463254) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1908841) (lf 108861181181966) (lf 1908841) (lf 1908841)) (lf 3440955))) (node (node (node (lf 204807) (lf 3506557) (lf 204807) (lf 204807)) (node (lf 11879620749) (lf 810743597954924590) (lf 11879620749) (lf 11879620749)) (node (lf 1071978771065159878) (lf 1022418280415428628) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 958547) (lf 990895282852429856) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 1026919680013271092) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 9150548929844295155764) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 1022425978875985968) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466033208) (lf 103366441533496) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563942553) (lf 117656670568534) (lf 14563942553) (lf 14563942553)) (node (lf 1126002723126591642) (lf 8486421110491804434490) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025212065) (lf 6493974566855176880140) (lf 123710025212065) (lf 123710025212065)) (lf 3195157)) (node (node (lf 88255274414891845003001860) (lf 98963563118620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 9150621011627589025888) (lf 5973286981) (lf 5973286981)) (node (lf 1117020816129425608) (lf 91269397528596) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211591))) (node (node (node (lf 1384581) (lf 3624108039) (lf 1384581) (lf 1384581)) (node (lf 34637904994347) (lf 837765195719196718) (lf 34637904994347) (lf 34637904994347)) (node (lf 15101206733) (lf 1044959918186889238) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 11006361636) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 125353251864630) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 1144013269855240244) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348761) (lf 1022431477239513148) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072827) (lf 114361826410556) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477275) (lf 1035953267681312868) (lf 33537319477275) (lf 33537319477275)) (node (lf 69823216705583) (lf 9371954898024021098554) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 118756651761676) (lf 811043) (lf 811043)) (lf 3522845)) (node (node (lf 88859811120682653817520134) (lf 1008908577555300380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 630859) (lf 9372063007504822370404) (lf 630859) (lf 630859)) (node (lf 13355938164704931299370) (lf 999887088273063958) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 1026943867054456860) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301381) (lf 1022420478901846028) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 14899396630) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 138547525812252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 9150620984139798331438) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443449541) (lf 1022435873407041568) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 108862791794726) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 1035930175722176519) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 117655261069366) (lf 66524279136281) (lf 66524279136281)) (node (lf 5570650139) (lf 124809335406672) (lf 5570650139) (lf 5570650139)) (node (lf 1148555360443678942) (lf 114362363281476) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 87971266216078) (lf 139646433361927) (lf 87971266216078) (lf 87971266216078)) (node (lf 97926681079912863791333380) (lf 9150593979034708475980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 990888684574605326) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309873))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 1400971) (lf 138546787516444) (lf 1400971) (lf 1400971)) (node (lf 14027415695) (lf 1022435872199081998) (lf 14027415695) (lf 14027415695)) (node (lf 17114718439) (lf 118757591285786) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187983) (lf 1116988374025961518) (lf 1187983) (lf 1187983)) (node (lf 12148170915) (lf 8264979113515059462196) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 15235055652) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 11811668016) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893717) (lf 1026932874152804428) (lf 5972893717) (lf 5972893717)) (node (lf 33539064422427) (lf 1117019159478976566) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827031) (lf 16846225512) (lf 1827031) (lf 1827031)) (lf 3260681)) (node (node (lf 1335331) (lf 1035923578652311580) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 9298194958719975735382) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 999917874062229518) (lf 62129454243913) (lf 62129454243913)) (lf 3244349))) (node (node (node (lf 204817) (lf 3408255) (lf 204817) (lf 204817)) (node (lf 15906250893) (lf 963865983540707374) (lf 15906250893) (lf 15906250893)) (node (lf 1071978771065127054) (lf 1022435872601735188) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 974899) (lf 107762877497376) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 1116991672560844852) (lf 11879456911) (lf 11879456911)) (node (lf 93091568007182266614972436) (lf 9150593965840568942644) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976533143) (lf 1044959919931719728) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456441) (lf 107764488110136) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 32437539397651) (lf 1135024762768031830) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570860061) (lf 9371864826031473524794) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961617) (lf 7231862344203410636812) (lf 123709890961617) (lf 123709890961617)) (lf 3326229)) (node (node (lf 15369281699) (lf 102258474139676) (lf 15369281699) (lf 15369281699)) (node (lf 7047159881) (lf 1135030259722092640) (lf 7047159881) (lf 7047159881)) (node (lf 1117020816129196200) (lf 990895282047123476) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342663))) (node (node (node (lf 1646737) (lf 112159112134684) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 7896125293534955274286) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229187940496) (lf 1022420479841370138) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056371) (lf 6789194543922755797030) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 9060614198) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 918836583665713206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900403601495359512) (lf 15235252284) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 208915598835820) (lf 14899707964) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 18143888187405) (lf 1117018060839911524) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685090977) (lf 9298185936127558189114) (lf 12685090977) (lf 12685090977)) (node (lf 1859747) (lf 999880490666328078) (lf 1859747) (lf 1859747)) (lf 3277089)) (node (node (lf 8486285992611741450374) (lf 1135009369000722460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 1144040757645934694) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 96767089967126) (lf 1941707) (lf 1941707)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p30056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e642388390ccd1fbe41f87eea0e31de43a5c8490e9541be3f7906d907e1df2835c8190f7141a61b98b4ea0cf212c3a2506582ae418e0748086a0c30dd482fc37714d141761f786eaa0b71e0c39d50598a061cfe034873f0fe1415682a873c88e70f6c0a185470a0611cc82bc7ef20ab20fc3f14987809a0a623c2c83f0f0926164c28987010d414e0708086a0a3056404347fd8d6e120c29187fd101a1eec43283450e3b17bc38e44b58422074a256c4ad0cde12d2827c2c505863fca7c0c6f91f011ef63de87c70ffd413637c86c70c7e1c82825c37520213f1e37b8fc686a30d4439047e7908e1f9a410c6350d6e2082824c5d71e79411e07680869eff05947bf50458f8e1ef2821c2a7052120664198818a08314ec3924fcb86ea3f2a42dc85b0f66197e38b865f068140fe7ba884ca07b2144402503b8d6a18e438a4feb90163faa81cc671058612ac1d08032a06f0fb404350358a0a12aa819c4830a411db6424876ca0631dfc817c73f00d140b611485de8f6320043d8502b89061312814c6351ff1409e39b871486a319e41a850258c6a1c52811c15d167920962958f388fef20942fb471f8d921c7a398c731109d1cde42d885f0e6e1cc442687f71f9b3f34810c5e70e093f761fb86231fb9407e37d824306a540761218614a037030c22e5019875210ba7fcc80b1ff23faa80bc6710d0a12ba80ac4f1095d3fe63fa87150e6e194c7fc501390ba1fd27f5c5250a4617b47f550118d721c62405c85b10be1cdc398884d0fee4042399c7331015404629285230bce195c37f4fe58c6a3f92807c5311e714036244848b006513b637d872686af1bec1ab44e789da19dc273500b8c7a1ae41bc8716a01307c474c5007880a100c01950058dfe1e5c801c6b50c721c5a2d1c5730b4540062bd8641078e1b2c2da4fff87fa3e9a7fec57b0afe07fa410cf450e291c1e38385f7109a21744104ffb8e661ff27fcc84d0dfd3fde7a885209feb21443fb4fdf8c3618d47ef87149fe710041ff80329ea33d443fb4ff1847a3fbe37d83509fdb205c4304feb8cba1c527f4c57d0afe00ca7f3c6b70e291f8641987e08a5b14b4315870e9fcb1ae438a4fe38c9e20b6427885110593f8679f882a9f4f18bc7d34fdf87ee3f7642f87310fee216c39b884d0dfe195c2904fdb8c6a1c5a7ecc84d0e6e216c38a4fd79cba37a40bf8d6e9fab072c1024fd38186090c14a4fd18af218a47d347979f86216a39ac7350f2d1e4e3c98817908e205a411c8230bed3f3e1b8870c9f831c747e0828097472e8c38e4be982ca2fa27e6c5210cae1c0a7e5c2b706813f2611a82b706913f1e29586a10e153f163fa8fc390ba2132142c71d1f820a123cac8330f293f063ca883310c53efe0fe864304013ef602881fd0c863e2a7ddc32700d21ebc39fc8290e7d0c0e020821d038607a217cc2f90ce20c0a0d8c13b01ea043c0d88fb98eae3ede425877a9f6b033c0d640ff81fe03f43434fb3857a0d427d8c6790d0a1392731c3df07b6398a7d7c03f02a2021a7d6c5a907ce3e627d5c21f043a09aa7d4c44d1f520f242208395085d3ea61f083e3085d3e9e37d823d0c293e960ac83f31f413e8e32083fd0c293e660288f989c8f086410a8e469f43014411080869f3f03ec08e4f9d842e0c8a7cdc0fb02a204727ccc20100620f227cbc4dd09ae1a1a7cac05307ce021a732ce6d0c9639927c9c03d1f2303ec179811c9f1f02c4317826a9f1b0e0c75f478390961e0a7c5c21d00a2070c1004f8980a2087c10140018026001c000806907621ce43eac8490fa93e1e37c86c11f013e1639b884d0e0d3e0e3d987bb0e6e1ccc42687fd0a46149432b85e70e0d3e0632387209eff0d1c7bec6650a4d1c3637b86250d3e1c327bdc335066e021a7bcc3f1010d17962f28707109a1cdc3d98835068217cc33345e58bca17a433383411072211c3db4f778c9211827bac85d0f653dce15b86b91ee30d247b3cf5b0e2d3d5e7b385489ea31cc442f4bfd878200ca2ecca350bb205740b28b83167b1bec11e836706a517665ff8a350bb22e0c59e835906be2ff47a5c6f70d423d423dac7b50f761cc4399885f0ffa1c542f68524967b2cf47a3cf5d17f92cf659e8f5697d30ddc31e82350e362e8e7ad83448bb32ffc51a8f4b0e6e21342ec8be917f917665ff86a117461fdc398885f0bb21bec1b4870d0c020d4259ec37516792e8e37b852507ee3d1c5d14f5d8dee18b435083710e193d2e42d87f51eba1c542f68f4b0a4a05945c14f6f857a0c022c8c5790b213db63b2883f0e9d3dae38a865d0a413da619782fc9ecf3cfc4014f658dee3d46316870c97d33d4438187050d121a4c34886170c462bb45f48ba31ec7079c7b0c579075216627afc6fb047a0d527aec6b916793d5e7ab8737109a1c0c32986590e320d0c7adc85f1eb321443da4f578f66216c1a1865f0e313d5615a83409ea71bdc38647118dee18b43884f51847a1bec1ac8351057a28d41b08aec9e9f1fd43fb87370e62213442f8f4d8dfe178c38a4f4b8df61c542ec85ed0c7a149454e815d04860d5a7a4c62b0dee14bc3874f478c5614bc3854f458bee217c411c85110451c9637c87249e870adc1a34f418586080279fc85d10b5176659e86b90586262438c871506f218c454e824301860a6414a821f0401175e2eb80850bb1) (ReplayFast.packedGroup 6 0x449632185aca2471b0c2e686eb0dda13c419a84c3075a16b42d985f91f7e070c2c95121844607f288fc0ff223b0b9c08e511b86c21c023e2c39d0f8a01a288cc3e507ce1baa88bc80d10810e9e31383a70b2144567fa90ba906f20dc42f511384860a62888c31905f53ea63128fa8a21f1a6c28c86eea21b1cc4421510b88fa15b2884c22f0bb5441e34685bb0da944167ae8b46a20718b48715101852a0a5c12082008f3f1e7c39d50ff82a2047287ec2431fdd43ee87885249f93189c7e450f98af20ea425890f781fe047287ac73b0f3e0a8a879c1e705f5217642e8f3ca1e33f1438050ef8e561d32876c7610e5943ae35285909f531a7c2c845118d8a020428886f31f521bba80cc47707fa189c2949018a1d3189c80c50e785560aa404350e58c8e1c92871c3711ea5438631186fea073189c81c50df8d923e02385c62b0d421c2a86ecfc50e05434e11a90d2a1b70da438650d98d16435e31190bb21ab3f1437f50d386be1c0481f83448e3f191438f50d18c561c2e297870aa17f132c28e4fc78c5a3f1a85dc48321630fdc2904707846a0d7c383508b83560e327ddc2171f7541e611685da9ee70abc7b950398d4a3f261d485909f6f03641524fa98d32176a7c8c4f50da53e3e11685de9eff1b0439144598c0e11627b9c2ad010d217677486d11e6d21461ca83c89047208c40a484ba16214c2424c2c5207111c60258470908f15e485d4845804241e241fc3f71efd0a1631e8284836305cc0d8483d807a3e3a239c0d708e50d4637c83509077014c7d4483586ea3dca419c573217d20c60238fb6905315cc84548278456214225ac039096920761b98fc8902705447c845858ae21612087c037021d167e2b9859e83ab00e40ea41d78072075a0e9c03903a50e7e01d839e873b00ec1ce40a7806a029a051c0350145029601a80a4815300d40544127808e049a092c047024904a602381288247011c0914113806e044a05ac045016902de02280b68177011405d40b9808a02e20fac04903e907de02481f683e701240f94115806e04520ecc03903b1044601b81108767012c1d943b580960ed21d8c04b07610ede02583b68b4315cc2d0474190ba1d02406c85d1025006641480188f9f20a43e7478f90521e3a3c3c8290f0d1d2641487488fb720a440e475190521d423ecc8290fb51f3641f87cc8f1b20fc3c64765907e1d923acc83f0eb11f1e41f87d88f531f1c3d447a38f8e1e8a3bbc7c70eed1fa640687e88fef20cc3fb481f906620c2407c84710891e8642387a08fa7211c40747c58f8a1f4a3f9c7c50fe51f963e287e48fbf1f143ef48019002207a3e1c8010f851f0640087c08f3f20043cf479190021e423c4c8010f111cae425872a8f97212c3e5476f90961dba394c8490e511e2e424878a8ccf20f433347439076199a3a0c8350ccd17de41385f680d31d0c034473b8e8201a239cc73b00d11cb639c806880331cb400c472f8e5e0062395c72b00312e8e1bb863d02ca08d45d145878ae2161a2c4c5710b1142be2be90ae8e3f1be438f4fd580a23f527dec21d1f793efe0288fbe9fa719247e9452d8dee14b27d9c6fb1f653e6e01f8f9a9f5b088c7d64f9f807e3e7a7c9c1511f2507f602881fc83ff01440ff420180a20802102c05104090f2602983c88e471be439147218df21c82393c6f90e4d080e02882029e8301447a040b1807a02c20e6c57f03990e662be8398823b00fc08e45b58af616d2097c04f025d164e2bc85928b2f15e42cb45b38af616ca2d8c57b0b6116be2bd85ae8b5b15ec2d641e9808207a21d5c04307550d4e37d835286ab1bec1aa45958af216522ccc5790b311c3e37b870e8e171bdc38550ab808242aa7fec0511ff9433e1ac838e8e531ca400c447181b211c239ec69b0dd90a96034873d107e1e741524471879e11c2866c1f10b7a3aba865ced31d9a1b4475a4397879215f41cb8686a1931a1c08590c0a18f183412382450d0e4316246848f0065430e72c8ef70a8e3bea860c60d0c16027c7f450bf8c72168285ec04d00a20a4a85dc57f0c1a07a413650b98d36146c37750b79b6609ec74e50b59c5605d46b150b38d8a1a6c28486eea0f300ac2029078a16310ac846c48709611bd634d908c8de71bcc33486f4a15f0f941f58398a15b05cc0bf8d52a15701bc01281e89a8f361c6bf81791a8d42a634d85190dd542961bb8373121540f62b9863b0d7a42922a8c551109f40f442750a7837a0e32852c1f10b41427e01f8043213d1e4e3c98280a1471a4430f8700a14339d46f182d31dad427e28a84aca13b05e463d509b807e010434e8f6e9eab08d47aa424b849618527e1cdd11aba05e47124f858906148a42dc7011f86216a3d9cf850f65426611a83730681425e197909586da0be2849c7950f7142461048cd08feb1fd442e88030a91423e28484e4902320cc408508d8a2a12c2845c6390b3d422641f873d00d111c62389055a0aa01a282dc06920b6074a843c80f108e214a842c14b010d420e26584d3034d418e3f5876190921d82428c15520c520de42888370ccd41b68368764a1031fb43abc84b0ead41fe1eb8502a0fb01a405190670e7541ee3be81b49f6f03cc09247459f6e1d1283cc3c908c141de1bc8a7aa0bf2c3482f8b4ea0eb1ad435e8b4e956f0ad415b8ab68f4b211c3d250738d2a)) (q (ReplayFast.packedGroup 6 0x21347b0cf3f20751e6e3528f608147034415080a320ce1e6a946c7170bde0d02945c6d52513203c417510b8a6e3dfa0ddc1bb22154a1e87f86eea50b0e6c20752839ff6215c38252819f8a148a4dbd27b138a26dc4e3868b138649fe2a18f7ea4f718b434490e2936f26dc329865721623fec4329025138126f631a861d08ca19324dbc689136e49ec42f927f138a1a2c34889c3137a44fc81d89bea4ff26dc34490d0a4f749ec4db527d8b6e0a6c327527b8e621a2493d90d1138949ee45589c0a4c316dc81c4fe18c6a1ab42e28fe08e231a843884fe19fc21c5a8f0c26b04e20abc0584f638c5e3d8a8e4c3a10731444643188611022203c2c386d5039e44428c1c67905f53f4630d87049f9349ec4314a6d8cf20d5252cc1e70c5209aa455c61b115629b452687050dfe0d643458a5914f20af47f84a73a40621822c2c5c50b092966345869314b129b6455861b0dfe1a2c4e14a5590224722455c8ab21c2194c7ef4a5384e609bc0ee823f006529361af870491571a6c455861b0c6a3fe437f86910d2629345368165136d29365268a550752294a52ac62f2306294e5398165137929365258165136122ae30d86350d36453438283590dfe194c348869314a6293445588a9227e0ea47e48a550b6e3fe438a815d10c60ff49308819103e167c326823d1fa20eb42318355233e1a1416280ad23c149ee40f864ea4f3186c37f52778d260d7438052758c361a4c37f527387fa49c6317842ea4df0ea4259518f8c52463a863c6fb218d3f867f0864c8f5340f40f8881b0f520c5a936c47f01c21182935c27f03e549a606481aca4cf052c37386e1020b04bc081c10502061a1a932c017001e02dc1d887538fbe1d4a931c0f30225467e2fc8607086510e62ed919f0bc110c621c85ff086110b6216841d0c294986161824506a9497e3d8875ca4bb18a42c9525b829649661108338a4af1d840915255806a034c396458b8b1610841d55253819e00d402380f30e721d5c9265251805a00a40b8524f87e211fa926c17f0221492e07a8173022148d61f99234a4931a9c2cc445f8fbe1daa22cc45908bd491e2a38f36a48b020428e524381da11fa920c07b0a3948fe213847ea47b048c00a81f2a47717e43038434a473055c28e4f3d8c963cf291bc5b9073d48d637485dea40b186c902523387a64222918c5ff0c2609aa20dc41b08521852917c2130072011c09b902ea45b08bc1f986e90bc148ae28e869b0d861a1a249c493093e1a1a914c7590e9d041e0838686a44f03cc0885225838e07a2911c2ed0239488610e81fca43f043c90ec00f0145486e269812ea4331ba419c521781ea05e40885215812602c2909c08b016e02943a6d0670e99484608791e50249483e04d81708cbf3cfc7ba865ea41b196c331920b8e2e48267ad834097fb43148f784e5025a2ff2903c22503d148167f186fea3c7401c8f15037808640da901c80f0da9480635884f5098547fe354900d096147f62f18716a3f71acc3588b22a3f3421c2c24e4d8196032472651f7811e02da8fac0d7019a362a6e9c037007600e46e951f387b6348a8f8cd15199a167469651efa18a13a2428c3e110a147b64078860a3d707040e951e9847a0d4a8f3c7970e0947963ab8762a3c7190430a51e1873200ca8efc63d0e2d477610a902ea3b71a2c38147498e921d6a8ecc63d1519475e8098772a3ab1ab438c51d38c461c128e8c65d239f17b429051cd90ca215c38d87190bc6194c37f51cb8d521a1a7e0c63d1f8147260e78586a38f190436583c70b5947161b48f4aa3870fcc2f051c1856620e28dfc35d1ea946f61b38ff0a2cf1a847a9435186d2459c1a88f528f831f0439751bb8d460dbc7a951b98bd20d1a8dbc5e90e0946d61af835d13ad46ce11c826ea36308e414a50c7857a431c7d951af869a1a1a8d6cf510a4943ce35390f2a3571bfc3cb8718a353431c1aa51a78a1a46628a1c3fd0c82450a8d2c5f10a41468e2db903ca3430244019519f8d8616d2891c6992245467631e8a9ca3370dd41af87fd82ca1ff28ccc6c50d39446e349911aa32f121c27551958d721acc60451938d821a728b7c2b722dd43c631190f08d3b1a7419786eea3231a4c7a7cf4f1fd5463e0f38592a31b3fb481e518b8ae61af441c5189857a3d7a8c3c24706a546162db85ae9ec71a947b1518383ce16628c0c243228145fe1b0917d8d261c0a8bdc741109945e606b9031a06206b28bbd0890e9d45d60f88e9ca2e70eb426451718d1643828b7c2b315893da634e8f688e5315dc394516d856e0d0a8b5d16b15ea0d6c5c6516b86c20d7c56251698442080a1a8c5f90c020d428b3c6690ce21c843048feea2cb01fc1d551639f8a14928b0c3a10955457e15e82fca2bb1d5c39c515b83ce45663148598a2af179c37f51558c9218528a9c4b302ae0fac28e5055857a1a1a237c3dd04364154237515190be1cc437f514f8c3e1a4437f514d847a45028a5c245048e40328a4c1dd04d5451e36583c7090e141427251458a523ce28a1c3c708ad45061b28fb2a27f17347e4513d8b9a1baa89dc6c70e4f18fc393513989061adc3459134a26f08ac19c51359e9e14842f385ed22673f6437f5131865e1bb27a6c80510061cc479f8f4ca25f3cfc29085ed0e2944b601482c6a2573fec291512989e21b4a893c7970e01) (ReplayFast.packedGroup 6 0x12c299bd1e502214cd63ec902f000a0ec2999c1af1f7204427bcc0ed1ef14cc601d83d7205d4cbe04780b4a1c718b433690e2983f307c0c1817718294cb60f4826aa65712f463b532981323fa2993cc830a8e3202629cc53195e339416b8c56a64b032461e53238c963272990c6810cda0e6c258531f859e04f4087531d82664c2e079812295d30c1c1914ae58af215ec5728ae90b7a2b9a848d30b212232f28f5c2d723d54c6e0a1813b18bd31fe817875b0221307e63f8175183d4c66672818318394c5e020803d04e14c5681786d10f5e0ca2989c5790afe481a988c0d9019630f2978c3090616331a62cc19505312bbe9788aee98a74c4462c82cd18a54c4616782d319614c3e0708091261b109c058530b842a083c6554cb3807600e4659505b8382416a984d309030205dc626530998b205cc63f5307819e035c61152e9a5d2289290fc757243d4a269448c1f02fe3162944c18125114c16010806b01614c0e135930185e64baa97fcd230a8e34b27d5cfab04014a260c18c1099bf4a243274cc19982337c1058cd0998308641078cc0a59f0f9496752fd9a42151c69552fb98be151c62e52f9993a05cc6404c4b98b612f462552f78fee1ee41a352f5a4ce34f27f0c6191fc1499e2bc857b24cd4b660929063a0c613f2933d26725b24bce2de85c514554bc62dc8af28fdb031c8174147828e1fb2977c74b01694bb692b8778a5d715e42bf88e0a5d315e42bd8a210b76287a973c5bb0b7a2f3a972c02701614b8e09a8124a5c302c4013811ca5bf19d434084eb088213a296ecd3d25b734bc3688cf0a5b315e42bd92d7946a16ec51652d5868e4b4e2fa8526a5a315e42bf822903d12006400873aa59f15ec2be84cb07914b0e6978d270a8e32a2960c41f257f0fa41d5518b8906462a3edc03f0fb5499e2bc857b247f28bc51e85b9146d463e1f480e7084611fa88cc5790af601c403785daa0bb039c91f479f8f3e0a8263ac6750cda0fc482e4c498cea19b488c48e1844e07a246ccd171a5612f463a47db81f6024c7f4473f8af215ec04180810bb516ae616817f18c9136e3ff9045068512a631a86ad0e2d016e353918e80af011c02b8d8480b31cfc27e40579892311c02580491b6e366c26d85a90b5612a402b86eb0dda134c9334057988e31240248d9b009636dc26d85ab0952040c02b921b1b81015e46c858100ae01246cd925b1b4e311c624804b1b6e136c2d584a9020616a46e3859b00b6016436885cb0fb61fc496192c1025d236602b80491b36496c6d38c471892012c6db84db0b5612a408185a91b8e0c0c6ca88d91b821b4447092bf259b0b4c965c11d1b013e660e582c691b301246cd8c471892012c6db84db0b5612a4081921a8953012c6db80491b36136c2d48dc70b56015c6248c470ce21a6c352925b0606369c6ca84a91b82124c2518db511b23602435c6290b21136e0248d9b009636dc6248c4710d6080401681cb2596136c7cc812ea597012c6db80491b3621ac100802d243637047c58d9500ae1a6c352925b1b4e12a46e383e70bb912a6352869b259e1b446da88e109520b4c6c0521b829a486a435c0491b363e2c6ca804b1b6e0214040886b1b82134c1e4802f025d21ae0248d9b0442369c1118dc70102015c27886d10de623841698d810fdb03e408e4057809636dc96580491b36012c6db805710d6052c0a68f991b4e37042d486d11b8d015e164800900ae21ac08d92c11b021fb43ab811290d721ac35480491b36012c6db8c49188e4b32960c05700b605240a68d911b824b0428152c3809636dc02b805b096e134c27f8dc090d721ac0258db707ca0f8404186a90962121c245812e90d7020c354804b1b6e312462380f910d6369c17392c290d7012c6db83e5010a020c03f86a910d54b3e368858313011f3e3e787f091b30b4c2c188d8a59b04bc01781030b560f22435c0491b36012c6db8c49188e21ac100802d03964b0e26d812e90d737040248d9b009636dc0278c49188e16a42d592c31b8e040c368812f10d60efc04344db89b6138c34352cb89be3712964c77d03653e6604180811f314b1e1108200a58b03e40a3812ea58716a42d586eaa583012c6db85471b7a11046e252bf828e052c6c082d31b4d48062419200a57b0b0c1228feea577053c08e51218b6a44842d652b98b3208a42c852b78c5e09c22c2c68d0b094ad607580ed07154ace027804d035113b627689c0a563120c29352af8d721c5a956c6cb218d4aae2849198a55315ec36591caa54b12c421584aea397121c8e552a38d6e120c89a50f1a1e242ea94ad1270e2944ce33c91bc937f3f1429344eda52a271495289c30c364a8c4dc9133138e26dc32284ed0d8e26fc2de92a7208226ea953c6b109ea443637f8537a21a1b4a276d133138e191494a89c5254a270c95189b90d62186c24189b709da26ec27a86ff10a61f9c40792010da60eb42db85bd0b5a26fa276c6450a6e13b2952d133138e1b0439091330c8a271a951d133138e1504899871f138d4a568999294901b203442652a190aa207c326529f878e1b2c272507ba11241ea94ec62904dd44ce7ae89c50c3618d4899529b88c616dc32651339eba27144db89b30d7244ca94cc5c50da54a5e1668586a52b0d444e34fa38af63e8a949c6450e41434634d90d0a523218440786d2a51f))) (q (q (ReplayFast.packedGroup 6 0x149c2f88838a81308e4a0594091f7a09aaa17c6bb1071337e30c85c519be4fc28c2c795103e0a0432781eb23091cbe3c4872e839b0afc0e6542d8c7e1b1c2d7542b8ff21ffc41c90450be60d220e6c23b039950a6020803d04d1509e0f585aea3830ff421a4fb18d6647021e2c3c51f6150966ef8d6702fe395aa11c1851cad508611e82bd06d60d52a0fca3f148616f451c541d83e2445aa0dc5bd0c9d50662e28c00a82f0fdc2935415812a02c28f0d1e1012609c2a09c6c30b5d4a1694285908fcb01a43f2846ca82316dc0e78592a81f16e4602540d8b7a2fbaa05c26f26ea0a3aa04c26f26ea46c2a03c04f009a069aa02d2b90bbe164288bc6af0c6616f42d091170da9500e29c80c30349406e324901a907f090c1ab45f787ee17dc3fb90450ff620fa7fbcfe709063fda351c6a3220529562e2868d0c323f24254829b10c6295413547a7846a0adc0f8831305021e543d351838cd2460a8a4c23b2291500605f8458a7ff187c3488586a7fb18bc21b516387ee458c8a741cd83ba07329fdc5c527f329cc254479383e21e4c9f453f7846a18ec97b53f5845e17827e4c6350c3212a42e28fc8a7e716ec81e53f18d2a17149e652078c5e4adc903826ea1f70fdc87d4f7d8c7a08d41bb87f70f721fec7be8348a5174a2c32753ef805208ec8f053ed86f24f348f684a8a24f449c38b53eba4ee40fc8df53e98b7240f29ecc1bd07154f3618d86b30da94d6e09d935aa45715ec91551e38af6478a5fec53f17f946a637d91a8a1f31a9487c48498d0a21228a8c61b22a11f3e1eb87cea66704ec9994273a59e09ca9b1c3cd26c5172e09b85caa66b012c99a439780a60e5a7b3c6b91ecd4ede0a293d8a7570f7c9e653a98d5a4eaa9aac08f26a949960669264a4a704d49295235828249a2906c22f24691ea635e87a88bd717ac906451181061442423c5fb108d06c601b81b0a55f18d495747cd87be1f329c7c22b276d4dbe06691f6a69f0f649a7534182724d028f5c20923d5493609d924ca427031c90941bb8a7206ea883c6af220d1c9e363872683d308a40f4458b87e2162a9b0c15726dd4d6620093a8803b046400e52ef844e4d8290cc22f243147d61f69358a2b7088c9c745858c321612726c0cd1c9944fe06c91f490671a6489f48318d6a20ca414c1331061204e35a88288f3300fc40942a381960a8c9778798936b13b44da4057808a015a353c6a722b53ef60e18fbca7cf19248214f6786ea3d9c7e54f458ae63d148015151a2a24aba9dec2c12779420609f9080a7cb059429253e39ff614929f0c7bd068d4f7e29293dd9ea21c5a9edc5e30bd2482a393c5410e4d414611590508b2f1a942cb53d98da20c9a9ebc085010607f4016812ea7ab011c09c9088a7a7083c2c181c103a94f4634c8592a79f14fc273458f8c92116a0f4c58f03d14f3610d93cb828a42223e6c1450da2140a006c03b0f9a4224006839ca79318243098460a78f1d147da53c581ce109c90a53c3812648547d38170a78317e4304826a9ef308b47bc409d813a026c30a53bf81d611fa9ccc0e727314ef615f8032a443070c910440f8c460fdc20747cf8f9e0e7282ac6fb20a920b64168650a777446c159917aa77319bc33b86eea76f089c1bf8268a72b47dc07b9394a76b1d2c3b080b72483003c091429780fe4902147c2970c120a3a141c63705054ece7f4869b072a1a1c1618032a76312f477a53af86b60d0a9d6c61b24ed4eae3459294a75302b4985c23f013d20d611a8834a44f03cc98548018266489a280d02f0fe214022e5c325266e048a084c8010b95041e0848106a74f022c9d3479b8c4e1e6a9d3c0c701494e961288614a7470f6481753a1838207ca9cfc03b07aa40ba9cec3e5010d4dae0ba803501ae04d49b552e7a5ce1762373c6e10dce03fa9cdc04b20f54e6621180b0a61b039c986427387ca055c265855b24560f22134c2690c0209ca8ffc2c9064500760138023003a00b48ff5397824e117c1da53959eda048a9c9c59b04014e460bf921f836a487c3bd47cf8f9e13f290cc15924314e3e2d48200a71b21ac0f4538b885602c2976d2ed03594e2607180b0a70f043c9c2cfb903594e0e04680a4a70308bc043537f826e086c091937d864e4cde3d88768a61704cc99b930aa6f7022c06380b6a6f3040409753778ef606ca9bac09101b602c29b9c0f924354dc63228724a6df0fbc2b2851ca6db024c41e5233809648ca17ac01d0046021a163c1c7058d006e00d8021010d0b9617a82e50d0d487e833921ea4bf497c08a536b808e40c29b4c00f01494d9e08e869b01fd4d9636286c307914d8e02583910f894d8617281e8a6bf0bc487f524b8276492a9aec10902e1025e1788f9a812b025404b8614a6b700dc0da877b0efa1d5c844800902214d662c783aaa6af09fc05a535584f602d263fc03718fd4d4e01b813f07b631fa9a8c9f913a60d74518534f872216741d9534d8a561c429a5c48709dd4d2601e80e3010d4d1e21f844b0c294d161e6839107620e743e587d6a6871a2c38044558a7a1c7a227c44f08aa18529a0c4bd02494cfe04080830b52177a574c20d15d141be0d7906f09f916362c683028e771cec3d8832283ef1e440fb533d807204e402383df23b94206088908109f9075e10481c103ad4cee11782270b254ce624385090d36) (ReplayFast.packedGroup 6 0x412a16fc68f0a8a1e8440782df05b61b5c086835b09e213d450d86a5090e212c3e04821890e1f063d0880f202a0b7a397c3750d661a2c3e0872f220e0d7c11b85451eba14c441091b48f831a2c1ba86b329ba1f04397910706be2824397910706be1a2c1ba86b310433d8c516861f23551f06883835d06be2734883835d06be1a2c1ba86b3235644d4410861f09021f044e94821908621043988f3f23f91f063529039075216dc89484aa8e5f1a2c394c37522a1199e09c92d88b5f00e439781d68a3f01240238316896b016c93e8a58846f0dd428f89c106ea147c25488631eba12ec35982b70cce227444d823702d2059c25a89db0b5e28c47b194a1141a271430e83f7241653641b185750aee1f022d7c37509522184407886310221acc15b85710d1a3f249fd8fe10b0a4a6441c80d9063e0c741eb848300b112d60b38169113622741ba84a910c2203c3d287a10d660adc18d868f27e24f3418a86d7146216dc2e486a50c5240e42c98a0d039e18741fb82df05b64204400833f10421d542ba8728846f0dd4254885f1eb2218c4088f5d09760adc41a8343069227142f482370b5e276c1b194a10f7e28c43c2868d1f92171425a85868b5f0adc1ba84a910be3d641a485f3106a2714430880f0f4a1acc18d868f279a3ec4189941f0b6e120c0f585af14350e9635484ab095e0e94a68466786ea199a4e0c68b22a116260b293ae8a3f4f7c883835f14464f7c883835f0d1612ec1ba86b3056e224c44891b50d52147c4e08239054e524c51685710c3e537450485290c5e09ac13781cf03ba02b4806904b10c6218440888390b12120c1cd9035142d147e1ba94dd14123d8c51685710c3e0adca51883510c6147c43053df9eba0dd435982b7147e0594825885f1eb24f7a28fc8390a3e5362a6ec6232355536e3038436a9b318f411a87f6a9af14fc94f52858c3a0fdc23292850c991e2634793cc8ccf12a442f8f590d660adc0b293de85bb218440787a50f420dd435982b706361a3c1ad866705ba0c4c18a920b0f120b6a1c9c3750952218c40888610d660adc2b8868d1f924fec7f085851072036418f831d08d20e4c3e254d5856e1ed60b287b527bd534e2c29299073613c425552998d1a4a62333c3750d660adc18d868f06b61b5c4078666a7bf0d242f785f527bd534608d8086a99f0e6c259516d847209aa25dc359220e0dc41ba84bb22da412a25dc35906ea0adc35984bb0cce203c3d287a124160c6c34793cd05ba0b6c18a83130dae083c3c4c4f50f121da441454cd81860a9c32491b08f1307043c454b389ea152225dc37106b212ec88394b306da2b82a65c3df211152ce1ac91070d660adc9058371296605740b289c5299306f4a0154b386b20adc1ba94b3068545b642f8f5922da0db4a6254c7a08a219c3dd8ffb09061c5c2f68526a98b05944ed51078d66441a8aed15d0225441e3458fca89771a3c25d47898f221e240fa910703a9405636b810d202917ae2328fe089770d643598375056e17ac333880f0f4a1e8418d93cd05ba1b5c18a80f302660f7c25d92d8a9870594a0b54b3a08a219c825540b878e13ba9edc16528153f2e15b837527b61c047e594b2a983378c6e881770306373490a8d4e8b5f1b2c32185aea83f1b3c51f941f27f152fe03e807b0671092612482590c2952f60be8d5ca9770a9c9ec54b98f3a0a8241ac63d106952de53e948f17111d062bb82b90e8152d63088294a53b08f494e54b3a7b6449a7e5c84d0bde3dd47e554b1846a52b2a57d3db224e17bca56c7b30681509e31f86c7284d52ae1158faea2f715c48bd914ea9530f041cc54a7809e01340cf54a5808600f421b54a386f2477aa50c2a72925527e3169408a93b3fec432948aa8130a9ca04549b83e21edc3d28312a9332184a4554978b7a1acc40b880f28820c1c36a549590aa214c40c880f28760c1ca20506b8b7a2074835903c8297052c09751518c6a4542a49c23914b152460b292d3a5a60d228d2c853109a20e480991a4a91f07c4a2047258c8a150c392548d8b7a167aa45c6ad2049522631e94879f0a3d447f354858c6a3f9aa41c09d02e1519e38a886128ce217aa40c57b0bae34f2a3fc093271151f615a82e0a4170ddc31e8235241551ee0618649203651e63098294a8ef030c0d35475a0da04a28fed1fd0dfd168e31c85a2a8e708d41a34bcd8b8a2f32a38c6190fed02f605e828ea7ef15cc9fb546f9df63c043688ed685d30ba4343546d808200fc1804f458c723d12a35c0c3051d51a60f885a2a8cf20e47fa91a4a8cb453c50f46678f6e51922f5c5eb0cce20e4822946590c24a322f5c5f30bd5518e0598286a8c3022c06380a6a8bf0f9c273501d8df2191c80e545d9cd237c40bf8d78869f0d3c30a545b87fa10caa2cd14f16d943b68768124a8af18942cc5455808601042cc52858b6e4a12a29c82f0ca151463598b0ea89f043c00c875a8f471c0c3d18858a89b16dc02d8a32a897016c5c054498d8616b2a23c05100a616d23c7c1f30f1e1d9aa0dc6332835104e1fb8412a88b16dca21c05b16f9510631985bd0d5e1682a1fc467019e19442f68412a87b41c40d7543b8b7a1abc36a542f8ae650baa1cc6af0b3d50de29385f5068950d60498170a5ab404c7ba92d4a867041c0b851d7a3ae061a3e1c7c30ed150c68098526a817)) (q (ReplayFast.packedGroup 6 0x2f7442b835116e6428c9d68bd1220e2b7a3a1c7bb06a22dcc3da8b2c8b1316245f2835116e647342c48be517ba21948728fda8b1328942c486a315bd162684987bb06a22dcc2c4909306a22dcc3ce904d17ae15042b98bb50d76120c93d8742a1270d445b982b71659413e30d8700a03b1ae49464fd586e61ed40f8909305013a5630d93ea8c8f08e4323496d858609141ab496b8c6a4a521a8c35117a225ac86d8be28c8f191c821496b944a2cb44b58be5229a2b7c1b086930e06213479f900b299a2a3a4b5d14d15be0acc1b086930e06214c94986c90d8e2ed48c58bd686a30d9c1a88be512d62e7c11e8b2d06a60fdc0ae896d151e46b4805496d92d650243168be3047a0d4c0ae896b22c62e7a1a8c96b173e18841a88be3173e453456f8a2522362134809845521762ed24b5c23d1fde3a545f28b2d0d7228948a68adf1e922f8c30f85810ae208f44b6896b0d0a0b0c82782c5240e02b401983a1073240d424183c117693a56512914d15be3d245f18361165a18bc2c0896d12d646f4341904f1f4e40745ee863f151e3f545eb85d70b7207c474a52ad812600ca872c6b916591e768728a8f06e62cb23c2c1a30132069a150c6a9057a51b495641d3898640ac1d9830508be048a005c21105421e743c290890016074aa49c04920b53e463588f90a3f3187c8fc914ea9030d941c454558c2610baa1fcec10b0639ca5a0cb410155508e1d6941f8b76204aa05cf3f20154f7e1bc9126a0130de48045129901e44a25a0c237168144be809912ea7bb2e3411b8b46962b08dc58a5299846e27ba8f6c6ad291647b494c4feb82ca3faa9c3c6b714314e061af8a2494cf299c1ba8a78a39b0dd45965175853e119c32850d586f245427e5c6350e352fd607a8b8982764e1a5c3c3c322412e161d685a297071ae47e54b6f86f245d25b1c3651ebd2d5e357861b0b7a4432406c61b2882203437f4b078f5e0c8a391d3dd1f0914ee29d872294e71ab4539948a958716f42dc8bf494eb145434d86ee9243522c2328f56923f115c48ec3e50791246e36286f0904b188c32e865321aa42c234bcfdd239a1c647fd865d216104261f89380815702ac5b78539021113de1fb8ff682130424055882516dd13ce3229040815713cc0558b6309ee445440244f7970613cc23280ab16c642ec7fd854910ca52145c485431efe13d45c244f396ae1c2c084cb870d2e2dbc0558b63124213d427984f714ea2e1c34b8b6f0e4a2e2448f891b123a200c415884d0a9a453c5c186350c361944326821901aa042253acb870d2e2dbc48e884d229e2de45c1861b08ca1bfc5ab869307521a9c5614921970e1a5c5b78725171202ac5b186b71706186c812885f10ca1cc4399914f0dfe15245bc869308ca4f7c561491d8e4a2e240558b630d6e404c79f87150bda40ca34bc697171214ec48e8f7f170924760558b630d16247486b8b56923b1a5c5c4853b22891a5e0558b630d6e1a5c2948b5721763fec432902517051a5e29c8f3883c31ab438a40ef8d2e440a055cb071eba2e1c5c1845517121ae40558fdf16ad02ae29f8a751eba2e1c5c184551712502c5c286c5090e142427283bd09d204ac58386b90c362474490902510c6217c40f8731229e1bfc5bc869320721e6c56185b70baa0784327864d010e2ff414d8463017e06e405580eea8172c1c35c93ff8c361a2c37f884d1e7e40929efcf6316ad4f360ab808707ca0fbc22c53bb877a11628cfd23b0932467a9dbc4870a1213a253acb830c6a18dc5c490df14e94ece061845aa75f087c0e4828903f94d568f68fe6a0b7082482d523d8eca1e3491e52ef811602d296cc14f1f3d457609f80f522b94b4e3ad81129047208c81e528580f6047293ec0190ee205aa8aac24322a9421e9ff9087229d49960798c7ea46b0fdc3fb440f8fc2103a908c579290147f60bf9422a36b086c9db516d81964d528a3c3cf24c944d60bb9234a22314cc8a3510786da52822d1c6b50b45071e0e392eea1333e54043804d08b142063469110a06b1a4c9dd501580a64eca4e0c32b13813f86153916c9f6301f42f04a598b762fca52ac2b729361ed22f9c7f90ffe20e482285f3068d270611482f8928f05fc909486b81aa50fa263c04b008e131a312c62528a9212e0618f76908320142a4452d86e214b2410c37314b51f062e28a328f6b0adc84c475981e64842397c6cb281517ae11d81fc8b273d647fa92d289771a9443543938eb2200216fc0bf01dd0b7631a864c846f1cbc11b8f5d06ea1acc15b82dd0726412c2c987c110c621842b8868d1032203c41c93f305be1b4c27884f50f6a120451c94d714350b7e15b86b306ea3d7439782dd0f82171416f4393a0960adc35983751eba1cbc16e87c1047212ec1c9862f14aa0b7a1c9c2b70d660dd47ae872f05ba1f0443087a50a3e0b7c39782371eba0dd42f5894707251f063da8a3085bf1ed451f42dd856e1acc1ba8f5d046e1cbc16f8593106a18f48258863103e1f8431486a505ba1f047b18165141a4a1451f45938f6a271216ec6a510c2203c3d2872f046e15147ae83750d660adc18d868f279a0c4c36b85b7041e13d481c859305ba14c40e7882114350b7e3978f5d09760dd435982b729420b7c3e0c7b513b50b7e31484bb04720a9c13581cf04de1cbc11b8f5d0d660adc18d82df10c2) (ReplayFast.packedGroup 6 0x18347f785790af601240f78b3b16862d3c55c8b0f0c321a4415a835d196233d410484b883df19b42fd8f530af215ec65a8bef17f22bac0f7861b0d260c3a65ac66d0bf63d4c65a86950d222bf265ac6190cda17ec7a98cb503de0c3a65ac6830c1a3fbc2bd8c0515e202ac1ae8cf3054e0dcc551430f809219b42fd8f530a8a18cc0f886bd20860c3c2cf8d131a2a32d464d88150286035c398907b2236416a821c2a7155d0c3e0f886830c1a3fbc18782a714fa0d7452d430f809233cc18784b8933f19b42fd8f530af215ec5ff899f17e62d2457b916f18162e3c34a835d0c3e331467a81ef09712f6e3018bdb0c1a15ec2bf822f0402410a5edc57b0afe08bc100857917b6431c1f89108a1a309e46704bdb8d0615ec5ed8a93166207c46638373237a2dda863d09d065e4b44374860d0bf64b0c1bf838304d542762bd85790bad3fb67f68c4d82fe05d46265093a54a0eaa829c2ef04dd406e11181fe9fdb42746274fd5843e3ff27e7c6750cda1bba7ccc3ef0d0619b417e8153008218342fd826f03c6039c0434f6188460eaa7a0c57b0afa134c1e44f278a520eaa754d40f17f114062bc857b0a01168635d85a088730fcc21c450195d616e457844b999ee33e42a28c9701ae050c380850110a612e4a174e1b997e33c41698c64981315e42bd85db80fe01f42ed4c078af6301c2e285b91805301e2bc857b281a2fda5fdc64b19c12fc6652932319252f96007924c97c716ec9084bdd8dde0fcc83c4bd782024ca25e8c3f30bb52e9e354946d218d2e7e067813b02fe06b25abc3ef20a5168e81d8fed0b4524ae0c78f38922339a479a85471e5d210631485cd27a1202628486ea900b188c34585bd254243823fac6690cde295236dc68b16ad14f636d89150a7a014c02684590abe3ce236dc53d00a6013436d8939108215140358053009a01c423f84588db714f427886db12261fd44888053009e387c79584bf2162404c4018b9e8db714f44048931100a1bdc010804d009e1b6c52a866f0d0250cc0d446db8a7a014c028804f09e21aac36586c5015624ac477903b0a5e21847938ea91c36203c2ce830b0db52016488853d009e13c45cf880510063fd479f90b12076120439780aa973f014c026854908c61162420c64507fa1182404c80912221fd629e8053009a13c422c83fd08c611842a486450c82200c3fa8938901314f4029804d08b213c42318b9f108114f62788539122a14f4498880912222e7c402854908ca249a5cfcff50e6242c432b90e09013014c02683fd124e186c5d3845b08c615244048805103e3fd439886ff0cae473c5cf4ba7924e186c31886450c8224e40558ff92076217c43287310e661c142a5817710f92e7e493805300a2013422d84630c9a16dc81c85b1171624623facf61015514f64938539122a13c429e8913173e244423287f521752e7e29c807100da434428e453d924e3f3c48c84f10a7a24e48f6850912552e2e2dc80aa8c7f18fc363944696c70f941f78456968b406c2c4884a95e70d848274aa58c52077c9f74a55809e014c2774a3da1de02da512c2a704d9265e25e8e1e932b0b9c954471d80a64e72315c6130c025292155c3fd074252a2154cf5d180e0aac5c582a91ff6215c51e917f229a2bca155c2a91ff6215c51e835f14a90aa61558b8b2046289415442ab855228f40b28a24855328f460482a917160aac7f58c07147a0aa45c5816516c50aae1548b8b18123fec432904b16890aa61548c090e3a217c7fa83670c56301c81182aa8c570aa4604871d2046202a154cc0905522a941bc8b448553265c4ca824320460d9c87e92bd06a619e4162816f006630241b38b45232a46045799191180e0aa442f8ff5055714941fb8f49174d0aa612186fb055230242a28997132a40ec38a8bfb0c623f4c80383c323c60aac9d985ad0c56493a5b1c52507ee1c2c5d3485b86de4d32310c63b1fa90aa61a882a9147914b631e885a85532e7c1548b8b02ca14b45d383f70c42301c1af862316c653345524b6386ee17947be462187ee0aa45c583710e1a52ec5f88aa50ae218847be452d96c614b46034b6385522e2c0b2835f16c60dd45a24b73a372446a5b1c2a917165334552823516e60d12154cb630486265c4ca8367203e43f495e816d02de00cc2018fd30a72192406193e708c20aa41e18f4096c72e7c5b191c5180d2f060ae9486973f13cc6044b63947a2a945a283790c7a1ae45cf86910d262fc457982bd132e26541b2914116c64af43098247229605740b6872300662f041e083a307312e7e5528b452016217c39890e1229e45fc5d38bf11ec62bca5b9d03f14ab1c14381869315e61a445f886231ec62e9a38ed0111689164e24194c70b260d2442f871c944b148c2418455178120c68018fed106116261f183c8882f1af452a4351882e2f8c1b8841717c63d245cf8a2507ee0d445b981650b112ed62bd86cb078e190439786870b6a040c7cc4b2d880a03042304adf8ae251c23d9c7b3068d179633086550cb6198c2f24589a7c6162220bc7250f39104620b85e7082117762bd85790bb91e763ce8bdc951f502c426485b90b62a3c32c9208951f1c5c329885a8f3b2f9459686350c360d445b983750d721c5c42f8731144a0d445268b728e870dd4957458986a22dcc2c48be327021d0c547858917c6)))) (q (q (q (ReplayFast.packedGroup 6 0x19b437891cd1a2234cc6588cb3112e316c2528c5e98b70a9406780351a2215e42be86d106a2391c25290590096316a44bc4df054a033c01a86750cda1bc48e68d111a6632c4659817f12fa4304368889720f543068608d1492fb15e42be83e1075614a497444df854a47346888d33196232cc2bd92fd25fe462c97d897d19da086c8608d1510a2137c9298c70a183086c152817f019e00d402592330e721d1c3ab921d249925f61528d111a6632c497f918b25f605fc97e80cf006a4734659854719d6086c4be898b1a26012c39c875710020664637498b854a34442bd885109be494c637497d854a05fc6888d3319624bf406780a1264e25f46898453218125f607a804b18fd1d164c5850112f902a63a280a8a41308bc81b4c1998324c0460e50db809e436a82bc3db08da415c27e51f9828604d46384cc98096012466451cd828646860a08ceca19350f4997507981ae4c92673cd2d26563462577ccc320f2339a576c9e3046e27d2572c57b15ca2bbc28085c515d9424e07b86669a5710ac9ba42a5854a34ac6544faf845e3eba7b0c5571a712fee5fd8d3c9e4f15fc2be804d012200cc3408683032206340854aef8af62bbc5724e4787c23c9a695cc4717fb065469c4bf18cea47e23acc87d113208dc43c439382661d62152c2a51a222fc45fe8c9b1a5615e42be83e1075615ec42880b30c06182c22e84df18ce0e4c2158ca08727101c30585fb182e10d49d384a50e8e0e4c6274d2b993611046514bfd9a2215e42be8d2b07d23d841d5840717fa484c6104bfd8af215f41f483ab0af621442038f6101662ff40c5921325be14242eb9267185534ae0598d110c06182c2bd8d2b21912fc61528d1117e2349c2bc857d07d20eac20392131c8d398e09992649c8f3d846164cfb87a24f2a5f8c3ad0166180c305846308b50a9668891a119f631ec8e68ca11ec2327406680450932129464f9093189e398c09f8ca5006e05ec64b826104b6324c7238bf10549473660b8fed094a328267dd1a119f647328fcc6030e4147ce96e82a9239f34f45fd8d26a39b34440598d33239a430665880430c06182c34086830af6014c42890c108ba129426f810aa39b34446998cb1219302cc863c6030c16116a5fec60d0c16027c02186750d021a0c33d857b0afe19b40298851218204b45fe84a1219133ee0598d110c06182c2bd8f6119f634ae428853f08b933ee8d08cfb1a2234cc2ab842b218d33ee6888f611912345c69091cf19f6473463080371a62126421590931a5634dc09f90e304c2096c2988cbb19ba1514108864b08e1473e0bd8c61239b1294698509d8dde42728dcc57b0bad3d862bc857d07d23d828d0d1a11a7146b634891f8a2cb15e42be8093085645949c54cbd809e040465e51a1831e32a2849c6810af215f433683ed2125462e68884a51a653d061f28f40a2df19d4340804f00a613aa8a5c3111159446602691a0a1fb0dfc7e742a384fa0a8a877c15321cb0fbc28e50db81f23fa2868c33d0622277a863d0e30a613aa60268ea88b1315ec2be85889ffb180c306857b0afe063414a8204997b15fc2be803d25590a2e10f828b1ff907ce106830b03e52f8e14c8987052920866778cbd059a33f2280c5bb0b720aa20e8c1d119e22f8c68683070af615fc41081d10a0234f4301860d0af215ec679829117ba175a83cc31118d5410e677830719a12f8e821857b0afe2f8c1028aa314d52f8e0e886750c061834336829119e61bb45f1505b845209aa821c1d117ba2f8e2bd8b430af22cec5f18b4c97bb19d42bc857b0cda2f7437649878af615fc10f8200907f20fc02886030c1a261c41fc683107d3aa601f857f0afa026407d803299eb186c30f8bf299e715ec2bf8ce584460802663c779035933166368afd15960d7c4ee4c6d98da0d841ad8b9498db291c1ae8a00980f31a463b859d18d92a6e6728c9503024c643ed8c5694b315ec2bc90789043081466945018cea19b40e885b70dda29620e8c1d11a7a2a6c30685fb0a0220825c5c32f25d609aa280cb8b0a022a6c18c860d0d0615ec14d8fef17fe2d245c786bd0c760dcc3d34b8b8a022e2c1538aa8971717ec54d860d104315e42bf8a59066a0cbc9964501980e0cbc28085790cda17ec54d8f5310421834341857b1fde33141ae8b8b1701331667f8a9b83a234f44c98cc506fa2a6c551ccd321a2343254dc5790af62a8c55485b915353316301860d06fa0a4265accab1a252f6e5ed8c9a94b3301c2bc857b055229645ff4cb399660f7c1ee8d1c996747cc6964cb18af215f49604cab9a4616746654bdb99221674652490d921a34f24c9c57b0afe4b1a486ccd30b3a346a41fc56f107d211e486899303e22322410c5790af63aa239fcd3d1a22160c65f456f82da05bc7f441d183a215ec1178821213a1ba42bc910907e22f6c1bf856f065e01e488c8c090e7e40dc423899f189343fc29492e4933f1a0437a482183a2427419792d103df18342fd826a83a34464604822f0e7e40dc84e832f25a232cc2bc857b221231241f883cb17b6151437486cf0afe08042db860d0d0617ec336838306fa3fbc7a9899f03de33346658cc91956331c6488cc50096050c06b82a7061e12e40e88aaf06e62e5225cc821159507461ae83611702074483d430f969e2ae41ae8b0e83df19b42fd8f530d06) (ReplayFast.packedGroup 6 0x15408781b10eba0fb4633856318e51d7664f85631a510fb62a280d1018e015402f8063000a07546188c9319361e3c1458391097a2f6c1da87d50fd613f20eac5631a6506c661680d300aa327468f85571a41043e61680c701a6162461e84531a41015606780c900aa4c1c6078449185101561f680d700be00142bd803d04ae015483c825b196e0134048828b19ee3fa466580f103aa160c6918781112e320444290db021e3174681875d05ae1ec40d88ae9033a33ac90692fc912f095c65b87db23d63172442c0d700aa31bc1f690790516332c12d8cf70c1a1a0c640835502ee434468147e3867a277a3c0c0d700aa0fb412b8cb720f20a2c665804d007a02447f480f104b6017c3c087870eb6043c63787d71a05043e67b803d021d075606b83ed04ae015465b90790516332c026803d01223fa4078825b19ee017c68181d50f021e1c3ad87d718de043e65e90db2612317416b810e8faf017c188925683ab070403081d480ab03246238055278a066c69847cd8d720adc2c94055809a00f40488fe901e20fb43c782570892111434183ed05160154002803b0c1a15e42bd8ccf1976322468b8d3703820e442c1859d269e1f5c395835702d22de23c7c3f114b11d261c883b089bf1e3c09143ed81aa33821dbc219043608543e68cd4800b344400284991a650a96833875717c90456067924b0e92258a032c3cf205d005e1e9902e800b344400283ed0af215ec88480050cea19b484e400589be001400b8d2d041e264c6664017800a137c1db8005002e083c08a84df1a2234cc65882a50fc6332c2a380648fc7264c26f47cd8c1a17ec656905325d511b67b6931c80cb0194030899318aa306c84892eb05924e4200bc115000a019403084df1a2234cc65882a525fe318c00b92eb05920bbc67e818108da487c615446d89be00141dbc01704ae264c6604115800a137c980801793264242002cd111a6612940028c5f054a4c6c26f8115076e34446998cb11a3a035c65989811906005c8b28c24802f00141528d111a6632c498d8c5f1a3a035c08a80371a5a3454919877d002e25f208ac017054a34446998cb1000a347406b84df063232cc2bc857d07c20eac2528529080e10ac98d8c5f08da309449e817f0fc6221484440179a2234cc65882a503564b0a002cd111a6632c41528897054a00142a384df1a2234cc6588cb30f9a0edc0a185790afa263c01b873900d2419c3ab87df0fe6304c1d5807f1316260427f93270d9e005c90a8c22802f344c0bf924d24a6045400b8c6f05920ed492d8cb4982734446998cb1054a151c203842b184605fc5f2cbe50149263e15280051a2234cc65884a525f51d1639c906712c5001626f8d111a6632c465987cd076e1d1415281430632001420384a5131e306449e908900b21df46098c11189631840cc8c4d035d304e1db8143063224f482c80591302323460e817f184212f46098199185130763679266983334cc6888cb119661f3400284070c06182c9ba845a931f344465882a520f24dd498340059a6634446588cb30e8a1f34002497d82fe06d24b1c175270524f601b8039006a306460843b793263322002c2a5028634446588579076e25f44c5846d0fc61fbc2818d1b0f8e48cc00283b30b76258c294893c93170a940a18d111962344c02584bd1a4231bc0cc8c811302129462e498182e630fa4becd1119620a9444bc0c520f24c1c048938a876f050c27e87eb0faa225c06b80d520f2344c66c83b7051632aa44bc4fd0fe2415c99a8d128f9b34446998cb1054a15e42bd857d07c221441d584b7094a101c2158529112e4c1c3e648979a6634442bc857d07c20eac21584a519620a9497e854725f6262c61147cd828613f482b87f31846317401a817f110a01a23a2c2a5028634446998cb10af215ec2be8d2325fe035c3a283e110a20eac25b840720ad1d1615281431a2234cc65892ff0e8a30ac4be8d2301ae32cc68c804b006a41ea3a2cd1900960a946888d331962348c06b92ff028632cc2528c63006e1f3226fcd111a6632c465982a50af215f48e6889709be1d146968d2318564bfc06b84a50856318c1d5803707c2346402587cd80b21ce46738757197a492c64547459a2234cc44b84df054a47346588cb30af215f4252874519da33ac60e8c570a8e035c215803707560f84674804b00b21ce425e875718d6492c65e8c7c8e8b34446998cb1094a1d1444b84df0cea19b437882a5239a32cc4c08d331a22129465882a5131e347462f8c2501ae45943e68739264e1d5c925498f9a6634442528cb1054a06ac368898f0a8e4bec611842b22ca4dd497c932720f230fe07a8c7e931f34cc68884a519620a943e6835101ae41e4294937518451d1633a866d0de215e42bd803718be1b443a249819a2234cc44b84df0cea19b437885790af6011461f86d1130214044c74c3f984a34ac61f47cd9a660a94688873900d21d5c3f987cd18be309492591651905225e30685fb0af615fc44b8219043608541078cd5195e330c12a8faa912f081c2bd857f19de08341008cd089bf137c15280cf1a2234cc6588cb3112e25f4252935b18c525f61528d1102fe129463148979a660a94688889712fa05fc2528c5692fb34446998cb1112e137c15280cf006a19d433686f1239a32cc4be939b19d1225e26f82a50cea)) (q (ReplayFast.packedGroup 6 0xfc02185330f3a4ce427b89508a671024a6688b5117a1a2c93c884d1e7e402c4794409807a010c2998949007e010c29984ad09e2102484f88bd0c6a01044a2868b17fa47b42db8597127d14ce2998c0f081222f430d86350a5221fc49d8ff90d6e409c0b28361121e30f4469453388121a6c35285330a52126c4a28941127d14ce34d8689081222f401f803d0082010c256889709e214cc82783590b0a251431592b68b0b1a948f68be5127d14ce45e884d1e7e522c45e86351fce256a204c8bd081214cc34492788a67102445e861b0c6a13dc607803f00864384382868b0d260d644ad88d5187251b2204c4090d4a30aa204c533109a3cfc2048c0f11f910264268f3f10aa207c40888bd0c3618d4a6686a90d3622a446b88df0b8a1614254864f0c9a102413b8ade8a67311c4ab86a50a66213479f8853101e22f4a66900b11724fc445f4533917a18d427b89570d4a19bc3348c4710aa20644788505222214cc27283ad120223dca0f88f892af303c4ab4c47807e010c99c8957909a3cfc47ec8bd0c6a533427b88b39166402c47848bd92ae0aa434586ad299a22f431e88fd1fb243824abd4cd117a18f447e803f00864ce427b895698731a1437a4943a99a00fc02186ad0d6e22fc99c88b291fb30e401f80410086250c46e879b0c5e25e430f88fd188e1ab435b82a92672255a47ed4cd117a0de447e4c478d26533445e863d27d6449c4928359188708f498b452d846a14b261cc03f00820db447e82f9065e30e2620c68b0d26237a61fc377237d30f601f80410d520d947b74c398d5200fc02082a9046e0db47b78924986f0acc5bc4c35a04a1e5e3cb9278986700fc84a4c318c6a193a617c69b1857010c02091589847011c7314c2182ea05cc6a74c1d8d22438260dc4f10dd5306630d929498270a547df828e981f00fc02184870a0a12c2603c63509ed2ff6356803f008612b444b84f112764d543694be5807a010c294894988ee10c24a0c68d007e010c256852b129244e430f86ff1276215424388190962444429986691282508c27242db86360acc16d4bdb909a3cfca454b798ae241ca577c075007e010c03c86690cee1b2428e84b095cb188c87d4a738d0a12ca52cc6690cee12ca4c7c6850961136e26d8522931700fc020909692fb030c9e493e6927b245c312892e91b31a2c9534897807e010c28284ac8d3f186c80246258d3e1892442c051009a184c30382988fdb024441e47eb806a01143f647dd9f7e46c40fe47d1826a4bb2350d06d0359159624a84a30d0d158e94c8a428abf453c4fc43ed8d72277a0fbc2d31bc107564fd86a913961a9434d86a113f227f44ff914f10a6203c9f889de821f171431a861f0d5a409443193a914e6204494b40638f12277a02fcc7907da157c0ea85630abe0fb4087803d000a0e6c34086830cda1f743f583ef02ae12cc02f825704b63dcc17d80618046047202fc7dd07da1fac2af805f26c20184222856480c319d4340853f09dd017e002839b0fba19b434084b307da1fac0ab85630abe043c02f806300c21a0c36785090b1207dc44b8391110a03c408e82c906da0bec7cc9305080e0e743e887b1065233540658c38910b225c2b186750cda2214376489799ae032c61d488599e60fb40ab80050722158c087805f00c60314002838706da047401380b1080e0e743e4876102464bc457741f78abe1fac284858907da043c2bd857f26ea065420380c3040a07da3ebc30b26fd07de0fb80f119a6346c031800507220e743e487d71a0d1fae3ee800507361a0433684aa8fbb438c2af8781021d1d761b6811c8ac7157c1f6810f21c61d742b18781884e14c23aec3ed021e00f430685fb06fe0e0c13593011e4e159666d80cb1881157e1f6810f0abe15943ae803d1e4d15962af83ed021e00f4341866d1e4e159412b838105fe314c2b285790af62f742eb8ae518860334691455f87da043c2af85fb0c1600141cd80c50f02009c058842f0af215ec24e85290fba0e1c5ee85d725ba0d44154846b1a4d1f7612d8bfd0ac91e060a786830cda07dc08e856504ae0e0417d455f87da043c2af81f70ebb0e0c2b2d311186e033466c455fa6020fb408780c50c1a009c1bf8383107907de01e857f0afa4462087cc2d021e03440638c3700aa324c0ca8cdc83634c84002410f80aa157c08789870706319c64883111931043e2af8c2d018e0154087828b070630c2087c55f03621e3c08792df0b12015402f806300c200142b28383193e32445ed8c9b072212f41da93970fba00540fb45658abe01541c18c668abf06c43c7810f25be162461680c700aa19d42bd866d0de2261c2af87810aca31c463b8c6b180e1d723c0c6750cda1bc464a857b193e32945ed875d8da22cfa2b2c9870cea1e3c33686f125be16242bd92dd167e2c848f884bd11b2065461d455f930e157c9788c788abf261c57741b1836230b2087cc2d01a6349c0878c2d01a2031c61b844919b9043e1f6810f185a031c2af8445188d157e1c1855f0f1e261c2b28c431876167461a455f8f1e0fbc4c383830abe15963c783ef0cea1a0433686ed24721124277455f800a15e42bd8c2f188630d461c830b11f62ccc47c858320ca089461943ed80aa32a2087cc2d00aa043c0d885650abe32820d8c0d31a4d043e33a8681021e14cc274410f985a) (ReplayFast.packedGroup 6 0x7042d748bf81c64f0a052c6ad27f100f635693fa802700ec9b1400d803e0fcc1169064800f10340068747014a001c009803c8b1b1aa42c6406581ae01921a0c7311eb20ad493b85e9068122f654790e09177007c1d4848b201a3fcc05684369057121c284882a917317e42ff845a916b050c0a086d6915f035413c88af2971098e131824f089d22ce0bd931e915f09e4105923c85ff1aa417f48a981224e22451c01f1ef5042600f81088e8b00d43a24897819243221d8c7510fb202dc00983b0912b186430d8b38912304f416983228f87054488e437b82461f0c1bd488b8162097c04a487f890e1b14847484b80fe01f42ef482d8186192488944ef803e192436583c70b6a212c59681fb200e431409684ee90571a6c2574809819e258a3fbc80f0f4a1acc18d8789062616dca1347a784160f6c0a280d900b11e761938793a66e04a237ac27d04f63a6236ccd9f1b2e09e46d746c78d8a1a6c404468988ca42ec80988032965197e15391b1051e3ef49e0462d9bc605fc6b4402f805600bc0b8462b8d520dac17d4625813205c2310c181263d178600f86790d0a2954a5480328b0700e48ee45338d520b04180448182720492119c7bb208a3fec42c90210a4d07de00f808720a208b43764079803e03b47bc90510dd901de00f804f210901ce06680b88087134c90d802f07910106184931c807f3c2c6b5840d1e0500f601d840d07aa1f1200fc233003e0ac4354836d28d9007e0fb8233003e242c1b6803c803f00fc2f080730d22187c0fb94cd003e231c8528235295a0d7c451401f803e0d6401ec2330d5251b433c803d00821c842fc860904e1007e01f80730bc2428c4268f750086214c4078079063201dca66801f03fa1a443da86b30b061b52021c533299a22fc3da8900807f00fc2f0914f00e500fe119862511d614cc49486b3299a22bc0fb893500f20c6403b801f03fa178403986910ae21aa401f804310aa214c40c880f10724fcc24080ab285a16dc36c84f1096101e61198041186501ce3128233008601cc353891680eb1a2c9024073846607dca66807500e600fc00f8041008601dc03c862d0d4e26141b6862103fa23dc17c829b06e60c6419793f512f250b431b862b12e918b611994cd00861a9c45c4625987a08ca310c621046517861198f5d00861a9c4cc82330bc20a6c310c36d285117867ae898300ee01e429985e11eba5334461863703ee26b4119801f00ee30f449781fd120a08d41b9942d0f262642299c98b046707dca66862d118e08cc49a82351eba26b4312835d056a267430d88a30813188493b423383ee18b44ce8f5d135a186c3128693299a231c31b8409046625c4299894d21c21194416423383ee18b44ce94cd118e18dc312807500e601dc03c823313560d9c11e9317121618a466f898488130a6c01e8041081119161b993ea8c5b191482092930d822bba315c6bd0f4d18960fb88e725262374a6688a903ee239c00f807700f21b1c36081ff11b6237c2ef90cd119918864268f7502ca0d1a2c1c1f7299a231c2db85bb285a22ea13bc2350c4108ce01f80430dea1a148de41f78b0603bc0fb865f11be0dc43169317047a24a4119835b112908ce3ce858301de07dc1b8862d262e08f449483770c4a25fc15486190c1208cca14829b0cbe237c31e88111eaa1aac35a87b9230a26320fbc58303ee0da43168c4283ef160c32f827703ee0a6c31542778d5a1e7449288dd10220d6c44841f78b061894356865f0f3a09dc1b881f7127a235c408835b111507de03b80790b06189436785e10d5a1e7431e803f0d1a18642e28fc90c9e4a2c1bb882f11a21f4c0fb85868cbf1a8c2c1c5830f3a09dc020890506f239da2c1c2770f3a00fc0218583053650a41ac836706da24bc47287f71022269435b933912bd16560bc8e2a8b0716543ce863d04ee00fc020858311ca30f41978905125e0be411a83591ecd160e2ca827713321e74a66801f00ee30bc4c186190b0608cc11a892f06ce4c5c0fe89050bf2402c4318819103e4fa461889910b6e504a2c1c2771332165461789830c3200fc021865f112e20ac61885831bd60b5c1698ef306fa3b7a32fc2771332165461789830c321e7431e803f0082010c6ed9429287e0b5c1b3864f125e20ac1bb865e8b2b09dc4d2827713321e742ca898310fe3f222cac27713321e7402080430c521a9c2cc859511ca1a242db93ed1209225e13b879d2816241243fc3791209204615a920a8fef1ab41ac879d04ee482c15a836d11c91e7613b94cd1eba230a315c371285107de16681f68b0b0d742964533807a010411e8367256d14b61bb852c88130d9c1344277881209dc4268f3f117a250c812440984ee213479f88bd290a402c4788277109a3cfc45e803f00864ce4a45890084ef09dc45e861b008249e48a787050d161a4c1ac84090a661e6c46b888b2136293448b4533808624fc35388d2881749e43299024881301044a2879b12fd09de021862b04ee21548b890e1183a3104353897e84ef01cc03c8409117a101c23f803d0a6611943158d7500863c7c20580411cf2349431a85850c36533440f87f70c9a19442db85830b2e25fc45c8277095118ae29988bd0c6a1614a4294cd007e010c99c88b28b0b119430d886310be207c39886510e0a0a6c1ac94288a67102445e86350e26))) (q (q (ReplayFast.packedGroup 6 0x1042679c32f14e9216e1d080328a771a448d540bd857a33cc4ef80bd136a0de467e8a00817b0af467989fb017a27f468989f50a761a2c4ff836f10b63d244fb868913e514ee67982bd017a27f468989f51a2227dc33c853b1402216c89c89fe9a2333cc15e8d1313ea277c05e89fd0d6627ec33c84f51a2a27fc7c0836f140252144308d110fce203ca4b85b70dae02ac18491732249345667982bd0cf234549498a009a2b33cc15e8d13254627d2689c2bd19e6277c05e89fd0d6627ec86f8a011a2a344a68bc85324f1345615e8cf3017a27f41b78d15269a27da68ac2bd19e627ec86f8a0110fa522c68885bd09de02aa689d3ff13fd3446431881f137a3d244f94d038256056a05ec2bd19e627ec07789ff0c363e1c5008635065e21f415f86790ce21bb434e83f3017a42e449d40bd93be3e1c50086b901de27fc43e8387071a0d640db80bd13f21a4494a4cfd8cf24a4a67dc6790ce244c2679c679252633ca05ec5d30b9a175467280bd010d33ce679837506e653344e34cf7865e0e22679c9f106ee53344d94ced8d6e278a46dc2e71f3520fe41f88da99d724947d34ce982aa03ac0844cdf9eea3cfc15b837520390ba635482e899bb46348054cdb890e141c258401f809a007a66cc3db2125335e302860f08b533569b787530765333e04c809b0529332e02983e71f5d330621180e707d2053c9cc9305010e00ac0f292be997b10ac90a4cbb828641ba65bc0e1009a0564084459382ca164a65ac93b214d32ce31a8c3c9907192464147bd82ca0d1c3de8f849963072c1004caf86e627c2656ce1f06123ba255cc2b5056e2ae23d1c2350f4532ae52087a3178932969dc84b0963b1ae435a86b716393276061819e99270ad4649415b836e056a64dc0df010d1e163c2817099330ff4320845a9007200c2a54c9385662c0a645c0510446021a644cdf302e639aa641c0c32201320624e928698fb1f847fa8733082531de0838687225a05c2639c18d071531c623e847b010d31be9238f3098d7065445c4c6382fa35ea62fc3791369317633c8fee98b70dd44e44c578d8a4eda62ace2b1c7a192c7224c4b82e24aca623c6c528be1baa621c03b007200d46af4c4198822ddc5988373152531066208a7106f22c0a620c37706ea298261ec165290d0c4e35c831289b7120c26d42f582ca239200dc01b05ea05c261ccb0f05662b2a619c6c5160130be349835d170530ae1ad881088270fdc30e84650826149260ec23506ee0d12427c54d109e1c12607c68709560e6c0024bfd830235725f2c2c502da3d7a5ebc63b28d1161e34687d3101e161c36a81cf06320bea5d3c31b0d661b5a5abc1fd0442088c3764b2d845208bc17f4af38d22435a577c623250642ea547c7972909299e897884c94a70ad45bc446f89ea3e442de846e949718e431a919c937f0bc40a344b989720dd41bc8a4a935b0bec15f81fc935700d4068902e91e704e41e884bd09f9104e2a6817508250d061ae834088df035c36b86d3116a11ba2ffc5ff0c0e107404a938891cb44ac49146538ca61974479471b86ca239238cc9230e321c6c7fd91d0934b05747c244df8c524f42008c20b247a1d3c05a800f0022137a4ccc309025125fe36185cd0d321bb21a4c2b702ca0d224bcc6c30b9e42a2491c97901de248a4bcc8651f964754154492390ca3f2c42b89230e321c6c32985e30dfe2d1a491c8652021238e0a2873a919f0fdc4df90e091973db49bd45a78b4e3e2a3d1d0bb02ca4f823bac1b9036e021a170c3a3023200ca0c3c36701de0d6401c803706da238c0c3887b119e1a4c3ba911b10a61e844cc82e08eeb186c491418781de0db44718359030e21bc34987a312fd061e077836d11c60d640b28035006e061c3ba87730eee1e847ba885912fe46dc7a188ca91c70d6401a8039006e226c49688e3056a05940c387750f4225e4170499d8c36479ca42497f8d2625fa4ccc2b311d1264636086ee931706f429c81bb131615b24c6c29b2409262e23d88a2930b1a4c87849838536433a4bfc039006e0d74a3e49798cb2195c01a803702ca061c96a877286d718a411e836b2842079c7b191e08007003c0018975819a45dc05b4971826e0c2447593371f39258e07b816a803f007c5ab495f803e2f5a41fc01f107d15be00f856e8e3b007c38e495b803e4f321d2c01f0749255e00f909892a3007c9de494d803e41424a4c01f2029251600f8f789287007c5294941803e478a49fc01f235124f600f91ee9277007c8734935803e3dca497c01f20c9209e00f88269093007c4244929803e401a492c01f1fe5245e00f900c921f007c7f4490b803e3e82482c01f1f49240600f8f948067007c0194087803e021a47ec63d0e4523e6533837906ee2c2a47bc681299e0012479d0dd0a4523c600f83ef208d23ae09b812290d71874435406580960192152c0cf05491f4607b87d091cf012c67d48e5857a2e9a2c9c6b70b25237e01c94928e471adc39145af809216ba46ec69122f513be29f84ee91b71bec8aa48d78d262bca406c68b1019105e1b98416807b1a3401e48b381ea22ca3a4c3cd0e9118ae15e862a80870f9402148d584124e82246c0c9265d0aae24682aa91a7031c97748d18d52457a466c6a920a90bee35482fa86031aa418042fd8d520bf2463c0471c3d230e35490808b5f) (ReplayFast.packedGroup 6 0x1924a3c858ea2f74d941ca8a58a2ef1a94937491f914221d411b887a8eb323e43ac8b9306e62d323acc8f9155918063ac88a68bf315f42bd860b0c06247a148c5f90c020a42802c13b022107960f2900488030e8424982c3058a0d2c200803285330a64416920ea2e7488410282bf05f510be1fe88b9085d137e0f284dea2cb2f94a10811ca2bf00a40e4883ca2b3024c07d8170a2ab0fcca0285d6a27f0cbc1c74f8f87e63e3a2ccc1df0b3144b624d9432a2572dd41ad8ae0a24f033406c8da28ad714a42b541db90b6076c7bc50cd81a2034c764462d8c5a39627e1cfc3184330848668dcc9aa335440bf8dc89e87186c30e8a0c9a873d0c6a14f1d830606046a743d387b20f4c78e51259c8237c40bc8d78a23b0fbc21851198456415a889c3670715440606480cf1a91431e8638388989b18242fc826d189a0b1a87dc17f1ac543a60b782c300653c7e3258f1ea1cf05cc0c08e32a18b18bc12986149c0b04cc09e8e04a0fb43147694e819cca3154740817320f9437687784a108613d0e06a8f42a1b70ff421ac62f086a126421950d182f205ec6b450cf8c5e09ba866c17f1aa943266be8df51cda045472250c784b60e3270bce211bfe192c70b50c59d0e167476150c18c963c6a7bcc62f047609b2737c5f929b536766ce8f789b7339bc6eb8e9d1d1e37f41698d209acf3b146b380cb1b7100460658010a17f0c441858edca15b38446fe83071c0942a619782faa14f484c6bc50a5a60a24d284fc2fb023942767b28530a13739a477e81771c81359e6b38ec483ef03940fb509989460baa6bacd631afa192c6ba509780e201b428e4def9bb637d43258deea12b02c41338094a11f3cbc767864b1e7510e65968438a10b50fc769508187de11fa06fc0df03ed41f66ed864b1be941e67de8e509a9b35347344fcb9be239a40b98e409d03315473281731bdd26064c08dda8deb174404346d98dea1b647408eba9f7b376c0b98e2a9ccb39947284ee18696091c1228f869d430ff48744e139f963ef26b3ce131dc23a846dc8d5b826e360a200c401013d354e6ad8d531ace05d47184d5382ee354a839cf8b19620bfa838c5fb0c1610ba492c5fb0c1610da42dc92510b63fca68fd2bd17ca347a837c24700652f8e3068be29d0309fc740490f8d061a04487506d92a20bf2832cabb08ca2afa6e5d2bd0065360e185801084bb011c6c1424b84ba092a174c2e91d6535368568dcb02ea353282bc159067140361ad836116193fb604292448aa32b0c5e6861b0aa21c12626c5f90c12180c174826c982b3fb460b8c11989a30440b98c1485d71594175900c9c4708b464d4d538306354a6adce571ab605f471140a981523ed282ac9d1144e0d744fb5053948627f41ae89d88deb1bd436c5051a59e431a823c3fd27f9410610f8cb084e317ec3068270a0431a942bc84a120421662816c24d04be1852810c15301fe488c2b2501da4e202c26e7d021203a373a810d425030606046a6501da3fa356a80ad2f3247d40461f583aaa01b054c87b44358c5e10d2803d379034d2fbe2b8857317dd4016352925c9d1329742328a609c03380476a83111d11099613293a49fe700cc48b83989f733db47dc924a98ff05349bc4bed827a31fa561cac328322fb24c0c13b13013fa6349904e9fb30fcc8164d4b806e00ec01a8d4a9d674e349128eb29b07012c6c14d5f840e080c6af4fcb8b72171459f47f7854a1dea3dbc7f70f6d2fae1f290be8b93171c2e485bf17d523de33688f69f7b2ce459986db166d3a2e18483111d1529ce3388a729f4f1804a2a490f8216243a7d2c4bb06053e862ef85d70452515a6cec0d51b393de67bc8d9c9f3304d4a3a81ac9ef303647bc4f95811600d483e4eb38afe1a1a3ebc0f70fad3936028821f010d34ae69584ea9b1b086c7594bcd979a0d426c5c0d71c9933866718ce10d0d326e0268c9a9ab3014404341f3838207ca2e5c0f70b950c9618583249aaf355c79983d31e49355e1ee83cf1e593516112822b05f1350e6a18d8b018e355a6a0cd451ab2034c0668d409ab335640638d8c9a8b033c06b80c91a893e1e48b84b30216216a7c0c04d01b6021a726c0c91b793676726913f1b392f362de8bcc9a87033c0648d428987120c35f84c2918b23144848835135d3dee1f9851c8653085c09e925f06513de60658d8c9ee7108c8fa4f6f80a60f840434f6d827606b26c1c0451b053d0e06580d11a813c9e0798126998f02dc3a58cc69e0737d473b8e209dbf063c9e440178096005a759c3df26293a3613e80b49d0b039c23f412f8de2146c284812e9cff03dc4b84015802a07ca2c8c6990b2139e609d8173270a492a73bc51d096e398e41491e51001391e1f284d3029a14723e2c03b0f89255625e89549c7b0e0c12b82fa8b970c242e54de18bf6182c2194d9fa6de365e3a9874885db1aa417686869abf357c6cb821904163a326cbcd5f1cfe083c7594d5f841a086c10b8e849a6f3a3c1058eb4816b06b483880b48ac7158c4ff4d318e3a0fcc8924d2b83321392694c21f03f9349606d823b1079348e55e8adb06ee293a690c1330612010499b83229a3f461c019431f8d9613aa13dc31f062a04e436b401184f6004268acf2f1af210347904d138426085c739400787aa001a2cac5951ac5344611b8a4099fb08b448044118736)) (q (ReplayFast.packedGroup 6 0x11141038225060636e49a290bf1c263c8a05fc001029a013c1f789348003000487180bf000219d41ce91cf07de127482e8bfb000a15e42bd866d06b213c426a84cf1a7a30b41db83d90fbe15441c98ca88fbf31e49298c64899f180c30584cf1e82257c23044d580020e748e783ef017e41745fd85790af60d642788509093a10dc6088551242110de2bc857b202a48421cec0bf0002126433685fb0af614248aa42e385a639ca000c0bf0932142424d800107e60b8c365843709a90b8e29f800107e60b8c0ab81b9090e29540438229017e0e74284879b184d1f2e85b827904fa366a384ceb51bfe376c6908ebe8c1f0f3c66a45959bd235bc0bc8e3a885316546ed42e385c600041f980bf0a12126424d842909ab3e84298442985c602fc24384290d9614c424d91b6899b17f4307843285c7000405f84990a12126c21b86cb05c510de2eb862722a910a605f8499085200040d184cd05c510a600084d5017e1264171c38d245a486417782e3249217f48e542e981c24202069c391079a0ed2053c3cf2061027687d8dda800302fc1ac84f1096e1424069846307de121c24c800103564efc8e3853f080e109481c852f0aa234fc79193451e5a134c2688443088a06a404e8752800302fc28480d300021f7c29887090dee14fc84080e100fa1264243849b07de417405384d51c8e0ba49e4826c814f034c000853f210203840d3400f8aa239b2000c0bf0932142c28480d306b240e4297840707de127482e846309e212dc8e380a71a8610dc3e585510002134c00740a7880e0fbc24e905d088a10a44a381971e06003e6a8800f014d251e8648c2120291f7e24c8fa90a611f2e4a38e6c81a702fc069839d86e214c2069c0d3080e02fc25b8e171e62132c3ef842b093a37bc4148d571e3e1d8c3e5839d07223c94796864b1d851f7e7988e170a1202fc6ba85070a1612746f787df1cee063c6a5c17918a91f7e25b8e171bde20a43b087791aea2e7c73247538936467489643d390520ec43b3439386fe1bb2034c04b0e7201a43e587df072500061e980011ac63b0c76087531b450f4e6be8f2d1e461d4c6e340019a960f4c10c8d71000204ec6a78deb1b021d4e3a4808b0ea602da000c05721120004396874f0faa02dc3a48db49ae3015c6f68d73060636dc09d8f94928f35f46fa89471b8d308e3bd8b9e87270e4491b83b4860737b40bf8d72814f04d40238ddb1ac63b4c7608829019e05fc1ec87670726160c61182c91ce6083c1818e86801f035409a840720ba003c6be8df502fe39ba007c0d5026a011c82e841f1a96101c10c8e8d1ae2353c6f583d90e721cb48338761024a003c0534d71826a011c414817f0ece4e8c6b84e8d81aa04d482e8407083e3a347378d4e9d1b086406a81351052308c3b083d90ef23ed46b84e6f835a1de43bd876120ce4da40924dd381ee1a840924cb781ee4b8a626d08308b130e62658d1a984f175c8e182232001034e2678f30800f034c0034be3a2d245ca5dac16d21d12ae655c8c38933304d44cc47c381fa1f0a448c21311210a960bf82a494b304cc9314a25a0a246ba4b8c60317c517fe0998f268bab183c2ff44df8baa137a4afc04d12bd074e33281d2929318dc8c2407987de01e2402c23914491fde29f8bb4801700e40054745806e457233ec0cf0e89043e347810e8cd718cc40244a38df6252221fd0c11e1907160ba8c26817f071405f837f05e2051c04b853f034502fe0e2837f017d10a673093451cbd02fe0e28507085201340ac843f045e02fc043443f838a10a484788f70a12121c65b843f01c2112c84091c7080e45dc249867d0cd64312249d45d202a35f47368df50fee2e7a214c1c506fe10a429f91d5034e024c08091be885351742144437a38e40548c58d7c8853350c78b8d791be239a47678dc302763a320e2c437038a128c69a8d3305d507160e291d10852124c8f081910feb09844b844938852474473484931f7110a647b85070a16121c0e291d101ce463c74284b3080e10a429f866b0fea021c1038c4d0352134c1308dd314b13136129934694b337c47738ecf1b863ca4790813d01964d8a249c0d501ae3b120e2c1c5094634d469982eb086f133479c44218c0a183c23044018bfa183c21b41c5a3a2142c2838509071a06e40e28df1224a478473b81911c3908c60ca8f38838b23dc28485070a16121c23f853f22ee4acc0438401088a0644060934b0e5e19a4339867914b2175c7c38421268e07240e28230880314fc95983fd090e06a426a84d3025a11843028e6f092610046264f03a02a3c0a8f1c6990baa1bb28f0c53f08b2134c0d4434b869618528eec6b9139147560cf84cf034939f66f98e7d1dd1474679c818f0719232e6bc8df11b8638744658828a39b3afc6ff83091d690e4e6ff83931bb546fe1b38170a36f467437b836f18ed46be305860308b946ae29f8458a353133426a81a6a33b1bec8d7518d90521d843bc8f6c9d1b022c7464f1f9e463c7c7604dfb86120c1c6fd518ba426371a7dccdf11cd23f2c7dc8e409e7b3ba46f98f3d1cfb0b4c73e49719be23b9c7678e1d1e2e390473d80f505a625c279ecee91da2390c78c8e7f1c3d3cc67988f3d1da1004670f8df31dd2371478c8ed11d5a04cc18480108cfb23dc8c784b30cfa4312770cee106ad429e8538dc2a30f) (q (ReplayFast.packedGroup 6 0x3afa238d0c5212910c66f78d4b1ae9061e24e803e812b1c5c42f87310e0a16aa01fc095030e00fc1c08195051e055c8c38beb07ca45ec0dc875c807f06542a1838102ae12842188a251fa619248c3829517d6184484c86dd211e2f845ce8b7116560dd401f4187812a061c25084310a860e040ca8157144a134c2388f7b211e34545ce44d3a1321bec6208d0488e310c436e908f17c22a345ce8b2b06f200fa217cf171c3a3b9c7678e7f1c81061e0c780950a860e040ca81930372061c21784710dba423c5f08a23151a2cac1bc87de885f055c217923917d63dec269845b0b5a184c303442f82ae10bc3aed10f19161cf20c3c3810c121144320923b0c0e19e42388357030d181e303835124720fac5398357188200fc5884607885e080c111873c885f1b6489289ba812b06540ab80e3144a1fd42508607085e025433992732129181e0718607203a009c3ae44718cee19a48a9418787021b746208d5f211e061c7068de51e0e3c2c75d813308e110be0ca8a2501c6055c91c8beb07d631ac66b842f2829025651280e302ae214405882671a6a0252428c3fd08b61c7439e85d110a249ca3fac18f0702064c3fa4a51818e4e52492c20d042e3a1a479d101018e3642461c3e7267e322a44bc0050736378204fc247013d212633686830d02303a388c00507362492051c21701451b966378e6a8547023c15146df9a7610b2132c6e50dbe1a1a0d9c30911d502266998088827f28445118c071409022679c87110111039e2e288c2811302240738b3d027e0674a668c411aad04fe04480e7036604fc16494cd258a310484d8daf1cb638d46f280c917e904fe0a38d732136377c7188ef91cae36a47768a2913ee04fc1bb8896836702240cf40b9944e28a489c8a108113066c0cc80e702ba197c04486fb257a45345f2816f006624a413280b907160ab40fe81b31d2638241888c38836721240d983791a9e28a20d9c9bb06c2294205ccf0f1cb638346d780c9028606cc3bc877d0e961fbc9bd80b911e635ac7838451078640b410286d8909327941b08ab284cb2edc5f38b2f15220de447e408981ce197c6208f0f1cb638346d78eed0192050c6b981b30ef21df43a587ef11e63c1c682844d08a24dec05b9251005e35ac0448033109209942994d73a0aa35c48954c399df2395c0a18e571c1236a40648c39036535c682a835f06c22afa6abc44908a63c2c71a8f0f1c1a3c1c25e8cd888030d7c20047cd976e2dd459781650f9920de5138a1113ee27945118a1f09061adc15b94850ae21a4441b45998c521662588cb53174208dc5884d518c4a0d425e9c6b1177116ae5f38bdf17b216ac2dc8bd29a9f0d84571491186ba1002465c93b1881039e48880e707120e2c96280ed045601dc1f484ac817b02f417e47d1846e26ca073cf3901ce067c22489108763035c3e840e781ce066479c40e79e7224440738849033611041c492b5071652ac1e58d3f0761212607d809302e2212407d9215229a4a12424c171257a353c424885b07423fbc2208fa681cf3ce40cd80e7080e232c6e790a69197039c48884470716093469a841a81cf2444073819b08823cd470e8f29097a232a073c0e71221353e95e8be5006502a606780a8876339a479a8dc31c3a3ca40a180c9035a12f41d8877e9a8719dc2554d3f9dfa348673481831af1346673481811be1292635b86b913c50c3e187900d15620ddc5244d1198da2b2c1af8afc956340345584cd5a2d6275c51f835d13f5039e073921480ff01fc7d84cc7963a1c52626c225010d30e69da8778984f03246634bab828a3632149c69d0cf23da20fdc1fb052517ae11085ea962b2d7458a8baa8e9b27fc3a68a428dab1a3436a4c218d6e1ae458c43338c6a521a034c33300d108ee11d803298232d849518b76899b13345ba456f8c1a1a0c2b7835697f72abc8348b94964f38dc6f381791ad9257e4af82a892ef36ec7638ee31d46360c70a495f93f634444f549479c8635ec0bc8df291a702b442d47df9bca38d40bc8d6a8ea72f545b68237164d1d3694c8a46899b13345f346f797c22dc411b8b2a8c4b28a42e4c9e5046e27da2d5cb2f17b233745484551965e0c6c57044d5821625b4837835683b74d640ed44d387d64472267c00507b20f3468c44cd846e2cba249cb8d15ea20445534331809a014c22c40bf8d6a20dc81d40698662021a02acb8d06ee2a9a007c90d12ed000600080bf04aa15e42bd835906fa0e045ee92110b9201540078d3280ab001401d85790af612dc65f8cf1195248446938215028201545e6846500d230e469c400f8af62f747c784f108c60fbc82e849d21c615e42bd84370b56003a1dbc3b71cd502fe1b880be88af4e9c3a688d281bf013406f44018c3614b21c9c3091bb902fe29f900f0002141c28580bf0702100471191c70182096c29f8509090e0ff48cf845709a613440d18393093213343a944018a7e31321dbcdf302fe35ea1cec40121310c0e30d8fe31fa1092e30d9028817f00041f79243070202fc181853f0dee0ff412543038a160c0a125c1a70896092a181c3030a7e3ce21c9d039080e069c24980fb1f3e0d9431243038a7e127400083ef2486107c0768e4d200202fc12d838106fa118c1ac84f1096e14247c79039001e3e3c1f79243207203b4726840709e23c0c6a881a71936) (ReplayFast.packedGroup 6 0x16a2d9c5190a362f9c2d980a117ce2ddc1af8ba11f96043426991d72175137e25d8b3d013e2f9c2e8853116ee0d7c28c851b177225cc26990db090611e429180871ff6137c42b90a317a9174604f8be70a32146c5dc85310b672ddc1af8973015e134c043848309be148c5ea8ffb10ae428a0e2cca1038a32120b9cde31cb205cc71945ab8d6e1ad45d8456fa16a3942082c679020913565b090bb16a5027e25d8b3d013d11c631a91d8813f03bc28c851b097600fca53856f013e0c8414a8b61133a2dd214ac16509a9027ea53869b0a363274324809f01860a5423886110c1a04122b7c0ef126a15ba25dc4bb1422288c2d58a2889ab135419044bb81de057425d8bb317be3e147fd85b306be0d845b8914d15b916ce432885717be2f845d986b70e2a16262f18704897705742c484bb17722ddc5f3861b0906148c7fd8857223616b68a68ae28977057425d85ab82ba0cca2c4c4d517722f9c1af84830a463fec42b8fd0897718d425d456f86b244fc6b944d58c6a0ccc25dcbb70c363fe2238c6e1071911766518c6102fe30a221ecc891c8510c68ef8f5b18390e5e68c8efc869b39648738de30697127477e4343a44239d2198c49d1e7107e6382884d1e7e3dd41a18b7716e24abc58141dba00e069204fc51b0a3224ea01fc72502ae027c7bd803f26c20e0c91c83eb07ca3fb41a884f103b606540c7824918d6461c875834a83b7027c01f81f91fda055c0ed8249a8420ce20fcc09f26c2055c7bd803f07060d4479886f683b70a5c84b8fed031a256a04fc157037200fc19a871d07061ba437085191216228c2d9804d12ce0a3c83e87cb116d00fe04f936107de00fc7bf8157277e07e41c081db167a2f9495e815d031a05bc1248053126909261fe846110b618c4124895283b7076c0108023189507e60fc8367070d0926a43897283f3027c1f780eb277e0ff401f93611efe055c124818d031600bc0fc83310e3a24749b285d10e790cc6620925107fa118432082051b623b6c75e8e0f1d360bae0658d5a83f351ac7bb8b4503f21c72124c09f07de03ac9df83fd26c203bc01f8f7f02ae4acc043834d03520cc412483970e7a174402182ea873b09f413f8e82872f0fbc36e92c5188240e43038f1320ba2c9a1a6c09f070e0fbc0ab80eb007e4acc0438207277e101c9b08f7f0322030c222844b1882342476d8ebd1c1e3c246838137069a35b406880131e0a1264789434d84a6106a198c6030b121182175c69b08420412124d46b1eee07e402141879c5235840bc8dd8813f06e401f8157030e027c7bd86e30dba0fcc12486fb0bf20cc44ab8105001a08a42e8838705d63cf40c6834d072e1162124c187013e00fc198800d28f6310478c4187807e4dc204fc1b9007e0cc404f81871fda256c0c68b3c830f00fc04f86fb02ae0e740ae851904920e041a6947b030e3cc49158be117662a345958a4b06f21c8a124c18d066205b495e8929049211721cecb3d013d09263048c5d0e79027e01f83310372092491c8fed12b6030c1f584bb013e0d42124c03f04920d641c0947b1e620c865f08a2317662dc454686b71745092601f833102ae0e1c0edc5191269061e33786770dd900fe0ed93610d3603bc01f818f02ae150c59e81870dba0e1c1908078830f063c01f81db26c20fbc07593bf0a86111c0c9815707de0ff407786cf070e1cf47268bdd0ce619e41248f5f230635cc0c388cb04b90e664948ff286971bdc3a98625188247b42e284d31c71076e01f818f032a055c2a181db24722fac7bd83eb167a22e48758351070e0a9c04f41db8a8600fc1c381b9031e06540c9815703b60d4c7af86090c2619e439e8cfd08b5076e077838703b60034190c96f12a623d44438973233624520edc1db070e0a9c1fe80ef0d9e0e1c0ab85190e7a393433c8c4104ba35cc71e843484bb38bc76a8e071dde1f5c74841db82ae0e1c15380ef0a621b3c28c8e4d18823c5474c8e351c1a1f5c76c409f8dee1d4c62085c51e3500fe0c781950326055c1ac8381007e4d8407583ef01de1a6ca668543064210f4220834b03b611fc0c3808723c60e6412e896d1dc20b1404f885a87331c44250839c83b70fbc077835908fe061c04381db0942411a0edc6770cf2110408581da869700fc0c78543087a111c1f794cd277e2cf46208d0d1882343c8624321807e4d8407583ef087a0254248849d0932055ca6681930d3603bc1ac818f088e11042988399084a061c04392b904ba1bec26a856f0695097662085950c0d061e4b7895312d226744b9409587de417201fd4cd032a150c5128187007e0e040c7819302ae06e421885d5012a0d4491c849917d63dec1e5837104ba31ac22d90eb0a62190420384711b8e37d47758f331da638847228f1b019a00dc7028e7f06421f92238c351179a4b9a04aca2506b203bc298849b092216ac59e8359188202545f08a2317661ff45b84095988214c41ac8d0f08e21a1c3188641056209843cd8607188202545dc8b7709a6136a04acc41163a1f3430d80948b5703bc35586dd167a40e462086070b5a16ac5f045ad8b5a3152303c837145116b626987cd204a186c8f344d382ca2dda218c543030e00fc1c0818f02ae134c1a8849917d63dec635945b0a620da421845ab951a2e8c5b844d381de436c29844318dee10c4312443f887e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68604f81a10f722c243fa94cd14ed1fd65b286bf037a14e431e837916ca1c5c2b5885f222a2d623dcc7f5163e08dc15487b9299a2a123dcc35f0f6a1ee440c89590a2a19dc4c586f323462ef20ddc0c30c9206eca644101820205c23f2c3770fc91fd60de853925461a2c15485150fea19dc2b680c30c92532423d81bb834e040442281708343027c0dd81a1110e2c045b3868b22a20de4a668a6e910f4a8c31a86910d162df480c87b789ee2d6a0d0c515034219dc05587b71602244c4c594cd0de6189453747b7837a18d429c87b7290d19de28a86c30c8229d4a23898a837732cc30d835f0a5a19dc4268cdf299a297a0d0c61b0a7206f42b681bb08c611ec7e88855103e0b742db86f313160cdc19a8077009a006c0d048518d5a1adc5b348498d5e21022b5c4770ad5210631985bd2882167c0f583ad12f91ef61af87bd15f6213415a81651eea51ca2eac68b0d620ad42ea917e8cc740645cd4661965a2f421a2c35f0906059411983448cb749845bf45278cc2196c3318526906f29a411b8aaa8fff08d47a247f586be1adc5d187fd0fcb0dd453247df83ce21023ebc68b06be476c3e6c2b70d7e17523decafb1fd20aa23dbc1771cd51ece3618cf28f2f0d7c30d8fdb0a5a1c0642f873111551756426901310a6120c9ed45b386ea164a2d5c6bf090605943cb455195f230ac55544718c5e22ea20bc36d19ed0fee1af8ab0813f1c9404f41f98562161a01fcf5d013e00fc09fd133252500fe0fc809f027e2dd45ef8165007e0d4459785d5103a1ee440c948f209a2f6209fd4cd027d0a56380884d2026059429285230bea19943d9413f882e0d44345809f027e0d7c5b88a71052a49e209fc3510d1604fc5b88a710c361c0414ac8551032150c89d8b03291e02aa09fc351027e0d44345861b0e022154426881f20263dd41fd8665056e05945309437209a2ca414a880c882f07e401fc09f007e464a085c11902150da6a20829584f2506a0fcc09f06d235cca66835103f20a5409f41f996ea2b845488b2f0aa207e455b83730f6e1ed214ac68b0c36413c4269013052a2d8455f86b10906324c8d24295852a0fee0b283fb0f662a0c2fa92b087f708d42d54369a4fe027a0fccb7515222f6420b8b2e81730fec1fc927c813f02e40fc8a2908e20da404f4471817207e40778d5083f302e40fc8471145228448c0942113760574a444471817216ca218c377086107e62388b3d03f117ce33c86ee88e302e450881f90f7a05743178a2908e2521a293c5f30a4d07e605c8a271446186c0fc47bd8172289c4e886931422435c50241f9817228a45088a2713a235c434986b712d6288a05cc0b9238a07e22d6c6bf206907e60fc80b90b5a07e45f38bb90d26120c59886bf056646948bf47978d260d843809035109a17c4a1847539ea2400a39ec69315c91c8e24491608e2318f481346e38c7a13da370cce50dd511c623884d587fa20fa0fcc0b9238a02e48a680b9007e2cf41b3816d237a19c434281f9095e047487f81b7071107e605c91bd0d0a19c459e815d06ce08f401f85310dc207e426a8bb706c22b4a0fcc471184213545d98bb716322b4c0fc8a828dc318bc153865f04d609bc0c692a51f260e1226ac471290d07e630d869327bd02e60fc80b916ee2dc407783512916217c7fa870b09a918260b287bd0bde521a269c2b50d1e17ca05cc60906a202e40fc86e11772134c24186e315c60dbc7a48ba1282e1ffc8228b31103a527c54946e386b60ad434785f329861c2c5d046e18c120d4411b86f719662c6236ec4832985182607781f88bf319d442445ab82ca1eca14ac2b5056e2aca0fcc29517ce2ddc1af81f90bf20d4214ac1f906a21bdc0fc8351052a2dd4190c68b0f2e522a14ac1f906a213340fc83510d160d7c14a41f986422ddc5f38be10c360d7c59882b709a607e4a668c40864318241908b7116c22dd4055948510c6217c40c873111ae2afc58185ab16da441c02d8a710c4b16dc66e45aba7d2533453843218c1216ac1908bdf0bb20d7c31c90268643182419085ab0c4919de1af8fd08c1300fc33b8b7116c22dd4a42885f0e62235c55f860928b119de01f867717be2cac1af8b830d261a4456e8609179d19de1908c210c4b18d430387148c131aa4361913c8c0f0d7c39b45d5a99a2a42190cb2f06ea1f3214ac6351842306201fc725007d04fe5b8816517662f7c5b886b10d160d7c241813f15ba2b942918b9d1ff6215c8518f63179d04fe241835f056a3e0c8d28b7281731ab45e9409f9e9204fa01fcf5d013e0d4405c8295167a0c8401f809f212e0a5c14a8fed02de05b41ac85d5257a0e241c58d210066245c4a6853107fe42ba190c321167a0a52190c09f06420d422ead0c7229a415a14ac09f06a217542fc94cd052917e626985f886430574303429586420a54a45873716e9181e2fc8607176e0ccc5ef46078d5a1a2c7a745f997722f9c8ed84832501175604f8351099a1a2c1af8c108ba3190436644bb830a2ff204fd27f01de027c25d8b3d0b6728a45088a271446521442f87310c6a27dc9d689d109ee28147b18606813f03bc04f44df8d7e0adc41c409f89762cf426f809f177212ec01f85b31a9a128482384bb09be00fc04f8bb90b6635345f38b7706be07445d08d5309a643c464386930d2242645718bd50dba) (ReplayFast.packedGroup 6 0x151431a948510ca1ccc2918527296630f48324527987a2b1a291d48510c2203c31a86b70a4613d43478ba712422bfc61585668a4730f43db44bba38a15142988367167a12ec0db947f1f3e105a26dcb6518562a121fdc2a916ce2f1c4888a86878715445c84361856217dc1b094cd07862f2456d8bc517362dac545868f06b60ad40b283f70c3a08d431b852725ed0f0e1e18afb15ee1a2456843c387860d6c1fd8bad09a7120c0b286b109a6148a1fdc3c3056a0d6c1fd8aa9046a32aa1fdc3c30d120ad41ad87a315590f0e5c78b5f0d122e4a1b0d1c50bee1514298836703a23bf2158c3c305620fec1b044019d6239c41698dd886c35334077840115aa2f0c542836122fe18f442690271eea194c81184da88035334077865b0ba6100456c45d381de196ca6685d301de196c1b0861b0e6e1a4c7f282951601196ea6686350c5e1bec11e8367167a3e8c95e8be502ba05bc58e8cc70d76218c4b08a8916462efc40c8696886340e494d8ea087f70ac41e194cd01de1adc21883fb19aa124c34c871114ad0feea6680ef0862196c1fd8ac9298a0cca1fdd48510be1cc4077899d06be453c4558ac1106640e405585b719ba0fea32dd48510be1cc4431881910c218d4a6680ef08621adc46b8483187a1cf40778a7b01562c349f4865b20791cf64198b7f186e2c32218d4cd0c5e1bec11e8b3d1f460574218469783e22e1442d45898b12409a304c2b50c11104e7568ee91b8a0bac70f43c381de0f0a208c86310be31f443243c3856217dc1e184110d2e5334209469799aa2f0c5cb8b6515aa059439e441388262b645668d230d2d104e20985d395122da41ad8be8882749d442a884d10ae1f8480987331fd6104c5a84411878617dc15894cd0ba633543dc86990822059456247b980aa1ff45c646998d264a8a2e9d48510be3fd439885d3151e267493a865706be42c455d45d3a90a217c7fa8635187a42ec5ae43c38bee151429882b10ba6533459e91bd02ba0b0c1e18205163a1a6435d86dfa3222b5235dc80b20491a665918bbf20122a222f8c6931869174e15894cd167a46f40ae82c3078610c6525948688032af42008a4e88231514218916b06be52145478abb20ca218c43286910fc2207c3998ac1137a153431485b7030610442c844318d6e2674562843114ad136e5428c3f16c90e9e34c85d3074d0ac607782b11a22533426d840996d62f2c56d8a8b178a08d430d82b50811136e15894cd09b50b8e1718eb48b5b344453e8aaf14b62aa47e881650906194c15a86932349136e6888ab909b61b7c30d8fd1109a404c35d8165090614845658b0f0be216b236fcb8f15522d243da81651f05136e5ca8165172a2fec26d46bba0263e1234ac62f0dbe09ba2f2c0c126b10b7e23c80af05bd16866058cf5171e302c57b8aa90c8a2d22158c0ef0bee1f5c0e8c7b9167a05747c28ffb10ae1fec40c94cd237a0d6495e83c3056205bc5f281d10a8a1a542f286bb1ffe40e41d486310b6e168235dcb3d0a6224ac25d45e58bca17622d0c6bb0b3e16841d687cc8faf533459e91bd06ce4af41e186710cf22d5c0b78be50f7617da3e6c84707311eee95e81d10a8a3bf474b8531108e216c7ff84511dfd0f0e33c8641288e44841e18bb48f732f2c1b08ada8d2b2fbc24186bb0a461fe441c869515fa2374575469586c21a545fc47419fea505a36ec85d05510f2601883c88d771aec35f8b428b571adc2d546d38d161a4c56b4677a93a1492331c20920b1195634592788bef058c04f85f7037a0d9c59e8ff10712236c29483968bef06f425dc367167a3fc41c5838902de236c15780b10975179657888d71809040629c94770202500a2d9c5b70b8a40e45c040bf8ae602fa0b1c09f1f8e058a2d5c6ad0d722c821a2c16507ee0d147be4567987a29fa1a2c6550a4d058e04f84f3299a058c1a2809f172a159c53d456b99ba2c322b3c539037a159c2b58b5c8acf1b8c5b44345813e13cc1a242419cb235a40ba8e3283f709040fd44bba98212ec31644179af23bf40c28df0868b027c0b18344869341845fd4345a99a0d1429c9144868b0d1415b8417046a0dcc0b283490f763fec2b388351795159e2c986dd175d105e15b8aaf0b662a221a2cb23169e29a40fcc37702ca23f20b1c09f09e6058a0d0c68b0da5058e0d08163171e2d245e2835f02ca120c11987b5299a2aa20b1c1a1013e0d140b194cd14f9058e5b5809f09062c3c35f8939037a186c29c816306b20d84565841703f22e4c5af868b08ee406429492791702159c42985c5225107e61fb836115960d6449c861b082e2e4c3459279119e2154429817d0fc210541cd86a7170223742e281f8882f18dc0de85390a2a105c89f856d102e0a6c231945282c7027c0de85390ad62d7c5b5809f09062c3c35f8939126e24cc0de85391fa22154429884d0fc2206440f880f2026505c0b18161082e2e4c34587410b5620e455c836d1dfd16ae2ba8ca70e5621ac45a9376882f145433b898b0de6468c0554345868a2c9420b94cd1515105e0b2835f0c3608d431b837321a6179434885f70cc62eea1a2d4cd037a186c3dc83450b5612e43eb84170eb10d160de85390f9a15ac1a247cd856e0d7c8e9884d0f9a404c7ba865729210d16540823506891ee60de8539090605941af8fd1109a404ca0b856b162d)) (q (ReplayFast.packedGroup 6 0x68e0b08093000211541b380110126056490c83390442089c0f28fd7098e068a1fcc1610126069c24e826318e6000424c845504c20d9c0088093031248642cb8f190186068a131c1890879069e0c481a68347168426983790b421f9453b40938022062404981a31f360eda0d1c0931f8606240a381a281270624049856d0ad24f1421393750349024e34b818902c2024c9ba83f9032e098a1fcc09326ea058434b862d01264dd434b83f9084e3f2a1fcc093167a4dd40b084550d2e062400886e504c604ac89b8351002205840958339045e3a0437b4093831200440b080930d8a0cdc2628b3d047a0d9c1fc94070b120e2c69583bb12691316049818902c21b140d28c57009e13122a8cf5d0f01024e0b081890d2e024c2a88367072d024e00894bf02c2062434c8b3d06ce485465e841d01251a660b081890aa11a5e0c48011028e196e7cd81a28813083c00b416d82da102499c462d890e1a5a25cc6b3097117861888e8e8b5b16b4a5e8e248b5b05dc0c18d548b2b395471681751ac9126e11e849b18ba16b224dc4e700a6178221ad3c502190ef634c8e011c0e0c2c748435b834e11142734179a1ce05ec712410d8c5a03ee78e8d5d030a3742008c1890022058407d81bd0a0a15b42b48529021a340c0bc83b6866744044798d5c861f121c1f183e909ca19a466d417988f6429207dc0fb021a05e40c58011037206dc0b0848703120ab4199807114aa19e48de801a82f3004407d8189256604341c081b702c242cc22a82a7167a24d41de835b0b2a05e47ae830e877b0584283848704be459c3858531254a19a41de84e48667121c15689350a0e16ac2738f6f0961043600880fb036e05840c492d92566051c371893481f7062407d90c7076d03ee1c48147034603ec1b38785034503060bb8dcc80ab0ea435284b080233d740b090b305560e1c1b394cd070e0e340de85310c5e03040c5815d02c211540c4810d03720044000865b0936126415483332572168478c86ad23220152008c38d02c2121c060818d0316062408685ab09d219cc00842ab83123ce2060c1891e720e34060819102c204b40de838703124acc086853126b2093c3cd82ab00663de43c091e12286175c36e424f84c2251a060c387071a06f40b08531031206a4959810d0182243c1278f3c84c7121c2d592a4849f18bc1278263088a4d1c339934a84c709841fe84351a76098c273470b9be239040bd8efc821b3d7408646dd9e621b7236fc6df1d91131e1488804821b06240868161071a06f496c814703523ce4298849d094a18bc273844528b5062629f8160821b05841c690b3037a11540db811d004e121c96c8147021a06e40d580a101622cf429f8189070e098400081a90f36139c27484450d96175c7984189855245ac0c487730eee21648ed8b47171a337c6054011898e004237ac7cb1d7e3a1c13f8da28cb7196c283801a8dc7141c1de84e68dbf3b0c6d18ec11b3e38aa171c70905c6376a369ce3f02ea35da2f0ca6d0bc10936072824c8787121c1e146bb9b9605c234cce0106120c1c6fc46978d364a92126c24d28291a262d4901a8cdf3a2c6fd8e028cb7142c0ad460984421f720e8c1d1155d178627485ab0d0a24fa2eac14718ad174e18486d126fd164635686b90b21173e35c919089731abc5a1430f8eb20c3c18d84b88b6701142d9434f8df60d3a2d9c27d21e9123e09b848e8b5b062c1fc84e88b5719a433784e88b231ad459f4589976a46f2049c093034e154409692bd0bc246f2247c3090f390fe6342848f07f1159e6fb8e4f1ca6392c1758d8e8aa3069c0d2812d2869149e59e823d26d9148e46185a91095136e3f792c889a72c243f28b4884bb1d6412e44c7a4a23ff410286cb18ed13160499251127a04b40b844bb8b9a1642251c5cf0de9124e60f8c9688df070c8af442d84423efa208c54719b1102628484870d8a34ac0b784a286672bd419982a887f716f42e28a9487f3024c7f781708787051c24e84e880b30f6c02c4361a57a4942126c24d085905e66ee8e2d02f235921adce3321a2378a1a2d12f10050cce8b58ac514ae2ad43da903f23b50ac624191a482c31c940b041f98d5a1a3c61a41d38b12120c53341d1906e29ea0b0c1f90e1607440fc8407056217dc1a294cd02c20d6c0e98ad715b21ab43698c3483a70fec34786ad186a2da46158a8882c31adc0b082a919aa44e424941618c6a521442f8ff502c2074c89c8c3d1591074e35b8ac71fd60f0a0b0d48510ca1ccc42f873110c2203c3f386350d6e235c1e18483066630f47fb920109ea52cc3479467098e13140b0892d07f20f3c2a586d7026e11bc0e9434583a207e431783fd05621bec11e883f1f460d1459e865b0b56057436f8bc2868b292c5e08b3c83a307e438581d103f20ac42fb8d11299a10242d6834518160aa457b85d5171d0d16688834515962bf457d868b0c360a521a2cd11068a134c3de8c0c868b2e4c5ca861b0b6623620e8d1c50df607e4317823d1f460ff441f85f706ce2cf495e820517ca05bc0e887ba83f30ac42fb8361097653340fc834506b70aa456a86ad09b50d16291834515ae2b34208948a868b18d41ad83450d5a30ac53f841103c10d165cc8a870c3a0d12291c85116a2104481241f98a46149c2a881f914ad15461ad86088a4f2d643718a768a47) (ReplayFast.packedGroup 6 0xa2e076828a84db07dc0f7826d02f31a0c008817904ae0c02145c3ef129907de0f781f70c1a17ec9818386800f001c3ed843283ef07bc0fb80790af215ec2eb818f18ca323404a817b19fd09b603c85790af6175c04a41f7871607be06f84c50129001e00385551a71001e145800683634b743ac8d0c800f3d84003856d0bf206c2003c1ef000e15140d8845d00be07dc03c8005007618342fd857b0afe09c49808fab0da609b406f92dd036a499c82c8d2c84db1b4c22e805f03ee001401d86f701be4b740da9058841332a40c18c2c83df001c0d887db00f2037c97a81c5995233fc0bb8c8c81bf15e403c91b8812b01e497a40078a8a15b404a81b101be0df421c80071d5235040cc8255130e1b4c0fb8079000a00ec2bc857b0bae4b7484890591a5d001e04a81b101be0df44c3825508720fe40028d27185a082400340df8c1a17ec06f930104d9025604a81b081bf01e42bc857b0bae47ca04ac0790af215ec12d85d7239e0aa496e82f1297e312203cc079012a19d433681c50dda1e3c1c3407980f2013451281ee812b037c03c8051012a180c3068381217a2a8c43641ef8cda19d437781c580f201b401180df012a0dfc19792eb10e604740f740798afa037c2758157065203ac1f78087038a17ec33a860d0cda01e482d86ec8afb13ac06f86750cda15f4330800d0dd919860e284eb070e15f606f83830dd20254002839b0af2473c516832f25d61cfa275c66d0cea1bbc194c0df07060ca2219c8970a610ca60e2860d0bf62e2a0e2c6750cda0ca40e286ec865313ac06f86e9001a10cc699849d065113ae87e80de838b0dfc06f406180da01820dac1b50436083c66141b599de083466840df838a037c5ee400f800a0e6c2bc857b0e7e003a06fc1c50afe15ec963822b036a1ba40ac80950cea19b406f80ed00f21c742be40df836a07140ac86750cda13ac06f8a248afb15ec486888e89d714640da41ef99fe319416b8cbe838b07141c7832f038a4bac0f744338cea15e42bd866d0f021bb2177c73f1459071669981b5093a19d433682ef0866071417786750cda1bb427581b488670bbc33a866d0dda15f433080ef000a0e6c30585fb04b610cc29846618a2a06d22bec1b505de13ae19485790af61e02194c0950d9e19d434086830cda33846328cf11c360ca2177c57b0afa06d4284891d0dd20bbc04a8005073615e44c9890d0e7e28aa145c5531a7106d60da8fce840b08141458cc8836b34cc0d881b509d64c0433a860d0bf619b4375878f04d913ae9868027065e43fa0dac1b1036a4b0c33a866d0dd616dc98080950af215ec8718a27143e28843488a230c6613ac4c681ee89d719b433a86eb1812332c34089bf09d6027a177c005073619d4340867b0af219b411382ef1d6506d67e781b50cea15e42bd866d0dd631d488441b58cda19d40da86ee8bf314d49624209997e082466941b58dc607dc2a2832f26021b3c002803b0af615fc0a3805f08ba4b1c36981b5193e323c3318c90836b02543678005007606d483d877d0fde41fc65c8209199911768fc871088731cdc8d08c9e840b012c0228c3a83ef00141ea83d71a390256008832f012a1a7433a86830af215ec33687850dd9025634e81f7012a1a7433a86830af215ec336837f002219843764095812a07dc34e41c58f1e1bb204ac8f7012a117404a8c150af61a742848675002215fc0cd8971040a15f448e866d2262180c34185790871025634e85f9012a00440e286750cda44c20fbc49d1a65071634e877703ee12740e28ea9144907de34e877702a60fcc3748005073619d4336849d20e24c140fb838c8f0b0bec3c0c22917a11dde34e86830af215ec33080108ee70bc400846f78dee327a39ec4bd1b3d0d2682f834920ed1a7633a869d00211cde0a28143192917e62fc8d388e23327c09c8c668da701240238c688bf31b4c2a985f88da719d433686ef0dc60544369869d1f3d1bde612818319f11b8e002839b133d1b4e30681630d060d5a249cc1f0926305c0be8c7a82c7151429a81628bf319ec28a85f888ff01c4035847e8d33060c6b746979d122992337c4c52135196e1a889650b76259a316c4c51a7d1776038806f0bb910be164842e8bc348a452c45ada3ca29622d0c66f1e2d165e85683090bc1041635481048a4f138496244d38da6399a263c7931f3913161b68010895f245c257449b924a34da1fccc2d195205d464642ab894e43da0bcd289182e325c0c28c4e82e73a7485f8e10818305cc0bc80c11ba1090604180850671068e58a8bae831301f404092e082c316b41204055922e0152049c62f08f24704252945a802305840c48093034606e4008833518ae1b1c43f83e700ed069e68f816f0065068e008809302aa0ce49c782ab1eba024c0de81a70a62109c049801107060dfc07181550672089c293809300220e0c90c81890345069e0b08189012600441bf81a7093607960c58b3c834f024c0de801102aa0ce41178383031214c421381a39e62024c008837f031245ac77f40939eba068c0b085090125068e008809302c2446428281a7071607940a381a283cb05840d3812d028e062421e91132869069e0f281a70022024c0ac8339040e088478b8df11c3a39a47678eab0266098e18888ae83cb062432d8010834f069c049849d04c631cc1fc8093093a))) (q (q (ReplayFast.packedGroup 6 0x31c41958cb503a2119c5c881650bad119e275846727b9175e1fb8b910552300430e85731efa53340e842ab887203ec5ca8b4f002215142fb91a7181a05948888c0b180a41aca668aae800b00141554105800a04121a7c005069d0936002824c8b93001434a42ed800a0bb22ddc005213115ae00294148acb0014675450f800a520a25cc00511151186002856488bb00147ff444f800a22fa20dc0051199103e0029366820f001408343c1800a113a172c00505c90e3e00286e682070014081435b800a106a07fc00501fd0c3e0028f9685bb001430a4271800a1a1a07dc52901f5071630d82dc81f710dc2a285f700224664243855508c6151494f838f0782164407d868b038a05947a740fb8aaa121c94f80112332118c1c783c1055203ec13894c902ca29e458580ab19ba16dc2dc944282b704ac08d832d02b5071694f80ab061e07145ac430f8d1619aca66830e84e31554243929f00224664231838f0782164415480fb29921d643cb8b5b08c202aa07dc01123320aa4243838f0aaa4a7c9e2835b04e2217c3988fd10972129407d435b88f61d641ad81010c9204ac49d8cce8783121c94f83c1172605942b543c1890e4a7c2a2868b0a1e11741e0840f24f1143e5d48bff0c460fdca66850e8ad72e4c5d68c03169a0d7c31183f7056e4fdca668aac8a730cbc29c86f2871f001423e847b119a0e3c195832d18e10e3e1b2856b071e460c08d8c4c881f21541cd840e8a7314e41b2913f023625121b4c61b24f221544268819103e3cfc254900b06d227a22d5c2a913da10548a843038c6a0c0a1dac39107690a561af82948aff186c31a902510c6217c40f87310c9e260c7e845378c36188c504452593c208dc505405990f627cc4fe805901550bbe29b82ef07f110561ba8c5e81473d0c50683f72916218c430885f0fc2206440f880f1fea105429290b1011a195c94f8a39291e50ec051941a8afb228425b8059253e28ea177c26d0a6e0bbc42f9024856728745238a0f13e2277435f848321761a4c15987f9285e1f9c5bc8a3b224628ca1fcc63507f1124e2be8a3f141a124c521457d849646444eb4537855228fc89c8a1685df1cc47fa853722e20bba2bdca1d148e283c86c8a448af31a445be456d8a8a14d42fb456b86ca234229cc365052514de50590bb1431069e95e81a687870d5c15e83c2861f2e3c1878a768a1f15cc5548b8f0c761c1a275cb411809119e1fb861d0ae616f423381651efa41ac5a744678ad62e5221cd14d00210bbe5079139140507163459279109a3cfc42a881910a6186c94f845d038a12a41778b1315fe21041af852d14b90f060088487003a0f0429a929f08710166345927910a6203c42a881f0c361b6c406866b283650ec024820b08ce016221cc68b24f2215440c8011036210e40ae8165299252dc58744cfa8420d940b786ba89733f448a7835f0d4e2df21e0d42122820d940b783610c2600cc1e08ff289270fdc33b43258d5e0c921e1c6710cf20f0c84644618d6a1a7c7ed86570e82217a22ec68b24f2214c4078855103e12dc30d894f12964a7c5d286330b7a1b6c406941b28761e9c3264059828a016221cc3f70a4a458c7fd885724f21a2c3538bf684cb00140a8911f04c910de29c856c886715142fb43f9941a13dc50d432993fa0dd44f643258c665232187cb09117a2d62177c743292e02aa13dc5c5210d09c62549003255e2cfa136c6ad270d098e31e8717201633b212ec6710be5082685c875c840b082c1314093815e024a0fdc3ef061d07de0ba921283df02844794179810605e204ac1370129017e287805e838b1ab425c41b58c8607ea0d8cfdd104a4092097c6b304f502d606480b480131a6c09740038012000a0bcc0851a61037e0148d24812b083419240798d36329202fc5ab188d003e2e48350800f0b245d540059a66438c00280070d0219d402f856100f201c491c8a55031e003c2628011284233fc686853d067a3232003d0e3000d017e002916f00f217740298051009e15ec6978c79121a255468d4007801e00140108007261a017a007c00500f215e42bd889f11322234447800f0d16453c35785bb09e214da02fc00500da01ac03780710c1a1a0c26284931fde006a007d16f00f21774029804f0af215ec4418899111a223c2dd8ce6800f001c03c80050bba0254262800f093a05e41c5400f80f21774029804f0af215ec8b792c312a6196c67340078c060014026860b00a6118403c80050bba014c02885530aaa001c8e7805f001e34f467f82570412499a02fc55500f200142ee8553000e473c029805104aa003a003d16f00f21774029804f0af215ec4ac897b1312140467340059a7217ec33681ef1ea607dc02f931300f2004400381930706261c0f780df0cea180c3068683000a314c410849d25b24b6c7f78c590e42414c12e405f83ee001c1c1898703de037c03c86030c1a1a0c17e849d1fde31645f881b0800b4c4c002839b0af21cfc4e94007800e09b406f805f093a01e421b92dd0551017e00380df04da4c0403c8005073615e421b82ee800f037c0038441099e07dc102826d093a07bc002803b0d06004416481c505f610e412b84930dee2a6c1538fd5036a066402f8bab0e76410c68541c584da4c040f782710fb60712003c0df012a07bc2fd866d1ea609b40f780070389) (ReplayFast.packedGroup 6 0x107c0098ec083af3b0c02583cf0cfa4954715874b26f604ee16b8da28093101c7618039084e10ac7648ec102760124728413b9d8600e42ee8dff026e010c89380a1832a3b42024c14101ae010e10380128073020403e80851d6a242c113822f1d0e3b4c0508e51008607d41ec81d71d8600e42038ecf08563b048428391073e1f243ea934e80733b2411781f5044e39cc03e80850102242c7438ecf040e01f490a8e2b0072050c09d86028073035c01c80490e5a1d2c9b785aa83af3ad40508e5107b23b2406b822f008607d41138e73007201f4042808112163a1c02482070ba61ce43c18ecf03ae485471585f3094a26022f9ced31ce64f4c76041d79d6a089c11780431d9e3b4c0eb842b287d075e75a822f008607d41138e73007201f4042808112163a1c02480a11ca20f6476480d7040e174c39c878303ae0b2400890308ba704d40a1813b1bfe3b349b98dda87b3010c04285550be507d6769855507ba0f64764918f1d81010e0218eb48383358c728809d0ade060c04b8eb8808702847288d63044e39cc01c807d010a02044858e87038208bc1038ebf0086368c0fa8dff0b97067476841f5840e01f40428081121608bc1138e731d0e070401c80a11ca2358c75f80431b46033c769813503ea3b3499e87670a0210a671582d783363b420fac1351ac6033c1178ed300fa0214040890b1d0e089c10381f51bb602742c481ac83eb39cc01c804909423b041ec87390f064f4a021c0cf1d0e0124769808b04fe4d5c3a7878d24d607d4188859b20fa37fc0218ecd0286532a050c5dd1bfe089c739807d010a02044858e8706fe3e341958eb9062200444e482d71bb63e6c71591650fc5001e2aa8085000e17cc6b140078b9617746ff8137040e020404280eb000e3b4c1148c8b1ce63a1c18580a11c5603dc09187690f6222446ed84a51d9d028618c85dd1bfe06346d18ebf05c6005416492d8800f00d418c82070bba37fc0508e2b031a368c8e680c7000e376c38485ed244d001e2ee8dff008e128496c80071d99028605085dd1bfe3afc07b815d0ba606cc766876309421d5c6ed84291001172e18c8207010a17746ff8ec10bf63b4c1ec860b00220b243068e2b0bea3afc2e58ecf093a432a306c0350bba37fc09b8319008e06346d191cd018e1cea305c3d9006a17746ff81370632081c0238ecf0c1a38ac0c68da3239a182c06392270e7603c46ed82c9257518362ee8dff01ee182e18c8dff1d7e47342e992270c073b3424e8dda8bf7020404280eb19163a1c2ee8dff0bf603dc0798e2b1bb6063496c8da31d7e0b2400a45fb8bba37fc040808501d6322c743830b045239cc0e08035026e081c02381230ed21d8c3c887b111aa22441918ddb05924b64715808d1d7e1cac13f83911b4617e62228ec28beb155421485f3a0ba3b3a2f6c2c9002117760c98ed08baf0fc464545559d9e17cc2aa8dff009e13c42ee80588aab3b3c2eb8ec90aaa3b422ebc5ed1d9a0f6c2fa8da30bae3b3c2a2805900a63b0c25e91470ccd17b62f68ece8beb175c767804d0bda01622f9cecd0bdb154c7684107820e50d22eec5571da1175e76885571d9d16ae9ba8da28b131dec3ab88008aff0f64769457d879e15ee2298ec28ae703cc91782d325a515a6117890085eb059417a89230cba19947fd93e50bea17b47b8453986ea1ae4a6a44db89b613f2292c33d12c5140607b8311024513b613e80b488db0c44236935689270fcc4e0808688fb366c1858d8488f701642b44299843e0a62126c25f0499119e07f8c80886b16b441443fb8a82027a1fcd42100210f1622a809e87871b1434d848704e10ec611b89c886d33fec39987e91f0a152c2a483b120550ace4da8725138e0acc177c725138e26d44db92a313720bbc1ae89b1136608dc95589c285df1c944e389b7136a2e0c4d942b3938a03bc3e889c2802b0c2409b8ae904fe1eac3b0878b002a23aa155c685092e0bf214cd221135909b61368a1d0d622912121c2430a022a742e28a9e84872a641fd8a96847708fc11d41bb8d1644320adc55300b1040607d89c7195e280207dc41513be0ddc4d940a98a4a27ca02cc52b00b1028e21a80c080b313cc29480fb00b2291c21b8555147e02a424382b314861ab42b189ef229a028c78c8493073610540ae8243078502a61fc8a3e80b303ec21b855500b2101c2138e6b1e6e35ec0a180a880b303ec21b855502b606ec15982ab096e151429b895f08f611f4888805905de53240618649020251dc0138ccf0256393414c42ef85de1a2c11b836913650bbe5058329146e270c1fb87fe85570acc5228a0f090e15142be8a408377056c07d84370aaa06ec177898b14ea1bcc36185b7149215fc50489fb142e27ac51a90bb06ea1d4a0ddca410af6283c1fb862313e2280423d898b14ea1bcc36185b7147618cc15581bb138d0aae2b982351045056e07d84370aaa118c0ad914d05660aac23d847d22220f1427684670d160da450488bd13d5119e4ec86930b550f164168fd328ee04ac72642ab967a16248de83c505550ace4c590b282b7056c15982ee86070d941c542b38a72262c3798389071a16dc1ac829b0606282450b898513ad0aae5078a41148a19ac51d415b8af614e415940fb8a5210e407d84370a8a0aac00885f702b6469c58a85450bee00448d3847b2222)) (q (ReplayFast.packedGroup 6 0x441648ecf008638ac06480450aaa0204050849d1d9a029c76493c51ac6060c75c82f71a262c1c998809c814f04d42a383db007e12dc83181288143020400882c91bb616b498e40818632047c8e64049896e374a021c049008609d40ae80b30032000c6718ebf033e09fc743808101f21f0c0a58203132a0f0c92d408180320e32024c15d003239440648ddb20f20124025c7570ef63db2024cddb0032492c728404382ba006472880c9091a1d2c3bc804300323944246874b0ef2012c75a91351d72131400c8e51091a1d2c3bc80491bfe04d4934404b8032394424680491bfe04d43a58779019206b400c8e51002205dc1788eb88093012400c8e51091a1d2c3bc815d019202cc0d2804b1d6a050489a81ad00fb131475c404b8a4e03e467187c30296136413884a71d9d012600c8e51091a1d2c3bc815d0192010e6ed90791ed900e60ae80191ca200447de817705ee3ae200cc5dd1bfe3b440c781951c56368c75f80f700323a1c147827f062200e43a787650f1a06cc98e88d51d6a376c73982f300220aca01cced1032a063c7158ebf00323a1c6d1827f011e02ea00cced1032a000c01c8019036a320a00cc05100061dd401c8275003217746ff8ed1031e38ac0ca8da3008e010c76684bd1d860f8c1f383e11d923b4c760912700764cbc3a793ab1d6a10b48d840439da20654001818f1c56368c1f783eb07ca3b247608ec307224e4c307403980723b340ab80511da206546d1818f1c56000c101859b03721dd438e83ef07d63b0c7648ec10722183a01cced1031e38ac0ca8da3011e17746ff80f71d7e000c02187670ee206cc75a85eb244207f401481b906fe3ae441e80390a49010e00c84b70bba37fc25e8ec300863b4c76881950006012c1f18ec9224e0122025c0510ee9010e1f386890b520f2200cced1031e38ac0ca8da3011e17746ff80f700863b3424087670ea200647649127016d012699e92211ce500662ee8dff1da2063c71580f700863b3424087670fb206546d1808f008e000c02483cb07e20fa41f18ec11d8600ec1c883b50032166c83e81bf0401012676880eb0bba37fc0c78e2b01ee010c76681391d7e06546d18003036e1dd46ac8e87051e09fc188886d02ca0dea021c5dd1bfe3b440c78ebf032a368c00181570092012c075804280973b440c781950092000c02580530ee9012e76881951d92449c2ee8dff031e368c76186df079e0f4c2508dda80930fbc1f583e50dbd010e6ac80871d0e0a3c13f914a807305f46b140078386456a001c03906320e3400181f51c55000e00380390aaa010c0258e510bba37fc09b80f700fa027c25b81250ed61fcc0018ecd19b213f476483d70091000e0258e510bba155403e809f0086000c268808080fb012c72885dd1bfe03dc053807d1da1020601c8319040e338c1c382610b760b8a03ec5dd1bfe00e409b84b7024a1da43c880030632081c040807d010a06542658da31d7e02848658229191639cc743827f03e5029e0258e510bba37fc07b80390632081c0538ecd070e473405084f5098a278a0ebcecf084e3b22053c04b1ca217746ff80f70aaa00e4103808524721b3c050cdff026e0c6475f91cd26fa06ca025c1ab03ad010e003840702ba00e46b180431ca215bc0a093c71011010e0508d63000e00e41038da3008639442ee8dff026e03dc02587eb0ece0b5a025c5dd1bfe04dc063808100fa02140258ec907ba3b4c6458e8706164e52025c04b1d82107c767404b8bf615fa021cda31ac6001c20381f6800f000c01c804300ae368c003804b08823b42025ce51019205041038ec9009647dc3a79089006e00ec7678ddb013b129476040078086368c02b80850aaa17746ff80f7000e358c7428ec9224e00e42ee8dff026e368c18c91cd2729001e01c809d000e3b2204ec0c7006a00e42ee8dff026e081c025872d0ec20b5a025c3d50095010e0018039040e4dd42228d631d9200d486680431ca217746ff8ebf008e04dc07b81b30ece4e7c817804b9d820f6c76784991d99010e00184451d924dd46b182071da206746ff857d26d5000e0428043013a38ac0018e51007217746ff80f7014e1d9c3a8804b1ac63b3c2aa88a920ba368c9b78ec880973b3c04e8e2b006a00e476180031ca217746ff80f7014e1d9c09b804b219a031c2d5404b8096081c81783d1073d029e2ee82d71bfd000e04e8ec3009600e410381410006358c85a8035019e0f640538ec887b3081c01c8ec3013a38ac0018d631d9e0f642d5cda308923b421ecc0cf006a050402591f70e9e4224473839f879a3b3424c8ec080073b3c01c81410356010c7618207010a155482e93750a623b246d1839f079e000a1cfc0431d86012c01c8207010a155482e93750d463b246ce801103120f3c5f68dda813b3b3c1cf80431d8601f490a809d03ea394204ecd631bfe00e418c80cf239a0f6425e8ecd093a376c04e922687b300e46ff81370632081c75f91cd13323e643b480110f6247fa1cfc5dd03af00e418c908b1ca101262118ec080873b3c761804b0072081c0248d63006a075c72885dd1bfe04dc0218ec9219a0f3c81781f50ece38ac07b82d783663afa021c03903ae39442ee8dff026e01246b184071d86107c7608043018e02846d141f5831e3b420ebc0491ac6101c7618039040e050406781d71d92) (q (ReplayFast.packedGroup 6 0x1bc4d789310c6a008a00ac04d016e005c00882c900a2013c78b8eab1c3a0054773401b803601be21c80b680db15b405b406b8042013402991aa80433d74010401b80da01ac026804f00de01c400d819e83034a849a14021804202dc2b681bd280d008605b806d00d601bc03881810e4a00844d0892713360d7c00d818302ca194c2f19026804306043928021135e18d4498847f07fa014c02680231eee4acc0ae88c4804702dc29f8c3d12c1008605b801103021c9423f8053009e008429e8939279e244c54786911ec62462010c0b706be060430d8023004205c40c1c463016e4acca53853f0356213c01f418186ce060c05b81810145060e05b8053009a00448a08edf284106060368023229a0472051c0a3072d05fe0278051009a0ef445680171de209fc74b417782ee26ba0bec05300a2013c6fe8e9f097a3a9a0bbc909126208dc4d441539e6e265c795414d9eae1c520a5ce9706163b5a0a0c053009a22142c7413b862249049ab4129815623bc0f888b0824b08f490340db8b8616fc15440b7816e3d7444f40b7816e229c44986350c36036c0ae8ff881b72cf443c887d016e229c4498c2f0e86180443988631032036c44794cd05de06c49f488811ec6223206dc05300a21b0c32085b4816f224c02880b70c8e21b205bd27f113218fc44785bd00de01c42ef805110f207c475740a78d7a2f5a050c6ad252212a200fd111238e0fcc80082230d961904a2384870e5e05340439401090e1cbc0a691c70a121b2c320944707e64004111808708f2007c8e1926d08421a94201840504e2040c045803305861fda04ec01113d5010e02186a6812b016c582408b8d52254413840818a6212aa03fc6a9047e08ec07f906c80fb189ca024065856e0dcc11a863720d616f4a4781f102ba1ea440d811f0e6a518c0d440618aae056a022c01113b1010e1d1823a807340048e3807f191500963348d42802f005c6d3804f1b0a01ac0118021007202c402180451b5a01946c88135030236046e190ff00c20092032c0171b4e01446cd804f1b0a0e0c0018db3051e1f2c8a54045802e369c1bf80451b21010e0288d9b009e010c6c240258592005c6d380531b6e01446cd82f3004a237c6ca4061884e362a022c0511b3600e400b8da7009e3614011935f1b0204cc12d8003040a36ca01cc0391b2235240288d9b009e36140368023008a04746c0817f008501166a4803903de364400b8da7009e3614164804505e23604079817f171101160278d85007236446a480511b3636b40c1804390f20c446d940399a92005c6d380230072360487f82f305e20e0c1344039802e369c028837f070636b4001828f030a1f2c4364017802e010c028804f08fa366c1068d85026e1e4c1914025879a0f446da84a11b81005e0368023059200e46ca801704c236b416792ca802f0b2401280391b2a010c028804f08fa366c1068d85026e014c6db80571a9200d40308d810bfe0b3c3b38dad04aa000c06889ab002e0f346e381e91b6900e61648038808701b4011804305924b2c03684b7008a013c6c280531b6e12f46e08dc50ab24394367805108fa23d4231886900860b2425f84c1026e0c64622805705a60b3c16a82cb1b2a36b441c90ab100e25fc12a82610a9e23ec0019101075e3eea022c0450eb6014c6db8dbd079e010c0278d851b8a01446cd820d026e01946c082d3059e36546d682611a92494c90b8d91031e3622032c04300c30b240304043809e36140298db71b8a12f46e084b700a2366c0368071008601143d780950d9e14742a98dc2808b014c6db8dbd079e0144027847d10d236146e284bd1b82366c106813700ae01948178d910ab623d423588fe808701440278d8500a636dc6e284bd1b8212dc6cd806d0ab2439436780950f5a1d5c52c8d81093a370a01cc06d00464b3200cc5891ed9000e0218da30852010c6d180391d920064728807d1ac6033c0018ecd008a37fc09a80f702ea111476186a1268100e60018ecd008a37fc0218da30032394401c8e2b082212f42bd8ed080fb000c76680191ca20204764854700f902060218da30102000c76680451bfe12f42fc407d8aaa01f4040c0431b464dd40018ecd003239440228dff007238ac20881d68073010c09d4003803239440228dff026a010c6d18ed10336022c3bd80031ac615bc7da40038086368c00c8e5101023b2476880451bfe066c71580f7026a022c3b18123239a056475f85011d0e1dec2be80d7008e000c06d8f81120a0fac7698ec100761ce410a8e73007206b2045cecf093a1d5c0218da300323944768819b1c56492c6ed4081803239440228dff0086368c001801f02a605646ed8eb501e63afc8e680410ed21d8c3b087b10eae1de44488621173e39cc75c82611ac5011602185cb1b45010e0218e2b010200647288ecf093a376c02280c9011612dc7688199231a37fa045c081008638ac0458c7f1bfd022e04080191ca23b3c24e8ddb01e60114064804b200902060218e2b0032394476780811d924f146b1808b1d9a050c0228c26810300647288ecd008a03242aa854707b632ec03ec4b7013d01160218e2b008a37fc0cc8ed0808b00647288ecf008a3b3424e8ddb030201f2022c0431c5600647288ecf008a3ad40e093c51d9204d406485550a8e0f6c01f84b709b5011600c8e51026a) (ReplayFast.packedGroup 6 0x4d41cd83d7019e3ae407280f1033a3b5c0a881af0ad2042477a90c3097a0e4484987cf1c66101c90a41af9e0208541078e751d2e0bcc7d240c981ae032477b84491b59067602482130333095c73a40cf9cb203540788217019e3b5a078c4f10092066403b8e0b1cb204d402393310ece03c48618efd278a38cc82e80f707c64d0477a40f180ee382c72c8135008e4cc43f8877f07ae06ba067c2190422082c73a8e9705e603c487f40499dfa12740ce90c31df63bfc03b8e0b009212f4046c4411de901260248d6904fe38cc0468e5900ee382c07b8161196e1d8c3b7816b0676039a024cd6904fe38cc72c80771c1605840678135009109fe77e849d033a430c2528ef31df635a477f819b1b5a01dc7058441276211049bd8d971de906760cc8eff001e14fc01f41999dfe056c77e4163819e0c946b4407780ee3bfa0a1d05d21a102d62b08efc80ef064c72c81630a7e0c8c18d8efb21860e240cc8e331de206740a18dad011e13b475c822b01da01dc05a827504fe4f5c74b431b833238cc72c831b1dfa39e424e8de28647066471983231bc603d472c831b02c64cca191c53f25890c6e064819d1b59058e72c8d0106d2051c0cc819d069a1aa48c4816100ae36b477d81630192050c77e84a50636125c779803b06d60c8c27087f105da09c48178e7505ce084c76b436ba58a0da60cc80c0852304c409b80211dae089c148432581ae032477e8ef7261e36b2191cefd096e3bec02c831b09fa430c213909c86370f2c1ed905d1ded0a461108e97010a0134001832b00223bc413c82b305223f82172d37b1b59088e16082fa82070f441eb8ef5072a3bca078cf010b4e070c2c682231a0203c40818e0b05ca122c1388cb12432456c2cd8efb01a63bd2172cd010b4e122c172406982b201a428e40798a3601e2188c3f108f20082175cea51b7e386476582eb1dc90c1601b85770aea513a149c5770aea28f2069d34108be12f406941af89fa06bc25b803e83930e54221858b22b6072421d82dc809f087c0274065965e0d7c581400f813e003c2a0829305660c144fb8a231efe1c9c1a88a2100ca2792149c31b001f279400782b306220a4c8838a1e8527288c514830513ee1d0c42f8731229e0a4a007c30513ee0a4c511861b145214b41ac8635062227940078743065e218c42f881f0e620b5ca324311860a27dc1498a230c363d746b9831105660f142968a2886230c6c14989d10d260c147ae8d7313ee0c44514431ba1be027a188cb8313c90c161498a23060a28a48a689d113ca1ae42f84305860a0fec7bf4305a29a0a4c1a8868b144627944e8831b060a0acca0e8a21062228a41fd913a8623288c1a882930d164352182c367054e407c639865e80a7014c11c862f219e09ac05781e300410bbe40787d30d52534c34285868487141412142e390aa218c20542e18a6212b216ac50d037a090a15ec62709a90a4e7ae8a2680db111c1264025865e145453a87b30a520a4c3799183004a046c2ed822900d9098e34582bd1f2216dc13186b109ea1b5c37f885310ae0ac43f382d506d10af634588431fea1cc48ab903284c7188c30f8a0f207228ca073c0e70e4a2872073ca1701ce273c1318a1913ea03bc50d8c2f13c5098e57691c514361ab43458f4f02ba2cf457641a797ca069a073c71306da0b8450c826d13c62bb48c082bd06d60acc20a8a1304c6186407342e193c60b8450987df00b6441c50a85b719ba0aca170d14d01de286c34889f50e52278a16bc6a703ce12d41d1918300ff184403f42c589160b1413842d5860a40aa150c2a11eba29ea150ca770c360a8434586ff109a3cfca45872514f90b2e00f94d6854329dc53c927f14fa0a8453782cb14f614fc2438509253e22ac94780aa859703bc53c42a194f20a8453c927f14fa29dc3809484854303bc53d40bf890602fa129c25306b501be056806e80d707b4102806a83db19045c340b9847e101416e40a581721482050c6b506ee477c431881f1032186c2c2868b0b7a08dc19294412836028405281ed053e0f44471428b83aa440c4ff401f878e007a021c6c50d8e121c34d90b304ca20aa00ac0150085022e00a808a80ff005403f4061802a018212ac0150925056e00a815a8487005423d423b802a1c6a102c0150475016600a8058834f00540d34203802a0a2a0fbc015099d07d600a8ce880ab005402a41f3802a12ba0f7c015094507a600a877483af00541cc41c1802a234a034c01500d1022600a8088836b005483641b3802a3fca0d6c01510b5069600a8564833f00541704185802a48220c1c01508e105fe00a88f082fb0054277400d802a0032084c015021105de00a8fae828300541504129802a256a05bc0150749021e00a934880e300544a2406f802a250a036c015206d01ae00a894080a7005449d4051802a24d2027c015125d013600a88268067005448b4023802a00ca010c015010d006e00a88a2802f16dc02d8242802b0134029802108b202dc00886a30a8602dc0378015134223fc29c8926802b006c0378051009a005c0bb801507060a3c00187cb11920c844604017816e00441978017002b186c00a806f00da01ac0108053009a050429883fd1932116c3188023122614f4094817c8047006c05b806b00a201341af8a4d02fe21341c08f3f0006331c3e588c8802f))))) (q (q (q (ReplayFast.packedGroup 6 0xd477b83db0eb640bc01d84bd1dea12dc00390c30706000c10c820b033100ee00c8efb00ee382c0028de301e6012401d8754809301dc70580051bc604cc0798041822217b4089403b8ec2120201ac03500ee006477d8e0b00763bd425e8dad000a378c1e980191df60f44027403b88823bfa01aceff000e00642298ef5006a006477d80771c1612f40ca80051bc601dc70580a31cc500d60ca90c2800f0014003803b1dfe00d402081950336030201ac0191df601dc70584bd1dea3bfc1ed8034808300146f180771c1604cc01d8dad000e12dc00c8eff0092010476b85731cea3bec25e8ef51a0200fc030870b082e51fc31782511f4620ea024c005072e056c01f404180323bec03b8e0b007612f477a8eff096e001c0028de3026600dc0aa803f00c2157420b8ef701c615a477883831e02000c32582190b6500ee00380191df601dc70580051bc603cc33380191df601dc70580051bc603cc09983db07ae0f7c1e881031dee3bcc7808ef5014607d476b803b024e1d8c3ab804121422962020d1f51ee6107c20b403b80ee382c680830b03923a5a003c04b00323bec03b8e0b000a378c07980471dfe12f477a800726a600d62208ef6800f01dc70580051bc603cc09981110ebe1fcc00c8efb097a3bd40338503006a3964913831d1dae0e0c003403580ee382c0028de301e64cca00cc0771c1600146f180f30032151401a8e5902c64ccc00c8035000a0e5c0308efe800f000c105821904223a5c78080071ce900d605a80199dfe01040c780351dee396406b80410076001400c8397033612646d68ef300ee382c0028de30266011c0088ef106c20b2452c87550eb61d2c3b0939f0276081c0d74019806a3bdc72c80d70031010601a8ef7000a378c71980411cb2035c73c40419c6600ec01a8ef700ee382c0028de30266011c0ab80490e164344071849900823bcc0ca801107aa36b477882c904aa023c2368a591e023a5c3ad85830685012671980771c1600146f180f30266044491387550e961db40ca8dad1de2023c026837312c500ee01d818f00ee382c0028de301e604cc02481110eaa1d2c01d8275006a3bdc7198135009b03349974049807609d401a8ef7000a378c03b8e0b009238cc0208195002236b416485e1265d01260c7803b84ea00d477b80771c1600146f180f30266396406b80491b5a00ec00882c914b21d543a58072809300146f18e5901ae39e40cd8e328083035c06681351cb100d61f78035009a01dc70580051bc6012472c81571cee01047784049806a38cc1f78efd20ba35a402680771c1600146f180f30266044408a8755080e1d2c02440418d9e0fbc07581570042006c10380771c1600146f181331dae0104184937c809b38cc0028de302861c2a01ac3ef000a00d4051815701d600840088d4506560e1a01ac035096e012e0028de300ee398c705404987de3a1417482e51ad100d6002804b006a01340248efe809b0fbc077923880970fbc0518157247203ac010801b002235141c3404980ee382c0028de301e604cc72c80c9007500d677f818f1cb200d477e401980ee382c00280191bc500ee0258110806b00146f193c50a6235a420382a518450016024800501ca38ca002c0771c1603dc02480351dee03ac002803b00ba4d841f782910036048c026838680bb00d477b80771c163bec9a0804f811a3bfa026c0351dee012403b8e0b07de080c027814a80771da43d8803b1df6012401a8ef701d6053c1f78021040e01dc7058291000a4d84367801b1dae0c9c1848ef0807701240a880771c1603dc02480351dee03ac0a7808f0076017406380cb1ad23ae4038804d1de60fa4211939900420624015805b0755013601a8ef70092053c0388f010ed21ec43b180771c16031474b80cf1dea0f8c0268ed7061646d2067c59d01a5031602480351dee03ac0a780771c16011c6808e4d043e0f8c77a839101a61cac2cd81bf03fe0a34144835b097100ee04780771c1604e43b387510ec603dc02480351dee03ac0a78047265e09d40628eb900e23c0499e8e75044a00841f483e31de63bd401d839101a61024395859b1d2e06fc0ff40c580ee382c09c8751009200d477b80eb029e011c8b68e970bae3c041ef8219267a4cc43f58e751de633046b44035800a03c471980cf018a0124074800301ba36b40718d69006a0d2c77d83db033906be0fe8e96833b01dc70580f723ee1d3c3b293d5268208641058ef503333c047d68e96819f0d2c0678efd1df60f6c03b8e0b027203c47198047094a3bcc01d81991b5a023c4ba4199809204260ca8efe819f3bf477d80f11c6601240a780771c16081c0848d69094a3bcc0678f0112023bd439e81519dfe04d60ca8dac82133bf4084840d094a3bca084c04900ee382c77d813901e238cc77f81951de236b40848ed706122942084c0490706000c13e821108ae39d4179801081e30394024400580920014072c18f1dfd001677f8e3301e23bd477e84dd09ae01dc70580f701ca3bcc1a58efb07ae04e425b8049029e340400286a905da12041878e750ece1dac17387f31dae13fc917946f018a2404116838681e338cc0728ef300ee382c07b834b1df612dc24087670fb21d22024c04906963bea024c0491de603962528efc819f086410a81991d7101262788e591dfe032402480771c16) (ReplayFast.packedGroup 6 0xe12054c0a9141d02de00886a90966122c244801103ee0db420b94350e1502d61b2801881671e244f840a7875a029a052c5f10011025635b81d2803f1aa4391862f0d52452400f823f040a04640f9401f8c5e4524135826f03c602b40578033016d002600f89cb012a0acc05e801f13961c944ee80c10012273c24180b50d6e44bc42686fd229e14c415e89d2812b1c944ee8009139e120c05a86b7225e213431e8ff71fce0fdc43189cd103214bc4ed9139229e01144e98833207227542db903d1391007e39289dd0012273c24186b7225e213400f89cd0176276c89c914f008a274c419903913aa02542db94cd10620acc0f889c8803f1c944ee8009139e120c8588ffb10ca412c4e440098a7e007c00489d5090e0b2a004c72513ba272435c812d023e40ec431886110321e9405283ad09c6204c06385b7139608dc15b8375008a0c5418c8008814b1c944ee89c9014a08dc43f8044814b1c944ee903b10be3fd443087a5139204ac0a3811f10de21c44e580a501863f4c416845901da07ec72640a58d720acc20a81f1062e199415d82b9014a239200fc0c1001e1c944ee801f13aa1ad481d80c510ca272c39989c9018e0eb49e784f10a92118c22c80b301860acc20a8cdd03e20a1432589d6818f40ec43188190b46029c0f5882d0565007e1e3801f279d031639289dd139208dc62b8044818303044e780b50a0a06f402c40c1816a030429489cc818302d406080450e4a277407789db0362275a060c72513ba44e429589da817b47144ed40b58e4a27748ee89d70e4a277405a89cb238a276c171881f0362273430d8635017a30d205ac0b50176276a05ac72513ba275c31a861b03622734171881f016a02f6348843113a502d639280b513b902ee39289dd01de0ec402240b5a3ba30d204ac0950df61a6c05a89cf07861b1428482c313921b844168414816b275c4ea8639133a521c1ac815d23d1025662d89ca811f0d9c006407186922fea032c68f05b500c601881ec80bb0ffc8e4404d8df60b12016c67f020900361c380070711002e28c851b0041001e39280b50022453435180b500220b240db802d0702001c00681bd0706019415382ad00a20a641e5804d06be002c587404d920e240c5a3905f1dba384474e8137041a1cec2358f0d00e205fc047804d0081002e00386a905360d7c1508b090c7a002c020805d05f643cc0e78b05210e1a442db8a8f18661bb2005c8ed11d201d400585b7012902d60db802d0702001c00681bd0706003c4f8887710ea02d44f780bb13be028c1ae82a7055a014407d829913d60f2c76e8e111d3a04dc106873b08d63c34038817f011e01344f640bb801a27bc59e89eb02ba092a05ad1c5001a27c405a82a701f502d600680ef13da0e0438689e705363f244f5402d854e00b40c981e5001a27c407d8f188147277c4e4835d13dd02363e08a44805b0e04003818b0326004401691bb04be0122016c1bd029200440c5819103260e041c1808d05fa351433f82c103d20a9c0168104811b03e40de8149031606440c9838107060a9c028802d258901266318e42805b004414c81cd201e4d640d683bb004500360de8381070600340a7802d00221aa415386a300a20a6402492c503260644040c507090e4eec1f48475010101de150835f03a101b62438507077e0c7a033cee9060e3ab2027ccad1e3100b60068381070600b40c592d9011a0122016c04f001a053c1c09165005a0e0c1538067053201da016c00d029e0e0c0a3811d009200b4036408f80e205fc379404fa09a00340a78381070611549628049043e08048208f8b005a427a024c59702e5003602783810706001c024808f0b2e062c006817b1c4e0c1c716400d87060124047859703162cf41c18381009202f4003804f017641347ae82a7056633541b981d5139602ac00682d9059e07c488b9052811f01241c093af011e028c7f780b501770a9c033c2b3082a019a051c1cb00d9023e1c08383002202361538298809301240c78f18809302340278381000e0e0c76e82cf009238ec07a88b30eaa1d2c3b680731c220c3405a8f19000e06546d9808f02d60cfc05140b5a09a0a9c7c440a383d60a6c05d82751f820a644ee408d870601de0b9807383263c62036c2a71a5101862758c00801b1b04006899080bb09743388679001b0034376404f809e37a41c183071bb9013e6eb804f07020e0c030805d1bd1018607481491c9a087c0c9801105320bf4839867f0cf21a1408283bf02f2139202ec05d00c1019e1b98a0080c30e04003804f0316373419e83831bba4ebc1a982f91baa0b344e5405d854e4882027cde91b920e0c1c9404d9dba3c443688f1a809719c44c740499c7605ec6f440478a260142020cb4b06be2c2a01dc6370c662a82005c5c50c6a187c356914f235a421c03a81bb10aa214c42683d70422207c4078f3f038a1b5438b80d9028a0b34005837911c500de2628231213500d61f98c8a8033001400381631cb1001e0028d01021236b406680c701963bdc6b48eb91dfe01b477e400580ee382c0028de301e604cc02080191df601dc705803b097a3bd401a8ef71dfe0f6c0028de3026600dc0238d010eb640bc0038ed70ae6083410b821b1cea3a5c75c8f0103861a242288259089a0a2416e400780ee382c02380051bc600dc09980191df6)) (q (ReplayFast.packedGroup 6 0xae5ac810500562aec349872516be1ae461a402b80ca2d6c3ef872516be00ac05540b18d1649e4a4a915080cb01943928b5f020a1a2c8a88b5880cb1c945af8379299a0a82027c2c1021500ae883805b0c4a0a82014c6a500c9009e29a8242802f06e40de8725002e001c013802b0df634ec24e81950222040468240278052005c00780270942053c28e8f7b07ca003401a8be501e63ecc05e4035800e039c01a80dd05520ca421f40358276098c522402b804e053c006832f071e0472014c02726c20fbc00d800c804f001c00b837f0662065424e802726c200a4339820901a500a62239081080e094c8534027832a063c00380d3006a000c6e18f171e763904773908f04360a8a00bc0cb001a032c0de80110942001c00b82f301f20cbc1f7849d21ba3e9c056883c802f12740e880e328fe032c0a780b1004e047424e8029005608fc9ba849509e200140d4908101ca0bcc173832b065e013c304826b2782072c13984611826423c36c86170b621aac1548113002e06ea072d0810cbe039401a87dd01da33ec7f640e59ace168436c869681c7032c00880e50019032e24e892b0ee600140088007085d021e3858fcb224a096c07193750006098413380b100ae00ac05b8d351c8237c46e18e7b0ad603d406582110bda074c0ab9011093e0fac0438581267607647738787027a4b4a0e9cdf11e6a1d141ed83d11e5e110c79441d1886614d479c41cb8bfa184413541c985e24ad407c41c782120adc88241c5a54a03c2030cf5d00c100ee7ae803a80833d7402041c39eba0b82040cf5d0101028e7ae80a2837f3d743a641b39eba33120d1cf5d034506be7ae8562835b3d747a141ab9eba0742038cf5d00e106767ae84cc83373d7466a41999eba414a0c8cf5d158506267ae8c6c830f3d748fd41859eba41d20c0cf5d134505fe7ae89a682f73d7444d41799eba2fe20b9cf5d164505ae7ae895c82c73d74521415b9eba2e420aacf5d13dd05467ae8a3882973d7450641499eba28fa0a1cf5d113904ee7ae8a4682733d745a741359eba2d2a099cf5d155504ae7ae8c0c824f3d745e541239eba2e5208acf5d1785044e7ae8aa6821f3d7460541099eba2e32082cf5d16b903fe7ae8a3081ef3d745bf40f19eba14c2074cf5d0a62141402c403582ae00d2023c517008d031e07f82c704e1031607c800c80631b0c0184065901e1e843c4941100c902461af8104810b5204181823b0656326c8d440778e061c1432b86590bd208cc1a340738b6e171402d80fa80db18dc8ba40678c3e28b202fc61b0301013e0ac86e91ef500b6016800d009e00b400381b70372017c033801124b2034a033c01908aa4534351865f00ce1bd403b80d280cf043c304405f805a1154027805f010a06540038005036e06e403380110d52141c2738f6f0776423400e82f3040a1fb41344067832a00b422a804f00be02140db800503720ce406b806d018a412202fc019000e06dc0dc802101f2089c00880c104d24dd4048883d047218bc02f870f20a603a4662405f845e089c00380c104d204044af930d087d013e01680050372003400d853f00bd00b629f8371000e0dfc00284c5037a003c22a8003096e06ac4638e1f1e323ba402780c7042e00b44f8887513de1a3c078402d861204dc2634005800a06440038109051e01cc0c5819301ee0acc00886a9284200b4006832f08aa3d9403b8018805b062c0c8800702120a3c0c9807301ee0acc0089421000a0dfc1b792ab08aa07443ac800309363714721806705460c8453540058322001c084828f00e6064c0db800501ee0acc008802d258a0c041bf82fe800b06440038109051e01cc0c58193258a03dc159801128420a840898005030e38a4130833d1d6d001615992c5049e0a84002833d1c85001606580048227361c6a3833d04c236aa084c10906da064c084837f019a051c0898f8b1cf9044e0038191032601cc084837f028e044c32191b08227033400892210566044c13e8400822736946bf82d31b25044630294b48213042400381b9021e07f4110800c821f488423782688213064432f410586da0062081c35f098a006207dcb3501df03bc3928b3a81df03ec087884d13ce040c31a810501de471459b8b0503c20bd41bb886314c6206429f8108821f279c08190131e7e522c59b80ef0d8a2ce411d8feb160904260be88491665040e58d8103166e0044a42885f01de1cc4082cb39112a29348a68b0482072c6c31a83211672471461e8b0481f700444f340f9865a0cac01040f7873a366413c8da081e7184c1238245036503b6110821d05f5037606e837f1e950376003837f0032037419580ed01d103c63568f4d0a96153419084f909f63eda076c37f17ca089c59e938f278248c422740e9801208bc11386cf0ac60d740ea8cd524ba043c9a840e585e609a206ed4cd0d9e0554003833901ba158c34586ad0e260acc07d91df10be1cc493c895e81bb50848c09141031a0acc2f586f481af016c0c286a681a70a3c37a82b2819f14fc43f40cd80220022064c4350bda398a063c217091d0306060823d018e0d4c071936d28fe4af48a6800d11c20e9c00d40c7847a0d4c06080e3047a4db40068155044e453419c40c181820032062d01525ae0aa2060c23d253a09a40e38fee817b3e6c87f80fd1ebd02ee153865f031a) (ReplayFast.packedGroup 6 0x14e0c6818f025100960dc8024806308bc1f981e880530cbc1b2800c804b0cd4005401f82ca3fac7e28076802b0054073400f80da0054073800f148a27c415b801f02020db4159832f0d8a01ac519862900b6079c3ef90f30b6e0be451d867f0d0a1ea4810811f0a7e13a200fc00f148a441c0358a32801f0db400f8a330032017c317813b001e0acc7f081cf04f5003e4f886b300da0adc367836d003e28cc00c805f080e023409d868b0c36229431b80650a52481446e81bb235a003c14e829f090a13ec27c87c4803f04ec345861b005201b200ac725002a007c5228a41004a0db400c805f1ec61c9400a84b7003e09b45228a410062003c27a813b0c3602340dd4031803e1c9400a8a41148a00941b6801900be12dc1368f630a5201945194029a20e0acc4f88101056e3d8c02f94b0804b00543928a41003e291409d806d001206cc9d68853004a0234314802913e100963928015027601b400493ad10a6203c059801f802a1c944f886bf00da0adc09d801f065e00243498a4105624eb200fca41003e28ec361869b12f242e4050805103720e3200fc13b0c3627c4319801f102a205c398882f275a00241b682d7229e28ca00fc13b0c3653341598645207a4fa4a268008802b005400f8155004a00c407f910700b61f7c02982b28063007c0aa806d02921d0c4318819006205449f48066806300c4033d4cd056500c60128015003e01b40aa81490e8621843d9800f0c821b0c2cd86190ae20cbc1b686a905921f9c431881f06ea0adc0a1817b0d6e09d411a920b29b200c44a4836300fe0a6c14e829f0f7e1f1c033814b137a0fd42db85c70de242241d984f102421322033c62f219e452405680b8804b0024012806d299a0acc00f815502921d0c43080150d6e120c52980ff106640e4029c62502a10096036801f02aa05243a1885f1fea42ec0a5401f8d6e1c94036801f004a002405182b50d260374a574025803e00944f58f6301de1a445474025803e278460389ea803f00540368c2f0012007c29b80251412034c5798a2c804b00540368c2f00120cbc1b683750d6e18d47ed886310c2207c16b848309ee01cc503401f80da30bc00483750d6e3d8c00f80670a7628b200fc06d185e00247b18015065e0db41ba86b70e4a12dc7ed802510c6217c7ac87310152014c00f82ad000e0abc14c800b039a029c044401f80da1adc00a8375185e00241b68fdb10be1cc4029832f1eb202a4431862f2292029c00f914f0175008e317914900de008a05dc0150a3213c40368375056e1adc7ed88610f4a147c43287330fce30bc0048f6306da00940078889090640ac2a48345024211a405e820722f1029e40c8c2f00123d8c155914f014e179405cc023023206d2053c2b3006201740538a2a80a718bc1b686a9054e46cc7f09149015e02b40f1800b00664a9408c811b0382008c1dc8052815301b40ae881d01760aca039c5710d22137a00ac06d299a0acc00a807306ee1adc31e871710be1c940df834100120db49ec407380da533415983770d6e18f438b885f0e4a06fc1a080090e62218c40f829b12be186c61885b700b6453c07d8237145d005600786b700da533415983770c7a1c5c42f873110c2203c431881f0e4a02a41b681bf12be186c039914f145e079c00a81190a65005600a84b480e71adc11b84f500e60682054c06d001220440cd80d90331019e30d8066814b016c80a40a18d8607bc376406d80da003c031851500da003c05081bd086d0286036800f00c6442c500828b08ee27ec0d889f280c70a2c4fe868b00c627cc31180a114021ab44fd863500be4a52050c06d09e6003a031c063014101b603680a18e4a2802036c9fb014201b44fe40a186420a2a036c28b00da02ac35a80a11fbe00aa036c06d13f218d40ea88330d8617344f991c708ca039c35b8c1b0299028614589fb064227f403689f90c4e0ea425d80ab0d4e1ad4052406d85161a441f68c3480c727f405080a90012217c3988861101e01b403140a990be1cc41458f630abd028638980dd0e31018e4fc90390b6e018a036d14f0515017e39286cf0152247c050868b035a0364004835924f22154429884d0f2a206440f87a5101e3dd45ed88a5140227c415b80dd025e53341598637046a523c036881d00be19041fb923502d2059c56f857505260c145198283050e079c3538629154a0a6c2d78c51039602e40cf40dda99a040202fc05f14750366050872503f20622050c6cf0e4a06fa03ac6a5075216640c184aa80bf18d411b887510ee27a42de949900ea1a2c407943b06321ab42de81a1028a18d440b943907a2510410680a10f3e036402f83590019034e88387df00b60acc3128a34808300440208133098a453406982a080831c9402040d386be0062020c011229a0104095815b06ee0bd2020c01106da00641af8b9306be00441b6829b071600340dc81b711f2010406b857922a1032e7fa87311f9902ce0598a44817b07a428d800b00a20b7a035c9f1065e0db4354813b0c3e15c48a7885510a620643f380bd210e073c31590a92306088c500867f057e533415982350c6e40f491a8a3b141e18bc03540bd8b6e16e451d86c30c82471c3789449143a13c41d684c280cb0db42c0808d148a04ec30f869105de345a015caff0e4a2d7c08286b900562d543488c3516b1))) (q (q (ReplayFast.packedGroup 6 0x2c4620817d015500a61a881030339008619886e4803f003c023810c802b2dac59283731515003e0048015001e00a4021800f801600d422a800f003e0c844f68487299a0084028401f88aa013c00f8043a55600d200fc6fb009e1b1400f848700861a6c85985090786106c0788467066e4a9416190f906ce0492014c0290df61b14016805f066e103c0b68b3c809f002c0df401f8276007c00581ae802b002c00a4045808e006201dc759009e04ac0308181026a00ec099815b02fe06149578cdd03e220d411a82b710c621842db85c10322036c0b38f670f2a1e9402d8281062e0c4c022829f026e0b4405f90ec809f013c01a8051155a2e4c601800f00820d7c13b4051806a1d642c892af10c620640288797146e0acc66e85b70149014615080ab27d2511466e404f8eb22d3458585910f2e27b2025c6ad28a1008e20f86e480174534008813f008e008c005404786da0d9c01a403981a203546ae40358022033400a803508aa0d64033806d04ea04047aa904510b2219c0048fe902764abc0aa40358032004400a853f0012004400a80cd00a6012c036835d01b2058c2ea801f090e315c43f882b0a121a6c99c812d01d207141ca80348037006c0e0402b883203c2011c3670045007e29a82d48037122c0274009801206f42798545004e17dc00a83670017011c1c540098012115400f4009803e0024154800b002200e452080510d16121c00d805521c2453c8ed8f4f06ba057459e802a8037006c02ac84d1e7e40ec2ec80218a7e0b2a00dc051229e45c400d400b8016007c004802100aa257a01cc2a90d5a46545a4400b803e002401080550a16141c3548487096e01642ec86cb0072002c0788d3504e20b0402e80871be250d4064945d0316387202ec62920410166028805900b901562858507005a0212010d14d003e0084028805500bb02445c7402192be002600f8009090e008436385b70a12033ca6b83ad0bb2204c40b886120750156243805500b3014481d885f0c0e3f74398914f0055008624386c50836142434d8051171e033ca6b83ad0bb22d2435e82b714820d7c0b2807710aa213419788191eea246c1a385b70bde167a004c01f0022290400880090a120084243805900a1008602885e30bce188c30f801b004201740cd8b3d00a205742e7809c80bb45f4065884d10be404c7b540598d26014437f884d1e7e40ec02ad4d70bb100ae5bd800b0055007e392801f14822f14008805100aa0084577835f229a2e3a02ac01100a2187c348914f052a21345c7901300b9007e0288055142e004402c801f016a2d9202cc01100a20d7c8a68b6480ab0144951809522721a4c1ac82a9019a0136197800c80432ea40058bf280372b3c573800b809a006c0058f630f3640e411480210106177c320806a80431e6c0ef9019207208a41d486271ef60c4402a80ad28b5006e005879b207208a41d48627074e008402c807b003500860108311015e516a02cc3a900f1002e7b1804d0f3640e411483a90c4e01940a3806f1066077c049800b02ee0084098814f022e01cca2d825704a2070402c81df0d9e189c20386fb034a0f042288f8b1b3a159c175847312ed01ce3cd90390452024c0328021022e077c7b1804d075201cc02c81a5088605bc0eb407380de1e6c81c82290126002c03a842700ca008408b81df1ec60ff402683a900d6110c225930b03ad01be81c879b045201942ef8641009a3d8c035c45d00b101967b183a920721e6c313808307e2516c1308251023a3e7c07e83550336006202cc011002901367b180590df6121c81c83a90d4a013436293391066103c1328510809b0164243879b207208a41d486a500ca12c402686790d96177c0418f9f047a0d5a026c3a9090e1a9403284b1028e1bec81c90f9009a09c48cb8083058601f42d281a480cb1bec243879b20721a947ec86cb009a09c41618641034901667b1805900ca40e43cd86a507523d8c03587271fb101ae24384b100b21be436480c680cb3d8c24383a90f361a943629339018e1be402cc0510022033403689eb185e2902028c059029201440328109002244141b2918102822f8c0898b6f1e8d019629c910480a3441402880598e4a043a028c051022a0164089837912463fec0a4801100bb2694a10405980a24604008814880a31c94087811502120dd40e385930291012e3928047801a08ac025804702b20abc8a6805100160902023c04b008e00348de91e911b6405a025c047054e040478b4047854e00340238015020214fc78c4047855e069c244822b237a47a446d804701e201741d0804b02b21c72023c007008e0162031c5b70b8a512a02fc00d00620e32029c02d002900d610290ce806300c429f8034806300c438f8034806300c401ac367098a0052018c36d00220df400490b306ce0a9c03182b30202257c74a81be804b00b400b4023800e030200bc023002a005c0474023802e00441b6800c802f06f40ab801701d60fbc0108335002e0fbc0169238802f00b40128fed052e1c94018809f006a017c1bf802524720fac0ab8fed052e1c743928011002e2f940798fb2802f48e41f58017016e12440088007003200140ab8fed052e1c74032805d0046014c027406580560d7c0d1405f8e4a009491c809f07d63fb414b80170062101c01a80f1016d00d60ab80350492) (ReplayFast.packedGroup 4 0x533400a803b00821d6432080031a1e39741268698802b002c0c3807100260bd4026816502f2049c15b8f850d1a120ca15401381ee00f4091400b8caa1a2c190835f10a6018c02592028003002c00080430052004c010843c802700040218035009e03c4203841f084e05847e182f7007e0bc46218d7b09a61654721814502ea397c72483d7042600542228e61002600e40188002802b015c6c8833321121d1ca304001806a010c014804f0002065c011801f0dca3c6423193c5088a038439293cf02a601c43ac805f002a186c32a80f90c6a215423a83e9103e070c3288799012e0a6c134401f8002026401a804f093a00bc078935d00be34ec195832d01161c940278043003e10747c085070ba22d8a011c0c30003013c02180350d520004011849d1a76007c08386cb052e011c006805100d1008e0278043005203c401180350dca34ec00e84250c82143a011c4990045000602780350d5200049e283b70236017c0ed80810391000602780f1008600a401a86e5004234ec02880530002043400680af01f1014e01a86a900861c9400f86cd020d0146041850703b5013e00584c50c5a19bc8ac83968087011c021404d827232cc0b94043809a0042019c0f1038a02b4019403f800243ba014c3c506a20674345802916ee2c0c01f800922a2)) (q (ReplayFast.packedGroup 3 0x74212802b002a006c079914080370f8c221834f003d005e9e28f38802b001400a85511e7100560248044800b0004016801703720014003801500221aa4023802101f2006c0ee82f30e1603c43178023006646ca011c0470002001c0218015004200441fc8f19063200640018041001601c200dc1a900224f0413480df26ea00dc21585c9003600741dc82048043011c0064015800206340108015000e11641f38f3080430094000401580020634010801508b100860008011003f06e4062401580020dfc0218001031a062c00380030dba148c2094001800214fc0218011009e03c47b184c50e4a003418c8019229a) (q (ReplayFast.packedGroup 2 0x7c00683cb0632002c00a800d0632015c8c4865f01ae01c40d58e3b1e22004c708829d053e057c27d84f502d643b2005c00b002b197c0204007800e0002002c005005a0002002c001002a0014008804326c2005c79c80f1083e007400d81710136001c02390ce8037010c002800126c2004479c80f1083e) (ReplayFast.packedGroup 1 0x78009000215142fb8001004e06f4000c7250002010c0088005098a063c0c98195003246240148007000600b40dc81b7004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30056 : (runProg 6 (evenMask 217) (s30056,get4 s30056 0) p30056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h103 h106 h109 h120 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s30056 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),(R Z4825 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),Z5866,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z7238,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4004 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,Z5257,Z1151,Z1151⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u121 Z2942 121),(R Z7574 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4358 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,(R Z5422 u91 91),Z1339,Z1339⟩,⟨Z2267,(R (R Z6568 u64 64) u128 128),Z2267,Z2267⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7768 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z664,Z4683,Z664,Z664⟩,⟨(R u96 Z1646 96),Z5576,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2560,(R (R Z6900 u64 64) u128 128),Z2560,Z2560⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4884 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1962,Z6002,Z1962,Z1962⟩,⟨(R u53 Z2759 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,(R Z4045 u78 78),Z228,Z228⟩,⟨(R (R Z1203 u22 22) u32 32),Z5305,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2177 106),(R Z6334 u46 46),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7619 u46 46),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z503,Z4404,Z503,Z503⟩,⟨Z1409,(R Z5478 u91 91),Z1409,Z1409⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z6662 u47 47),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4720 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1743 106),Z5692,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,(R Z6979 u47 47),Z2635,Z2635⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4900 u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2008 103),(R Z6086 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4244,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u121 Z1271 121),Z5334,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2209,Z6402,Z2209,Z2209⟩,⟨(R u121 Z3026 121),(R (R Z7666 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4494,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1469 u61 61),(R Z5501 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u79 Z2446 79),Z6716,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3357⟩,⟨⟨(R u1 Z814 1),(R (R Z4780 u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1802 103),(R Z5811 u120 120),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2673,(R (R Z7030 u64 64) u128 128),Z2673,Z2673⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3883,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1119 86),(R Z5215 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u103 Z2029 103),(R Z6158 u47 47),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2926 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4303,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,Z5401,Z1313,Z1313⟩,⟨Z2234,(R (R Z6490 u64 64) u128 128),Z2234,Z2234⟩,⟨Z3088,(R Z7719 u46 46),Z3088,Z3088⟩⟩,⟨⟨(R u45 Z606 45),Z4616,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1519,Z5552,Z1519,Z1519⟩,⟨Z2493,(R Z6826 u47 47),Z2493,Z2493⟩,Z3422⟩,⟨⟨Z899,(R (R Z4801 u78 78) u91 91),Z899,Z899⟩,⟨(R u68 Z1848 68),(R Z5849 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2718 u120 120),Z7135,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R (R Z4845 u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1925,(R Z5870 u120 120),Z1925,Z1925⟩,⟨(R u117 Z2745 117),(R Z7253 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,(R Z4025 u78 78),Z175,Z175⟩,⟨Z1156,Z5283,Z1156,Z1156⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6282 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2946,Z7578,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z431 65),(R Z4364 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1347,(R (R Z5427 u91 91) u120 120),Z1347,Z1347⟩,⟨(R u106 Z2271 106),(R (R Z6592 u47 47) u95 95),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3204,(R (R Z7779 u47 47) u95 95),Z3204,Z3204⟩⟩,⟨⟨(R Z678 u46 46),(R Z4696 u120 120),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5580,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2585,(R (R Z6931 u64 64) u128 128),Z2585,Z2585⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z4888 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,(R Z6018 u47 47),Z1966,Z1966⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7340 u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z254 u22 22),Z4190,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 Z1213 96),(R Z5309 u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2182 106),(R (R Z6346 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7627 u46 46) u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4410,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1420 u32 32),(R Z5489 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2385 106),(R Z6674 u46 46),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3317,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4724,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u106 Z1755 106),(R Z5704 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2649,(R Z6997 u46 46),Z2649,Z2649⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1103 86),(R Z5193 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2012 103),(R (R Z6100 u64 64) u128 128),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7410 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4252,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z5338,Z1288,Z1288⟩,⟨(R Z2214 u47 47),Z6422,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3037 121),(R (R Z7677 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4506,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1473 u61 61),(R (R Z5505 u91 91) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6730 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3376⟩,⟨⟨(R u65 Z849 65),(R (R Z4784 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5815,Z1815,Z1815⟩,⟨Z2683,(R (R Z7052 u64 64) u128 128),Z2683,Z2683⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3914 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1123 86),(R Z5220 u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2047,Z6182,Z2047,Z2047⟩,⟨(R u121 Z2930 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4313 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,Z5405,Z1319,Z1319⟩,⟨Z2238,Z6506,Z2238,Z2238⟩,⟨Z3098,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u45 Z619 45),(R Z4660 u120 120),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u96 Z1530 96),Z5557,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2503 u128 128),(R (R Z6847 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3428⟩,⟨⟨Z914,(R (R Z4808 u78 78) u91 91),Z914,Z914⟩,⟨(R u68 Z1857 68),(R Z5853 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z4869 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1946 u46 46),Z5958,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2750 117),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4034 u78 78) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1177 u95 95),Z5296,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2163 106),Z6298,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2951 57),(R Z7588 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4376,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1358,(R Z5447 u91 91),Z1358,Z1358⟩,⟨Z2278,(R (R Z6626 u64 64) u128 128),Z2278,Z2278⟩,⟨Z3209,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z736 79),Z4702,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u1 Z1663 1),Z5584,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R (R Z6945 u64 64) u128 128),Z2607,Z2607⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1018,(R Z4892 u78 78),Z1018,Z1018⟩,⟨Z1972,Z6042,Z1972,Z1972⟩,⟨Z2806,(R Z7358 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),Z4200,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1235,(R Z5313 u91 91),Z1235,Z1235⟩,⟨(R u106 Z2186 106),Z6362,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3002 57),(R Z7640 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z546,Z4416,Z546,Z546⟩,⟨Z1435,(R Z5493 u91 91),Z1435,Z1435⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6690 u46 46) u47 47),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3331,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4768 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1787 u39 39),Z5797,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2662,(R (R Z7006 u47 47) u95 95),Z2662,Z2662⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1108 86),Z5201,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2020 103),Z6113,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2883 u64 64),(R (R Z7433 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4258,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1301,Z5362,Z1301,Z1301⟩,⟨Z2223,Z6442,Z2223,Z2223⟩,⟨Z3072,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z586 68),Z4594,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u95 95),Z5523,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6763 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3386⟩,⟨⟨Z879,(R Z4792 u78 78),Z879,Z879⟩,⟨(R u4 Z1827 4),Z5840,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2701,(R (R Z7081 u64 64) u128 128),Z2701,Z2701⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3987 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1127 86),Z5228,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2055 u39 39),Z6214,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2934 121),(R Z7509 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,(R Z4334 u91 91),Z387,Z387⟩,⟨Z1326,Z5411,Z1326,Z1326⟩,⟨Z2242,(R (R Z6530 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3102,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4670,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5568 u120 120),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6862 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3446⟩,⟨⟨Z935,(R (R Z4812 u78 78) u91 91),Z935,Z935⟩,⟨(R u68 Z1863 68),(R Z5857 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2731 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4873 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1952,Z5974,Z1952,Z1952⟩,⟨(R u53 Z2754 53),(R Z7284 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4040 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1181 u95 95),Z5300,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2173 106),(R Z6314 u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2974 121),(R (R Z7601 u46 46) u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4400,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1394,(R Z5474 u91 91),Z1394,Z1394⟩,⟨(R u106 Z2282 106),Z6646,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4714 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1706,Z5677,Z1706,Z1706⟩,⟨Z2611,(R Z6968 u47 47),Z2611,Z2611⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4896 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1976,Z6058,Z1976,Z1976⟩,⟨(R u53 Z2817 53),(R Z7368 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4230,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u57 Z1250 57),(R Z5326 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2191,Z6382,Z2191,Z2191⟩,⟨(R u57 Z3012 57),(R (R Z7651 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4420,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1444 u91 91),(R Z5497 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3351,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4775 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u103 Z1792 103),Z5801,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2667,(R Z7023 u46 46),Z2667,Z2667⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3879,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1115 86),Z5205,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2025 103),Z6130,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2918 57),(R (R Z7452 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4291,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1307,Z5388,Z1307,Z1307⟩,⟨Z2228,Z6470,Z2228,Z2228⟩,⟨Z3076,(R (R Z7701 u46 46) u95 95),Z3076,Z3076⟩⟩,⟨⟨(R u68 Z592 68),(R Z4608 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,(R Z5528 u120 120),Z1500,Z1500⟩,⟨Z2485,Z6787,Z2485,Z2485⟩,Z3415⟩,⟨⟨(R Z890 u22 22),(R Z4796 u78 78),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1834 4),Z5845,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2714 u120 120),(R Z7115 u47 47),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3992 u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,Z5232,Z1134,Z1134⟩,⟨(R u103 Z2060 103),(R (R Z6230 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2938 121),(R (R Z7556 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4350 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,Z5415,Z1335,Z1335⟩,⟨Z2259,Z6550,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7759 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z657,(R Z4678 u120 120),Z657,Z657⟩,⟨Z1571,Z5572,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3469⟩,⟨⟨Z950,(R Z4820 u78 78),Z950,Z950⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5862,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2737 117),Z7217,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u91 91),(R Z4840 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5867,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2742 117),(R Z7244 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4016 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,Z5278,Z1153,Z1153⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6274,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2943 121),(R Z7575 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4361 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,(R Z5424 u91 91),Z1340,Z1340⟩,⟨(R Z2268 u42 42),(R Z6578 u95 95),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7772 u46 46) u95 95),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z666,Z4686,Z666,Z666⟩,⟨(R u96 Z1649 96),(R Z5577 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2576,Z6910,Z2576,Z2576⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z4885 u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨(R u53 Z2761 53),(R Z7303 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4046 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R Z1207 u32 32),Z5306,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2178 106),(R Z6338 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2979 121),(R Z7620 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4405 u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1415 u32 32),(R Z5479 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6666,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7817 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4721,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u106 Z1746 106),(R Z5698 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,(R (R Z6981 u64 64) u128 128),Z2639,Z2639⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4901 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2009 103),Z6094,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2845 117),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4246,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u121 Z1279 121),Z5335,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),Z6406,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3027 121),(R (R Z7672 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4498 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u61 61),(R Z5502 u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6719,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,Z3359⟩,⟨⟨(R u65 Z840 65),(R Z4781 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1803 103),(R Z5812 u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2674,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2674,Z2674⟩,Z3611⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3884,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1120 86),(R Z5216 u91 91),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2030,Z6162,Z2030,Z2030⟩,⟨(R u57 Z2927 57),Z7477,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4305,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1315,Z5402,Z1315,Z1315⟩,⟨Z2235,(R (R Z6492 u64 64) u128 128),Z2235,Z2235⟩,⟨Z3092,(R Z7720 u47 47),Z3092,Z3092⟩⟩,⟨⟨(R u45 Z608 45),Z4649,(R u45 Z608 45),(R u45 Z608 45)⟩,⟨(R (R Z1526 u22 22) u32 32),Z5554,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2495,(R (R Z6828 u64 64) u128 128),Z2495,Z2495⟩,Z3424⟩,⟨⟨(R u86 Z901 86),(R (R Z4804 u78 78) u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1851 68),Z5850,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z976 4),(R Z4846 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,(R Z5871 u120 120),Z1931,Z1931⟩,⟨(R u117 Z2747 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4026 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,Z5284,Z1161,Z1161⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6286,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2947 57),(R Z7584 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R Z4366 u91 91),Z436,Z436⟩,⟨Z1349,(R Z5428 u91 91),Z1349,Z1349⟩,⟨(R u106 Z2272 106),(R Z6594 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3205 u128 128),(R (R Z7783 u46 46) u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z732 79),Z4697,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5581 u120 120),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2598,Z6934,Z2598,Z2598⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z4889 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z6022,Z1968,Z1968⟩,⟨(R u117 Z2787 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z258,Z4192,Z258,Z258⟩,⟨(R u96 Z1216 96),Z5310,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2183 106),Z6350,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2999,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z526 79),Z4412,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1431 96),(R (R Z5490 u91 91) u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2386 106),(R Z6678 u47 47),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3319,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z758,Z4726,Z758,Z758⟩,⟨Z1761,Z5705,Z1761,Z1761⟩,⟨Z2659,(R Z6998 u47 47),Z2659,Z2659⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1104 86),Z5194,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u103 Z2013 103),Z6102,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2878,(R Z7420 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z340 4),(R Z4253 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1291,Z5339,Z1291,Z1291⟩,⟨Z2220,Z6426,Z2220,Z2220⟩,⟨(R u121 Z3039 121),(R Z7679 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4509,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1478,(R Z5506 u91 91),Z1478,Z1478⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6740,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3382⟩,⟨⟨(R u65 Z851 65),(R Z4785 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨Z2690,(R Z7064 u46 46),Z2690,Z2690⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3963,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1124 86),(R Z5221 u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2050,Z6190,Z2050,Z2050⟩,⟨(R u121 Z2931 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4314 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1320,Z5407,Z1320,Z1320⟩,⟨Z2239,Z6510,Z2239,Z2239⟩,⟨(R Z3099 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z620 u15 15),Z4662,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u86 Z1531 86),Z5558,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2504 u128 128),(R (R Z6852 u46 46) u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3430⟩,⟨⟨Z917,(R (R (R Z4809 u78 78) u91 91) u120 120),Z917,Z917⟩,⟨(R u68 Z1859 68),Z5854,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z4870 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),Z5962,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2751 117),(R Z7279 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4036 u78 78) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,Z5297,Z1178,Z1178⟩,⟨(R u106 Z2164 106),Z6302,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2953 57),(R Z7593 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4388,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1363,(R Z5449 u91 91),Z1363,Z1363⟩,⟨(R u106 Z2279 106),Z6630,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3211,(R (R (R Z7791 u46 46) u47 47) u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z738 79),Z4708,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u1 Z1668 1),Z5585,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2608,(R Z6956 u47 47),Z2608,Z2608⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z4893 u78 78),Z1023,Z1023⟩,⟨Z1973,Z6046,Z1973,Z1973⟩,⟨(R u53 Z2807 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,Z4218,Z281,Z281⟩,⟨(R u57 Z1239 57),(R Z5320 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2187 106),Z6370,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3003 57),Z7641,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4417,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1436,(R Z5494 u91 91),Z1436,Z1436⟩,⟨(R u103 Z2432 103),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3337,(R (R Z7842 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4769 u78 78) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1788 u39 39),(R Z5798 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2663,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2663,Z2663⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1110 86),Z5202,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u103 Z2021 103),Z6114,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2914 57),(R Z7441 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4266,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,Z5383,Z1302,Z1302⟩,⟨Z2224,(R (R Z6446 u64 64) u128 128),Z2224,Z2224⟩,⟨(R Z3073 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4596,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1497 u95 95),Z5525,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2481,(R Z6775 u46 46),Z2481,Z2481⟩,Z3390⟩,⟨⟨(R Z885 u22 22),(R Z4793 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1828 4),Z5841,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2706,Z7087,Z2706,Z2706⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3988 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1128 86),Z5229,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2056,(R Z6218 u46 46),Z2056,Z2056⟩,⟨(R u121 Z2935 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4342 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5412 u120 120),Z1328,Z1328⟩,⟨Z2247,(R Z6534 u95 95),Z2247,Z2247⟩,⟨(R Z3103 u128 128),(R (R Z7747 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z653,Z4672,Z653,Z653⟩,⟨Z1564,Z5569,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6868 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3451⟩,⟨⟨Z938,(R Z4814 u78 78),Z938,Z938⟩,⟨(R u68 Z1864 68),(R Z5859 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3792,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R Z4874 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z5978,Z1954,Z1954⟩,⟨(R u53 Z2755 53),(R (R Z7287 u46 46) u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4041 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,Z5302,Z1182,Z1182⟩,⟨(R u106 Z2174 106),Z6322,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7602 u47 47) u95 95),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4401,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1398,(R Z5475 u91 91),Z1398,Z1398⟩,⟨(R u106 Z2284 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z7796 u64 64) u95 95) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4716 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,Z5679,Z1712,Z1712⟩,⟨Z2613,(R (R Z6970 u64 64) u128 128),Z2613,Z2613⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3840,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4897 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2004 103),Z6074,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2819 53),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z4234,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u57 Z1251 57),Z5328,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2193,(R Z6390 u47 47),Z2193,Z2193⟩,⟨(R u57 Z3013 57),(R (R Z7656 u46 46) u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4478,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R Z5498 u91 91),Z1447,Z1447⟩,⟨(R u79 Z2437 79),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3352,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z793 79),(R Z4777 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1793,Z5806,Z1793,Z1793⟩,⟨Z2668,(R Z7024 u47 47),Z2668,Z2668⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3880,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1116 86),Z5207,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u103 Z2026 103),Z6142,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2920 57),(R (R Z7457 u46 46) u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4294,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,Z5389,Z1310,Z1310⟩,⟨Z2230,(R Z6478 u46 46),Z2230,Z2230⟩,⟨(R Z3077 u64 64),(R (R Z7702 u47 47) u95 95),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z595,Z4610,Z595,Z595⟩,⟨Z1506,Z5529,Z1506,Z1506⟩,⟨Z2487,(R Z6789 u46 46),Z2487,Z2487⟩,Z3417⟩,⟨⟨(R u86 Z891 86),(R Z4797 u78 78),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1836 4),Z5846,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2715 u120 120),(R (R Z7117 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3993 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z5233,Z1135,Z1135⟩,⟨(R u103 Z2061 103),Z6234,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2939 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4352 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,Z5416,Z1336,Z1336⟩,⟨Z2261,(R Z6558 u47 47),Z2261,Z2261⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z658,(R Z4680 u120 120),Z658,Z658⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5573 u120 120),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3470⟩,⟨⟨Z956,(R (R Z4822 u78 78) u120 120),Z956,Z956⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5863 u120 120),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u117 Z2738 117),(R Z7223 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),(R Z4842 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5868,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2743 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4023 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1154,(R Z5281 u120 120),Z1154,Z1154⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6278 u46 46),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2944 121),Z7576,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4362 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1344,(R Z5425 u91 91),Z1344,Z1344⟩,⟨(R u106 Z2269 106),(R (R Z6588 u46 46) u95 95),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7773 u47 47) u95 95),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z669,Z4690,Z669,Z669⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5578,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2581,(R (R Z6916 u64 64) u128 128),Z2581,Z2581⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z4886 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1964,Z6010,Z1964,Z1964⟩,⟨(R u117 Z2784 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z250,(R Z4047 u78 78),Z250,Z250⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5307 u120 120),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 Z2180 106),Z6342,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7624 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4406 u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1418,(R Z5480 u91 91),Z1418,Z1418⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6669 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7822 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4722,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u106 Z1749 106),Z5701,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2645,(R Z6989 u47 47),Z2645,Z2645⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4902 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2010 103),(R (R Z6097 u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7397 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z334,Z4248,Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5336 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u47 47),Z6410,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3028 121),(R Z7674 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4502,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1471 u61 61),(R (R Z5503 u91 91) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2454,Z6725,Z2454,Z2454⟩,Z3373⟩,⟨⟨(R u65 Z843 65),(R Z4782 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5813 u120 120),Z1805,Z1805⟩,⟨Z2677,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2677,Z2677⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3885,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1121 86),(R (R Z5218 u91 91) u120 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2044,(R (R Z6166 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u57 Z2928 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4306,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,Z5403,Z1316,Z1316⟩,⟨Z2236,Z6494,Z2236,Z2236⟩,⟨Z3093,(R Z7724 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R u45 Z609 45),Z4652,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u96 Z1527 96),(R Z5555 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2498,(R (R Z6838 u64 64) u128 128),Z2498,Z2498⟩,Z3425⟩,⟨⟨(R u86 Z903 86),(R (R Z4806 u78 78) u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1853 68),Z5851,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),(R (R Z7141 u46 46) u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R Z4847 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z5872,Z1937,Z1937⟩,⟨(R u117 Z2748 117),(R (R Z7261 u46 46) u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4028 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1162,(R Z5294 u120 120),Z1162,Z1162⟩,⟨(R u121 Z2123 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),Z7586,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,(R Z4368 u91 91),Z440,Z440⟩,⟨Z1351,(R Z5429 u91 91),Z1351,Z1351⟩,⟨Z2274,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2274,Z2274⟩,⟨(R Z3206 u128 128),(R (R (R Z7786 u64 64) u95 95) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z733 79),Z4698,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5582 u120 120),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2601,Z6940,Z2601,Z2601⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R Z4890 u78 78) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,(R (R Z6026 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7352 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4196 u91 91),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5311,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u106 Z2184 106),Z6354,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3000 57),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4413,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1432 96),(R Z5491 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2388,Z6682,Z2388,Z2388⟩,⟨Z3323,(R (R Z7832 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4730,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1765,Z5706,Z1765,Z1765⟩,⟨Z2660,(R (R Z7000 u64 64) u128 128),Z2660,Z2660⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1105 86),Z5196,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2014 103),Z6106,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z2880 u64 64),Z7428,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4254 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,Z5354,Z1299,Z1299⟩,⟨Z2221,Z6430,Z2221,Z2221⟩,⟨(R Z3050 u91 91),(R (R Z7681 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z581 68),Z4510,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1479,(R Z5507 u91 91),Z1479,Z1479⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6744 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3384⟩,⟨⟨Z859,(R Z4787 u78 78),Z859,Z859⟩,⟨(R u4 Z1822 4),Z5838,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,(R (R Z7067 u64 64) u128 128),Z2694,Z2694⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3984 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1125 86),Z5223,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2052 u39 39),Z6206,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2932 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4315 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1322,(R Z5408 u120 120),Z1322,Z1322⟩,⟨Z2240,Z6514,Z2240,Z2240⟩,⟨(R Z3100 u128 128),(R (R Z7737 u46 46) u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u79 Z637 79),Z4664,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5566,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R Z2505 u128 128),(R (R Z6853 u47 47) u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3441⟩,⟨⟨Z924,(R (R Z4810 u78 78) u91 91),Z924,Z924⟩,⟨(R u68 Z1860 68),Z5855,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z4871 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),Z5966,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2752 117),(R Z7280 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4038 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1179 u95 95),Z5298,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2166 106),Z6306,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2955 57),Z7595,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4396,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1364,(R Z5452 u91 91),Z1364,Z1364⟩,⟨(R u106 Z2280 106),Z6634,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7792 u46 46) u95 95),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4710 u120 120),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1689 65),Z5586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R (R Z6958 u64 64) u128 128),Z2609,Z2609⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4894 u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,Z6050,Z1974,Z1974⟩,⟨(R u53 Z2808 53),(R (R Z7366 u46 46) u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4226,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5323 u91 91) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2188 106),Z6374,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3010 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4418,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1438 96),(R (R Z5495 u91 91) u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u79 Z2434 79),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3339,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z784 u32 32),(R Z4770 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1789,Z5799,Z1789,Z1789⟩,⟨Z2665,(R (R Z7015 u64 64) u128 128),Z2665,Z2665⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3877,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1113 86),Z5203,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u103 Z2022 103),Z6118,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z2916 57),(R (R Z7443 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4278,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1304,(R Z5386 u120 120),Z1304,Z1304⟩,⟨Z2225,Z6450,Z2225,Z2225⟩,⟨(R Z3074 u64 64),(R Z7688 u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4604,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,Z5526,Z1498,Z1498⟩,⟨Z2482,(R (R Z6778 u64 64) u128 128),Z2482,Z2482⟩,Z3412⟩,⟨⟨(R Z887 u22 22),(R Z4794 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1831 4),Z5842,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2707,(R (R Z7094 u64 64) u128 128),Z2707,Z2707⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3989 u78 78) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,Z5230,Z1129,Z1129⟩,⟨(R u103 Z2057 103),(R Z6222 u47 47),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2936 121),(R (R Z7530 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4344 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R Z5413 u120 120),Z1329,Z1329⟩,⟨Z2248,Z6542,Z2248,Z2248⟩,⟨(R Z3104 u128 128),(R (R Z7753 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z654,Z4674,Z654,Z654⟩,⟨Z1566,Z5570,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6873 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3454⟩,⟨⟨Z940,(R Z4817 u78 78),Z940,Z940⟩,⟨(R u53 Z1877 53),Z5860,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2735 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z4875 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1959,Z5986,Z1959,Z1959⟩,⟨(R u53 Z2756 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4043 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1189,(R Z5303 u120 120),Z1189,Z1189⟩,⟨(R u106 Z2175 106),Z6326,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2976 121),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4402,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1403,(R Z5476 u91 91),Z1403,Z1403⟩,⟨Z2293,Z6654,Z2293,Z2293⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7802 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4718 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1734 u42 42),(R Z5689 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,Z6976,Z2623,Z2623⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3841,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4898 u78 78) u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2005 103),Z6078,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2821 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4238 u120 120),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1268 121),Z5331,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨(R u57 Z3014 57),(R (R Z7657 u47 47) u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4489,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1450,(R (R Z5499 u91 91) u120 120),Z1450,Z1450⟩,⟨(R u103 Z2444 103),(R (R Z6710 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3353,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4778 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u103 Z1796 103),(R Z5807 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2671,(R (R Z7026 u64 64) u128 128),Z2671,Z2671⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3881,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u86 Z1117 86),(R Z5210 u91 91),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u103 Z2027 103),Z6146,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2921 57),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4298 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1311,(R Z5399 u120 120),Z1311,Z1311⟩,⟨Z2232,(R Z6482 u47 47),Z2232,Z2232⟩,⟨Z3086,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z599,Z4613,Z599,Z599⟩,⟨Z1507,Z5530,Z1507,Z1507⟩,⟨Z2489,(R (R Z6792 u64 64) u128 128),Z2489,Z2489⟩,Z3418⟩,⟨⟨(R u86 Z895 86),(R Z4798 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1837 4),(R Z5847 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2716,(R (R Z7127 u64 64) u128 128),Z2716,Z2716⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3996 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,Z5234,Z1137,Z1137⟩,⟨(R u103 Z2065 103),Z6250,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2940 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4354 u91 91) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z5417,Z1337,Z1337⟩,⟨(R Z2264 u42 42),Z6562,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3158,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z660,Z4681,Z660,Z660⟩,⟨(R u96 Z1643 96),Z5574,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6883 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3471⟩,⟨⟨(R Z964 u91 91),(R Z4823 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5864 u120 120),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2739 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R Z4843 u78 78),Z970,Z970⟩,⟨Z1924,(R Z5869 u120 120),Z1924,Z1924⟩,⟨(R u117 Z2744 117),(R Z7248 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4024 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1155,Z5282,Z1155,Z1155⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6280 u46 46),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2945 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4363 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1346,(R Z5426 u91 91),Z1346,Z1346⟩,⟨(R u106 Z2270 106),(R (R Z6590 u47 47) u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7778 u46 46) u95 95),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R Z677 u46 46),Z4692,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5579,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2582,(R Z6929 u47 47),Z2582,Z2582⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z4887 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1965,(R Z6014 u46 46),Z1965,Z1965⟩,⟨(R u117 Z2785 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4048 u78 78),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5308 u120 120),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u106 Z2181 106),(R (R Z6345 u64 64) u128 128),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2981 121),(R (R Z7626 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z517,(R Z4408 u120 120),Z517,Z517⟩,⟨(R Z1419 u32 32),(R Z5488 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z6670 u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R Z3263 u95 95),(R (R Z7827 u46 46) u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4723,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1750,(R Z5702 u120 120),Z1750,Z1750⟩,⟨Z2648,(R (R Z6991 u64 64) u128 128),Z2648,Z2648⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4903 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2011 103),(R (R Z6098 u64 64) u128 128),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2847 117),Z7399,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4250,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),Z5337,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2213,(R Z6414 u95 95),Z2213,Z2213⟩,⟨(R u121 Z3036 121),(R Z7675 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4505,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u61 61),(R (R Z5504 u91 91) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2472,(R Z6728 u47 47),Z2472,Z2472⟩,Z3375⟩,⟨⟨(R u65 Z845 65),(R Z4783 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1808 103),Z5814,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2678,(R (R Z7036 u64 64) u128 128),Z2678,Z2678⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3886,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1122 86),(R Z5219 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2046,Z6174,Z2046,Z2046⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7482 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z373 68),Z4310,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,(R Z5404 u120 120),Z1317,Z1317⟩,⟨Z2237,(R Z6498 u95 95),Z2237,Z2237⟩,⟨Z3094,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u45 Z618 45),Z4656,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5556,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2502,(R Z6844 u46 46),Z2502,Z2502⟩,Z3427⟩,⟨⟨(R u86 Z908 86),(R (R Z4807 u78 78) u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1854 68),Z5852,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),(R (R Z7142 u47 47) u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z4848 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),Z5954,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2749 117),(R (R Z7262 u47 47) u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4032 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1176 u95 95),Z5295,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2125 121),Z6294,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z461,Z4374,Z461,Z461⟩,⟨Z1352,(R Z5430 u91 91),Z1352,Z1352⟩,⟨Z2276,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2276,Z2276⟩,⟨(R Z3208 u128 128),(R (R Z7787 u46 46) u95 95),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u79 Z735 79),Z4699,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5583 u120 120),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2602,(R Z6943 u47 47),Z2602,Z2602⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z4891 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,Z6034,Z1971,Z1971⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7353 u95 95),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4198,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5312,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u106 Z2185 106),Z6358,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3001 57),(R (R Z7632 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4414,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1433 96),(R Z5492 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2391 106),(R (R Z6686 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3325,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R Z780 u15 15),Z4732,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1773,Z5707,Z1773,Z1773⟩,⟨Z2661,(R (R Z7005 u46 46) u95 95),Z2661,Z2661⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1107 86),Z5199,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u103 Z2016 103),Z6110,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2881 u64 64),(R Z7431 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4257,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R Z5359 u120 120),Z1300,Z1300⟩,⟨Z2222,(R Z6438 u47 47),Z2222,Z2222⟩,⟨Z3052,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z583 68),Z4511,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1481,(R Z5508 u91 91),Z1481,Z1481⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6747 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3385⟩,⟨⟨Z864,(R Z4790 u78 78),Z864,Z864⟩,⟨(R u4 Z1825 4),(R Z5839 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2700,(R Z7078 u46 46),Z2700,Z2700⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3985 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1126 86),Z5226,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2053 u39 39),Z6210,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2933 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z384,(R Z4316 u91 91),Z384,Z384⟩,⟨Z1325,Z5409,Z1325,Z1325⟩,⟨Z2241,Z6526,Z2241,Z2241⟩,⟨(R Z3101 u128 128),(R Z7739 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u79 Z639 79),Z4668,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1539 96),Z5567,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2506 u128 128),(R (R (R Z6855 u64 64) u95 95) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3443⟩,⟨⟨Z926,(R (R Z4811 u78 78) u91 91),Z926,Z926⟩,⟨(R u68 Z1862 68),Z5856,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R (R Z4872 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1950 u46 46),Z5970,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2753,(R (R Z7282 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z208 65),(R Z4039 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1180 u95 95),(R Z5299 u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2169 106),Z6310,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2973 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4398,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1367,(R Z5453 u91 91),Z1367,Z1367⟩,⟨(R u106 Z2281 106),(R Z6642 u47 47),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4712 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1700 65),(R Z5676 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R Z6967 u46 46),Z2610,Z2610⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4895 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1975,Z6054,Z1975,Z1975⟩,⟨(R u53 Z2810 53),(R (R Z7367 u47 47) u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4228,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1248 57),(R Z5325 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨(R u57 Z3011 57),(R Z7649 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4419,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1439 96),(R Z5496 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u103 Z2435 103),(R Z6702 u47 47),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3341,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4772 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1790 u39 39),Z5800,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2666,(R (R Z7021 u64 64) u128 128),Z2666,Z2666⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3878,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1114 86),(R Z5204 u120 120),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2024 103),Z6126,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2917 57),(R Z7449 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4290,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,Z5387,Z1305,Z1305⟩,⟨Z2226,Z6466,Z2226,Z2226⟩,⟨(R Z3075 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4606 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1499 u95 95),Z5527,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2484,Z6781,Z2484,Z2484⟩,Z3413⟩,⟨⟨Z888,(R (R Z4795 u78 78) u120 120),Z888,Z888⟩,⟨(R u4 Z1833 4),Z5844,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2713 u120 120),(R (R Z7106 u64 64) u128 128),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3991 u78 78) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1131,(R Z5231 u120 120),Z1131,Z1131⟩,⟨(R u103 Z2058 103),Z6226,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2937 121),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4346 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R Z5414 u120 120),Z1331,Z1331⟩,⟨Z2249,Z6546,Z2249,Z2249⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7758 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z655,Z4676,Z655,Z655⟩,⟨Z1568,Z5571,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6877 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3458⟩,⟨⟨Z941,(R Z4819 u78 78),Z941,Z941⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5861,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7199 u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z4883 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1961,Z5990,Z1961,Z1961⟩,⟨(R u53 Z2758 53),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,(R Z4044 u78 78),Z225,Z225⟩,⟨Z1192,Z5304,Z1192,Z1192⟩,⟨(R u106 Z2176 106),Z6330,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2977 121),(R (R Z7617 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z493,Z4403,Z493,Z493⟩,⟨Z1404,(R (R Z5477 u91 91) u120 120),Z1404,Z1404⟩,⟨(R u45 Z2313 45),(R Z6658 u46 46),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨(R Z3258 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4719 u120 120),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1735,Z5690,Z1735,Z1735⟩,⟨Z2634,(R Z6978 u46 46),Z2634,Z2634⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4899 u78 78) u120 120),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2007 103),Z6082,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2843 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4242,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u121 Z1270 121),Z5333,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,(R (R Z6398 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u57 Z3015 57),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4490,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1455,(R Z5500 u91 91),Z1455,Z1455⟩,⟨(R u103 (R u79 Z2445 79) 103),(R (R Z6712 u64 64) u128 128),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3355⟩,⟨⟨Z811,(R Z4779 u78 78),Z811,Z811⟩,⟨Z1799,Z5809,Z1799,Z1799⟩,⟨Z2672,(R Z7028 u47 47),Z2672,Z2672⟩,Z3601⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3882,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1118 86),(R Z5213 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2028 103),Z6150,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2922 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4302,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1312,Z5400,Z1312,Z1312⟩,⟨Z2233,Z6486,Z2233,Z2233⟩,⟨Z3087,(R (R Z7711 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z605,Z4614,Z605,Z605⟩,⟨Z1510,Z5531,Z1510,Z1510⟩,⟨Z2491,Z6798,Z2491,Z2491⟩,Z3420⟩,⟨⟨(R u86 Z897 86),(R (R Z4799 u78 78) u91 91),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1838 4),(R Z5848 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2717 u120 120),(R Z7133 u46 46),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4002 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,Z5249,Z1146,Z1146⟩,⟨(R Z2082 u120 120),Z6254,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2941 121),Z7567,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4356 u91 91) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R Z5419 u91 91),Z1338,Z1338⟩,⟨(R Z2266 u42 42),(R (R Z6566 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4682,Z663,Z663⟩,⟨(R u96 Z1644 96),Z5575,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6898 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3472⟩,⟨⟨Z966,(R Z4824 u78 78),Z966,Z966⟩,⟨(R u117 Z1903 117),(R Z5865 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30056 ok30056)
