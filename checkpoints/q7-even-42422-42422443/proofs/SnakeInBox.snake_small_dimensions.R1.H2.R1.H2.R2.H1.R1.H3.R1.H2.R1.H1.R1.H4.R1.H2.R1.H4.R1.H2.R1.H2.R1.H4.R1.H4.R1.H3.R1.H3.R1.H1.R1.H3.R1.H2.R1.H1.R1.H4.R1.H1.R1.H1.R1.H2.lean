import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s30790 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 131956831289446) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 1022401787740766228) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 990900779605344276) (lf 8389501005) (lf 8389501005))) (node (node (lf 2885902347) (lf 3441023) (lf 2885902347) (lf 2885902347)) (node (lf 7583703085) (lf 1080977167783411758) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 1022418281623388198) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 846773497706709024) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 963872580610506759) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287171734) (lf 963872582892437562) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126020867820241098) (lf 16846127198) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16980484285) (lf 972880885953790008) (lf 16980484285) (lf 16980484285))) (node (node (lf 2214764557) (lf 117659824472116) (lf 2214764557) (lf 2214764557)) (node (lf 46734412128323) (lf 9298140915524447191126) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266394310) (lf 7305586271203111387150) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 1144008871808188460) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 138003474448404) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 846773497035620374) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743115) (lf 688133) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959840787) (lf 1035953265466703918) (lf 3959840787) (lf 3959840787)) (node (lf 48933972369429) (lf 124809335144496) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566565) (lf 855771896439357472) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 125353251864660) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 9298122895628379537484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832836817) (lf 7969660049559096819724) (lf 14832836817) (lf 14832836817)) (node (lf 2072817) (lf 972886383780364358) (lf 2072817) (lf 2072817))) (node (node (lf 12013838499) (lf 12483231802) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649892996) (lf 1080983765390327898) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642313) (lf 990896381156114446) (lf 66528037642313) (lf 66528037642313)) (lf 3277107))) (node (node (node (lf 1171591) (lf 3457387) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 8855419034664868462636) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104534031) (lf 1022418280818081818) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129722695761) (lf 6493974574551758274586) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113259362508934) (lf 983047) (lf 113259362508934) (lf 113259362508934)) (node (lf 11363716797751741415444) (lf 9371864822732938641460) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 119311441649815) (lf 124808529936464) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 990899681167441956) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 1144039658134208519) (lf 3825410069) (lf 3825410069)) (node (lf 139100905971885) (lf 1026933971449708622) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876195) (lf 720652912501719052) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 972885277960503364) (lf 3326217) (lf 3326217))) (node (node (lf 99517413531813) (lf 125358150811726) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 1022398488668962828) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 846761402273316884) (lf 893027) (lf 893027)) (lf 3408193))) (node (node (node (lf 1187973) (lf 3424633) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 918836583665713198) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 1022431475360464928) (lf 62127843434573) (lf 62127843434573)) (node (lf 16174948529) (lf 972880883940524058) (lf 16174948529) (lf 16174948529))) (node (node (lf 14026940559) (lf 94566926450732) (lf 14026940559) (lf 14026940559)) (node (lf 12819308723) (lf 1026919679140855860) (lf 12819308723) (lf 12819308723)) (node (lf 12691900403601495359512) (lf 1022431477910601798) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1040507) (lf 120958896963632) (lf 1040507) (lf 1040507))) (node (node (lf 3959644179) (lf 12482723886) (lf 3959644179) (lf 3959644179)) (node (lf 175926021652528) (lf 1135020364117508174) (lf 175926021652528) (lf 175926021652528)) (node (lf 134705543946405) (lf 103363489021964) (lf 134705543946405) (lf 134705543946405)) (lf 3293463)) (node (node (lf 15503515811) (lf 126458199326806) (lf 15503515811) (lf 15503515811)) (node (lf 14564270277) (lf 1044959917515800588) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 990888684977258516) (lf 1958091) (lf 1958091)) (lf 3375437)))) (node (node (node (node (lf 548899) (lf 3293529) (lf 548899) (lf 548899)) (node (lf 12416589993) (lf 138554572243056) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 792714904921833492) (lf 14698504331) (lf 14698504331)) (node (lf 16175177933) (lf 120956211937300) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624254603) (lf 11543814188) (lf 13624254603) (lf 13624254603)) (node (lf 132503030833321) (lf 131948912214062) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107603027) (lf 936839988602601510) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 792721501656055840) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1080966174076698682) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 1026922977675739194) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020317460381850) (lf 5903597691702104670220) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529118) (lf 990896383974686776) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1318945) (lf 131953475846196) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1026938370838528086) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 7674566188674247294990) (lf 1908841) (lf 1908841)) (lf 3375405))) (node (node (node (lf 172037) (lf 3424613) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 7896044227642150830124) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1022408384944848918) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 828744801116946454) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 14362001415) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170915) (lf 1080990361923141678) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 124807187726392) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564533) (lf 7674737335355692335136) (lf 7852564533) (lf 7852564533))) (node (node (lf 1252047976952643590) (lf 8926462036) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 103916399648923) (lf 8486529206778466173004) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832771233) (lf 990874390789013516) (lf 14832771233) (lf 14832771233)) (node (lf 3227907) (lf 114361826525264) (lf 3227907) (lf 3227907))) (node (node (lf 55528894275619) (lf 13690896460) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 9298194966416557129828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 990906276760911886) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473717))) (node (node (node (lf 139271) (lf 3408241) (lf 139271) (lf 139271)) (node (lf 103915460010125) (lf 8855473077860397006892) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1022431474957811738) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510795824) (lf 720660609083113498) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 16912449543) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447573) (lf 1026919677798547508) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068102) (lf 15235252318) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781975) (lf 990893084231794726) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155865) (lf 102266124582956) (lf 5973155865) (lf 5973155865)) (node (lf 138551150149804) (lf 963883578008715342) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876069) (lf 6789194529629104635916) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 990906280519008326) (lf 3244303) (lf 3244303))) (node (node (lf 6641602578041397330052) (lf 138552290541646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 1022407284762116108) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 6493974571253223391252) (lf 909387) (lf 909387)) (lf 3359043))) (node (node (node (lf 1253521) (lf 3187075) (lf 1253521) (lf 1253521)) (node (lf 91276186993368266130636814) (lf 1026922976333217838) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 101553901283135817486237712) (lf 124805307940896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958547) (lf 990899680496353306) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 119852807602181) (lf 11879587985) (lf 11879587985)) (node (lf 16577454265) (lf 1080962874669400116) (lf 16577454265) (lf 16577454265)) (node (lf 119311374549144) (lf 1044959921408114758) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089211) (lf 7969849220534656024624) (lf 2089211) (lf 2089211))) (node (node (lf 6107389979) (lf 14362001454) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 117655797940308) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 990899679556829196) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490077)) (node (node (lf 3288670247) (lf 139652339056726) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 1022408384407977998) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 7674674278363839266836) (lf 2056395) (lf 2056395)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 139654889193596) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 124807187431444) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676909) (lf 846764700942467094) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476885643) (lf 12080685108) (lf 11476885643) (lf 11476885643)) (node (lf 1080961228892078224) (lf 117655797940270) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107586627) (lf 103365904982064) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 828750298675085344) (lf 1859763) (lf 1859763))) (node (node (lf 5704458261) (lf 1026932871938015239) (lf 5704458261) (lf 5704458261)) (node (lf 11511308765289616048152) (lf 1144016568390189114) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353229) (lf 7674485122781442850828) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 882806688343162936) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 112162668904506) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 9298194958719975735382) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642343) (lf 7969741115451901263886) (lf 66528037642343) (lf 66528037642343)) (lf 3522861))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292772) (lf 9371783753541599313964) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898132620) (lf 1022431474689376278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194319) (lf 990896381692985366) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 15301910628) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 1144046255204073518) (lf 1466515) (lf 1466515)) (node (lf 52232775721031) (lf 1022431476971077688) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 8560226086891635212320) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 1035945571099918422) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 9371972922318135263308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777825) (lf 7969687071156861091852) (lf 1777825) (lf 1777825)) (node (lf 3514795) (lf 14765490270) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 126457528238156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 1144039658134372452) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 1044956069359321102) (lf 132506789404841) (lf 132506789404841)) (lf 3359035))) (node (node (node (lf 335897) (lf 3506545) (lf 335897) (lf 335897)) (node (lf 6936768500368374268044) (lf 9372080991117006307372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 1044959918455324698) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177961) (lf 7010555466210603302938) (lf 16175177961) (lf 16175177961))) (node (node (lf 3288473613) (lf 17046757502) (lf 3288473613) (lf 3288473613)) (node (lf 103915996881045) (lf 8043744285419708792884) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270018969750) (lf 1022435875420307518) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 66528440295481) (lf 7969822198936891752496) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14563877015) (lf 117659287601196) (lf 14563877015) (lf 14563877015)) (node (lf 8523341871) (lf 981897976518230094) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 990888684440387596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 972891875030270032) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113757855876) (lf 15301640276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973352521) (lf 124807187365900) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 720657310548230164) (lf 614443) (lf 614443)) (lf 3260741))) (node (node (node (lf 1646745) (lf 3416479) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 112155823800366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 1022418281489170468) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 120956614590490) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 131950321729582) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 1144013269855305780) (lf 12819259543) (lf 12819259543)) (node (lf 12765696389844703002650) (lf 124808529166416) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436586065756268) (lf 990899681972748336) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 119857170497674) (lf 16107044910) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624713411) (lf 125352379449428) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 990906276626694156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195173)) (node (node (lf 3825541157) (lf 14630715482) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 936826794463068174) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 972880883537870868) (lf 1941613) (lf 1941613)) (lf 3260753)))) (node (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 3154468875) (lf 981879282806931500) (lf 3154468875) (lf 3154468875)) (node (lf 114912724082829) (lf 936830092997951508) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007367613317292) (lf 720658410059857942) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3020038157) (lf 13690830855) (lf 3020038157) (lf 3020038157)) (node (lf 1466419) (lf 1035947767908483118) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 855780694478536752) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 103364831199264) (lf 8389599349) (lf 8389599349))) (node (node (lf 83572884127876) (lf 1144026463994478599) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576115739) (lf 112158239785036) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451407) (lf 6051198665889813790732) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443678910) (lf 1044956072177893432) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3422904355) (lf 119859250413626) (lf 3422904355) (lf 3422904355)) (node (lf 918844288368394372) (lf 8486529214475047567450) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227529) (lf 990888684574605326) (lf 62129454227529) (lf 62129454227529)) (lf 3457327))) (node (node (node (lf 122887) (lf 3309929) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 9371864818334892130348) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523139599) (lf 137998776385558) (lf 44535523139599) (lf 44535523139599)) (node (lf 1144046262788341966) (lf 891795195900248086) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 81605370723237347941498886) (lf 16107217008) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638579221) (lf 8043618184630142189620) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 124806918553656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 1044956070567280672) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 119855693889626) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 1080976068808933452) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 846764700271378444) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 120959030509630) (lf 3211529) (lf 3211529))) (node (node (lf 125905424130211) (lf 139651667968076) (lf 125905424130211) (lf 125905424130211)) (node (lf 7896134315035445444742) (lf 1135039055815180400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 7305586274501646270484) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506491))) (node (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 1026919677798285358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656526) (lf 1022418281220735008) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057660081) (lf 846777895350632474) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219409) (lf 1026915281966759980) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 8486484157588052852788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865737) (lf 1022435875822960708) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164280) (lf 882808892869345328) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416458905) (lf 11543707692) (lf 12416458905) (lf 12416458905)) (node (lf 4228325425) (lf 1026933972792016974) (lf 4228325425) (lf 4228325425)) (node (lf 134705812644037) (lf 882808890453426188) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162391) (lf 120960775340120) (lf 3162391) (lf 3162391))) (node (node (lf 10847144904496058220550) (lf 16912449620) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 1022435872064864268) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 6789194534027151147028) (lf 1941707) (lf 1941707)) (lf 3211591))) (node (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 1144026463994478638) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 936838889090973732) (lf 14027448465) (lf 14027448465)) (node (lf 111830139851395718072385586) (lf 7969732118148251156512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3422773267) (lf 1026919680013271092) (lf 3422773267) (lf 3422773267)) (node (lf 855785096216887446) (lf 8412643141396086767674) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 121510733439179) (lf 118753900347480) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711436586065756268) (lf 120958090985520) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 981886983751221386) (lf 102266661453876) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161633475) (lf 131949449314388) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 120955675066380) (lf 135805324288199) (lf 135805324288199)) (lf 3326245)) (node (node (lf 7046897705) (lf 131956697071716) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 138003474399246) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 990896381558767636) (lf 7584194605) (lf 7584194605)) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 15436021862) (lf 11879653541) (lf 11879653541)) (node (lf 14698537163) (lf 1022405086275698708) (lf 14698537163) (lf 14698537163)) (node (lf 8389500973) (lf 990906277163565076) (lf 8389500973) (lf 8389500973))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 1135020364117164078) (lf 7583703081) (lf 7583703081)) (node (lf 8855378520966094717072) (lf 124807187578918) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007219) (lf 7674638256163890004000) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 1026922978548154426) (lf 10403111059) (lf 10403111059)) (node (lf 1107989973884518550) (lf 8412697184591615311930) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126020867820241050) (lf 127558113624163) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980353213) (lf 120958897029176) (lf 16980353213) (lf 16980353213))) (node (node (lf 156132798840852) (lf 119858847760436) (lf 156132798840852) (lf 156132798840852)) (node (lf 55531042021443) (lf 9371927891819419615318) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394278) (lf 990874390923231246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309863))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 9371756731943835041836) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 124804502634516) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210991) (lf 990888685111476246) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835723) (lf 1089620) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289668610479358230546) (lf 1080989262411497518) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 48933972254741) (lf 138003474677808) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 7674728328156437577760) (lf 8389566549) (lf 8389566549))) (node (node (lf 1252013892092182534) (lf 131948912214021) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11585104749883086422042) (lf 9371909871923351961676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810649) (lf 990873291277369356) (lf 1810649) (lf 1810649)) (node (lf 17047716080) (lf 120959568150598) (lf 17047716080) (lf 17047716080))) (node (node (lf 11476983971) (lf 138550948364346) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1144034160576233562) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 990899679691046926) (lf 66528037642281) (lf 66528037642281)) (lf 3309875))) (node (node (node (lf 1237127) (lf 3539307) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 9371927868729675431980) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 124807187480602) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129454063665) (lf 846764701210902554) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113259295359110) (lf 1106040) (lf 113259295359110) (lf 113259295359110)) (node (lf 101716973740197) (lf 8412643138097551884340) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 124809066807384) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 1044956070835716132) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893717) (lf 126452763656294) (lf 5972893717) (lf 5972893717)) (node (lf 103916332548268) (lf 1144027563506171982) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892579) (lf 990882087370522636) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 8560262135479863541828) (lf 3195149) (lf 3195149))) (node (node (lf 125905692598437) (lf 126457662455886) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 1022399588180606988) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 7969687075554907602964) (lf 893003) (lf 893003)) (lf 3473729))) (node (node (node (lf 1253509) (lf 3449251) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 927843783054671918) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 1022435873407041568) (lf 62127843418129) (lf 62127843418129)) (node (lf 8892402629997261095088) (lf 120958896783386) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805715085) (lf 102258474074119) (lf 10805715085) (lf 10805715085)) (node (lf 12416606375) (lf 9371972909123995729972) (lf 12416606375) (lf 12416606375)) (node (lf 12691900403601361141784) (lf 1022435875957178438) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1007707) (lf 103365904941104) (lf 1007707) (lf 1007707))) (node (node (lf 6107127827) (lf 13690830894) (lf 6107127827) (lf 6107127827)) (node (lf 175926021652512) (lf 1144027563506466894) (lf 175926021652512) (lf 175926021652512)) (node (lf 9003074085041039229124) (lf 1044938477039058956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326231)) (node (node (lf 1035920284480454790) (lf 131955757547606) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 1022398488803180558) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 792714904586289172) (lf 1958059) (lf 1958059)) (lf 3440973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 139654083887216) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1022413882368851988) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 1044956069761974292) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403045515) (lf 11543830572) (lf 10403045515) (lf 10403045515)) (node (lf 132503030833297) (lf 138546787287086) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933443) (lf 124809335062566) (lf 5704933443) (lf 5704933443)) (node (lf 2056419) (lf 846777895753285664) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 102263507845178) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 9371972912422530613306) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853197) (lf 6493893502061884063756) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529086) (lf 855785090578890808) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 270361) (lf 12080578612) (lf 270361) (lf 270361)) (node (lf 97926090784102505085681668) (lf 9371972927815693402198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 720654012013346830) (lf 62129454243941) (lf 62129454243941)) (lf 3440941))) (node (node (node (lf 303109) (lf 3457381) (lf 303109) (lf 303109)) (node (lf 24741897609229) (lf 8043618180232095678508) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 124807187447830) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 891816090379272214) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046280383705464964) (lf 14362402902) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 126451891093550) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 1022424879901212728) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 990900780410650656) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893331) (lf 138547391594580) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 8855464088253328293964) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810593) (lf 675616916227932172) (lf 1810593) (lf 1810593)) (node (lf 3326211) (lf 1044949475376562256) (lf 3326211) (lf 3326211))) (node (node (lf 55528357437477) (lf 117661435084876) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821732469624815622) (lf 9298240002412830916708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404901) (lf 990910674807488526) (lf 132506789404901) (lf 132506789404901)) (lf 3522869))) (node (node (node (lf 204817) (lf 3441009) (lf 204817) (lf 204817)) (node (lf 130304812884133) (lf 9298239971626505338924) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967751) (lf 1022435873004388378) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488242360368) (lf 990882088310046746) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288473615) (lf 16912539772) (lf 3288473615) (lf 3288473615)) (node (lf 101716973625493) (lf 98964100251700) (lf 101716973625493) (lf 101716973625493)) (node (lf 972895731106496662) (lf 127558584074344) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023655) (lf 990896382766727206) (lf 2023655) (lf 2023655))) (node (node (lf 10268893333) (lf 112161729380396) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 9298122896727891165262) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 846773496364531724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260687) (lf 936857580453101638) (lf 3260687) (lf 3260687))) (node (node (lf 8412490009117514285188) (lf 139651802185806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 1022408384273760268) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 846764700808249364) (lf 909355) (lf 909355)) (lf 3178821))) (node (node (node (lf 1384593) (lf 3219847) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1035930175722176558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226540220432) (lf 1044959918857977888) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 958515) (lf 990900780007997466) (lf 958515) (lf 958515))) (node (node (lf 14027071633) (lf 119852807602183) (lf 14027071633) (lf 14027071633)) (node (lf 12416508055) (lf 9298239976024551850036) (lf 12416508055) (lf 12416508055)) (node (lf 1794139) (lf 1022435876628267088) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 990896383437815856) (lf 2056411) (lf 2056411))) (node (node (lf 120409073868947) (lf 14630469678) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 119854821228628) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 882782499087351820) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522845)) (node (node (lf 3825541159) (lf 125358956118106) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 1022413881966198798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056363) (lf 990893083023835156) (lf 2056363) (lf 2056363)) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 837764092583591980) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 1022421578950361108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484301) (lf 7305631311597431685142) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624369291) (lf 12080701492) (lf 13624369291) (lf 13624369291)) (node (lf 131953275011216) (lf 1135024762163740718) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698602707) (lf 124807187660848) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 936852087324147744) (lf 1728691) (lf 1728691))) (node (node (lf 5704687637) (lf 1080976068271767559) (lf 5704687637) (lf 5704687637)) (node (lf 12416622745) (lf 8486430127586663841868) (lf 12416622745) (lf 12416622745)) (node (lf 138553297944780) (lf 7969633027961332547596) (lf 138553297944780) (lf 138553297944780)) (node (lf 17114783983) (lf 990906279579484216) (lf 17114783983) (lf 17114783983))) (node (node (lf 2885984291) (lf 113262180548666) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 1080981566367072342) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454243913) (lf 990883187016384526) (lf 62129454243913) (lf 62129454243913)) (lf 3359023))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 11068532859376786292748) (lf 7600977387255553949740) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854107422429315212) (lf 1022435872735952918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 855766398881218582) (lf 17114718439) (lf 17114718439))) (node (node (lf 43433863553039) (lf 15435874311) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550824099) (lf 139646433427502) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1022435875017654328) (lf 52232775720983) (lf 52232775720983)) (node (lf 138554908639412) (lf 990910676015448096) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 963853893275631750) (lf 117655797940229) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 8855473095452583051340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1712289) (lf 990876589812301836) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 127558114312296) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 131955086458956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151171) (lf 9298240003512342544486) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080992019110461640) (lf 5903633724897170210836) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391803))) (node (node (node (lf 598041) (lf 3539313) (lf 598041) (lf 598041)) (node (lf 8707709976289488486564) (lf 837768490630152238) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416656582) (lf 1022407286104293408) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507057856721) (lf 7674638252865355120666) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957261) (lf 94566925844524) (lf 5435957261) (lf 5435957261)) (node (lf 134702322458773) (lf 963869284357554228) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 124807321206846) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528440164409) (lf 990893084902883376) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10805780629) (lf 119858310889516) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 9298140911126400680014) (lf 69823216705583) (lf 69823216705583)) (node (lf 134706081112293) (lf 792710506539778060) (lf 134706081112293) (lf 134706081112293)) (node (lf 3227925) (lf 8560262142076933308496) (lf 3227925) (lf 3227925))) (node (node (lf 1368103) (lf 15435874388) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1022424876948422668) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 7010501419716539875348) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3293509))) (node (node (node (lf 1646761) (lf 3441021) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 1035940071326973998) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 124807187562532) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 1044956070164627482) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 8926461998) (lf 1812111379) (lf 1812111379)) (node (lf 12819161239) (lf 8043699252721969889338) (lf 12819161239) (lf 12819161239)) (node (lf 12765696389844702937114) (lf 1044959922079203408) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1711436586065756268) (lf 990906279042613296) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 119859250946194) (lf 983086) (lf 119859250946194) (lf 119859250946194)) (node (lf 14161584323) (lf 1144039658134208596) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 936825694615896076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227941)) (node (node (lf 7046766629) (lf 138553095848026) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1022431474152505358) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 120958896734228) (lf 7584194661) (lf 7584194661)) (lf 3342673)))) (node (node (node (node (lf 1335435) (lf 3244383) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1035922479140683820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1022431474555158548) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 738672808569372694) (lf 1957999) (lf 1957999))) (node (node (lf 5167521805) (lf 13691314252) (lf 5167521805) (lf 5167521805)) (node (lf 3959857203) (lf 1080983764853276718) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1022424879364341808) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 1044938478381236256) (lf 8121131109) (lf 8121131109))) (node (node (lf 810731505810817156) (lf 113258623828046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576050203) (lf 1135019264605585484) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418639) (lf 6493920523659648335884) (lf 69825364418639) (lf 69825364418639)) (node (lf 17114833137) (lf 120959031279678) (lf 17114833137) (lf 17114833137))) (node (node (lf 87650737709102135901454371) (lf 125356808634426) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412634141899923931268) (lf 1026940569861783642) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227497) (lf 8560081961807954444302) (lf 62129454227497) (lf 62129454227497)) (lf 3309873))) (node (node (node (lf 188423) (lf 3342697) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 9371873825534146887724) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 1022405086678351898) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974385) (lf 936831192174034966) (lf 1974385) (lf 1974385))) (node (node (lf 9961593105863934074886) (lf 16107044871) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 31339638464533) (lf 8486340042399976734772) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1044959920468590648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 846773497975144484) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 1080989263820882020) (lf 3825410071) (lf 3825410071)) (node (lf 103916399665325) (lf 9372026965513663807564) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 7674566187574735667212) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 1044956072580546622) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499043) (lf 13825114190) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 1144046255204139120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110232232) (lf 7969669061156398088212) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3522875))) (node (node (node (lf 1253511) (lf 3252619) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 1035926877187244078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416623758) (lf 124807187529760) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175145169) (lf 990893083426488346) (lf 16175145169) (lf 16175145169))) (node (node (lf 9731956877) (lf 1026915279751708679) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 8855419039062914973748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865689) (lf 124809335308356) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466033208) (lf 891816092124102704) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563942553) (lf 138550008840236) (lf 14563942553) (lf 14563942553)) (node (lf 4228325409) (lf 9371972923417646891086) (lf 4228325409) (lf 4228325409)) (node (lf 134705812644005) (lf 936852085981970444) (lf 134705812644005) (lf 134705812644005)) (lf 3211543)) (node (node (lf 10847144907794660253702) (lf 17046683732) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 124809334849548) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 846773496901402644) (lf 1941675) (lf 1941675)) (lf 3227975))) (node (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 3288719377) (lf 113255335444526) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 124809335046180) (lf 16174948557) (lf 16174948557)) (node (lf 2023669) (lf 990882088712699936) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 1080962875541815348) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270054) (lf 8486430117691059191866) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 121510733439131) (lf 124809066037336) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980549853) (lf 1044956071641022512) (lf 16980549853) (lf 16980549853))) (node (node (lf 2214813717) (lf 112162266251316) (lf 2214813717) (lf 2214813717)) (node (lf 8338874188302428700867) (lf 138546787582036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 1044956069225103372) (lf 135805324288167) (lf 135805324288167)) (lf 3162407)) (node (node (lf 11342766245) (lf 15301804132) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 124804099981326) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 855765299369590804) (lf 8389501029) (lf 8389501029)) (lf 3490133))))) (node (node (node (node (node (lf 548875) (lf 3227993) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 138553901154406) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1022407285298987028) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 936830092662407188) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 7583703057) (lf 1144027563506122798) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1022424878693253158) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7969786161343779700768) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1035930175722176517) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8486484160886587736122) (lf 1515577) (lf 1515577)) (node (lf 1126020867820175514) (lf 127558584336488) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9335178535360133824700) (lf 103366441812024) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156132798840844) (lf 125356405981236) (lf 156132798840844) (lf 156132798840844)) (node (lf 46734412161093) (lf 8486529212276024311894) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 675618015739559950) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 7527109346167288709164) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 1044959918052671508) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 792716004097916950) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552868493) (lf 688135) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482931) (lf 125352379449390) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486623812) (lf 1044959919931719728) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566517) (lf 882793494203629600) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 131950321729620) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124557991190806554) (lf 8486484170782192386124) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832836769) (lf 666609716973174796) (lf 14832836769) (lf 14832836769)) (node (lf 3162371) (lf 108864268386374) (lf 3162371) (lf 3162371))) (node (node (lf 8338730055520019054755) (lf 139650460008506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 8855473108646722584676) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 7969885230639977381902) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 8855464070661142249516) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364581849158054887438) (lf 1022424877887946778) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510992464) (lf 7969714100451206758426) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 16912449541) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 8855364995867386429492) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 15235514556) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 846773498109362214) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825475609) (lf 11543101484) (lf 3825475609) (lf 3825475609)) (node (lf 138551150198964) (lf 8412679181188222074958) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 738667311011233804) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 120959433162820) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 131955220676686) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416071) (lf 1022401787203895308) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 990876590349172756) (lf 892971) (lf 892971)) (lf 3522881))) (node (node (node (lf 1384581) (lf 3473785) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 963872580610506798) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716465226540220488) (lf 124809335013408) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 974965) (lf 1044938477978583066) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 112159112134702) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 1035926878395613236) (lf 12819308711) (lf 12819308711)) (node (lf 14564384969) (lf 124809335324742) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 1044938479454978096) (lf 1007675) (lf 1007675))) (node (node (lf 3959644171) (lf 13825065006) (lf 3959644171) (lf 3959644171)) (node (lf 175926021586976) (lf 1026938369496236116) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074085041039229092) (lf 990896381021896716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375389)) (node (node (lf 1384489) (lf 14362280022) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 1022399588314824718) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 846777894947979284) (lf 1859787) (lf 1859787)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 16912449656) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 1022418280415428628) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484325) (lf 7305604289999667413014) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 1089582) (lf 11476787339) (lf 11476787339)) (node (lf 97318323159184) (lf 1035945568885194798) (lf 97318323159184) (lf 97318323159184)) (node (lf 5704933395) (lf 1044959919260631078) (lf 5704933395) (lf 5704933395)) (node (lf 2056403) (lf 7969822190140798730272) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 1135009369605242938) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 1035930176930496570) (lf 8120639529) (lf 8120639529)) (node (lf 16980353243) (lf 7231763265011608305676) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902398014) (lf 8560145035292481929272) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 270353) (lf 138550545711156) (lf 270353) (lf 270353)) (node (lf 97926681079912863791333380) (lf 8855473100950141190230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 990882087504740366) (lf 66527500755045) (lf 66527500755045)) (lf 3457325))) (node (node (node (lf 565253) (lf 3506533) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 8412553061706957799468) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1022424877619511318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 972880883672088598) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891447050372) (lf 14630838362) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1532083) (lf 1135033558256893998) (lf 1532083) (lf 1532083)) (node (lf 12544308436063486509076) (lf 1022425979412856888) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549861) (lf 990906277968871456) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879251) (lf 139646903238740) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276699) (lf 1026932873280389196) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777873) (lf 6493947545257412608012) (lf 1777873) (lf 1777873)) (node (lf 3416479) (lf 120960776110168) (lf 3416479) (lf 3416479))) (node (node (lf 55528894308389) (lf 119860458373196) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 9372026978707803340900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659625) (lf 972855591146553358) (lf 128108608659625) (lf 128108608659625)) (lf 3178809))) (node (node (node (lf 335889) (lf 3457393) (lf 335889) (lf 335889)) (node (lf 130303739076749) (lf 9372026947921477763116) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 124809334964250) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312604388730732592) (lf 990883187821690906) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957263) (lf 17046741118) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025317) (lf 1135006070466052148) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068054) (lf 1022424880303865918) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023639) (lf 846777896827027504) (lf 2023639) (lf 2023639))) (node (node (lf 10805780631) (lf 113261241024556) (lf 10805780631) (lf 10805780631)) (node (lf 4228341807) (lf 9371909873022863589454) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 7010555458514021908492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326223) (lf 972886377472131142) (lf 3326223) (lf 3326223))) (node (node (lf 8412526037914533249156) (lf 14362001492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 1022413881831981068) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 7969714097152671875092) (lf 811083) (lf 811083)) (lf 3195205))) (node (node (node (lf 1646737) (lf 3375485) (lf 1646737) (lf 1646737)) (node (lf 91277957880799342247591950) (lf 1135009369000722478) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396716465226540187664) (lf 1022408385884373028) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 990906277566218266) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 125353251864622) (lf 14027202705) (lf 14027202705)) (node (lf 16577405095) (lf 9372026952319524274228) (lf 16577405095) (lf 16577405095)) (node (lf 52232909840411) (lf 124809335406672) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056379) (lf 855780692532379696) (lf 2056379) (lf 2056379))) (node (node (lf 120409073868939) (lf 15301640238) (lf 120409073868939) (lf 120409073868939)) (node (lf 97322144410151951708749891) (lf 1035953265466703956) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 8560172032700990390284) (lf 1892455) (lf 1892455)) (lf 3457315)) (node (node (lf 7046766631) (lf 126458467762266) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 124807187382286) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 882808890990297108) (lf 1663147) (lf 1663147)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 3154468899) (lf 94563637510188) (lf 3154468899) (lf 3154468899)) (node (lf 12249124496039062568972) (lf 1022424877485293588) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484269) (lf 7969714098252183502870) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155085) (lf 12483354682) (lf 1155085) (lf 1155085)) (node (lf 131953274978448) (lf 1144031961552699438) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134467) (lf 138001327194160) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 972880884343177248) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840614172431630340) (lf 112159112495180) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716906541208) (lf 1026932871938080844) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909938767) (lf 990869992742436876) (lf 52232909938767) (lf 52232909938767)) (node (lf 17114783935) (lf 990910677626060856) (lf 17114783935) (lf 17114783935))) (node (node (lf 3422855203) (lf 12482936890) (lf 3422855203) (lf 3422855203)) (node (lf 125907840311491) (lf 1144031961552978006) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243881) (lf 846773496498749454) (lf 62129454243881) (lf 62129454243881)) (lf 3408175))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 11068532857727317475340) (lf 8855355984270085161004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898083468) (lf 124809334931478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 882787996645490710) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961448974183116652550) (lf 15436144742) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 1144052852273938478) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 124809335210040) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 972865486751203360) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 117656670634070) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 1035940072535146572) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120960776274080) (lf 693631314737446924) (lf 120960776274080) (lf 120960776274080)) (node (lf 3383707) (lf 990906279982137406) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 13691191372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 1135033558257041510) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080992019110461608) (lf 846759203250028564) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440955))) (node (node (node (lf 598057) (lf 3359091) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 963869282075574318) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936862535504150670) (lf 1022408385615937568) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057856689) (lf 990888685379911706) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288604689) (lf 837764097616855084) (lf 3288604689) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 9371909858729212428340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1022425980218163268) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 828759094768107568) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393365) (lf 125355869110316) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 8486529207877977800782) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 846777894411108364) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277077) (lf 120960238469200) (lf 3277077) (lf 3277077))) (node (node (lf 10846892702916925472774) (lf 16107044948) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 1022425976460066828) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 7231862348601457147924) (lf 1958125) (lf 1958125)) (lf 3342661))) (node (node (node (lf 7379454317793767374980) (lf 3473789) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288719405) (lf 1080976068271767598) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 1022424878559035428) (lf 14027448521) (lf 14027448521)) (node (lf 811059) (lf 6493992592248802672672) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 138547391594542) (lf 3422724115) (lf 3422724115)) (node (lf 16577454231) (lf 8412634134196832010298) (lf 16577454231) (lf 16577454231)) (node (lf 12765696388194831515674) (lf 120960775381080) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 208915598884980) (lf 990910677089189936) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 119859250946186) (lf 16912449582) (lf 119859250946186) (lf 119859250946186)) (node (lf 13624729795) (lf 1080990361923141716) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 990910674673270796) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260709)) (node (node (lf 3825606697) (lf 139652607492186) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 1022435872199081998) (lf 6107521091) (lf 6107521091)) (node (lf 8389533805) (lf 103364025892884) (lf 8389533805) (lf 8389533805)) (lf 3375445)))) (node (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 1080958476085477420) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 1022435872601735188) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 7305658333195195957270) (lf 7584211047) (lf 7584211047))) (node (node (lf 5167751181) (lf 13825515598) (lf 5167751181) (lf 5167751181)) (node (lf 3557187619) (lf 1135026961187029038) (lf 3557187619) (lf 3557187619)) (node (lf 981902380672499858) (lf 1022431476434206768) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131093) (lf 7969849211738563002400) (lf 8121131093) (lf 8121131093))) (node (node (lf 98966046916740) (lf 963883579015348302) (lf 98966046916740) (lf 98966046916740)) (node (lf 11585104751532957909034) (lf 1144026463994544204) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1576312102422495310) (lf 846758103201513484) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 2089213) (lf 120959433932868) (lf 2089213) (lf 2089213))) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 9371972930014716657754) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 990893082621181966) (lf 66527500738633) (lf 66527500738633)) (lf 3162419))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 9298122878036193493036) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1022407285701640218) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913489) (lf 120956346155030) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79174434898054) (lf 16107233392) (lf 79174434898054) (lf 79174434898054)) (node (lf 11363716797751741530148) (lf 9371783757939645825076) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511405016791359471638) (lf 124807724630084) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 990888686051000356) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 1080989262411497479) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021045) (lf 1144026463994839116) (lf 139100906021045) (lf 139100906021045)) (node (lf 811075) (lf 7969714092754625363980) (lf 811075) (lf 811075)) (node (lf 3260681) (lf 7969930296323065118788) (lf 3260681) (lf 3260681))) (node (node (lf 125905692565667) (lf 117661569302606) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 1144052852273938552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992018976014504) (lf 990874391325884436) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3350935))) (node (node (node (lf 1384583) (lf 3375481) (lf 1384583) (lf 1384583)) (node (lf 26941189349415) (lf 1080962874132037678) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071970524325265550) (lf 1022424878290599968) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175145137) (lf 855787293628678170) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805715087) (lf 1080958477495304236) (lf 10805715087) (lf 10805715087)) (node (lf 9002857884217955877012) (lf 9371927873127721943092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691760790363645214744) (lf 124807723860036) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13872496542763149099064) (lf 936852088397889584) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14564139161) (lf 139649520484396) (lf 14564139161) (lf 14564139161)) (node (lf 4228259873) (lf 8855473096552094679118) (lf 4228259873) (lf 4228259873)) (node (lf 128108474179749) (lf 972880883000999948) (lf 128108474179749) (lf 128108474179749)) (lf 3227927)) (node (node (lf 11342766243) (lf 119861129461846) (lf 11342766243) (lf 11342766243)) (node (lf 15638012103) (lf 138003474382860) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 7010555462912068419604) (lf 1958115) (lf 1958115)) (lf 3260743))) (node (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 7583703087) (lf 1026933971449659438) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 1044959919126413348) (lf 14027432081) (lf 14027432081)) (node (lf 2056437) (lf 738678306127511584) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 98964972961844) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270038) (lf 8412679170193105797178) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 121510733373595) (lf 1044959922616074328) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980549821) (lf 1044931877553291312) (lf 16980549821) (lf 16980549821))) (node (node (lf 2214813709) (lf 113261777895476) (lf 2214813709) (lf 2214813709)) (node (lf 1613893) (lf 139646433427540) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 6493920524759159963662) (lf 128108608413863) (lf 128108608413863)) (lf 3211559)) (node (node (lf 11879653543) (lf 138553766936676) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 1044959917650018318) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 8560145015501272629268) (lf 7315693645) (lf 7315693645)) (lf 3359063))))) (node (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 15637749925) (lf 16107110512) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 1022408384810631188) (lf 14698504387) (lf 14698504387)) (node (lf 16175177957) (lf 990910675210141716) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 91882494582086001678942224) (lf 126450682986542) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 1022425978204897318) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 990888685782564896) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1035930175722176519) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 8486529196882861523002) (lf 8120639541) (lf 8120639541)) (node (lf 9224362949183415074970) (lf 5460875833932270125068) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 7969849224932702535736) (lf 2089087) (lf 2089087))) (node (node (lf 156132396138508) (lf 126455917625396) (lf 156132396138508) (lf 156132396138508)) (node (lf 55531042054213) (lf 8855464093750886432854) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 990876589946519566) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244331))) (node (node (node (lf 106501) (lf 3391845) (lf 106501) (lf 106501)) (node (lf 837764100167843978) (lf 7600896322462261133356) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793800333) (lf 1022405086409916438) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 990893083158052886) (lf 7449927727) (lf 7449927727))) (node (node (lf 774698310208405636) (lf 1106004) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550840499) (lf 1144039658134208558) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 1044931878828441648) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564565) (lf 8560172043696106668064) (lf 7852564565) (lf 7852564565))) (node (node (lf 1252047977019793414) (lf 131948912214023) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 105016045559963) (lf 9371927886321861476428) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810641) (lf 846759202713157644) (lf 1810641) (lf 1810641)) (node (lf 3195139) (lf 120960239239248) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 113263388508236) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1035953266674679908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 990900779202691086) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424565))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 130304812916909) (lf 9371972904725949218860) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300615) (lf 1022425977399590938) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992432) (lf 990879889286758426) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 16912523388) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447589) (lf 9298086853637220974644) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 16846127292) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089207) (lf 990888686185218086) (lf 2089207) (lf 2089207))) (node (node (lf 5972959257) (lf 98967589650476) (lf 5972959257) (lf 5972959257)) (node (lf 138551150198956) (lf 8486466157483194499150) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 990883186882166796) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 7969930297422576746566) (lf 3162383) (lf 3162383))) (node (node (lf 125906229502117) (lf 13825409102) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 1022405085738827788) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 693635712783958036) (lf 909411) (lf 909411)) (lf 3547567))) (node (node (node (lf 1646725) (lf 3506553) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 981886979388424238) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 138003474546720) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 990896381961420826) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 113258623778862) (lf 14026940557) (lf 14026940557)) (node (lf 12819308695) (lf 9298194940028278063156) (lf 12819308695) (lf 12819308695)) (node (lf 14564384921) (lf 124807858077766) (lf 14564384921) (lf 14564384921)) (node (lf 2072827) (lf 7674701315354766327856) (lf 2072827) (lf 2072827))) (node (node (lf 6107127819) (lf 688174) (lf 6107127819) (lf 6107127819)) (node (lf 175925618933792) (lf 1035945568885194836) (lf 175925618933792) (lf 175925618933792)) (node (lf 8707908163813707907236) (lf 7969876222341210996748) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440925)) (node (node (lf 2751782949) (lf 138552827412566) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 1022405085873045518) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 7010591491709087449108) (lf 1859755) (lf 1859755)) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 17046683768) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 103364025933844) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 990876590483390486) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624270987) (lf 1105966) (lf 13624270987) (lf 13624270987)) (node (lf 131953275011240) (lf 1080981565829988398) (lf 131953275011240) (lf 131953275011240)) (node (lf 6107619411) (lf 1022418282294476848) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 990893083829141536) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 112159112200268) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 1080966173204283450) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766861) (lf 7305550241306580729868) (lf 139103053766861) (lf 139103053766861)) (node (lf 14093884496544365527102) (lf 990899682509619256) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805772432) (lf 139650057355316) (lf 10805772432) (lf 10805772432)) (node (lf 97926681115941660810297348) (lf 1035945570093285462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498665) (lf 7674593210272011567118) (lf 57731273498665) (lf 57731273498665)) (lf 3506477))) (node (node (node (lf 1155205) (lf 3539301) (lf 1155205) (lf 1155205)) (node (lf 11068262641749675245580) (lf 8486340038001930223660) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707800064226900869260) (lf 1022425977131155478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 103364160110614) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828891648401540) (lf 15301640197) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466531) (lf 1135039055815114798) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 936849884207251512) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 936836689732173856) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 1026938371845161046) (lf 14429659287) (lf 14429659287)) (node (lf 105015911211163) (lf 9298185946023162839116) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564335777) (lf 846761401736445964) (lf 14564335777) (lf 14564335777)) (node (lf 3449251) (lf 118759873036376) (lf 3449251) (lf 3449251))) (node (node (lf 55528894341157) (lf 125358016593996) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 1135032458745413732) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 120955809284110) (lf 132506789404873) (lf 132506789404873)) (lf 3277113))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 130304812884109) (lf 1144008871808794668) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 138003474497562) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194345) (lf 846773497304055834) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214731789) (lf 17046683655) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025301) (lf 1144013269855010868) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 936853182742134846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440295513) (lf 7010591507102250238000) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12416393367) (lf 11543412780) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 8486484171881704013902) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 7674638245168773726220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 120959567380550) (lf 3178773) (lf 3178773))) (node (node (lf 8412526040113556504708) (lf 14630469716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 1022418279878557708) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 990879888884105236) (lf 811051) (lf 811051)) (lf 3227973))) (node (node (node (lf 1384601) (lf 3391869) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 927853678659469358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226405969936) (lf 1022413883442593828) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974931) (lf 990910675612794906) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 126452763508782) (lf 1204243) (lf 1204243)) (node (lf 16577405079) (lf 1135006070466347060) (lf 16577405079) (lf 16577405079)) (node (lf 12765696389844703002698) (lf 138003474939984) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072701) (lf 8560145030894435418160) (lf 2072701) (lf 2072701))) (node (node (lf 102264984453258) (lf 15435874350) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 1080989262411497556) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 990900779068473356) (lf 57731273252903) (lf 57731273252903)) (lf 3178789)) (node (node (lf 3288670245) (lf 131956025983066) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1022424877082640398) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 936852086518841364) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 963864884029014060) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531337228) (lf 1022425976996937748) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906480301) (lf 990879889018322966) (lf 15906480301) (lf 15906480301))) (node (node (lf 5167489035) (lf 13690830853) (lf 5167489035) (lf 5167489035)) (node (lf 1080961228892078224) (lf 1026940568519524398) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134419) (lf 855780692867924016) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 120958896832544) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 1144026463994478597) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 1035940071327039564) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 639588119208902668) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114718399) (lf 120958627856440) (lf 17114718399) (lf 17114718399))) (node (node (lf 3422871587) (lf 117660227125306) (lf 3422871587) (lf 3422871587)) (node (lf 125907840344261) (lf 9372081014206750490710) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642341) (lf 7010555459613533536270) (lf 66528037642341) (lf 66528037642341)) (lf 3440943))) (node (node (node (lf 1105927) (lf 3228009) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786243596) (lf 918828890037256236) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 124804636852246) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 7674737329858134196246) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593089371192508422) (lf 16107044869) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 7600896326860307644468) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 138003474743352) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 120957017243680) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 117656804851798) (lf 1677910037) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 9298194953222417596492) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 6493974566855176880140) (lf 1859683) (lf 1859683)) (node (lf 3178761) (lf 990910678028714046) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044227608580) (lf 138552156323916) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 1144040757646000230) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 7010438369321756573716) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473723))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 981883680853491758) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 1022413883174158368) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177905) (lf 792718203121172506) (lf 16175177905) (lf 16175177905))) (node (node (lf 5436088337) (lf 918828887084204039) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759972) (lf 8412697181293080428596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 1022431477776384068) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 855787295105073200) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877013) (lf 131952938975276) (lf 14563877013) (lf 14563877013)) (node (lf 17047216314) (lf 8855464089352839921742) (lf 17047216314) (lf 17047216314)) (node (lf 130307766132901) (lf 990893082486964236) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326229) (lf 1044956073788506192) (lf 3326229) (lf 3326229))) (node (node (lf 88859811084653856798556166) (lf 983124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 990882087907393556) (lf 1941731) (lf 1941731)) (lf 3162439))) (node (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 1135019264605519918) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948559) (lf 1022425978070679588) (lf 16174948559) (lf 16174948559)) (node (lf 679987) (lf 7231862355198526914592) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 139646432821255) (lf 1812127763) (lf 1812127763)) (node (lf 16577257623) (lf 8486421110491804434490) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825607806998102042) (lf 124809335472216) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 208915598884972) (lf 972874282844225584) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 981886983751221386) (lf 17046683694) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 126451891093588) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 972854491634925580) (lf 131407277777063) (lf 131407277777063)) (lf 3309861)) (node (node (lf 7046832169) (lf 126459138850916) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 124809334865934) (lf 6107521035) (lf 6107521035)) (node (lf 7584194637) (lf 1044938477575929876) (lf 7584194637) (lf 7584194637)) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 1135001672419229740) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 124809334915092) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 747680007824130070) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000834017446539126980612) (lf 13825531982) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959840803) (lf 1144034160575987758) (lf 3959840803) (lf 3959840803)) (node (lf 48933972369477) (lf 120958091026480) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131061) (lf 990896382364074016) (lf 8121131061) (lf 8121131061))) (node (node (lf 98966248267908) (lf 113258624122958) (lf 98966248267908) (lf 98966248267908)) (node (lf 11585104751532957909018) (lf 8486466156383682871372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1576329145188270158) (lf 7231790286609372577804) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 2089201) (lf 1044942878306795588) (lf 2089201) (lf 2089201))) (node (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 1035947769116541018) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 120958896685070) (lf 66527500738601) (lf 66527500738601)) (lf 3227955))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 9371909854331165917228) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784527) (lf 1022413882771505178) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129856913457) (lf 1044917583902130198) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 927820697673220230) (lf 1089656) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11363716797751741530132) (lf 8412634130898297126964) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804250415303) (lf 124807858847814) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 990893084097576996) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 125353252028516) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021037) (lf 963883575726997582) (lf 139100906021037) (lf 139100906021037)) (node (lf 811043) (lf 990879888347234316) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 8560226106682844512324) (lf 3293449) (lf 3293449))) (node (node (lf 125906229436579) (lf 119860592590926) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 1022395190134030348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909421) (lf 6493947549655459119124) (lf 909421) (lf 909421)) (lf 3375425))) (node (node (node (lf 1646727) (lf 3408249) (lf 1646727) (lf 1646727)) (node (lf 26941189349391) (lf 1144013269854748718) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 1022425977802244128) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 936852086921494554) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456911) (lf 1080958476085460999) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 8855464075059188760628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048106303450790821912) (lf 1044959921273897028) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1024123) (lf 972880885416919088) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 12080021550) (lf 1269787) (lf 1269787)) (node (lf 3825606689) (lf 1035941172046774350) (lf 3825606689) (lf 3825606689)) (node (lf 134706081079493) (lf 120958896668684) (lf 134706081079493) (lf 134706081079493)) (lf 3277079)) (node (node (lf 15503532199) (lf 125358687682646) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 124803965763596) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 7674638249566820237332) (lf 2056431) (lf 2056431)) (lf 3342663))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (node (lf 3288702993) (lf 1035941170838618158) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 1022413883576811558) (lf 16174948553) (lf 16174948553)) (node (lf 2007267) (lf 990883188224344096) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 927843783054671879) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 8486466146488078221370) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 120410684874907) (lf 15235514462) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980484317) (lf 882808893406216248) (lf 16980484317) (lf 16980484317))) (node (node (lf 1812111373) (lf 12080283700) (lf 1812111373) (lf 1812111373)) (node (lf 46734143692867) (lf 981902374564741206) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143297191) (lf 990873291411587086) (lf 131407143297191) (lf 131407143297191)) (lf 3227943)) (node (node (lf 12416524455) (lf 139653278580836) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1022399588717477908) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 990899680093700116) (lf 7315693613) (lf 7315693613)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p30790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c37a4f7b842e3dea851c48f0a2e13c27f1c6f310f73f8c43d47e9909e1fa2824c5170e11390e8248d3902fe390a824c17b030234ba3d8d0490f61428643c873306c120ae0d790a0857b0af43d4c82b109e1ea2850c6a90a7217fc13a82110a9e08c441488630f15425613a9094a13f1e643db4f9f9f3e19e284ec1e71919426e0308065051942663178582a12f3e643df5095842209aa849c2ad05f54246427882aa11f1ba43768356a11b18942b8473b90b61cec02b508b88da41ee83d8056a0fb015c83e81b0a11320a44318872a10f053c03a508590061d6643487588ea321ac3a84481890201d2536c35114d941ce02180450605215e43188570cf1201642d88048e8f21a43a34b81a10a41cc5c050858a2e146c5a948018d8212e44008570a1071fb43a1c86b0e8542061be84a4a0ff015c0d9907d8ee21ce2271c4e30e7b015c39e8806a0f71cec42d87ee8ee7216c3b9507981c201d283bcf6306c141d60ae807482eb1bac376817382ea00640b950738a322d2a838c245068d41be10983208de33d9c35185c30de141b618182fb0206053c099506b8c061bda3ddc7bb0f8e205a3ffc8630ffd3e9e37281691f4d41a63e387ba906b213c41a50678bb21754229852d099521ee43d87b10e171b843858671063941967cc886ca0c740642f750058bf240127fac53b1fe9418635e86250e11417e06f80bea0bb0e942b8505b8b16191a82cc2090629415e04e83890829415613a8364a0a70fe421550518e7a015a827c2070b7541362be85b88e6b1cd4384504b82fa08ca813c61f0e11210642085d290df1bb434982b3056a409c284472d8e5a21ba7f6c4610c911cd6371887b10fe1cd4396886d101e3fb42e186f6a0931cd443686f0901b21f4406470f8dc21c3a823c86f10e21f02149c6311f810a3e149806b051d411637683551eb5410e21f827089a31b3418144cb89a21a1c26550418c6217ba81fc4050802009281ec6e10de23ff481c503b876e117422980e1017940e637086bd0c4a1c2a2bac53b0ae940de2a18635076e1b242c35035840207ec2b250338a86151c0f1483d8e6a20f42e946f98df2174c436887d107920563058ea703c51cc63988814a0631464370902f0de221b439a880d10f63e32817c51907e618a437086650cd21c247cb84eea05b21c4407502b8812409a814c09302d6409e203802487ff0ffc1fd8024a04b1c247cbcf97101d408e010817086f3024c1bc810b0049408619f861504a5407e04a8254a03b0a04323501b9066220280cc5450a8e009280bc6bf0a361c2280ac8750fcb213c3f244138bf211841f7809d0825404e22f8458a023191c807c86f10e22122806cf61108d1e4e2fc8ff70c8e1e4c43e8846a017185c7e050098c3e401e370870aa00b0a0432450038c1e17ba800c5410d5a18342b24fff8a8218447e04ffd9fc621ea7fdc33f1d4d20ce43188329ff3085c1354ff7842209dc135483f907e174a7fac3a50ae9200641a884f10013fce22f86489fe3039414a4fef8ba6204c42788409fdb1b8c27786690de93fae24384b89fd317742ea8fe88e131b843844fe98d5a15927f3c15d06293f964068fe390fa21b23ccc84f0f313f863cc884f11051cf6422873c9fbf0ac434a810705f93f761b783ba8aef01142bb81e285bf00cc0fd819d03990b5616a868305bd029e0178245014d3f6e24985029fb3040407f86949faf0a9c1984fd58d9a04ca7e9c2a505f9045e01882a50562045a7e8c6890d261322754c3c707a23aa27e7c03102aa01d22bfc5430afe17ba7e6c19d0396072435882d89f9706740e54fc985b20b5435882070b713f1e023837507f20ee2758c045043a078a753c1fd03f6094a751cea31d4e0f2c7584fc598be0f146304227865e068c1134ea387a60f3c7514fc387ae0f642154fc18dda087c2f74fbf87f217ba7dec02f049a10940554e7583ee07cc73a4fbb808a07fc03a4fb981fa045a7dbc0fd02aa045a7dac159031d3ece02383dd00e93ec62a186e90d861a527d7c2491f513eb67d480a90c2e094a7d5c3e70cb616ea7d4c02f014d1dc643587708faf21a43eb4fa7864619dc27a4fa5843e09641298337010a03940544fa3835e1cba7d0c3e700e917062e086f910da1cd43d88855063a173c33c45c18b82171433c831d1f3f215c43187b49f3b03ec08e4f858dd63e12397c3890d4e027429c855110521cbc3c587e31f3708d42e884149edf124c3758f6f0a12101c1dd4f9990fa1ec27cbc72d10fd3d767ae8508846b181411a4f798a721aa42ff8f789f2b0a9c16e45638a82158a7c9c75d10b61d227c8c6cd0d293e3e37583fd0a0d3e36370862907e61c2433784ee8f8b221c1b287338e661f127c5c2ad0d293e2637b85c506393e1e37584931f0b100c2804f838dd63dba7c0c6a50c061bca7bfc6ed055a0cc27bbc31f0cd63dda7bec87f0f6721c43d94235813a08d27bdc29b06393de60d785509eef0c842e286f29eeb0f8c2dd4f738dc2203440787350e5a21b443f86f10b7e1c227b8c74710d21faa7b7c403092614227b6c6e10c56084438585d310fe20fe438883e9ed71a6430086f29ed31a7c18386da9ecf1b8c24484ee9ecb09d4315835106c21c2c7b1c7bf1ec321f443d4f5f813a06127aec499093600927adc6c70e3116d6034806f052d16ce2d980730b69) (ReplayFast.packedGroup 6 0x41b288bc45f222b0edc229511386e60e62888c15f0671443e30186f29ee73dcc27785c30b9244263798ffd0e111bc635186f11ee613bc43f91088f8f1f1c3f7510d8b7e1c22885cf6109de44262e48708a20f16241d18580a20b1624881c4d50dad44067fe86f2a1ff06840e450fd822612ac37990fb8ff621da87cc36f077143de3799065063d43d631986c307b60fa42c050f38b0e160410085bca1e3040c7ea50efa05a13ba876c38b0faa015a875c4d70971213e42786d721d3208442e50e7860a0b5a872c08b0179438e396885e8df30fbc37c50e18d36163436c50df841a16ea86ec80b1021436e14d831ea1b3022c06150d78b1a3fde2fe8ff6a1ab071c16b46f1a05a1cb437850d3824a1d64395505f8116417a868c08b017d433e23890cd87f2114a862c54d094a42ee3fd882ca1631804379508d842e4232851c4030a1a1402846c6f320ca0c82837c0e1018141b628585008df31b7c10b86f8a0d7080c0e8505d841616da81dc3f309dd3fee24985009fef0e242a64fcd8ffe12e27d6c0df01813e9e108881e88ab178422a4fa586de0ef27c6c58d0dad3e26392872a9ef7135c36b4f7787e23d9a7b7c63520752abe01f8aae9ecb1bb47d245c18dbe17027aec6df1f11292e0208a4a90fb150485d4871856242c2400c53b100121ae1f88fa690d341cc83646f18dbe1bc23c9c2770f252056022881490c71bac7ae486180663f3242dc02f1f59216636f8f7690ab1b847b2484f8d824172426c0471edd1cbe302872e908b14647c648438a764312420c6e51ef520ee29d908c90731b8485148378dca41ba418c6df20d520a63118ff6904f18547fd43218dca0c822a6c5390a9915c629d8570836700ac0d941b5805606d20d8c02b03610e36016838c871700b41c5438f805a0e3a04fc027013d049601d8124825300ec09441278076049a091c03b024504560148114816b00e405a40b9807202e205bc039016d02ee01c80ba83af00f40eb41d9807a07620eac03d03a90e460168390836f00ac0db41db807a076a1d4c03f07510eae01f83aa874f00fc1d343ad807e0eb2386c6e10e1915ce29d8572904721c4413478790fa1e1a1b6c87d06d9208643e88308ffb21f43fe47d1908a1f423c0c8450f011dd642287748e9721143a547f1908a1fc23eec8450fb91d0642d87408e53216c39447db90b620da3e7c85b0f9d1dfe42d877e8ebb216c3ae475390b61d4a3e3c85b0fb51eae3e387aa8f231f1c3c8476b8f8e1daa3fdc8230ff51f9e41187e68ed3208c3b4481f909e21020cdc84f03352066427884c9017218c43047a790c61e9a3fbc8630fed1fce43188288f7b1ef441047d58f7a1f523efc7bd10751f363de880a8f931ef43f947a38f7a1f7a3b6c81f0ed91e8640f88388f37207c3cd4783903e1e0a3bbc81f0eed1c9e43587268f3f21ac3e6478590d21e1210dc86904351c9643487248f3b21a440c477b90d21dea33cc8590cf11e1e42a86788ba7210c2e9436d8f920db2151c7a105451e163ce82a28edb1e8c15147418f3e0a8a10dc78504351cfe3c3821a83371db40cd40578e82015a39cc73f00ad1cde39c80568e571cdc02b400b8e56002a394c72900151c9e393800aa1970e242fe86a7082a025412c81a70aa1203e43f8871101e13da18ec6e506390c963728324863f1b9418f43238dca0c8a37bc6df0ded3dae36f8f6a8e231b8438844f38dc613ca27bc6e309ed13be37184ee89e31b8c27844f58dc613d22a7c5390a9d154629c85509f4718147d150c38082430a82fc04120bd42662a19098a16711cc8594fd580863f52053c0e5014d40d62a090349fbb011c7ee5021843e408280bc629202d3f6e3758fda9faf1bb47eb4fcb83f63f2a113c091044d3ede0188fb69f7300c47dc4fbd81ce3ef27d5c20d1f55078e02281e2877b011c1de43bf808e0efa1ddc04707750ee602383b88e331ba438c4f5b8dd23d6a0e5c0330395141637585048a071bac28143398dda0ce2284c6eb0a11140637585008a0f1bac28340ad805e02b2054c02f015106962a381a486f715141bd411d8062047208cc0310231030e02080c28b0f150c2c34f9d80623e72099c0430265030602080c0817b010405e40bf808202fa055c02f015502be01780ae823700c408d411f8062047a2b2c5410ac915a62a085688b0b150c2c245838a86160a2c0c5430b01072601981c883a300cc0e841cd806607320e7c033039d0e6e01a839a873300d41cc439f806a0e7a1cec03507390e8601a83a086631bb419843338dda0cca19ac6ed06690cde37683369f031b7c7c045678a82159a2b5c5410ad51c163738704a067011481947258e4a002a557c0d9078a422a525c0bd011a023c2f74a1f949609f41408a1e94972abc13a8a4a86ef0ef42a283770d2943262f3822504461a54863c495092e0092862c6250ae5430e04780bea183272428d89e6a17f17fc0d78230a17b011c26550bb8a8e179c0e68254a17314e429d8ba8a16f35946fc81811d3d42d60bd81811a6542ce31883f908b142c6839801f0206078c18150af9c1206046bc4dff802600540b84d699bfe39a40bf8d688f631b7c3d850ad9ec22092855c21706a618ac7f1c6df1fc542a635085fb0de71b7c379478d909e1e32853c3f31ecd39060bf8c3a9b9339046e4817f1a6d42967b183628deb)) (q (ReplayFast.packedGroup 6 0x1a52829c47120a5439e44188812122202c2a786d9034e439a917d223110548b61538f9505ae055408c522b8bea1bda411c8231091470e8e18880a453165c2a792250db1489e2cb854ca44b208c42f516ba12245aa911c8190c8d48868068708a277184489d51558dda45528f6d1ed073104b600f8019025a2ad28c6c3bd07723f1c8c6521f820e041434a4f7381063dca90ec7a30e99486e06e818ea433128c0788114886b10d42ec842ca42f0acc1118336a42b054c08c52138c2215927dfc39d0732183c7df5211804e034c395520f8af212fc1de520d8bb617b421841ad835a0e3a905c6b10ad5482602a8051087a0e9c09392078f461d8a902c4a306d60e2a22dc0690151115622a845a9c7300fc01d8e388f3718cc38c42878e721e6c143518180de4602901c5d50bc210c2900c7d50ead47fe2c58b8ea0ff1efc1b145938056164c2c5907ea3fb1dec0ea51fb81f604628fcc5f520211a262fa913e84330f4c321826b04e2085410c80cd1f1110962ec85ed04a5106630a86af0e090c0620c84250bdd0be6180868905f147de1069166a3eb050c07891f3896a04928f8c44d017d47be00e80a8a3db11c41dc51eb82121a528f4c2a50d2906860d081cc85a7081c00f8fd905a6479e2ad81cca3cb15742de51e381fa04628f0c55d0739477e36684cca3bb10741cc51db810a02a28ecc09102e1475e3a7877b03b147563ac8124a3a718442f7823d0ac947461588024817301e405c4dd59baa1d228e7c5590739473604180db017d1c2e7b08f990e15472e348868505fd472637291c7103e1edc441870aa38f19b433a91c5a00e46fe7be831ca357021c8d0c0e70151433610181cca0234044379508f840a072a003d05100ae1d7c3d18125000e0e9a38dc3d101ae422a170d08f05c117ae24984cc85c318c4239860907f2114c22c91a10cc608341ee90cd0bde46ac2dc85eb041e1624170835706960c1438d8a03140a267434c91bf0de9470e40586d88bd70fe42f551ab8c6211cc1fc84590c1243342f7808d08a6468433183dd076a16ac8d58f7381b602f2565c5171ee51aa635386a90d362b2a8e0c6e30dc22e8a8dfc87310da202c7cc86d9237b19c418e51a18c6211cc1fc84590c1243348d051bb82aa0b2418a51b980fe02da6eac75d024511ae014802d00563752232c465009e11aa8dbc6cb0b0d43361fc84730c62150c2a090cd041a16e41ee8452a19b11cc3048631219a198a8dac62b042e3f8a8d7c3d119e5433686683f9235e11628d9c19103b146be342868b0a860fe406f91ae85c311cc1fc863105c2114a8d0c0df211e292a87ec7770e710b86304847307f215b417084af1f4a10bc3188459010643f405e519f986212cc67850fd87f211cc31880db08b1406e035806906290b8638f82e096fb180c3cbc6a30de50b8623986310c12467c33183f90ada0f7410685b90a82011c8ce82e905c21e5c37386ad234217bc8648356959f2b3c57886ab16f92b3e34e869f159d1e5e2b6820d07ba16e417382e906960e8c2c48bbd07f211642a0919d060a1e5c87e901b0bdd43f634684cd172a1a6435c86d921c61bd280dc5eb06ad2e5e28f87bd0ec52ad686384cc8bd702342f582e105d2011c8ce80bd00d2036c18a842f0d6243247d24a518d4a43f23cbc34b07462ef40588047172e133434685ef041e02348638ab5043a1e5c13a8a50977b1af481c901b10751e5e313826f0f2e1e6441988830ae240e435c8bbca35b1a4c266519f88e60fe4318919f01be11628cfc65d07f21824239863108b246b484782e9233d46b62b683f9235946c610b826ea35f467c8d6cfa5085e468e04180bc9f4b0f5c7d2519f8412011c1fc919d07660ebc03a814f099a1a04349868f2346467c8d5c39d085d46a64058880a34f06440d851a58486072a8cfc5ef08b208e48cf51a3808e15042b285ef0d2a067c22c808d218d4686373804706ee3e9437d842aa33f037c146519d806a00bc217519b8dda0ab47c8519982ae047a8cbc683066d46567fe86f6856b0ad419b51939ffa1bd28c8c0e3015d463e31a81e10b0d463631a85eea31702140b8518982260afa8c3c2ad05f9461634c86f4a30717f48ac518180d20a528bfc3f1082945f608984aa8ecb20343b2517b8d6e1c328bcc299066d45de0e98270a2eb034c2379083a106027a8b9c6010ded45c60818132a2df21c40f1801b02e145b60348118a2d7069c2a751698c6a1b241db8580a2cf0fa42de51658d461bd28b1d0d71545458615781e2a2bf1ac434a4a358c0228d28aec5fb0c0629128adc48909e145661c48550a2af071c16e5155854e43247eb51538a920e328a8c3290d29453e81f85eea1ab1ac486a514d8de63ff4386514b8d921a528a4c47107f2451e31a9114a28b183c8a1c6b10ac545060418024a27f1a94379513d89ae129289dc1c70ac928d63018a34a2730a9c1994fa78c5a3e9a89bc5890b0544d639d8748a26717b412b50638b121592197c16d02d60cbc831513184ea0d82897c2a705b144b61938172a25714cc2968eb4a253092c2f750eb890e43aa893c7510e6d44960e386110ad5448e19e8704a243121c252511f843e0cc288ec2a70d290ae63fb880b10ae12a415c86daa2370f4c0fc907ba0f611a27b9c6b70d323dca88cc21f1fad06ee0dd82528de31224378506d87fa) (ReplayFast.packedGroup 6 0x4ba6342868f099e15049748c17184a2ffc60a8c1d180a12d42a58ae9171216445c352e98d1e1a142678ccb197e30ac65e8cc3096a4b962518b6796ce2da2050c6150cfe14dc382852701414b8e3a480b6a57b00a40168c1481434b6c16585370142090c952cc5b18272f440c08c10814318542f3853704ae4b6c165887d0cfe1c142a085450a22148c1cf8b3f255a330406b83eb1826330c96d82cb040a00cc18980752066301c0148b0d0142406407782b7028e4a9408192d1224e051c08a84a319794ab600980590151301e2ee85e508a6301a952c5dd0bca114c96d82cb056e0814019868f0d220c4c03a80c501b6028480c80ef021a0bac5f48b0d254a301e6038c22a54b00a48288755255a045259fc6850d1e13242ee85e508a6300c6308c5f18c64b1c5728c6890fb185433f85370e0a179c293887d167e094c8e0c2cb25b52cfe30a85370cfe1c14293887d02aa179c104831505963fc412c4b09a5b2046243ec5430a8e151458483bb00e6078c30a85e70a6e470412b85430a8a2c241dd83d707b60f0403683bf0cfe1c14952887d010a2fa458684af18b6330459f80d7257a30425f4c03d00722fa243ec5430a8a0eec036887ca57b00a409f873d255b128c5db52a5810602fa8e0c5430a8a2c241dd8f9f80e601b414a4ea79d4e078a584c5dd0bca2c24104845918ff037c14a4b098c2a19fc29b87050bce2c2412b4c1399820f4c1e88cfc961b2c3465281e919192c360fb81ed18fd2c262ee85e508b2036c041887d8a2202a229bc5dd0bca179c2a085430a8a18541a0853710fa2c240ae87030e4214b496e8ba120360c5402e806503ca08240ff92ad25762c341dd8459073a020c21580a8961b33fc2f285dd08a6301c6728d0519420f245868c61155f190c5574b0d807e00a409f8b0d01aa414407884b716bb1d7c0924aaf887600a42a18b5d18aa31fc09f8aae980f150c6128c1b1816301c3218c1716bb10ec2b78b5c976f31740bd8c44974f31840bd8c48967f30740bd8c4a961321f429b83410d0a1a3c2a185450e062c245d083bd167e13325d0c07100e60c5259fc121161a3192587c64319412c365868fb7256600bc0428c350086040c80c4b0d989a30d40bd8f9d183d2c261a085370e061c8496e8cf70d0a1a3c2648ce519fe12c46828ae913ca16444f14ae98a82150c5c28b8f0b2e2e3243ec537068218540ac887d031d2b9621d84b1167d14de95e85310a6d21f6030887c95c3304c2518ccc8a6f4b8c95e833f0682179434787030e421c742808cf70a8615042d981890a6e3412354c153023d14de29b85430daa4b7c57086a915d22c345728bb7173e0a6c0b48113069e0c7c0c187690f712ba68e0858b17422ba45878bbb09120a6c1a786bd10ae4a92570d1c10a6e15042a18b09174e2b845cd8bb1053605a43558489069e1af47cf831ea5bf15042a18b7916ef2dc42c58b76a5a72c6458b858d16294b3e0929085a10a137294bc4b1252d4af697192df257a1c0c96992b2a57b4b3c19f834125ca1c0c39092e7257a1b548cc8c62a57b30ec2a08543257a05a45868b090b162c3a972c3410e064b9462692e781fa0472972c17d25a62f6a967d2cf0a82150c39085b2a5c71c0c65a52e187be4b1296fc70318c94b762a08543041a16e40388314a5b715042a392a6a5b3006405452d78272049296ac7d10ebd4b4e12292aea5a300fc01d8c2ea59f1c0c68252cd8a82150c32d85b296cf15042a18b670b1a2d92965c6850d1e1332964ccf70daa32d2862c5fd07124312963cc5d0946318a962c5410a8a0e72961c7a10e714b0620e83df07354afe10082faa57b1794347850713e14a7e018929ea577055408f52b980ae1f541c852b7869e265295ac87f0f660c7a959cbdb0302307a958c5410a8a0f841ce52af98ca32d41af8ca0a55b057403a82092557081412a52a983c60bfa953c20503994a964409038a547339c67d84b5186d4a860fe81e2a53f03f4042901890fb01ac07480e310f94a7640b9069063d4a6e3568704a533187c35b9006a2771ac489d504d87ba413239ec73d09b94a5e1e8843b074e4a563e3846689bf0f1c1b584a30756137c3ee8806a52718442b1529182a24a3e26083db09d14136100904ca51b0dbc1ce528b8fa2201a263c40308b1131626284c70d294a260ce81c8a50f0acc1118330a50b15ac1038562a507185c12c52278d36489a940c0dd21c949fe1fe850b0a0921be349886ea4fb17b4111822510c549ee0ac8314a4f308140e85277829a04ca93acfe509e949ce3798fe52075497e361925ea4e3443c807901ca4df1bcc87186d6a4db0d5419c526b8ae21b5c1d184d50991213e310853b0b22213a934c6371eb52086410886ca4cf21d440c864490df1424204886ea4cb124c2645263876e1b2426450498d7e4122930c5970dad497e1aa879aa4bb0df42a64f8b8dda3e2a92dd069110e401a92cc1e305f5495e2018452a4ab162c30e901ca4a70a747c452518d9a0bf2912d2250dad493e8748570a49b0aac7ec82dca497401c2e5831c89431e9c4058857057e128436d52498db2202c4255247850208c280ec5f92039491636a84a4a48746a48035241a122204a91fc415247b1f9c416523b87c60e8291cc61f069e472284bd09706c148de37486c723d148d63f38850a4670a041b052318d96))) (q (q (ReplayFast.packedGroup 6 0x48649ab8ed8a6bb4d54770535b83ca007c0e481cd0c224d642b1535582fe4d546a5535980324d5e0bd817f1d02352c770935581c64d3e21380a885df4d3c177535382ba4d4a9a7cc93192a0b4c6ed8021056e0b0c189849723c23b649a78edf26a70fa4274534f8256388402880ef269b48643a7844f8eb2048a177cc93192a0b4c6ed82b103ca007c0e6855b0d2a042c72782ef02b20bde0bd8e8085df079418a412b83ca324c64a812b1d9a0bac1778ec503da079c77293471d7504ae0958c93192a07ac0f881f91d8a3aec77282f7089d4d2e205931181c602a2227d311243d04ae0f280fb26960b5400f810505b21ac40e5822900424d3c77291e11db23b340f58ec5056e376c09582f31dae113c1ad8e80889f07ac762904d1db607949a68015001e01d42de846901ba03ac31d8d4b1b2a3b7421e844ea6974d3c772934b03ca324c64a82eb0d963b149a381e71d754d2e9a58ee5269f07b40fc8ec505d63b329a5c2b701f6376c02a805103ca03bc00c8c93192a4d3c90f86b1269616e29a8c0bf1b294d3e07d81050cf60bbc16c534d80aa01440778019269701b41ee83e707d20f8c76d8edd1dbe3b6425181150eaa1f4490293498816103c0548d4aa68f041c00f921f0586479a9a2c4a307323b629a1c2a522bd4d061b783d707314cfe362931ca67b0f141d3533b80f2031c05b42f585e20bd434a533987b60ee299bcf731b294cd604180db01514cce07d8132a66323444668074a65f083418a530781fa4c1a996c00f002a01d2166cfd902310b0e16682c30d294cae1e2843b08cd4ca62138398a1db00fc1b590eca64f08342dc4fb78c6a160a044c2c91f6d021e04380890bdd4c9621f80b6a3c30f8c8f0528983f64a22991c43d016d4c861b5856f07514c7e0a89170a107036c7d44469805e038c03a444f879603342078079210611a2224c449089e17ba98ec6370e314c6e1a68840a6331a64379470b869e084c38544198682106298bc373073d4c561e0806d0f96481420580a8a62708b404f423780de01c42be85ba845f08bc2e28236a3cb0f8c8f253118ab60b7a986c1910f061ddc986530f832200f439b87390ee21e0c986c1b104ea0752985c03d079215bc39c878303b14c26036806b073a008c0e6530782ae0462982c1e3003602f2981c1e7032206d2980c20d040a15927d0c7dd20a2000c1d340ed81da3e828a9c3e7090616dc2059152a5ff00b41e69050a3bb0f7c8ee40b580fe02d265cc2cf257532c635786ad039932b6129825901ca02a2654c08b203130466088ca8955f17742f28453161a06246478cbb196232b45578cb8a5fb03245f952f18c86318296fcfab184d43f6601814318c52db62c88b6ca13b04dc07881229993150c66492df07122ce459ac58b166933262cb858d16660e245ba4c6da5e2337c1e58cf2985731b484e8c7c8cbb19742d94537828e04fc60e40a18a6e028466492fb25fe1a4429b90fd0a8a150433f8c2b073a4bf466480a104860b5c9778ca92332332c6398cbd1986152c36a89faa5ff43f4664853725f3310c0be8bd0a1fb14dc2f3861521fa4be412c820304ad4be630a853721fa01ac33f92ff0e0943f630a867f0a6e1c1405090fd00b24be48ed850f1bfd4be602d80150c2a19fc29b85e70d2215042a3825923fe073287ec5410c2a19fc29b80a10bce1a442a38b9325f201a407290fca5f3185429b867f0e0a30ac2f392bd00ea4be497fc51123b54be609a86150a6e02842a285410cfe30ac1ce92fd1992179c95e86910a8e09640e682b705b203f40ab9019011632a46658cbd17a2330c5f683d503f200b406786d500721eba95ec033005e0962615d2fd1992028430a867f0a6e1c1402f806700da01c403983c118564be287ec259039a478c16c4c2b972608a46658ca903f2051497f8243010a476c94f8c732032109c21192bd1822040c65e8cc11856152c06b803b21f94bfe8f18c129727179c34885410a8e19fc12b8253253e2e4a97cccc9014214dc65492f90a6e33249778071014219fc3488c4302fa2f4412182d7023d4bf666480a10a6e15042a185b30cba4bee65492f986be324a97bc5410a8e43328ffc11905b147ee06c80cb17e52e4e16c81cc971315042a18b9323fe2e227d5c14b23f5332630a867f0a6e1c142958c5a997f05348e54c1198220aec63947afa0a21ebc1884c2380de070408f40a18c2a19fc29b87050bce15042a182290a5602847d5820d0b6616e431d865d00da0f041f483dd07c62e8412b825305964af465f8c2318c2315c6318c5f1806315406c8143007e07a4143826323462f9a611ccbf0142150c2a0820d0b720f8c1f486150a6e16cc5d085e70cba094c165825707ba01b4033805f1f561a3c342869125de02148ed90190816040c18184cf05c2308a65fc0a1041a40ca611ccbf1816306c60b8c15183a308c06a836b252d32fe6608cbd198632fc6648ae589462b9297ac4230151028630a867f0a6e1c14295872101414bce2a0854525d531b60f981ed18d943f687e81b6a5e30f4c1e78cd6a0fb064483e52ef982205ec62152e982aa478a43ec0cf01ae2f5a050c6150cfe14dc38285110c2a19fc29b87050bce028412c887d04a60824974815501ca2c22976c01902314bae213839ea5d31a442a085450cfe0b745d0831502ba053c97484270735) (ReplayFast.packedGroup 6 0x46823a7c137007600a402892308cb7031406b91db08463b7212dcddb09be4634710812b1d763b8412d932d0cb614962928ede8cb703ac76e80c5026e00ec014805101de0f448288755022a0adc15d927b1d99096e6ed812b09be4634710874f1a963b8409b803b1d7600a402880ef02b6056476f8ecd057604543aa877504b606dc8d385491d8a196c8268eda84b7014404c905107a214a476e425184a2176c12d474f826e3aec02880ef0032005423480e31f52056c0ac885b04523b7c76682bb022a1d3c3aa87590eea469c7628eb10afa47d476d518d802a040c727817b02fe3a046a5814d08d1137e03683c107ba0f9c1f483e31db63b7476f8ed9028601540d68e2080ab0fa476f83e31db20f7476d836b07ce3b741e0806d003212d402a87d7267a111e21b843d26a106b601480510032040c727817f1a963dcc0548d9508164782095cddb0052014400c8015025638840818e4f035a111c740814d09be46340bf8d4b1dc211a40718f730152108c9aa83dd1b2a102c76e8ed91db6478606690eca31b00848f08ed922bf128c7ded3611dbd137e6498c950286050476f8ecd268e130c9a9444b82f6376a223cddb02560b4e710810326c506b60958e2100420f041698edb035a3b641e683cb1dbe3b740a884c1265a11e41dc412b9bb600640958edb07ba06b476c84df079a0f2c76f8edd231a3a0494592d5026e0f3476f802107963b741ee918d1d024a2c8a9875f0e96483c0278019003e324c64a81811a963ef49978437088e112c8dc85ef1c9e08f408581090392457c0e5532f801e3ecc1ee802109ce0ee2945c3cb1dba039c904c1811a9546360ad80eb2659137e0958edb1bb604dc01d802900a2137c904918ca4631cac3ac9152a31b04dc01d802900a2003c7d9815b1d02454c3af818d20a1454e077812289bf04ac76d81ad1db2376c00f8edf09be454c0e492310aae152425183dd026e00ec014805101de00640108c93192a4a2c1c887cb0f3e1d6439b932f047a02a48c684af02494cbe6a580d3018e3b7496ad1f11b294a2e00c840b0152352c2078ee10a4e3b72918c137007600a4028920981de03148f3c44f0e55454e26f855b0a92376c0958edb035a3b642518137007600a40288019001e0adc15581c724320b643aa87d120a20e44062840b1f6602ac0ac8d4b019e3a0226fc1ad1db2376c09b80ef003e073415b934c871f04dc077801f06d6128c32d9219056e07342a4838f09be1f2a32dc0ef0e9e137e3ac91f2825704ac169c3c3035a3b62095cddb026e00a40958edf035a3b64169836b07d200ec02880ef002a003c092928b0eb61d7c2b6879f0fba41441d380c5086e01d40ad8e8101ae3b7432d915285a712dc77141ad80424782095c01f00424d9c8fa875b0ea204dc3ab92190a920adc0e64055826e00ec028801907ce0f8c76e8ed924224c546a54051825638840d68ecd03f23b9416983dd1db60fa476f84b507c63b641b583e71dba01b402a805101de0064092875f24121f746ca83a7086e02fa169c1ad1d9a07e477281f11d7607ac76281e51926325426f810105a619ec91844df835a3b340f58ec503ca007c26f81e29f93431c8ef475789460dac8fa92d5071d137e01081ad1d9a07c475d81f91dca478476c8ddb03d63b140958e2100a215b42be8edb1f923b7c3ab84b50612137a7e4c021035a3b340f88ebb03f23b948f08ed903d63b142be8edb06d6007c0f28fc90af615b48f38ddb1926325499784e902b63a049b4869502164d8a9b4c10926c705ec727532f8256388402a805101de12bc945c3ab0f461d8c092524d82b611a27e4c021035a3b340f88ebb03f23b948f08ed91bb607ac762812b1c420adc1558fc90afa3b6c3ab8edf0a463b82918c01f03c60ac49184757896a0154028921909460bbe3ab87cd09b90bb600c8fa885874a2c26e41ad80320054007801f0042324c64a82c31d76079c0f98ec51dca0bb40d6857d26ae431c826934305de057499742ef992a324c1618ebb03ce3b1417682b10032007c0078015004207cc77281ad0afa4d5c8638695209a156476c80ef0256388402884af05de04920d6cedb05863aec0f38ec505da07cc77282b10256388402a805103ca03bc00c8015001e007c0108c93192a06b40ae83e926a612bc86381250d2a1d7c8e787dd1db20dac1d5856d0b724d0c99741ad9db63b7c077812b1c42014425a81250eb61e7c3a882c31d76079c76282ed03e63b94158924d26d23b641b5936300aa014490c84a303594da60108c93192a0f8c1ce85591fb21a546ed810b26b34d64727536582fe352a926c2c31d76079c76282ed03e63b940958e2100a200846498c95056e493435882cf1bb6486476c82cb87c60e72161c12b1c420144077802105861b2c17686cd1d8a07b477293531dbe4d5c76d84b5024a1d6c3a8879f26ca0adc1658ddb24324d9e8f08ed8a6cb01540f2801f039a15242ae8ed906d60e3c2519363a576376a9abc3dd07790bbe9b18ede8587325464982b105de4d5c34a81e5058604ac710805101de3f9c76f8123003e07940e685611db24d8e3b187cd0256388402a80511972376c2518ee3096613729abc6810202042c6ed8e4f26ae3b7c0bd8e8126c31494770535f83924a4c0e6535b87c213a29abc0510256388407781230eb61d4400c935b056e)) (q (ReplayFast.packedGroup 6 0x3b1403980210ec21ddc1678ed90a964c0c15b86a8859f1aa41cc839d059e1d5e3078564836b00ec02a806b00a203bc00c8021036a376c07f810107223ac4092875f0eb24144908802b1a963ea46118eba847b08f42f742f788764cf20dac02900760154028802105ee1dd475882d320a23b641e98ee50402081c1068ec51d763b340c882bb036a152416545258576469c1148fa885ef1d7c077812481b700ec02880ef004204e406d8e4f0216042407e8ddb00520bdc76e80d70722434a17bc0db1c9e03f46ed801923c1036e09c803b01de4b5c06d875e85a700b41e5905081b701540358051003200840bd817d1bb6352c77080ff020249340548ed9084600b476e80d70722414202ac05501fa393c1698e8101b63b7417b8edf0eae039c0be8d4a85ef3f241698e811f7a365406480db1dba015407d8e21027203f4727803b00a203bc01085251db63b848ee8ed9005a0f3497f872b0ebe1d1c17b452585a63a047de8d950192015407d8e21027200ec02880ef23e61d7c97f85251db13f261698e811f7a365406480db1dba015407d8e21027200ec02880ef07b20f941ef8edb1dbe3b648f992ff0ebd3ef606d8edd1f7a352c93d93349f7b01541698e8101fa37560be8e4e8eaf0054007815707ca01d2292c0db1dba00848ee8ee081b70b4c740805501f6388408080ff00a203bc00c80210722130c6a58757005a3b6429280db2499149602a82d31d02035c07d8e21027203f472780ef1b2a3ef476d8dd50a493ef63ab802d1db200841eb83990eae00b476c80ef00a2015407d8e2105a63a0401080ff02020e4426191a11a951d5e010805501fe04041c882d31d02035c07d8e21027248c2292c07f26450e461e083d3078a3b941c88eda8987009c06b813923cd0e466498c9507960f4476c84c31dbd0b4e02a810101fe00540108c93192a054c96a8edd05a64cb42348d4b07220f4c1e583d1078a3b9476c8edf1db6130e8e7920f0d290e4607e8e4f01f6388406e8d9500f6009c062803b00a20e4476d93230e923b8439d813d0a490e4607e8e4f01f63884013803b00a203bc01093611dbe04f439587470eb20bde8dc8125086e12bc1dc42d39f7a0f0496a8edd00aa03ec71082d31db60f5c76c82f7071f12cc77142f7805a03ec710813d0076014407781250ebe3ac482842d380aa4b5476e82f71db203ec71084b5027a0f04036803b00a20064169921125150bde07d8e21096a0f04036801906d60bdc3eb8447074d0bde01680fb1c4204f401d805120990b4e02a80fb1c4203bc8ea40558032376c1c781031c9e0bdc1698edf00aa128c9ae8ed880ab0bdc3ab838f0206393c02a8ee505a63b7c1ea84c31bb600a402880ef0032007c8c6817f00da352c77093111ee64d3c2058d951db200e482887370eaa1e7c1c8811485ef0e3c0818e4f05ee376a3abc38f1bb646347e480710eae3b6c062838f0206393c02a8ee505a63b7c1ea8ddb00320f7c76c836b02fe352c98a87d723ea0e9c21b80bf1b2a03240c78e80a3eb0b4c76f875722a73b6c2588ee29f933ac476e4757871e040c7278ddb02fe46346a58f7307b247d220ec41d1dc1196e3d18056871f388401d80551dca0b4c76f83d50986376c014805101de3f2476d84b50cb63a041c78ed922a60314869438f85a63b7c02a8ee507aa376c1c78ebb0a961d5a8a9d15325eb3b7496ac5291dc14a5621080a8a2a700648a9928b9a9649369a78ee0a2a7015477282d31dbe00ec1ea84c300a203bc8ea92108cb73b9476f83d5003206048f0865b1a963b841f5806d269d3f2671080191f9201b41ec83d71dba3b649a48eb105a63b7c6ed84a30076015477283d5098600a4028801f20a21cdc3aa879f24320e461c882b70a92152c0e68eba9d63034c7584fc985a6006400a800f003e3f248a9465b80520144010817b0302393c6a58ee10cb6137c39e51539c42454c01083b90076015477282d31dbe0f542618ddb0052014400c8015001e1d7c3b190510f9a031403a8ee30966493476e844d1b2a031c6a580a924f7108c770524d87aa035c74084e102b21b5476651f59dba03346ca51539c42130c8a942d3898601547728ddb0052014407793611d020b4c76d83db23ea3b7406b83d3231a479c710523180a203bc8f3c03b23cd47d600c8ddb26c2478474042d38032376c9b08e8105a63b748f0c1811a963b848d5c0e725e90b4e6ed93611d020b4c01f805100aa3b941e484c31bb600a406b9230a09b1cac9088eb1819a4cdc6a5457b88160e62261cddb026e38840818e4f26ca376c09b8e2102823b340a18edf027e3a040258053026a01547728019002a038c23483db07c20f9476d8ed91dba111c9a5929526420bac762425b89463b6477083e3265104ae90f84c309d101560958ebb1bb6096c08881131d6241346a5817f1c9e3b84081810b021238842928055007600a402880211926325425193451db210741ce8edd0a92156406983d10d2a414439b875f0ee24c0c762857b0d9a47d49ab8edaa09b006400a80e30152413476f84a31db246862138ee0a09b0fa49264eb180423a040bd81811c9e352c77081031c42015426f85231dbd1d3e07384232356216a26fc4a3268a109c76c425b9bb6006426f918d1c42096c740817b0302393c6a58ee10a463b7c32d874f07a20f3476e8ed9083a) (ReplayFast.packedGroup 6 0x1a3c2f753218c62116298ac21f04a54c4e94d9216a61b470c94c4b7b8d361a845bd530b97424bfe10685bca45f187c2f992990b2e48ba85fc275042242fa8f3c86d0b96479a97ac21f1efd416e13e905a8527182c2018292a5ab124c8365283855a0cda866c6172506433412b529b8036007c0b847c58c5609f43e2870ea49349243235101803608746564f81842209dc7c090bf0f2221e25b6d101200d120623f8480908344fc83288408b2b165c5b645938b2a164a197c6ed065d48c62f4923080030f1c00042c3879a0b0a94ac1f12619014e1eb8052a1db0f0c876431182760c42948c1ed26152e4e2eb8b929f4300fc7d051d38a82474a38dc1470e35432637690c886ef011c1bb51218d46448253fc5f514fd201e2fa8806836b1adc0da44c381ee130a096c0630259471e2e391c68f27188c3c9486183f621825aec13d16b9001e1e38006a51f0344989528d819a4c92945c3cf264149ee2a093428aef08042bb51f3827a47ca1e4c407079148161e39204a43304f490c50e18d7243821b6c53d06d9066e29f819aa39f03948e7455d840e1572260c33d0981052e0a59332a3cb081c8f251a783ce469a913c5f3244d463e365918e8173031c05c51a58406469251ac5f5146945762fa915c90871af4421483b8d7a20ea413c21f104d420e0419082a4b7054c8f1524d87ae4a323cdc6c30f3544963589124a1f30f5c87c4fdd87ae3f727e5c0331f9548c61c7809302f1487613e91eaa41f09f48508688a3eb0d547bf51ed830237928f5c34d212e4c6a8f3cf9906394786363838ea3bb0b6c7d582fea3af0d3c0b4925b064147562df85c5238941d61049074a39f080c12182969973055465c51a187321d5c1ce518d87a20364395515f8c261c1265cccb905992d7625a80f70249001e258843b074d000601f84b5000e3e840008b5ca2a700ec09e873aa23b07248a181caa09b18c414a4fc98bb211622aec55d03993f1e30586629f7b03941674fb781be43927b8c0c700f210fc9928f7108cd3d362f185ed08b93b16073842323b53aee1b8839881db082c0764eb1812602442f74dad81ce4a526cac63107f218242f74c9590c60e2e0b5802485870b0c1c54c938dda4472611c60921662da606f8a4a95a70fbc2084a7f8502443c427d00f0c91201e13e8646900315142a1868f0d0a13243ecc3d907751eb64f489cb0a2a27d23bac153031d09be311826e8eab18dc3198a7e8e9f14ec30e883c8a4b1a0438244df8c1a4a6a260cfd70d5e113e2ed8704825704ac2154447829a04cc24d8500885b10b4218860f251910760a9811923c6040428343c9803a008424c816f0a0d0e4634182fc85df038c167c0851f51096e36084d7109d06d634c9108835b36b47a8843d1e9904ae30b8fa9086904a60d78eba81b70e942c688008157414440384e080ab11547d293411f8e18d422c4053a1f20dbc7df405180aa01cc03780ab095e113c06d8e2101f6376c0818e4f00aa01cc01080511dc2137c9b240518156454c055802100a2015403984af077a077c02a8073004202ac25783bd0d961072028c02101b6388402a8073015612bc1de856d00a603ec6ed805101de0804103820d1d8a3aec76681910576475c08a40ab80a6036c71080fb1bb6015407781291db602ac0d68ee5040e08340958ebb1d9a3b7c15d81b505de04520dac1ad1dca04a476d812b1dbe036c71080fb1bb6040c727802104b64d920d6c1ad1db2036c71080fb1bb6040c9ac41ad81b6388409881ad1dbe036c71080fb1bb6128c1be858902523b6c02a8073004206d420e867b16d21b5476682051d7615a42a58b64836b06b476f80db1c4203ec6ed805503fe07ec7668ebb05aa1b5415d8ad2835b04a40958eda8157036c7108105020e0154039802107223b740558ee507aa0f3c76f8ed9098247b2055c02101b63884083810507223b7402980fb1bb6040c727805500d6014407780190402081c1068ec51d763b3415d812b1dbe06d408a87550eea469c114817f079a352c76c8421015504ae06d92911c4104a606d8e2100aa01bc03980211926325409483c707860f2476f8ed91dca473c095412980a6036c71080fb1bb6040c727805500d600640948ec503f605ec0bf8e811dc2352c9aa874f1db23b748af81ac825304a46ca80db1c4203ec6ed81031c9e05fc7b98d4a8253036c71080fb1bb6040c727805500d6006409484471dba05ec167412981b6388401f805301f6376c0148051025200241d387d70e56032406692f51d0104a601f805301b6388407d8ddb0052040c727805500d6014400c87ad075a0e9c2b7836b1dca3b64103820d1d763b3409487390eee14949b2412980aa01ac00c80cd018e04a23d6c0db1c42040c727807f007e014c07d8ddb00520154035805101de00643ec87d70e4e1cac1b580cd018e3b64094cedd252a352a029c0db1c4203ec6ed81031c9e0154037806b00e60064029804b0286050476f8ecd03fe4a3c1068ec51db63b942b784e9095e3b8c05e8d9500fe110c05b921d0759036e06d805500e612bc0378129089f13a476f43118622113c3d6441d87723edc1de438f821647aa094c38f01b704a406d82cf8a663a020dac05500e600842519345083a3b62094cedd036a04dc6ed813b1d9a036c74082cf01de04a2167c055041a3b941028ebb03fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1a225c371073d0e863099052800f288c225815f089e148c28886fb0a1a14ac2938a4d000e2eb46538b3b269a1cbc00f81a72459001e140935925ce376c7718edf1dba3a04014814707a2128c06b8ed9249a0e7c1d0923b1db60da45d08ee5007e001c76681f90cb529365238a4d149e290c51c882b8d4e17cc2cb848907120fc4415854c889f288c227482ba48213d23d5c2811dc1113e4158ee08897288c90b844f0a221bec295844b23fe20ac028444b994e1eac14080511d02393c08e844a889f288c77e82a70d5e113c19b4a238e060cf41478efd064e4b9c5118dfd15da2eb45dd8113035e0c1c6e992791bcd37f61408eea9447291c5268a23149e165c08983071bfa4c2c6f34efd9416257414092bf1df94dae31186468f572b3c5238a23149e28e42f9859702260c1c1c4854d105a20bc3fd87ab095619dc15f4f4d9e9a284435684df22be1434295828f10564dac4ae805102e226e4042809d1a954dae1568337044a02b46eacdd51d012d869b08b610731408e00e90229bab37546a54f4d9e9a0cf450851dd8bf20844414823103a6069c8ee536980ae1f242334f4d837e0d2495f8f4ca6cf01b49a8c071031d4c8e59e830715814afe50790b9860e263a7f4cadd060e2e8a7a6c7031e9a0c9c9738f0920363ed416790b69e9b0a3c4158efd9da6406c95d8fb51561366e35d84d70db52b1e1188589034e1592558ce871bc205ec72a482b95623d34526464b9bd6396c0bf8d56837f192c0df871d158d06fe325834b25ea192c0df882b158d329e5768a4d175a3e8c59d482b86964d444154af183fe078a325c1bf15e23fa432586c7055a0d2c50f828f141a28243cd8f5b263a42e42d98a050bc6186c2c88339194e3bf486c8d9b13fa256c4ba89c90be60844220922ea50b1644917524f81ce0b3a835d24f0db13fa65088af1837e2bc2415c82b141d2bc619f833d0e061c747f48af11776293c5d88281035e044c94285b5023e41ac6eb52859bc23af408e801f039d3fa638e833d067e20ae505898f13fe257441589769fbf03a40c74ab1850209d45584e8d9d1a0d641ad8e849057165c4154f0fa6461402049c093010a10c277bc38f02e13b4678a8deb09463c3a746ced106ba3a320dfcef7037d3f5624484f4972b4d042b183dd1fd12d8e5d18b630a2a2e527a6c27d14413bde38e860d0d5a3d3426f915f0a461434293854106961bb45078a0b055a3dfc97a83330bc617b4112828f23b20084085838f23361b2c77b903508b201b405e42b385664a6c19c4f4d855a0cfc19e87030c1a1ab41a586ed1e9a4ca49b4832b02d63f7c34386cb20da40d4038807317423f5417c928921b940d61cc8fe9a50a16ec2b14fdf8c1a1ab42a08695092613fc43485ef25123fa45a9932f0aed3d3638e8a0b141e0d2c19f828f055a0cf430686ad0a821bb47a68339253637fc9b08b611fbe1b34365903526d63bdc95f85ef26ce0be4081813300de07247ba8fe89fbf18343569361006a150434a838f06f20dcc2f7849d1fbe0bec94485771fd13f7e356860d2602072418a8fe9025e15dc1814f4d9416283c147834b0bc617b411182251fbe4d845b086cd0d963e9481a936b1dee114c7a6847901793bde3d68ef6a6d713a40a8815d05f12d869b0807307c62d827efc22326c200d411285e3141e0ab42a0834b0dda1a5483990c906e6009490f8fdf06062e8480d9301251201d4525856502ba08dc7a687ad051e282c77bc95d13d20a0426b8ef6a6d30ab419c85ed0446089428393610d0e126c24c803520e6009281ad03503c54d9e30686ad17424c0486f81c91fd14afe01a83f9080240fc1cc810300e62e840f182f896c307242b241bf837e2b1e1a5872310cb3dfc2f18f5a837f06fc325c33b043e0d2c156833902be1c8c3638a0d14121e6c7ad931d140a186c56385910d721a744e48975131a096c13e830713ce1b6496a8865136e2064230864a958f28342c886b9158e1a744f9898d09120fcc5b041bf8e460d2c37682ad0d8e41cc95f879b0e320d242ea85e30bc21ac493d833916a612640b68033037e32529b2c5f904654afe39186c7055a0d2c3cd87190baa178c19c8349038b0ab43588b53038a0b1c8b782faa1bb15947ba856a96c30c1c86e4b538aca15ac1f18f7521be4afa563cac716a62a0c5b086ab091209f418385910d721b64432885f103240b432385c309e9437627a90dd0db14d8e06f829684b71a7412d486fa4fa21bc19c53618ad64a140e4535d89463bc2435c6090c620fe485984532106493421745d387e2174c40f9069102621aa877d049091e145c877887ea6b34a6c9a65355810a02b2917d01d107a211a8afc51122bd45ae2cb869b0be648bc94c8273110645ac129534d854e4d329a8c6af250e0a9c88c8333269b47fc07e8f95211e0b628ffc2a7245a072c037820523fd4d2e10683dd0b7906ee10e81baa693053c09953478b12191a9a2c27d245d4d0e2cb8806a1ef42a44368f991ec21a842fd90f7064219c499ec5cb200d4cde2fd86a10a9d412e1fe8504a05717fc313477b82fa0d92155c693055640ac284462784ea412c82a4269842e153c2a686d90dae0c3418783cd03621dbc3b8877b0e6e09ec1b280c9236209a431381d8900f188c403533388120092997c1e103494ca624c84070a014c961fe900aa647) (ReplayFast.packedGroup 6 0xb4c19187b70f72206439887c285a70a6415082db021e3eac2da81831c1e391c3b381230a661fdc3af8e6d05a612aa7f9c7890f22203442987c389ea0fb42e48ff3086116d68f1925b0b6a3a1a3c7c233030a1da43c747bf82d212241408213106e1edc3da87b91f321e343fb87310f7e4d9427a8365012a0fb40c0843306fa12aa3e0c28104260d843e187c10f1a1ecc9b2832102fe3782656c1c7203e0074656524182fe12aa89bc6230f3220644149137203948be3cc881904d6191c89bc1d3226d488e15286b1038e2d4a8ffc1d3060a0bea192c589227506fe2448623042e1b942fb82df037e19b433a83249e9b18cc36185829daf135c2544e51841e207a5d9c637143d096e38f871d000e096c4d18a091766263490e8974864b1b94408881710ae41a42e7832489431a742504b2f87c20e6212dc25b165e1c7c1474b2f800e096c38e8a0d0e3a3d348ff82730e3e1ba47288a0912ea188c3638b2f02d227cc93f89b722ae3bf44fe4b2f8e3a085c15286c70e3e282431186e906421edc3dc8f990f321cc43df91b104d60d8405881d3060a0bec38b8b2f24fe287c4f989c91caf12241f984f4965f455c5974e518e3a3d348ff871f02be485c5048975054a488c36381730dd24b548369119021618cc38b816f10d2006c95041bf87e206fa6fec6c32639325e3118efc992317642f68258943f0fe464b4795806600bc128425b8e3a001c12d8e5112ea1c741a3871f143e3d344d18a0912b6283437282171bfa3b5c64889f30e2a1c5c3ca927f07da26dc282809d07de149c6a589c921061162728c00704b61c744ba871d141a1c7438f8a090e3a3d3413e862323fe231c4658dfd13e649fc4db8efd13fa353480f4dfd842e1c740b484891ca20c8472a87170f6e1ee42938e570f321cc4729826f09ea10fc05883ed08b227226a6c01d0046101c43147958bf2188c41f8dfd0f2a35326fec5f90c4637f49178a050b1218cc2c1522988b20fb440f440d881a19227f7d20b1fde159212dc0070e3a48a412d8a0ca45305cc38f871d143e0d1c028816f010a352c4ad809d136e142c770425b8e3a1c7c50480070e3a25d48ff921702be1c747a6825b2447407c5975217803a00840b7425b82e61c7c38e86e925aa4464319863704b52cbe10b862304fa2cbc19087b71032191c2cb89fca3ff1c744d15157a24a44ec93d83731fdd44660b986170a160ff48368f0f021608840b75097a12e0c8280fd12522763fbe1f18398965f17dc2f98b2e9fdb11c47b8c3f908613d364d1834d12e905e601081789e030e3c0bc4eff8d62455a77ec3890f513bbe36490989dcf406c7da4edb8582061c0d3901e9db31da40c34ecf8d6215926eecd950a8221aa577c09d0c0a08ca575c06f00d20a320dfcfef05bd030e6f98d5f03023a5a003c0070e3e1c845084007837e001c061871d141209f44ba4ae783fe0c5212dca09141a279c4e4825b1409030e1aa80c281d3087c153833b066d030e0618dd3043e1c7415686c725ea0ce4973879b263a2b9c8c082451f3e416417e82fb020607f414a81e301d2008c1dd90b70a4645bc09984fb09912b9e9738ddd1d9e2e8486f8eef02262bac577859115cd3b3e5d98ece9ba70cec88c4d978c423fb26a6c1d3105132662c8864681871c7450f83550185325e23884588187030c1478ed6976726341838a0c81871c7450f8bb31ba605b438e8327051e3bb43cd80c3177318dc8224bb38e3a0a3c50f871d1db2149c2918dd3064e3ba41938ee707a23bb4289840b0f361b1c98e80c321b202146cb8f711a992eae5dc8bab0b1a2eca220c5971769030e64c8c970186365c504895b141a25d44e48a05088237f276ccdd3064e1c741478a1f1dd537f610885f90c464a126e9c71d1ba5379e19c85e30bda1c6434385089ba70d241538ca786aa0ce45ddc5e320892eb66f08e5502fe3542214c41b085217ba511c6a70712288c16fc4891759001e0df800705be28425d8ce5b1d1e05f46ab4ae3a3023f7a16fc2df14150ba684887e521950b7e0508615067e0b7c357841922be14341744a4f8be648a2174c21f054e0cdc57681c71762069c0af91190dda2b8c8f182d9060a0ba47c5838f090a05c4042825704e6293a5d8c69d0d4e2ec2527cbbb17622e8c59e85f307120fc45274bbb86c21f0c3e09091205a2eec2f985970a9d2eee5ce8b31175b0fc427a4ae380d246048ed825686f3021c05442df843e0cfc30a92bd01420b7c29185110df61434571815f15da4b9c5d6827323024164101829500da016494d9023039a0e6481a85630b122eec9918fe90d963e2c2fb83f109120de427a8fff1026186c9114bbb9bca3c042518efe975b087c57686ed04ae02148ed806d00d64a6c8118171039a0e3c365903495c7087c94142df95c60b7a59dd2d502e12bb6656808504b12b8e19f918120b24afc7814acf84160a523d4c5f30b2e489c411864685bf40840d3821f067e18543828683066e137c56792e715c617cc16f827d1566297c2cb8113060e153c3d482c085bf0cfc26f821f0c2a1c14341833725ce2b8c12b808520421a0433d8aed20da0b7c94d8171039a040c10282fe95db02a4984901b1de20e249918ed295c72b8c553811304fa376a527c4f5144749042a84007800e284232dc0e5015d113e2ea85e10855001e7a681bf051e)) (q (ReplayFast.packedGroup 6 0x329e2c886b90db1289e5148a2f22d2289a64fca1314d609c49194afd8c1e159a519c4670a3e1e743f54215842a1eae5318a6522d229aa10ac75520163ffc2a18aa0816f001c27586ef0a2602dc3d58a33144a0852519c0b70f562bf4512c15f192d1eae27586ef0a261a8c2fa86f310da203443a881909120b7c27a85c907e61bbc5198215944a0d1c14787aa816f13ac3778513042a02dc5c186ef068a25e418387ba9707057c10f82ad24d902de0af86a30bea1bcc43a9091016e03a44c886e900a21b1c589d15714d1085627586ef0a261a8c2fa86f310da203443a881909120b7c27a83f3042a1b1c5898355068a05cc7314b138f364c745378b831625085635185f50de621b440682df10ea206437482150d8e455c530934315e9085619d8214992f0ab46534b838b22201a519c3550d8e1e6c98e8a331626164480e4afd8d8e1a8c2fa86f310ea20644a48afd1eb61e6c98e861b14fe4074230859115f52bf6363887510320d2c38b8961100e44dc2c8899c8e8309c489b42d386aa2192138c34b0f35085635185f50de621d484886e91706057c07480b714c2014453486b10c220b4a05bc15f01d20adc35185f50de621b443987f710ea20643cc84890dbe4d0c403827d0c4616242c8864922762c1c57a86330d86160c231846103a62be43cd916906962bf413582710d76135c2e78081042a02dc3c384a90e9203d43a04b838d4617d4379886d101a21d440c82df165e29849a18807064a2bd2597c21f23e92b4e1e9913484b70d6c0c1400784b6001c5074a9f9fb20472282c4030a0929362308ad294870e3c0b7463d87121a9c29c83f10bee42443f2881f1fee18f42084a3b9dea14c4743494186b63a1a429c34d042e0c8204cc307013120b61098aef013a20dc1ae8184904b48f48bf47c18f3a147a003c25b000e1f043908a0a8f83096c5084679894a1fec33c47bb82261d9a3c8c16924f21eec19045b589261a52003c25b0b6a1e4412d8007131d1e4e34e8f7a8f230c1c90e89768b0b1b2c2c2478b89ea174e2e88320883b1a746cd41bf890e44f204cc29b231101461c49226800f16d412d863b0e46001c41281bf0132148c288850d0a56149c381863b051e014476e8edf1d02135c26c84db083a376c7d581191c4201a4189803b024e02bc76687591a960c34908441d80a205ec0c08e4f1a9602140bb42bd873a10d204cc25b0c761c8c35782bd22be184c2da8825037e1b9c34e8007051e32843e085f904261e444168efb0132069c16891e50462378491f8ef10f16128c4058ef50dae14b429886b514762ac204cc8250c76096c2da81bf051e001c34e82bd0f821e4439186af0c26457c2fc882d0ba63b4c187830d054a482c16d837d021e3eac711803b01321e4c1fe841d1d0e0d6c64b47938d3a2a7c1a686230f2640740e9884b05fe1fdc36684ad09ae2e0a2e9c63b0e461abc2e9915e905b084c2c48565034e0b1c1188ed30f161e2436a87f71f323bd485d85310cee3a1c1ad831c8f231f0431d825b0b6a20940df828f0e461abc15e8613054a1b9c34e882d1fe63bec6f0811110a63b4c3c882db061a25048f28099247e2e72429d2ff23ee0f8c9ae8ef4905b18ec12d85b5104a06fc14780070b2e425c55347c1904a18ec12d85b5037e0a3c00390971441174e3e08393869a25da15ec25b0b6a20940df863b0e46001c52682bd0c761c8c37386af0e020e4c1478ed30ba617e4109882d1486354404e8a79069a188c323884910a61ecc399877b0641290e0579191015a01a400c808502322ac2416c5890daa20b42b28ef5003a00841e482d10a6205dc55845d38c760a3c64f86e5147228842fb834d042e188c2e98a4307923fbc1688de1105a191c42488530f661ccc190817b06c920b62c486d50ac62cbc77a42bd8c760a3c41682bd212f0d3464bc3571dd51e46152863b0b2e1e447f981a705b51f0618282c90f810af62fc8a79154e027415e47918b2e1e42526c63b148f0a3c77041bf854a18ec39186af0dce185405084190682144428682d3148e0b6416b81c124b6293431d869d02d206fc2cb8ee51cca46048f14a478c760b4c1828a47149b2a7c5938c971739291e34e8169037e20ac53c834d042e425a0dfcaa716620d340df482584b616d4140882512b928ee0498f00905b28e431d8a4707121e3c9138a3b105a1fec9428a4302d22932942c69d21463e1c242913d147d209631d88250e454a0e1af8e9aa4b716cc2de86cb00e20b32412c6af054a09f430a834108321444286863b0dce0b4c92d81a7104a09f4553482584fa1a742f985970a9e20944068a79153e49e60b482dea4b70b740878a79154e2a7c3dfc4890f7d48fe1fe84330856039c167927e9ef71aec7bd50bb8d3a158c77d837d24893fce6508efb0b661b2c166882f80e201bc2de47918bf2153c41787f30f22212c11885cb0c8d3dd63c68232857b3bf42e482bc9047378432d8d2287270b1c7f7920b0aca0e4c1b990df0d9649ea15ec389247e489a0d7c5f9035e165c527854f0ce20af23b2c2df0eca061a3e1cee10cb6357a3dfc69d0712489c85d84aa8f1f18842cb85f30712118491388230c891d9e78192bb1be516d612d800713490b4e15291252276455c86a93010d963dd204cc281042617e431d848902d21efc1ad878f012a02647f98231034e) (ReplayFast.packedGroup 6 0x4d0c403827d0c4602042c485a10b221b54368864909ea1294254837d01e608645839145157503d60048005000e1a8c2fa86f310f21ccc439880b194e327c0048005016e0a3c00386a30bea1bcc205827d10e6202c653841d0dde03d41a38ee281eb188c2fa8875103209f432488070b4216243cc878d0fa209f45138a330422034c9b24009816e102c003800901ea28940ca419986b20d7c74f41958d4617d4379886d101a122427a84f10b920fd41f98ecd1c9d03d635184890bea1bcc205886d101a020451284f48103188c24485d10b9a0fd41f980f48013001c35185f50de621b44068873101612246538009144a13d41f98e4e8013001c2058a250c461a8c2fa86f310da203424484f509e217442e683f507e62e0a002c0b7000e1f4c04082150dba0c3c18683070d4612242fa86f310da21d441a881910e6202c0ea8229081621e4399880d14d6238c319879b0696001400486470c9a17247b3819b0329002635184890bea1bcc4368875106a2064439880b03aa238c187830d060e1fdc3f6840b10f21ccc3ff86df0b2e168436a86d1094a12a4079819914d618cc36185890b020e8c2d08597081617d436f81b70c92171c31087870f5612f409187610eb61db43cf8009071906de535879b0696066e06b83648333015c39c87d505460e32002c30f061a0c1c35184890bea1bcc4368875106a2064439880b03aa08a4205880d0fee0a140028793032a429c27783ed0b921914532911714c5065635185f50de621cc405879309121fdc3f688751032065426c86d7094a12a433883cb070e0dfc32285cb0c42066440d851e833303cc3b9877f036e076c0b3819b0e51065627686a30bea1bcc439880b0f2612243fb87ed10ea424443686df0e56015c39d87390e6e1e743ea877704361b4c3e08621032a03e429e853f071a12ac07981670e4d03e63c3883d01f206643c241958dbe14e499b8787032a06c210dc4ed0d4617d4379887310161e4c3fb8875212221b424486df0dae129433681670a3e188441e873f0012064c99b838c800b1a8c24487ed0bea1b7c2cb85a10daa18fc3958057094a1f541c6853d000a00241fa821b10791b76187830d060e1a8c24485f50de621b443a8835103221cc40581d50fee1fb43cc86df2686201c13e86230b12168436a86d10c9212a4079811104331b0c2c486330b06074c311879b0f960d2c01c80cd04321ce4151c53d00121db43c34111960e44ec55d4081800e1a8c24485f50de621b443a8835103221cc405821503aa1fdc3f6840b101a10743e781110db21b7433684d909b6020485384ef0b9247e43228283050a119c3f788e30e75020611480070d4612242fa86f310e61fdc3f6840b10f21ccc43a8819212221b436f84ed14d61e6c1a582a30c4247e4322883d05060a1404088e3231a015c10d87d50012064c99b838d06c605ec25542a38bea23fc151864c91ff238c14182850f821caa088c6a30bea1bcc439880b083a12244368875106a20640ea880d0222429c3d541118b121a8c2fa86f310e6202c20e848910da21d441a881903aa1fdc43c87330fd213b43d58a6b0c661b0c3cd858106960e8c1b086210b4616843f682850c86111401c80b50e921cec26d811109511fb6014802d09551eae2c487aa8f9f001c35185f50de621cc405841d091221b443a8835103208540ea88790e6620343fb87992686201c13e86230b12168432487ed0816122435190a709de0fd41b380d702f6119c25587ef0f9e0e323f6c2a30fa310fc4ce87cb8c661b0c3cd8583069645da151c40b1b35085620586a30bea1bcc436880d10e61fdc43a8819091213d427885d107da17242e683f507e63b3447f830d061e085435d86d10da647e432284a5050a117c1e584671c421fba10ac48908161a8c2fa86f310da203427a85d10b9217341fa83f301ea13c476683ed10e6202c3ff87f710ea206410a879323f2191436b828509b228ca10ac40b0912165c2d086d5042a1294254838d0f961f5c3ac83a9213a12f207ac3070d4617d437988730fee21d440c879910da1b7c9a1880704fa168436a86d10c9212942548787071a03d43cf87d105461fb40cb8467019a09b247fc6a308163b342fa86f310e6202c3fb8875103210745c18755042a47e432286dd05060a1422f84d909b6119c3f78e21095600a439d88ff120e44544804e218c2e0df4016842f0e76028c01b88ff120e3dbc48042158b12165c10a4b838d4617d437988731016107476687f710ea20643cc886d0dbe4d0c403827d0b42168c324851f1706206c3c387cf0d9e0e342524b839466147c066881b04da1dfc0cb81d88fa72e0c3e9478184fa0d820eac6df0a7618742c886b90ae6329c4038787032e0c1c18680f903aa1e0415147d3816e185c114840b000e1a8c2fa86f310da203443987f710ea206424484f509e20fb42e483f507e63884183830d1d9a393c9a1880704fa168436a8649094a117c1be838d085610bc3e9879f0a4614ac3bb87ed036e119c06b8e85239e39e2766c5f50de621cc4058875103220d42c886b90ae247e432286d7050a4a5a710c40b0d4617d437988790e6621cc40587f710ea206420e8ca71c42393c9a188070b421b3c252838d0f821f2a727c75520893886653841d08161b6c36c84d90b12165c10a827d0c92366e1b380d71465))) (q (q (ReplayFast.packedGroup 6 0x180c99f8275042227141b3823302fa395a10ac95704ea25c20cdc005000e0d546e9819b060e26220cdc19b1ba6087c64b92e702be459443b876910e6202c3d387f70d46107482285d50bc2262408981db057e061c8c089e30cee416496a8ffb095626cc293840f1bd1066e6e9821f0d461bd4439886d10ee1e9c40687690336374c10a86c7055a1e6c64b918120b20bec0fe916e83370c1c36382ad263a0ce40af819a842b374c10f86c7055a4c7419c815f208a17540cd81db82263b6a0cdcadb1cae2b12029c50b08610016003800500a62682040c3890955014e2fa8053060a0d543cd80810f2e21d44368799103225cc2fa86df04fa188c324895914061b1c15682fb04224c740e9826d0e9e10e44e3408192e6374c18285f50d4609f431186f310ea21dc3cc88190ed219240cd835b1316325c08980808337262c36382ad05fa0bec089931d1f56074c6fd9043138d06561088aee8223250477540f58bea1e5a029c5f500a603d43cb88750f1a20644b988070b1209f43cd85f50dde25645018865208a084492a83490baa08c44fd81a71d9d03d6351834b032a2562029c22906aa374c3cd90450c3625cc35185f50de621e439988730f4e21d440c827d100e0d9c32480d71406262c46080528103057c0c140538226062c16082bf053a164a002c0070bea00140408305060e044407a82850bea1e3441a881903364b54836927f0d021a4c343868f03b6014c3cd871905f617540e981b714d628bc13e9343100e08445638b0680a70ff440c88350dd21a8c38b821514262994887887310161e4c1bf85890b2e29ac53485830b02183c2b1822700a508561a588190f321e349a188070b1208542c19137044e400c5164215900e164413e8a2f23ba2aea0edd06d0d0e1a4c30b81d50f360bec0e981b714d62aec9a19223160d075693f86e90e2e44620cdc8191572299c10a9343100e0c9458140f58bea0a141828307022203d4377819b25aa41b434086930d0e126c1aa886505fa0bec3cd834902663eac03782db038b06740f1419b860e03d40cd41b78c3a164435c85728337206413881d5103209c49a183550f362b645cc86c7192e219430781c481eb03d443a81b681eb087c30b85f50dd21a8c41a88190336142c1fe80f51e1e0cec31986f310e6202c10d8986833720640ed4111861e0c3418385f5033604443cb887512c220642fa827d0c464d0c40386490b42164436382a30f364c7457b846115f50a8e36388190bea09f431186490f321e341a58717054644dc4a442a384fa17d457b8a2f120e241419842158d8e28ac40c8271160a299c3198740822317d410a8111050b21d498c41118dd2424408886c714c2294c0288b12822320643cc85f504fa188c9a188070c9216242c8845f022218cc3e580b1098e0a142308990850b2adc89d8af8842b17d437486a315e62ae436386f322ae21d4581909100a1066e2fa86a3042a4c6443a88730fca20d440c880b050a0a8c1aa879b06fe066c8228a1b08261d521bfc61d0b221ae42b8901d0dae1e4c1d184d50432285a151c28510320c141aa86c7055a0bf48228c970bc20dfc7fd931f088e0a8a1bfc5230a560a8a198c463042220a439b82310ee24c0a151c30504fa201c14786d51d1a3ba2142c8190bea09c40ea881904fa188c32483550f362c9423086c7263a2d3a138c61d0b22201c80e8a18842b0c1c2fa931910ea21cc41a88191016085410d83551ba61e6c4c3421b8d4618742c886b90ae2201c36b8793074613541aa8dd314aa08663629264842b17d498c887510320c1c0edc1db06aa374c3cd8ad883b716444038a57016f0d546e94081800a001c3518081016e076c10a92d5036e21cc405841d194e28a457f8271032908563518a2b221e0654439834b1016329c3cd8b0483b702dc37486a303b64b5493f81b710e6202c20e8ca715fe18cc88c41db8d46299c0db887510e620644059343100e329c5818589160a44ec3cd8ab90696483a05bc5f50d46076c10a85f50d461bcc43c8733016d076e2fa86a303b608561a5879b042a4b5437988731016107465389e0842b0d2c3cd86a3036e21cc4058ca713d9076e10f86170bea1ba435181db0a160ff496a8f0f0c661bcc439887910161ccc20e8ca70f022a320edc6a3036e21cc43c880b0e66329c3c081d5a4be2a620dbc5f5263106568879047246503d610f86170dd20ff48368f0f0d261c5c1984081800e020435180f5194e06541a5879b133906564b0827d0d4617d485086f2816f0d8413e80b6810317d4351931910e621e44058733194e06540cd8781069602020cdc3550f3629ca0cac6a30bea4c64439880b194e21d440c819506961e6c4b7834b0f3609f4311864908c21b1c98e89c2832b17d498c86a310e6202c43c8733194e1e0492f896e81f318442b340f58bea217c3969318816f48cc4a240818f3626c2004c0090a56149c75740099eaa14cc75b4005800e02dc2058005001203d4040830f061a0c1c35184890bea1bcc43987f70fda21e4399886d101a202c43a8819106a1e3436f88e314260a040ca84f503aa29ac3cd834b06ca05f49b285cb0b9e29fc80e80d70b421b4407c872a832b0a042e885c907e64d9453f901d01a616849b44081861e0c3418386a3091217d437988730fee1fb4205886d101a21d440c87990dbe) (ReplayFast.packedGroup 6 0x1ac402390830b5610bc31fcfa50c4f1b3486445c7800e1a8c37a88790e6621b440688750f1a1bb4002847b0e3e1bbc19a834b0b8e186e4bb838512b9186623d8ddc8b8f395c2e344d9800e1a8c37a886d101a057c24484f507da395c00284d90c32179c2f186ed0c1211ec38f902323b2042c4e5886b08a6308c358927b0cc6466c36593568c33057c26c800508f6001c35186f510da203472b86ed0e3e171e6ee89ca89b3001c35186f510da203424484f507ee395c8ad800508f61c7c31d833b0b2613645074593843e1bb46ca89ca89b308a42058cc51982148c2328cc30fd613643a39175251a2f445f685738146029405e43858c0615ca11aca5f060e2aca0b1c0050e3e001c35186ef046a058c59e8b2715824c8c24486f510e61fdc3d3880b0a26044c16082bf0ece12ac0d3867106920df436c860b0b12152c2b38b3082c708d400380050e3e1a8c37786010de621cc3d3880b02c62e8c7f48add0a26044c16082bf0ece069c33b86710692294436c860b06fa0e242c4856717390e060a7905882c7001c002871f046a1bbc0b18b11157a0c1c28983450f75059e0d3856682c7001c35180050e3e1804379886d101a0b7c0af88790e6621d43c682350dde0ab40b1821f06920ccc1a585c682c721b440682df02be0ab443987f709121fb443c87330f4e0ce44bb834b0b42058c0b3838507024afc4c788cf06c60d84089818d031609e492982be846b001438f89b9000a1c7c11a89f48633084413a8aee846b001c30086a3000a1c7c37a86ef0a2608d42d083890b260c6458586510c9e28c41a38541013a331c6af85cd810e02b22d0c86d101a0b7c24488730fee21d43f285a086330df41c49125161508d600386a3000a1c7c37a886d101a0b7c0af860110ea1e343f29091054a0c642e6834b0672083c2ed8619013a08d4577917f034e09d41be838924162a9a30cc0050e3e25722e6c6a30dea21b440682df10f21ccc43a878d0b8f2574300857312ed1686920917e8b270df41c48b0b0c0e450a2b9c2110c4d0c66305821f01d20cec5768cad02be069c16f83188a7f162413986628a7b179434a449f87aa02aa223c4710a690aae10f8348802f449480f8035002e3532154c2a905550e362e7867506390cd619c8335054e0d221c3c1111da50dfe1e9873a866305fc69f431b8aae18620cac95d032a25da18cd159173908c62c4837d0ac5065e5708cd0800b001c3778723000e00140cb8231140e0d341a586a30dbe1e6c37a887510e621b443b90910f1a1fdc3d3880b101a3e643b4831915361b1c7ad931d15522a042ea861b0a76026452e837f14ea18041f783310636207a1bfd2d520da2a3c340848509ae1e4c25285890b1a0df42b18aa286632aa44168a1d2446458a18cc34b0f361224363931d15522a0429d86b91cae0c6442b42318462281a151c3ef103d08c64b882a30d461bd44368f9910a6057c118821710ea1e3443c8733066249fc51a862712ad0cc652086030c4d0a8e35186f510e61fdc10b886d1f320c7433b867510a6057c98d82310d8e1ba44f7927f1366057c3518285131227148ab8f8313f2278c1c4913c850b180431686f884631a8c37a82a310d9065e0038005032e08c41a68972846325cc35185f50de621e4399886d1f3221cc3fb887510321e6410b827d1082188c8d88807063a0d941b08649007203240fc867703160f4c3f687ae83ab46e40a28ad2832f001c35180050bea1bcc439880b10ea20640cb834b069a075436386a30bea1bcc436880d10e6202c3d388750f1a42447ad879b0baa1d5404c8a5b054a09c454c82851542488c3588a1b16a6084c14081a704610a162cb80510f2629cc96a8a8c84e305a472b41d58c3a09c20cbc007000a1a8c2fa86f310f21ccc4368f9910e6202c3d38875103220d43c69091062e0a1419282a3013207543cd819714320dfc50d41979eb6186c2ea879b0d8e202c35181970662164435c8ca7036e15c43c986d7060a074c1d184d505f608641528a548663296c9118aa10b66165c0288f3b0a1629ca0cbc80b0d4623ac4748a571532488c2c886b9032e2a5c36b849f244d075636386e912d625144af81d522ae258c028896c864b084c14088370ef64d92151cf99101a12240b4878a850b1a8c2fa86f310f21ccc4368f9910e61fdc43a8819211a085c13e8807063a0d941b086d50cee05ec25442718b22329c1ac864684db01140238586844f17b412a4197901617d436f853b0c3a164435c8ca7036e215c36b91f90c8a0c34187819723fa46320cdc61d193100160028a07000a066c4cf421b80e6078a0cdc005000e066c1aa86ef10ca0d2410d835522ca411430d86c7263a0a3c43b876910e6202c43a88350f321e343cd86e9054e379c0af826d060a0bec0e9827106b20d6c0c28227143a2aa404e86b90ae629d436a850b1475089e1138a01138a1aec7fa427192e209c4135821112ad09c613a895684db10741138aa9151e4384249927b1545089e4ab89e304ea084496a8aef1365086e1aa82ad04360c1436382fd263a3eac4f7828f22ca21b440688750f1a1b7c113835912ae25c44e2860304220fcc72b82331f4e05fc6044227a2ca21e4399886d101a21d43c6895712e2271430182110c4e395a10dd16510f21ccc436880d10e6202c43a878d083a27bc4ab89e312e2)) (q (ReplayFast.packedGroup 6 0x5ba187c32b0bdd0b562d58662853b18242398f7084d304841344285867e4bd2134c3051fa508d67588f0083b748744b141b3867e447a0d7c307035d0656319858082cb09f49b541638c1a15aa00bc27d002d0586183921c802f188c3244007806a00cc2b54005800e001438f8a0e800f058c002871f000e005c23d850b0c120ff4215837d0d46459443987f7037e4b544f44099890e3b5a00bc007000a1c7c0ed916510f21ccc4368f9910ea1e340ca8a79069a214c00b83851471005e0ed8007000a1c7c0ca8a79069a45944368f99042e0c7414f86710cee214c0af816502c202649918919122e0c34187830710f21ccc439880b0fee21d43cc909102c61a8c1148017166217ec13486d50b3a12a4252817b070606ca0cac099000e001438f81db22ca21dc3b4886d1f3221cc3fb88750f1a0c5c0b186a30dde0a7411a834705aa0a14291852b032a0fd424384d70b2612a20cac8750f1a0e4c1ac8194872711944bb4285800a1c7c0ed800722ca21d43c6886d1f3221dc3b4823505aa0c5c3778347053a21cc3fb81630d4614147ed861b090e135c2548f2d0a6205ec74b4235853a026400380050e3e076c8b2886d1f3221cc3fb887521220c5c0b186a30dde0e4c291852b0a4e136424384d70a7e12a411a834d10a60e341428017068a164e0bd8e94850b0a140bd817f16b634f43189335098d13660ed80050e3e25dc1a6829d01320c1c00380050e3e076c8b2886d1f3221cc3fb88752122058c3518217063a19dc29f846515aa005c5c5446590da3e6410b838d0c0221d436f84931f0614241f684d88727001414e800701321c7c0ed916510da3e6443987f710ea42440b186a30dde14147ed861b090e14fc11a834d072508d611a8017154d0e4e18b83571e360d1400b89fe853b001c002871f03b645944368f9902be164a04cc0050e3e26e400380050e3e076c8b288731016107443c873310ee1da44368f9910ea1e340b1809908ca124c16a815f0c7e142429185270bb20a7216ac853105a288204cc007000a1c7c0ed916510e6202c20e88790e6621b47cc87a70fee058c351860b0c32057c31f85230a4e0a7454a8099069a085c56a8363063a005c0bd867701022e2a14ec15f09263e0c28485e1080e1b34264839310f21ccc4368f9910ea424443986a306c20a74139866f0ce2198c18e82d507ba085c55385ab077518fe35185051fb6186e54a8b4d069a0e341424619800e001438f81db22ca21b47cc859390a625da26cc81f0c5a272a232c41d152a28fc1a6913087ef067412a424387fa10c20edc0050e3e26940b180050e3e001c35181db048611ec304850b07fa4b5491f843106fa025437a88730fee06fc51f82711529090e00386a3000a1c7c0ed824310ea1e344ae89b9063225da1faca3f16460c6454a41db82c6001438f80070d46182c1fa847b0a160ff496a842b06fa0fdc0ed830715aa1bd424384d710e61fdc25241db87ea058c93f8007000a1c7c1fb83f508f6058c285860b0d46057c97386f510e621dc3d3880b0ed210740ed43f782c60fd41fe800508f6142c30584310146029405e833b02c6142c002860b08f60ff421592d5264243e438f8f271b3e3314791843d0b250fd6002860b0e3e001c1fa90b9000e001438f860b07ea4594439880b0f4e1fdc351898f02260b0415f81a70cee19c425586d906fa152c2c4856713fd076e10f898f13d2044c0ed8f871c12380c7d689cb087e35fa1fac21f0d4603a419d8aed195a069c37a887521221a8c4dc89ff0c024562138c603221e09d41088f7510e9090e8878f6b1471058e0b18243000906ce393836504f61cda0b1c0050e3e283c00386a302c61bd443987a7000a1c7c0d98099131d06ce00386a302c6122437a88730fee1fb4436800509b211ec205871f0c7606cc18b86ef068e3e64406848902e62574467821302d209c419184f51cbe0a7c15083f507ee11943e4800a836711ec0b486a309121bd443987f70fda21b47cc880d1016214c27a915b1cae23dc2e883f507ee2a1419181b3053e0a8428f87bd0015171e098849702191366002871f09b227d229fcff707124912118c4d70f2608c425244d9800e1a8c0b180050e3e1bd4436880d24f226e216ac7f70d461b7c29c8ff70712215c36784a4853b21e4399887310160d8429f86d884871c7c4fa4163800a1c7c0b189f483670fe4318860909ae10743c984a509520c142c4837d021e3f1c217824504860b520b1c0050e3e269400380050e3e1a8c37784d90dea21d443688790f1a203439982ad03660d240b18e5702be0ccc1a5861a82c700140b186ed03661c7c4e5861908f6179c30483f9233a18c415686ed08a642cc4358c23008e420c331842f0ab216ac31f41b382c6136415680070d461224002871f0dea21cc3fb87ed10f21ccc436880d10161e9c114821f0b8e272c72b815f067225dc95f898f141e233c1a5811306c60d8425584a905820afc0c6818b04f20f34338829d0e6e1b643b8854b0365171e31883f91ffe15ce23d83f90c62182422990b3249a15cc21744d982c6001423d8609000e1c7c26c80e90b8e17b48ce822504461a8c37a886d101a21d437686df12ee19344e583f3214e1eb44ae88d10d9a431c3018fa724f614e44ff464d88f618242f6919d0bce178c15386ed184621ac22990b30cc6) (q (ReplayFast.packedGroup 6 0x57c3ed81850b520d7481e4b03936a1a048364b01843e2bca57fc60b01d23f040af83ed1fa923464688a0f0b3620842fd8697069e46d44b945cb8e1e1c342e591bc95f723445074af38c1603a419d8aec95c319ec38c48d18e3e08aa2b9c5730fa50206244808089570e24468422b93ae08ac4f8868120da12aa548c58b140512ae25589c71042166c854887521222a4450e8a071406162c51d89b49523281c255859b0ef22084340867b136a28fc43a9091147616242c58af316922e3c20186350b06160428483b5152224d449b887b15c22c02579c59b147e21b47b087790d7e173e36889728957166c5038681104212ac83689b4895717cc1c484ab147d08ae3578a0d0ef2208415b86970bf6275c85485cf15e62bec11589b495f7168459c4af395f62bcc3bc8aff06a225ca57fc821229217ec34b903d14052bee3bc8af993ae27942e7c6bf0b9d2bde31a86b10d0219ec93183b709ca43ca579c779151f20843578a0d0bf640c44e34a4d8c3e1c3a3bcc00513ad18f624492728b371abc5064599951e42c2255d015149908ae43987f710ea1f9484884890bf61b7c1c4863d148228ec8bf84ab094a064c2cd85990456050c0d8877909c12b860b681e119292b7651d90890de52b1e13e86230dbe17cc29c834d042e42a443a886d10f21e6440c881f1f321ccc7fc91b1002e0594429836106ca07b406684390b3246e40a2913490431ac44fd86b1104227423b8c6970d021dc24ffc3dd040e16f23adc75b16f9208641089ff0d6e2b1c34b83f490f718ac10b835310f645924ffcab713fd2b6e8718a3e95b3142c7c74ad5869e266a4ffc6b113fd2b4e7fe916490431ac44b644bb8d7217d42c8926e836f17d40db88210de509a634b867b0ffe202c25d82690db52b1e35886af13f92b163688f7d10a52b0631485190e1129e61f98a78957b1adc8e1882895772dbc5bc858d16e916562ca8b76900f21d440c880695731a0433d85010bc21c6255bc70700092ace2c8858b175d2ab61158414954f18dc2294a9b87b60ef254cc27d142d2a5e0b7810323bd2a5607e808b02dd2a3e8078016951b0c1c1b04a8588f610d2540c3070d3e1b6253cc62921dd29d630f90ee94e70a0450b47c586a21f12535c6b70e1129a613e821126c9299e1db8b9494cb124c8514a6383ce41f2530c2451f79240612092888183037c5b4904d0181054e0a98fb881e7050c079890094bf02b405793550cb6464400c806902362ac2412ca3b07122092112c0ad26aa089419b4a5d834e08ba52dc09d0c0e1ac42d585630aca0df40d38f9a93eb10c47de89f494af0fc440f42b384460aca52ac4772641294e1a89344825b016c09642d58c0e0b52420c6eb1081290635391828aeb1af42ba4a3f8d4642c251dc6a71fed28e63538b7a946b0abc9974a338d36439a15cc69f057128c6015930e945f01ac2de4a2d95262ab41d28a8294570e246b34a29a15e3ada513c9eb1f46254a0cac6c3032911ce2398452944b117c21844bd807e00ec25e4a218c1a001a41eca09107a27f250ec49308063e1c9318521228d286e50285911411286610b831c942f17dc6cb48ff8d9223fa509c021023128061b7839a85ab18bc16a49f58cc610ac2c4925c93db18c48a7498f827a4b3a4c3d33508b10a8e30082a2928314e42fe89169233100c28449178dca18ac10b881e8ef31f343bc49078d364982202c40508b1241683488870f721cc424785170e22172427b4901a24e045247fc3b709a523de31485190e2116be90b83ba876316bc364862f0762160233cc539071219e2475c96522d225ba1cac60f07fe0e5401248e99f5613321cac395085508c634e823091c7087c14648d1813a3562467d1d516d921062a18840907b1a741c4883c897318bc25c40998d3a0262460c5f50de521ae1048fce90cb0a9c16e80fd2459217e0898e0890870ecc1bd48418926452a30dc3fd0a1e186c3d2c6810a011e1e08987870f4920f62cb9225244d1e963d282be90731a7486b482d8b2215c2414c6b7204d1fb641c8f9720911fae357833d22a91f5630f904882ef3ac40bb47d388e621aa118c48704611f4604293108c9b0fbc326461b8c26186a3e7c62f0d9612e23e5c3530c56085c8e247c18926466a3ddceb102dd1ed636985e11ff51ebe8ff8ca68f5718b41f7883c8f3f3f34440479d8bc6095a3cbc6070ac51e26349876f080e142226dc60303690c2e34e84db06161b6a3c2d329266614023c0cf611f32492a3bfc58d10851dc68b4910524c515d6312857489731aec26b84870ffe202c25c91070f250a460fe82908edf0abc8e8444b88964c5c284476d81c243923b3c70b0f111d6e83288368eab0c1c35b88548e9f3a3478342c5858a1a523a0c4930a111ca67b087888e4b027426b8d5c8df305ec6f846dd806600c416e46d38d8a1c62368c3510b3919c604e86708d9f0c1c42a4671a5ce4d54691464d8fca424429c85fd1ca2432a150d0251eed014694c90ad00a10a7e150829f0e4a1dbc0d845a18712168231fc519214d186e28787048c33117c80245cf8a2e1bc22cec62b200d164e0f090988a7f1b2c84c44d9860e0d8a250c34f0d6e1b84183829b095212843da8881249512a62e791c688cb163487090e910850fd631583512326401a1c9c1fd05190e1613e91f885570aac19c43838936) (ReplayFast.packedGroup 6 0x61431188210b2e1a5c1c240b7816e1abc54540b79042014c854887510320d5405b8a1524aa1e6c54344bd87ba0eea25cc6b924d51296304847b082b0ff4285842a872715c451d437b8bda10aa1b6c5150c79014e0298321800a276a14fc6bb21d509a606f83928467014c002407d829a1332029c6af00fa014c384826880a701f4357829f1346232c463818500a612e435b88210d621a5c340867b0466100c50e850913ce05ac0b684d7090e41b44db837b107a431401285890b2508ce03e86af00a60a7c4d1818509721adc37088210d022724314906d136e1e3c1f78a090642220c1194321936e17f429c90910fca207c5209057041e069c579895a853f01f40c280530d6e20843578681069e0a7c4e48629200e41b444189b707de25044ba429f869e09a431a829e84d301f40c28053097220843578681140a09a4190429f8d02014c357807d069e28744f3829f20da26da03ec18500a61adc41086970d0217ec03e834f0bfe43dc855862902be1424201896480fb014c340906d030a1adc41084b900fa42a44368f610da221d48488963107228ec2c486f10fa501f60298681030a12e483686290d6e1b8441082b7215221d44368f610da201f44b142a383c23bba14fc4b910420e242fe8185090e135c35b86e1056e1a5c33d90c50cf212942c4859f0ff21fd42c090910fca3d843fe83a31482401c25e802b0b92415c1b68415012e0a7a03ec7e5212217ec29c838907de0a8c51d8a41082a064c2cd859f00fa06c43b9873e876b163441d437b8c6a1ac4340867b076a0dec91d858086a70d4c4ba43218642163481c88831102424440588390f2641b44d54321940a278426b85cb20da26c2134c185104216341904053904206144fa90a910da3d8435b86d10c9a40e44b781850d6e27d44108269215221b47b086d100a6145c4b48821030a09a44fa86b7215221b47b086d110e6202c02985190ee22592326c1850d6e27d44108269215221b47b086d100a6145c28c86830cf60d2c839877f111a25a432689648eff20840c289f5215221cc1a5877f0d6e21b47b086d112dd27d60c2805304d2145c28c88210d5e272446388cb13ce1934502858d06421c261a8897486431adc34b86810cf60c82134c6af13e61a5c41081850bf61adc4b582690c562db2378c4d70b9519363408af708ee105a2ffc34f16d9172e1c48a3f21f644822b8d089147d13be340867b1f56046427384cc8973208446881850d6e42a44368f610da2259a190cbbd20720e8c44084c91016440a0dac9cf0a2e273206dc80d2215014e0da870910421abc0298489064212e4441887f110e1e34816873322b613bc0af85d101d2256c4ba83512055014e02987070d5e1c8a029c3210972036c0da86af00a62a7225cc1b5030a1adc119c6af0e19036e19081b5030a1c2435b88210d5e1a5c34088831102424441a87f71016036c11984b90b96163431285710f262c8428580531f0a28b22e5cb371722182423d850b07fa135c2439081085512e61c48839037e2e42119c0db110642440c28709036a208435792d5136e20e450240db830a1c240da832111064244317867b110212e4119868110421ac406d83891476162484c8581249a172c7a285231e82133436a82eb1e21172e33d81850e12220425c8321036a1abc0298a9284671a0441086af0d2e19fc304847b0a164b541fe8ad9264a27d42ff8a3c81b70c840da86af14ee014e029833b00a6182c3158883036a061438486e110421abc33f89f30526272432689b7264a4b5431789e7140a135c24380da80a7220c3c681b5030a1adc41086af0a7227cc4ad835104ea17fc1088f6d07da0c6411989b7012a182423d8052864306d419086af134506d60da8185104217ec35b86970b960d2c8a641b5836a1bc41a8896e951f0ecc22946f1830a20842fd86b70d2e45322e5d0610efe22020dac709030a1adc37888210bf61a5c0da914d04d30d444b541b5830a20842fd86b70d2e09a42e58a55036a287431489648b9717ec35b85ca84d31c240c288210bf61adc34b86f5229a21cc1a5826894ab0fd44b445cb8c564422190c1850d6e20842e58707062e0d5c19048338d0219ec2644321830a295419086af140a1dfe4058833030a2084341867b0efe47fc8704321830a1adc357834f151e1c4443f87b30d021c2452a882104d22ab42e285fd06422bec8eb89f295f7057c56c89b6955b1a043578821030a1adc384834f0e2221fc3d9902d110614e44ba89e710a6245c0af83ed155a14244f94aad9eee0fcc4db914913912a3e35781850e12295440586b70c4a18a413489e7140a1dc44e44a55869e22048bd48eb88062952134c18509ae121c13445cba15221b47b085ca91a31abc4ec47098d5e27640c286b7104242a44368f610e1218ac4b347db8d6e20a48d489068fa723ac4b4470d8da225d22e5c34f0e1916a61a785ca8b4305cc8ed821f04ad166e2e88aac845703948ed418591a226840c2859b15f620842fd822b0d621a5c33f8a8f0c62275c854886d101a2bfc4eb87d30b4226d220bc3b711fe451c8c78131207d09fe28c89c6830b27c446889a113ae08ac581840b0b36208457d90a910ea424452081a716021a5c2fd8add03e60e2443b87690f1a1f9431d868112b2027420a84170ba20fb41f783d315de09fc23685090fde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197e2a085430cbe4172468ccf7096a30d22a6c14b0a9a234452892f318c9294601c80b10bba17942a08545178e009c54380c72562319462d8c6316022d145798ea918c2115c62f839f0596316421e840b18d6052436a8b2291a329444684b458a824932528ca5102952c9603892c494a3038c9a892c487bf15042a283df14a11536058814b0bba17942a1854d11a202146d684591fba0a3434288d1164e1a3c2a1814b0bba179405880851b5a11647ee84d3164a150c0a58fdd25622c4a592c5dd0bca02c422c89bc91a3052c29588d125890a361468cf1087a339a589d2a3162612c42598c2e9627338c25b8c328b1f05348b8454d962600e4058814b0d0a17742f2868f0a82150c6348c0300522c9422c8c611fba033421f8c5f1f8a31949588c630992050c2588b45168e316c3818b4b0bf61a848548875212215342c5858f21152c9e02181030c992c965808c64964715042a18b5f16b2162c2c7907a9627052c54ec0fd0fe34b140388118851b10fc2218ce08297336c591814b0a4e335a0a5c28d182a1fc46229307153a0a3460a8b0717de337421f85dd08be179422c814b0d0a1a3c09084cd13791fc61468c151f5633742918cd902be1a4433f86850d1e14f45898c2d164a03dc593875f0fe2149c66b83d101ae263c0028707197a1c0c2898723081618ec2374b13851a2c4c60a4b3d8082450259cc2b71f392cde9768fa8966301bc8f14b0780822c1a339c5430a8a19ca593c0f7164a0492589c139153b3eac616414b99ba0a3460a84af164a052c616428d851a32ac54e8c9b167a2c4a591c52b18b92a7654e8bd303022cf462e4a9d851a32ac5938b2315392c9e5db8a61197919362a38545005e193254eca77190920f63218a06851b2cf462e883d051a06045e98ec519b520f65db828d0a52336a146c029166e321401e8b39051a326c0f48b3d18ba04fc1ae8ccd153a098c5f78f73164e2cf441e4b27851a326c59b8c85005200f459c81e9167a317409f8cd716620d746668a9d04c62fbc593873b0fde436421b846c953b335c5938b310e761d242f285d7050e08a454e8cbd17a6420c5f780b5188a4d54193842b0e060d1a59ec52b19b52a762a08547045208b48478c74851b0a3454e8c5c851b2cf410480e5197a09141464b3d83022f4a59cccd701b203340698c9b17de2f4c5908cbc966f07fc8194b31878215042a1932718d92c9e2a085430c76190c2d98cde964b12bc2a18545096612dc66c8a9b19a92c8e0e98fdf060a32fa16cc6910cfe278416c92f69643020c0534b1386be3172588c0c901aa2faa587c58d0b16281a585c06f031d1dd606e8774960f00c42a38545011603f40124b0583022f2257fcaff18bd2c0e58183d507a633aa581d1af19f92c062a0854525812bfe62a856f18d52bee5e98bd909462f0257bd2c718052bce16492ba84170fa41054add9f562902543ca87030205f4600420b84161cfa56cc72d21512b2e5e88cbd081e3302563cbc718ae08b46294aad83960b1c12b4a9d82b23f7a549c26318a92a2e10081e2950f39046014a7783fa40ca535c1f103ea31ba531c255068d2946210839a9483150c2a392a1239528f629e851294772c3c6824a2d840240ca4ffc5410a8a0b2a25ec5430a8a12f24fad2fb18b527862a085470482080c0e549b198d64bc462b49419f96472a482cc7b0a96336a468c5e50a82175c2a283df119f10c41cf483d98ba2f4c0be8c449077040c65443e587ca41e2410c5f520611ff634c83f48667180c98c42ab85560cca382c5d51f911bbe13a828111e11b3e3b78f908cf3123c56546719eaa36bc21e8f4e89771a6425d44ef8d723e32255c62914d5126631986c304d9123602d805f09d106a63018351232a167204dc7b1133e06a42468a0b141213bc30d809b1366428c28689d50d021a4c24c84df0e0a0e7c30a822512ae12ac4fc44ef867a0cfc50386b71312255c3678970891b4b54504850d091a4ca47ed8ffb064e26cc4ea816b0bb21c1426f805309de27e41cf89890712044c6f6448da5aa14342608fdb1ff6262445e88b9136627548148113250e0cfc33889568917010c02384d283531ec40c3c6ef0e45060e35183f48137278c28d89c4812f044c33c88770ed2061c04b809b030621cc3fb887521221a8c300838915ba290452884ad03e60f540d4848b091a051c7c447d38c2e414a3d8cab713a91e3e05480af0c16021a3a0c6150e091b4e3a085e10da5053e0a791708f0f1b8c24486ab0f0d1dfe35591888ee3185419f821f232e1c1233ac3891bd919ce1ec83bc8a7b1bac29e85088ba707848db44f7869e145c35f848f02d213dc48285d286471ec419145c18ce6199c33686750b811cfe2a185410b711c46109834f1fc61c4433591be8e23401c3328fe28e130a6c92545a98e62221440b90690b511ac610381ca8d5f1c048318646856b047497382b48cf3180489f466f867603a41538eff25d24352326c085004917fe31583510e2116d637585b48b9719dc3378669069e475446791e70de5164e029803300620b6a2c0cfcb0b0e27fc2c145718502251224ec3fd093911ce76f87031de90e161fc8472846700f453140538466014a05bc8192685014e05b899511a2014c410871f12ce22944508ac713a9061633b84f6816f02dc4ea871f00a502de35789d9016e) (ReplayFast.packedGroup 6 0x10f60a580c5019a43945f343ab9d8a3192165c14b009600648d58c6481073184066808317cd013e01785470a8a2cf2025c2cb0296012c027852f0a423192027c0d3029614c4630404b8d0a1a3c26682cb029610f4261804f0756012c613852918690eae631852919ed013e03d837d0bca175c2938432809703440a5804b009e01ec2a085430a66315c62f83df14ee0dac25a8aff07562c7c5c287d70712200c26e44c3887a0b2c06380d300f60df42ee85e50bae10bc6188bf319d633c4229804f018a15348688c48887b0b2c06380d3009e01ec1be85e50bae150c2a2867326ae10bc6188bf319d633cc67884b30a9a312458392e518350b2e0a58bc705962f542618bd7019a10f45df44c38a5e130a21ec2cb17aa052c5e3804f0a6201ec1be85e50bae10f42178bdf17861a1434785430a8a2f6426684b326ae2f842a68bc5160e2bec5b3454d896601ec2a080f7131e277c1c489aa89874b2c33942cb97861a1434783a305962f7c269814b178e14c425b807b06fa2bec4e642cb97860b2c25b8bde859701ec1b58bc309862f5c0668bbf160e2f1407b8bdf08760b2a261c14b178e14a45ed414b8986033c5e884c3019e052c0648bbf14ee2f2c43e83df17c210f45ea856f00f615042a189e11792152c4fb44c38296035c2618a4916423302267c66105290b2e025804f0595130e06480830a4e2fda232d075148110f622683e78a8615143ec40838106031405e43df87ce197a165c2cb02490e9e1b583a686db012c09142cb8ebe1f741d3414b81aa035c5888b23193a020c8d58ca080f7052c958814b0a821514165807a85b32f5c0c08c1a80f7052c1ef85410a8a4bac03d41cb8a82151c58691a5185501ee03d836d087a0b640f981cb03ca07dc2328c1313c22c1460244658bce15042eb854718de2ab496d436d887a072c0a583df00f615042a292eb02aa478c1b691c103e62f240be8c3c887b072c0a583df16022c0c03d85410a8a10f4675846525d605545ec91e31896130c7d58c3288cb10f40a583df0a82151460e839f084e1dcc5ec443d829615042a28b4d02960f7c580807b099e0f7c0a58b011606072c16c854d0c82162c03d8147060a233c49984650fbe015c3e4817d087a305c9748c46887b2c0421e8155258a1fc48f1806d00e611bc31d8643052a30fa21ec43718363004237843d0c862f8c82f8c0a8fbf162c03d8147060a119402b87c90fbd24ce979814a919f0f7c0a58b011606072c2a6858b00f6051c2a085450052015c3e4877325d61f7e0a58b0117ae2f549958bde8c83162c03d8147060a052c58085410a8a4b141cf8071084e21f423280570f92119c5eb817d03021fc2232c0290056009c2328bc08b172b1c17592d0899f0314524887d01064d3a16cc2d906db19045f042d982964bcc1ef41cb82960f7c2a085450396162c16c92eb17c10b660a583df0396162c03d8a8716022c0c2a08545073e4934205842717aa2f645eb8bcf007e1b5406b85110a160b647d58bc100520db216ccbd5007e2f64342868f099e2f0c25a89330155072e2f385410bae150c2a381e505b207dc0fc81f303da323c6388c810396278475342d9997607d40f88ca518fa2b7416c458b8b16190603d814b030205f46128a9d18a1162e03d814b0b1606040be8c0d153a31022c5c07b150e052c1ef8b0116061dcc2c58c1d258a01c48f1817d1895162e03d80cf004e052c2a086d502fa493458085410a8a4b141cf80710816144428587f106da00fc9688fab182d0db62a0854300ae02ac27187c90fbe11bc23386410b16169c5cf8bb514720db22c5cab30b161a8c1b68b9a8fe3306c8f18c488ee7060403d454d968a052a1efc14b25c20f7a232cbc923822f3a1efc14b0a8215142eb83df0bca233a1efc07b02960f7c23280d719d911960a587f1258a01b42a0924d0ee60f7c03d8d0508ca31340bd8c1e88cb1a3c3428b27059e133c96888d116ce08a46768cf70a6e2c0c2ee85410bae150c60f8029022633141248a6118f6198c2a68a3b03e608cc1828b87171a02ac23280048fe32c9408f87f1059233123f8cb390ee6052c1ef85dd0d2215042eb85470cfe2d1c33191a50fe20b5a5a3c14b07be1dcc6768d05198a1534122828e8fe3029c00c87f09673047c592cb2502952c8e06a80cf17992ba60a3813918652b1e01f803d190d23464688ce4950f051c0a28cb29493035c97e454da59228ec503407b829601ec543854c948b312c62886d5188127fe5c48ae90b2216345c3454d8a9a01ec2958bf68ee727fc0a5474581ee263a03dc54d029615042a28be705964b846358b2318a607cc0158041006a31841e98a452562318c5248c57168e036403d877322a6309c07d901901062b1c1758c551672469a03dcb0718761d1463285410a8a4bac1cf8bc7081601ec9474a4998c229240698bc70106037c05e4a49964629dc5228c55007a31ac63083d318a607cc0158a490e721e0c62a8c6b03e615049268aff236529269588c63027a4b7a522cc0316962f1c5228fb71c8129165a58c6b164617742f385410bae150c4d88663158e09545228b0f14912d36205839e96974cd42138c64968f316463586d5168d2c8e6358b2318b24b849588c630daa2d1c4f08c5a968f17742eb89b10cc6281a591d2db058e316a543cb2524352946679843d19d1)) (q (ReplayFast.packedGroup 6 0x302440f400f802201840318053006200cc7ca818f00ce1b1c19d909b001e003403240678022014c01880331f2a0cec4468275111100be018802f1a1606046be406598ae0d04649817109f63a1a008c161118e00440478065000a243a032c0670b121964329825f00ca237446c859711c1019603385890ca6196403288f111da165c479406580ce1624329889100ca3e04458406584be019c2c4865300c2019432c829511220584019893b0dde0d2409440678cb2023c03380051249019e033889102c2023c12e80051255097e03080650cb20a540b085eb0cbd0976403868880cf196400883671122058447a88f111ce2394352862124e2234c2f583450c8d00461b38011011e001448d4011911a1b140b088c70bee224436f86a50de611842fb862d07de0184033865906ce102c24182cb001a02fc448801100ca21d443687e910321924322858904be11145f883a30f56065412e81e31b1d097e23085f7006200cc132825f04c61eac6448ccf183231e417282bb195d1b762f6842e86cf0b2c36286dd02c20d9c46346c58cb222e21b3c8910cb218dc1b38a0711e20c1c8f5904512110d9e44886a50d1221cc43c880b0e660d9c4798307194e0d84477834b1bf90d9e448868910f21ccc4368f9900ca018c18a80610cb20a54018802f26361b146ec8d4903020d9a362c891060e2ee4485465f868a1e5232cc08f0e3e233232ac6c706aa424a2dec161118d15ae0c0817b1a59155e36382ad06aa0bec3cd81e288670ab41814341806200bc6e4432580a648da165c08f11990586047871d000a24b2059c63108ee495a047c6550166196444684330d6e15ac441887f110e1e343d9873306a2058449d808f0d8a24241a082170cbe2372047c161086601840328659052a19544468033204223743aa808f11f50586219806100ca196414a8655016622342ab803314a60584165902111b21d5404788f882c322342198a5306a21adc2b588870e6621fc3d988830f1a1954059865902c223e41a0832511b110ce032865900ce195405985bd00c20a544468031140e24fc1a8827d0e4e250c2a187730da2293435f893522d2247c28c89390866086c4948915090623f408984611bbd1dce32a80b3127e01840328659052a223401988830f1a1dcc485902111c242fc47e808f867a023a3b9c659140e223432a8883110e1ccc43f87b30f1a0d4498d88fd06820c9447047278be60d44315905b201a40e2362c6b70cb2223448486c511f51b7613e888c800f00cc01a80070ad217c49a346c585361f2a32fd02b106d196639086558aae231a1a0c06100ca0d0414a87948ca700cc01a8afc8c8f185c2fa802f006600d41288c9104e610bc22f8641909e23022f5c061005e00cc0328617043e0a5412a45b7822602622abc557114515ae368888c8aaf22341a8916510da3d842ce86b7117d155630f86468a9b187c80e452f8c0a415a219c613005e00d41fe850f0865130e01d90d288cb17c42fd85f5000e24ea228cdcd1a7a05fc722443da53a13c2198cdcf0662391a20fcd1d1b9605f46e043df8d8a17aa1ecc3a51fd50eae1a3808e8597240c059890c852300cc01a85f10ad64572116cadb0f25086e3668053054a16d20ebc34f207102ce3568a20811f014c15286dc811b22ac28d889e810700f401c8e391c3e3614046821b1a56020c05986090c1e3f2c1ef8e1b1c7e075c712822d11be236c047854b1c76107c71a41d781be0a42059c08d1c7202cc30381d7059638ec01e8e1f0106023405986071f96386c10d8d2b081e235c488822d0a96389432a8e3e859700f470f8083011a02cc3038fcb1c36086c6958e3907b219643298a011c4a38fc71a822d0a96236a059c0391b0a38e41658e3b01c202ca165c2cb1c7e023c1d542cb8596020c10d8d2b011a00e46c2803d1c3e08042aa85571c6a386c20788d7045a4d8c71243ab8106086c69588df013a244a165c083043634ac01e8e1f1c723f2c1ef8e1b1c7e023c49e89130a960b2c5008e348107086c695808d007a387c71c86170c1618441ef8e3f01060f641658e3b011e244a041c08d0c22182c30b80391b0a38e45008e35075638ec0708082875738e401e8e1f011a182c30883df1c7e185c10d8d2b011e103c489421b811a00e46c2803d1c3e38e48e6844d1c760eac30b824d0c16184470d83df1c7e023c10d893c87bf08041ee857d0b6d0eae01c90831b090b2e1ec83d71c76103c71a421b8a96075e71a83d71401023601c8d85011a037470c80df1c4a00f470f81d705ca0d7c71441d78072361404680dd1c32037c712835d1c65023601c8d85007a387c71c8c39186e02342288a4a811f075c3218e24811b02fc00e801b011a023c2bf821b0775075e31d803d1c3e00e46c281fd18fd02ce1ec8083889a120a03fd1990097014c16640498dce1bb41a2400b8296002c613804b00f60df42f285d70a6630c40668be5266a14ac215400b801614cc024404d9942032c5fb4049801601240628fb48093290402580c5234647ec5f580cd1939002e025814b0106052c1d58c3b01ee0b2c0a58c3b009600bc06285410a8e013c5f380cb00fe315c8d283df18a629dc00580470ce60f6423292ca801701ec0a58c5f06d631ac024804d005a315457f819100161c9c3d1877d251602cc0eb43ab8296012c21e83ab18c1) (ReplayFast.packedGroup 6 0x39cc0bd8e0a877343d41dc423b847644a21dcc6e91e9a06541dc857e91f3185c21848f5868a0c5410f9045040a23ba479ca2903161cac3a3928d1afe060468a48f1854a0762477c5d504a923b61ae838691cf239c1ac835f1d41239e776835b1d1109361aa9186847b093411e42278bb2089a470c3870c862382220cab308822ea2472c3e9209d236e014802d004e347a460d35f03422302171c2e320661a52064c0c911b5224601f889091c30d741af8f0c91bf1b1422948dd8c76150c2d989b08193035406448db819203640688d3a91b300a401580271a310cb6196869491af022c22c48d391a627ec2c889f691ab3bec0f78ec283e707cc0f881f91d85234e2cb8a90919f113c7ad437b8bb60dea05bc6c7016d23364c1830713e1231e74386431d7115c613e896508c2258a103c27d0ae1058e2dd85b3040e058a45cc03b117123062a3869487730dd41dc48bf8056152c1e792b8817305843a380b8917300fc01e8e1c83e73afc0f98f18916300e46c140c98192033c06b8d4e819334dc0698e82818f032406380d3019a3422063cd3b018e3622064c0cf01ae032468848538966214a451c5f50d32404209bc13f026d227602383d700e9224601c8d80826f050c09b8e14911b04e40a38dba885f175c2f2842e9113222476981ef1d7d22260f881f51d790dfe0fc837e875b12d48f992070759189e156862690fb02744ac441f9c86107a437c11312cd21966868d071a1e345c5728d128a4b428c28685248d571aac8be48638a8218442f742c580a60b12270c13d096a1382429c3d503f21b54055484f803202f2213c42723b5210e90f92769077014c89145bf81b621b42df44f78b5213da412ce9f1bf205ec73348079af239c40bf8e0888af0fe431a84569007010c02282f888f30114100807488eb11e423a80748fe335846fa81811d311dfe31884c68e6b1a6c3f9880b0a9e1b640d3830505ad103630f821305020d3c38585c12392211c206420d840e08340ec46f7869e401c7be90da83930b1c0e446d781ae1b6c36b81452235199635b86bd1405096e3bf811304b516fe37b86f50b7e199439a4767854a0b5a05dc43f017519a62018f871d8a261a18fc677063d1706109861f05021d9c9b245b18742105e926826283ab07543838365800a274a14ed0b31ee60a721b0c3f124ea42c20ccc1a70331075638381d50e3a09ae00289d883ab18cc8228707000a26540ea896683bf085c311827d0bea48bc3db8875143219ac46041d582d207520b2c34d02c907160fd81c483ab214c834801110f219a437a415183be16c429f4007a2d240dc10081e1076e1b2c31a826d082e132447f813102a21b14003845c82cb170410b86df0bea188c13e86f710ea21b443c87991032207c7cc873304de09ac00b816510a60d941b080cd087207b40ea47eb9f4a115a3f4c6e314ad1f7e05680af003245b23ecc3f121dd1f2e042816e8d430d3c803887f0f661cb437a866b1eb90db62fd836d215115467d581d886db4224015802d0d42154205ac0f70e8e1d641b680b487cb04f40a18dbc800f001c1f247b9800e20ea367c0070d9d1eae003886e882f001c20b47a3800e27b21cac00707291dbe003876e8f0b001c3c24789800e1e223cac0070fd5189e00386268553001c1544481800e12023bec00719291dce003927c81db001c0764727800e2ad2197c007065d1bbe00390c88d8b001c81f46b3800e40a21ffc00707fd1a9e00388628d4b001c7dd465f800e3eca32cc0071ec90096003802480eb001c03a46539aa23bcc2078ef08c7b0c9c1a245c58c66078a091c13b024516663008598846700ac119459b8b8a166a130c6a30c79024604882608c8f1a3403341bf8d3a06fa040c6a7010117f62fe8824836f1a640db462d8bfa288a1e1c0e123e10e9e1e183a68bd7125442143a18a220e822e3c2b10b8d170e029912e8b7b014c64942d780a60b5a16ec05305b9164e02986b2810700ec041451580a628ca27ac053269912b60f78a30894f142c91f44658c62308a222d2c51f7d0fbe0298864835f1a7c0d743ab8bf2491a0ccc69b149d04460cc811087171adc9864001827a00021b3c5e524610d0601690ec863b332403d42db85a22402165cf8b14850a4619f84de820f0c0c17d8107269103d607a88a684e30cf426f4145828e051436d426388e2433c22a8f732405098600382230715097e09784cc84a30d1c1a4832903b3014c16d419f8a96128c564417983224c0c2c681d882c3009c063872a825301b403585ba816f0be48b082fc811f1a643518b6a80ff146c4ee406782ae01fa032c48f0a2a49ca031c26504c63b2a030cd991b2609846d04035803a05e2019c0851676476a018c13d024900be2568669094d00463dc90690e6221e427a85c30ded003e30a825104ae067c0e6400d800e010c8434007911a196445c8007002216f40298465005e003401a88d51212242c8929319120602dc43a400784fa0d342de82170022014c232800f21521bcc33586a314321edc40c89251242188c003402f8452003400881610755003e008886d10f23e64399831d06c20a641828592801b023c466801100a600c40198f95067616f438f829100ce0d54363909b0dbe018400680bd263a003c017888d111222fc45c889d04221a6498c862304e221d453f81810872))) (q (q (ReplayFast.packedGroup 6 0x35ea36ec17b189d196e6f98e9702f6398a320ce711c1205ec75b457f9af239c40be8eb688af115c2bf4621a442192230bcd7f1a2a05fc6c3457f87f2480c3f584348ae32cd4596456ba5b24852221c4431e9115a61a38345049207622b0cf1f081e358a27fc4fb064913a62fa8640893b081c20a4443888636a2246d09f2361116e30b823f0bdd06f60de8dc888571874311896e884b2a4c5f340af815e107a1e0c17b1bed042e122865a80c72e9c60d406180c601840858eea866b0cd41a340ff9c0635c40bf8e6c806b14b401a86370782055c374811f0232014c010810101fe3ec454d84530bca019c38a926886cf131c1b3845888374a6c6ff81710d8a235a20ace812412376a01ac0350a4614c4246891312520f040ab807521ea0fa41f091e3166e1c74383811f00a6105448d823905a215a2202d32920450f06202803512520b3c31d8913052e14c42918707078206ea20ac0051376253c4ec89d70c421a649384405806a24a431d8913052e14c4291870715620f0600283b98502253a1bdc5db0db9099e153822484733a5c6af817d1cc506ee0dd8e86846b243474d41bd921e15ac0be8d1a837735440c08de08343175c2f2842a82ef0c9c1a3410b84ce3b1a032d28921fe0bea01ac10b02ee242c2968523122612340bb810b014600d4374863b00ca06841f4892522ce1cfc36186331fe206f41c781bb072a0ff410e8862837b15642ad8425025506ee3748ef6834314b40bb80650c2e00d40d0815d09d22cbc1f0841502e5068631d8035021605dc489852300ca0f0438b8ff10e2a1c74296848d0376164c30b86e917260e3c0d08425025608d41b9906c837705dc30b85230a5a06f403283c10e2e042c374863b0a8206ec8e78239085203e20dec195077243e41bd41bb82ee1ba4085806507821c5c0dd8683122600d438a931f037a218c10e92a8837b1ba438b81bb0d061c5421281bd25510f060858913006a1e6c3638b2f120501960bb927f0e3a1c1c00289d7137627344ec89cf0bea1a6403241bba526106c8e941a18c2e08f40d081bb07fd0b1610e86a6849f4bbc62d41a1839a068411e8023003e127434a4177821614b40bb8929058905de31d89131252042c374817707d224948b3873f0c66093a0bbc929021605dc0ca91ef267105de1e08523006a1c1c0bb43c18782042c49485410dd2184438b83788783244c89d8fe70a62148c31d852d02163fc447042c5a66a18dc202424f8c220de2085c0350e0e042c0ab84e921ea055c27483e90a46466489d817792363cca085c0350a62148c06140358c7600d42a18925006a150c2a087070a46246c68240358e3a24a422d9307006a08fc12791db02ee4c7c08541778e2e1c5431e805302ed042e22d9307006a244c3cd810b1fce1b1c438833b0f95042e3cd8913016d00d6246845b0a5a148c31d8035086a0f8448a843511f20fec1ce8617241a1ba412a8561037a47841ff40359226116c38e85230c76042c1f4892522ce1e6c1938035224a18f201ac0350731089e01d8890821718ec48a810a83c70f8475d410b9226116c494871d0a6214b429187070ae24c7c27f807107820f6c87a8227154e4344162857f0a021a0408588e5242623d448d833b02de006c03b81e31172231c46d80c91eae2354479457f82e60cec1938315016d0b1622d84ff0a5a089c038931f0a62244c29186e9047606743898717058a14043498302858b05cc19d831511c1089e27f80710e3a089c48f82c489ff116c38e85310a5a148c38384e902ba0b1427f88e50a0205cc463821f064e09543cd8611123615fa472c6930d0e076431e83450e32087c47744ff82ba0b14298852d0a461ba411d871711c10b1622d85710a62244c38e85230dd21c1c2ec85ed044e23942c9892b125a100c27f83b9058a246c38a88ed1e7524b694d817306760732495c5310a5a148c4634921862a1952489c073124123962f085d92276158c31e8ae08aff35ec0c08e0a8ae3116c29183e122260e6475d85012045116e298852311ca091422d83e909d2055c383891288b71ba422d86c700cd116e38e88e508b615c4127823f0a62148c374870712561c5c21487d3077215fa495c5310a461c1c3cd857f923615fa2b8c24f047e0924374913b2426159c1a2868308521c5c155445b91ca093c1248245125214b429186e90e0e116c0548567010e18cc31b891b1df615c47ab492980da01a4274445b87c20e64274801d08b524961f485bb124301bc27448e58d8e239248dc0050b29244e002891312cd239629185310e3a14b431d891b0baa178c38b8633122a095447288e102ba247e16388f492371ba4033871d0c7641141a2891b07d24d4c274806f22ce071c478491b8dd2019c298852d0a4618ec48d89159f3e4604274437387c20dcc8d041778dd21c642f783fd02ed00d699480348b8b0d74784419d833a1712198c9150661246e48a88c6858b0b1446048e1918e04444708f12918f231c7564915a16a37140be8d22922709f4558491194a22ff211acfc10469243e2b58dbe921b358c0c08df692173dcc5d9490985ca0762202c4050151018e03180608257028c052812a84b3175c2f3825882ef0e3c1938176920721c43e542578bae179c12b4901825602a247fc325203523f62ec91328f3b17543ce48fb8b2e1644594457f9d72) (ReplayFast.packedGroup 6 0x40c3e548f5802a016c08c48d980be017439f439b91ea31320f9c8d903e61cea121c2430aca0e6a55ad2192402481210ac20704292ace0be8d4690b335d442c8e6e8c9f193c3288086955b164c3e04a3193121d544b847fd8d6e1ff2471ca3105f922fe37688e30cae17ba1a0c07b00ea40cc09a8be9068222fc67447c7a56631923d1cf3b1e6e1b54784446d8c9e194418743a9878a0ea43e3846c8037006c009801904421e8a550c019023925de0b489a089b725d44a2897709b625ca3abc7571d652a76314897c833f0aec0cf48af85aa2a721b6c8af06da231254ec59310812a4654889a090fb21f44da4a9b8d9a0bfa549cfc307752a460b489f0950f1b5450341058266007c08292588ddf1bbc19c4a1f8d6e490c36d498f8a22184c7f649279f3a4b9c8cc811f00e21c9a40ecf27087e367a3a5c51f0e962072426cdef1ab60604749445195221142212c42518ad1f4e340868d0d0e1a3c54f417b9b7205ec706475782fa35d21fbc02d00563b020d1c1a307ed05760ae8ae685db047c08e806905d91c9e24984cb099a1b2442646479a9e394c0be8e82861f1bb418741378c8e04da2d6c43f211515f648d83591759113e26580470e4d0ffe21a844f0fa6287a1ebc67b0d0213321cacd5f124e398a095c43507fe04aa0dcc04726820f5c1b7889d1fba0e741ca85ad03721d5a221ce9f02fa35921e9c443087610fc6d34137826e263c09e8db2879f0f4c5438f53079e3cf211bc2370afa04a2548ca911a4205f46e14a91830205ec6984a89900a1cec26e803d007236421e9c3d107a51be637c8e9494e729cc70843d387960f4c7a1449f887e3692055c0ab093e0f3479f4a87879a0f5479f4a7194e23a5209fc13f1b96050c74a413f828e04fc6f846f98df2398253fd2f918b529ce6da81811a4d1e76050879c94e337c40c08d5c94db16442cb8aa094b70f4439e4a579cb237940bd8e8a825b047c08e9199025923f65388a8908c229ea3cec21f0c2a1e7447e85ee94a33cbc25a8e2e924f05fc6f9474b8e964cea387c70f0c7d21660bf8e0690070c1c35b86a48f031adc183829b069e1e0483f46c180ba016c18a88028b3b0d4442c8f630b390f6636083d89247249c4918286949f4b9c08e849b1f1d293625884b71c5929261ac8f3894773a1c72a817d1aa128de6f58e8f0302355a512cd5523da3a2a49cc3510b3a3f8484a49178da206a443f8ad912a90afe0bd82be91bf11d446f485986a24152418c831230a45cc51b4817800a2c723c5c0d326d11dae35f851712711c3e3988677910a12aa12dc81720d21dac40887a704b50616314818487e743a4653418582d20fcc28c81848b7f48e4324809507da2892220c441175516a635f8517091e16fa0c2c5a9030a1c3a2e5c005168500460b485cb069e004442c8fe5063d17462558ffd230913ce31486a086e3407c892801d00460dc435344f19e4a3c842598e2a88730d3c40c8799042e09f400b8917087209ba0efc34d03bd0c7e18f878a86471bcc436880d02d213cc27885d10cee0c8a51cc22514670a3c6a5441394e648d42094a3195e20c0a517c27d1453164445148f19f9623c21e0ce6507823a6a511cead1cda05f46b84a2186621c0c20f425b8536096c86d4729867e1d02387c34f256a1c3a2ffc5ff0e520c624f6c9ed1d31286e287904a943335cc70281811d5d28061af8cb6817300e405c45618ac23caa4f6cf0506be3b8a4d8c4b30962384a4c7c647026e373223cd22b22ca275211bc3dd046e11e2217c07b06fa10ba4c3c029004e3472495c13d028636da3a7c74f1d1a3a741af8ee8858b1bac20182c51255115e2168456928700b40158e76927f184c12143918cf60e42073c0e723b524f60368a2e9277014c8f4438f8b260e3a1a9c35314d924e630f82a0926b0fc453a4933840a0c52388c6030e2124b631486a3221123de101911c843b0874012480f87e6203c47b44f78a2e13da495c60b208122fe03d88bf068231da492cc6702fa2f7248fcde30302354a48dcdf91cce05fc6b246a586a2429436845c58b8a37446a0817f1c9117162e28dc702fa34922e2c18102f634d21c3c111070e3a3a219c2ad05fa057480d8ba10d4a10ca1c3c1110b8a0e1a06ac63108b9034606a8e8701a234fa06ac0d5019e354248ac69f0d3a2b32487c041008e1152486c34905130a24145807492170d3c1a8896092070d3450c4845a05e1bd4436880d1ec221121fdc1d906910af621883fb05791e2628484090f1123ee1fc90c2911b286c50647b981ee4b5a334c1032315041e349810689c30f1c27040cd8cd23e0a05dc0cd017510362fb840c82c300e40b0407f8a3201fa0f3c1e7236515ae071856a849b1b1c1264647827e22321c2c6310709072610281c883f71a1c323419d83f606722f5c0410f71100620085ea91f3188c91746058c0a296a357c6ad0d5d025e1b6809681e700a4079417983da05e236ecc210dba319a3ebc7d7074d23d60be8bda88b7021c22d48ef9c0223bc73548f39de60d6478948ef82fe35ba476c0ff087e185a472c3270ad123862f285dd08b1235e376915088b7116c7d448d59eaa35e42078f44918f239c76a8f0b06ba3a422b8c8fb0ae122e65b188b90a32145c5a448b996a2146c5bf4891a01240342aa48719ee615fa3e9d3350fa6420a3f5cd710c86)) (q (ReplayFast.packedGroup 6 0x7dc8c2803f198a1ce443688c10f423d8448290390b490226005853480ef018c474867280c7002c67f85430a8216cc6828cf70d0a1a3c2648ce5096227fa01ec00b0a8615042d98d05007a2adc391404f8a8615042d9800b00f633dc6828c1f094600f2005c5270bba002c02085e5008e117434786850916236402185410a86148c5898937125e24c448e858d1221002e2938523001500f62a085430b2a0222005c52b0016028403d837d0d2215042eb85430a8e00f439087030b664a9453f91e325ce4ba4037911d05ad00f6286851101422b749aa8703049d002e295800b1f56018a005c063009e002c03b8a7f013e00f49748a40807b17742a085d70cc64ba44a0803c813f1a442a085470d624ba416b92e680ef095c12c91c11481018e005804f254900f6217807b06fa15042a18acb03da332c2b88b2a8017002c7d5800b253e013c01e8063148203942a085470a8619743478685099a01ec1be85e70d221514104886b07d63fc41df881511c20c0c170933480c7013c005929f007a179c2eb8253238227d201ec68f0d0a1334348867f0a7a179c19b85430a8a420c47083bf162627744cb81691885002e027800b164e093a005c537009e2bdc2f385410bae150c2a3800b00c61934077803d234a08ac7de840b045201dc6088ea715c101de34885410a8e469416e80e50a8619743478685099a002c57b807b005a17742f285e70d1619fc1048ba106ee114c5898ff1102a47340e58341098630cc2518bfe807b013c4fa804f00c61934077809f0a6e1a44042807705ba2bf40e082b70bae1774331864d0d0a1c8c38c803d0a260294872868f0d0a133403d837d0a86151447083bf07d60c4c996403d8bae1774331864d01de002c57b807b005a1a142a185450cfe142c3be933523b60d9c03682e5077600f40e58c0716261cdc2618751022a30ca03bc5e725b601da04fc68f0d0a133429b85430a8a4d5c58989f50a8615042d9863b00162bdc03d92dd264e0adc03691db08162ad423787ef0ea61d740928c33022a2ffa044c5410a862aea03bd01b10b5018e127804f80c63eac031804f00ee02245208077085e179c2eb851325ce1df41688a6280ef10bc342868f0d2219fc51e4063809e10bc2f2868f0a8e151428985090efa018c081802500ee17ac063853715ee01ec01686850bba1a442a08543068e0d1411480ab0cba27840ec82e705d6053c38c8be9185612bc391863b013e31845f385ad18d1027e5f48af700f600b439b874306fa2a2457d809f081e0b62055c22911c2031c29b8af70d0a17742f385d70a86151412a82c70382043433187230e0e1c6417981eb03020efc25780ab000a2a22055c4250155060603d85d70bba198c1be8b3f180e2abc0c08afe821b1a1434785410a8616cc2dc84bd0e3e01c426483570209018e0868fb700c504362f385d7068e0d1412a81c1058e2b92055c53715ee150446e8af11246315a031c68f0d0a133403d837d0a86151447083bf167e2c4c2a2854311c20efc16c8865051a26f2027c04f253e018c5908fab0219018e7d581cf15e6018c08691cd08161a3c34284cd15b229ac5748af700f600b42ee86910d16150c2a2867f086e433c9ab837700e640cc01e80ab0e564da4522875918c230c4675919f0f7104363478685099a1a4433f853d0a86151457340638d1e1a14348867f0a7a2b72027c5e70d22018c4f08a61048a0d2419a804f05ce0762031c6850d1e1a4433f819703922c9c29e851308161a44593853715ee17742f385d70a8615a419c834b05c618ec331871f0b120fec190824914d6018c8e68437219e0e8c5de88b314d62ba4086406395d214dc57b807b005a28b45f480570f9211bc03142e38bce1a4419c83550e4507260cb86850d22013c47282fc832f2ba429b85dd0a82175c2a185470392065c32680ef05c6142c1a98663264e4b7403682cf067605ca1a9c6850bba1c8c896871885c72c9c57b807b005a1a142ee868f0d16150c2a2867f266a476c9aa88e100da01ac1dd873f05c6162c5898fc71856130c6038c3309461cf20cbc6850bba179434785e70d2215042eb85430cfe14f40278b010cc61c7c993832107ba0b9c2648453067247340cb8adb06a626fc4e3867913792c0634285dd0e460b9c38c410d80f600b49b48062809f1a4433f868f0d0a14f42a18545021a13340278ae791c20efc58989cd15ce00120f6c07b18e6152c66541eb83d607e40f68c8083d732ec0f58c8c839f15042a38249039d2bfe1af8bcc839f0b440e748c180f60df4342868f0d16150433f8205058e230257ec07b06fa175c2a3820522392ba60a58c6101b2315a570cc730466320a0dac50b1611065e03d837d19a6065c0da4a6b95c229ac0f78c7095b32ba456c4af780f60f2c1e68cea8a6f14dc87e4af180f60df457b411589460452573c5450a8623841df8adb13792b9681991ca95c329ac647477d8bca151c2a2816d0ef9219603d837d10ca06045f14add8fbe02842894adb851a01fc5fd40ab985600f40554a8997d201ec016814b15121cf43a48cfb19d64a345fa4ad998c604f461340ab801601ec1be8c6d005a4da4675919f015500f601e803b1851072612481c887f71a442a085470d620fea55ac07b186233846758ab518352b361af8cb487370e6c6324ac7989a2f6c0bf8c1e8f97) (q (ReplayFast.packedGroup 6 0x1f943fb8967019225444d5852f13bd032626b8099021e1142044d3350a26100c37584eb02be022c044834702de03f408187f114e229cc259899712a227341a7875b13cd0226005815f020e4cd43188437035608240448177061e11b432b8607079e03241b68147028a256c4db89e7041727f404e84d71455051634e883110e621dc4058769041622a44a889ab0a3a277c7af881b0726167c0a2873a8417135c20e83050e9d051e4ec891712cd022699a808912b626dc4f3872513b102260af8107266a18ec34c883107ea21cc43b880b0ed2082c32b86070ca203241b68147041a02244a889ab13be0fbc0d3872e841b135c20e8e9506be3b7a0a3c3cf13a2253c4d488a5013a3d7c2b08d5d1ab6051c2cf908a8417002c5b4896312ce25a433185890459082608381ce8357002c0af863b03d608240bb8349061e11b432b8607079e032446388e706da4ba40a782c7026e286404181ab21161a64418887310161b640fb891f1ce9082600587f123c64ba40378069117e27b20f6c09d09ae35da0f5ca0d10fa275c4188d771ad621dc2518ed883b3485c9ab85ab0af20e3a0e7ca0d0397275c0e4c18312e5070e08381c1038627244ad89b70c5217fc26d41c38ba21a641fa8964838328344ac89c713ae180c49641b593ce145c4f941ab92b627f44db809d1a8235146bb8d7303561c6a0d0c169063d065e1f980a18d7202820c0c9b5141e24d44f2414b910a4a62043c0870215028630e882c810f03ec135808701f6144c00288a511421c8c050896702ca0436002899481f3279480b89c6814302841ef812f01f1042e3d8872281f3002c10d82d30f8241141a4859301f2070c0ce8920813f213404f823481431b1c64b82d3055a41141aa80a10baa21a42c9819d0acd03ee3838722815326744e9887b12dd027e3218414812f4bd49aa828f093902264c089ab1152273404b89de810f144c04380891f56124c26684cb0d920f742dd8b310e4d022604385130dd61c8c04f805301f6043489280890c6e100c5538459046e411454a800b1f561bac15489190d0e32e417f40898016144c04f858909fe02241a3810b051e02a2086c00b0b6620bc36182cc811303a4147810b040e191c08a80891146188c08640fb8fbe449449e882f036902a61038dd4810f144c375808709261c8c10c83df07ba02a416981810e2e03ec00584930a12102420385ed1f061bac36685c70f121b3c93280250296156c1ee8a35077506063cd86d3267e16ba054c00b0a26086c2898349068a02a464b414b8b2621042d94115936a11844e3410d91fa25a44b1822d12e5042e50389e31412275411689b2820f1adc35f89e481e7268450689d710f625ca043c7230a2603cc083800b00a61bac36382a512760b7427c84fb083e021c38b819d00c5021e00586eb010e08f418d410781e603943918513068e44942d9893d105e1b0c319879b00161bac152893b041a13e432f823b1212161a07dc00b05ea040c2c985530f7503ce391809f8e0e1624002809e81cb144c072800b0e4613fc64b872281cb1c8c16987230a2603941a440a9843e1bac27e832702da1e6c2d9812910c6184405487130142156c567825481cb1b1c82282ad06aa325c2ea863310d205b40948201151602a414a81a28157002c3e040a1801613ec46b4089939211844db408780161bac2e680871f8202248808a430d4d027e4b389d913aa09744bf4089801608f42e6407b88e20ffa03bc62b1271018e3438106809f143c49f404d8d32245201fc68106e500f628885b0805b0f1c1d6400b801601ec1be85e50bae150c2a2802d1a0a01dc01e81a120a611ec5498062807b01ec01e800b009a2f6c01f804f001600f4354807b06fa15046628af305a24b244828b2c807f002c67b803d00f6307c251803f009f103c2998cec809b00f42b5804d009d00b6005807b06fa01dc04481a1005901de298803c805b150c2a085b30c76002c03d8cf7079a01345ed808919da103c069846f0fde002c2a185410b66013403d8cf7079a00f40168077242a1aa407d8c3522a6331457982d1196a07c463d4077801633dc03d8c1f158e128c0a18076811314cc01e40778a8615042d98721162e2c5458c8b1b0d3617ec3798875106a01dc1d183b50e3e0c8203bc00b19ee00f403d8ce506d60b0c257858f11a10136005933517ee00e467b803d0ad6307c0a1807b09461f44626919104520f3431d8189005a331408582491942013463d871f03de0c8427180f3050e1adc15d86a4807b00f439080890a5a1a143478077009d022601e800b00f60df40d085430a821c842d98ced19fe341404f840f17b64cd45fb88e1087e0c742a0854316aa2d642c88b56807b00f42968088813f150c2a0857116562c3c5994089801601ec1be81a1007a150c2a28c650296022404f83db0776238499a839b260e1f1a04fc00b19fe1794682807b19da17742eb8ce508a60dac21d809f0c76198c1d4856f14ee322a04fc00b19da10ec682807b06fa068426a85410a86110404f85710b2a0e245ac84bb16a9027e03d836b0a82281c1d4858d16ad022600585410a86082c1f48ca1264e2b3201fc5410a864b4a01ec03d0e3e0c8431d800b00f600b41be85e50d1e319467b814b079a051c04492cd08ee19842808cff1a0a0f9c4008ca111722e0467292af06ba) (ReplayFast.packedGroup 6 0x82630f85f707e21b841508f770cda1adc409881f12b208444b941fb93ae25fc4a7875512cd07b603582030b4105ee228817b0b8907ae2788a4d14a105ee25984b102f626c20a3d217028d01a6249847708fe1b3493284cd077604bc03441d980fe26fa00dc5270035075e0b489a28017002c22d41d580160de20e7c00b11fd070e00588428383002c21441b780160b2a0d5c00b03f506a6005821a80cf002c033419d80161e3a0cac00b0b69030600580c082ef002c54f415180163ac209bc00b16d104ce00582928217002c2de41058016112207ec00b098903960058f8a81b7002c8cd40d980160c02064c00b1495031e0058fc0816f002c2f740a980161a52034c1510901012e28c870e8037006c285804b00d21c1c00289ce80d3012c03480718e0e09aa034c04b003601c436386e30e0e102c38f8479021a042c3bc887510e621b40b485f50d3220d440c880b101a3e64191831f03aa0d2c29d861d00da01a435c82990922215a043c169132501c6363870706aa0ab438f879b08f221cc405810b0ef20d9434c806c8097006c285808713e6021c190804b00361c8c03880a9015d01c603880af941a022604489c90e62146433b40a9815221fc81687b3134605a41a7831e815345244d181d7140902264ec863f1391021e00d850b0642021c4f886b70a160222047c131089d021e1908087011e028634c91930d6e2b0404fc6d112c9023e42289c68113273c0c1896a810f012c190801b011221fc3969185010d02268a4872300e206a40544087a29203f2039c053054e1bba038c00b0c6242cc30486ed1b2a11947b9857306f6189c2ac866280db1ebc0db40698b2212ec050819b0c8a036494b404b8036142c3918321009627cc31d840b141a276408388c9118a279c0da848909ae1a7453c80db1ea23ad442e86d68097012c047810707ea25aa025c10715f21a6433c8a548037021c289801b0e0e01a40a3839900da0f8c64b804b00e2027c1a28ba114ae0f0437c86d50ef101c61a380ae8097144c0a3839900e21ba4363800b00960332034c0870a261c7c00d934109fa13ec55380c900d2485c1cc806d00e20f8c8ed90d101e6031c09b822700e6027c1a28ba10fe208d45128a71130e214c5394073868e01cc08540698016006c04385130e3e13f427d9341043203940ca80890d8e0b4c82282ad064a21a419583490baa06740998255084e01ac03488ff020a02da099d18120b203cc12640898e2e0224197855f0b25032600583250199022600586e90e2a0cb2043c08700364d04289837d04d62764044813313cd022650681bf0fea1fec7b08867202e1e4c4e484030166114c31a888c810f021c00d93410a260df4391832101660224439886d0fee3d8409980c9020e05dc31490170d42265a043c01b2682144c1be80870642041c39180b301921a64044887307ea1fdc0bb85d10a3625a20bbc9bb037e26f2043c00b010d059e112841e813f027c90b901f073d027e1b8844a80e74d5490b839900da01cc1f18297013d051e00e8023080e1a9a066c11d023e008406641338d9a4992079c10321e2499409940cd80e20e62043c8330f81006e00d871f010d02268c2916522e62c6200dc00b0036021c2898321011228344ec80cd1346086c250898c819b002c50686b713b226dc24980cd139218a438688831102424441a87a7101603cc50286c9099a16f47d5814681e7002c34e8493107227f4303821b0d9a263425c8307022616240b382c0819b002c4db86eb080618c47c18a1d080203341498091140a256c2f7809d0c0e19444fe83890b1a35b2044c00b0a26006c1908493010e022435b8699230a21b47b08f9907ea03cc0bb86c9099a06ac10d8961069e1a843848a9c8357002c7d586c9092616f40a3c151025e0c540a341778d321adc1fa918510da3d84439880b10ea20d40bb81ab133a13cc4e141aba30a21b47b081a9921640e20bbc96f20720d2c00586250926086c36687c1055a499426684b90b260e8c09785890c0e15d42b381d312660bea079c49311d63e0c200808b152e002c7c1863108061bac04885ef0c0e2ab2044c00b0926086c366812d099a04bc0448a0302a20c54079814780160ec410d87c1055a164c45786070b56159c486828910c23bba07eca0301131af40e7401b803602241908107019203f44f3869914a903f608386e1019203f44e489b713b2405c28d848709ae220467c8f4105720e244c6912513f903f634c918507ea21b47b0901712c9032650689d715a603e2044c00b0036021c28986eb0642041c044814701fa032405684090c9e1424340879702ee146c4dd89c9134e1bc44e0417783860c8207ec9bd12a226ac4f386290c021a643888b6d132e0d2c3d540c981fa146c4dd89c9019243ec4184147820e27944e3851b03810226083815f26aa02240a3895113ce06a44b4414781fa146c4dd89c9028b060c4b240fd81fa17444ad89b703da276207ec94d137607b44d3408993ca271c28d81ea8037002c04385130dd618c447580b30112182c149801b16d20b140b781d91f8d022600580870642144c47593350dd6022448c8687093603f41a3841f1f56047465c83571fa503f600581070c62100c37587ab0ee617bc2f88607039e03f44ad89b713ce082c4ec40fd8696041c34c8831122e2db443a88730b92))))) (q (q (q (ReplayFast.packedGroup 6 0x4c00a81710c8205ee4558045008e005400980430a5246ac290850d02e223d40bd41bd8e3a01160de8045111d06f6465803700b6017402c805f037a4cc430f88ad1042227c238889b0fb207944554045806e232c22f80451136229c3518598808b06f400b80450082142c96a806104e6016c02e805900be4cc445586bf006e187c46585f508be19241138849011a1cb4238889b147e229a0dec8cb006e117c24c88b50c3a17d4461859124ce4c6201bc0ad1179005e00b8015002605bc193852d03d5005e02d8059031e149c47a8013066236b402c81bd1f5e11ac00b822d015a00dc45e889511960594447422d846a016c00a8237023208b211bc0ad117a0164009805d08323ea414b888b050228ea11ac0ad00b60054009811b037a22f41168331014e2ac413e888e845b1c0c0de41eb808e010c26581eb115506f620f865b08464ab200bc45f015a016c02c801500ba08b408d8893002e06f411a8296837b06f411ac5270ee1005e05688bd11961a242fa88751032005c44741bd815a22f402c80131f52222c14081bc845b02b445e8059002601740748fa911160a5c1408527147502b6056871f045a016c02c805d00be4cc444786650306229a116c721119508ae1e8908a844f187c31041e58a5a0792112c27d09d1088e24f8f4682d71c2c423854c81ab011c02080431c6e10fc6c040b788aa227a056c047008a18bc8db40919f0605b40b584030dd618c430380b70122088c1d980ad0eda035210bc9d713aa259c52989d084030f4c3384007a2d240dc10086c90c6a09b48c78007092e139c46f4081a2d240dc10081e5025e11d404041d99c463be42598ef4816309f42fa86e50c46085c1a682250de6199c33581d9120602c43db8819103e005c1f69012844b085c31186e510ea21b43cc88191f3209bc00b838d0162117c91442218c3e17e414082130e16170442385be843b103c3c54185869e27c44f786b72012220443f88870f4e1ecc39981c712a61064466898306c60a6c34f82bf21b505a60b48185138e271435b861f23ae1bdc109897d08322532108c4bf00cd075610881d484370d2c88841c7869e071a07ec0fd09a108668428126841b0f44908420b8966049a00ec01d06ea2402104c21104ee23e20fdc8a704c222b20f2c043217907661a6848d120507562fc828102c71e3440c8162838f1704140877b106d069e00d8534819b03345054197860a287a0c0c6bf2092145c247879e82cf0c1c50f41638756052e0d386ae827f04fc5878aa90b2e2aaa09fcaa514da2a8a08ac221043903364f1851713dd01fe3d681d90f5a01fc28b89bc818f182c06340ad8d8a2a3c01240818c6a451c93183b70ba6125c362404b857221ca00dc01b0e3a006c390804a80a3408c94d8b608097006c04083210a1a05cc28886fb0dfe149c381804b135a26644f789cf13e210341a7869d094201444a9898313d644ec0e382a50b120b5c182838a8097012c4d9899f140e03344ea404b80960d3c0b483571cb9012e30f8991132a26843b5804b0d3a265c4c980ad07464d0453383af076e266c469899d02c63bf49418196819b49e41a786b70e621e44442933c815b132c22a8fab1ee6288204bd0772531020600d85110a1a020437f85270e06205c04b89ad043e225c4d489b3113226d4025869d015a0ad44bd8113060e372c6f78df1027e06341e893690b460a141a5838a815b087c6e9866f069645ac4d740979366252c4da82810bf21adc147896308e60d4442a86d51121020600d85110a1a0c8437d86ff0a4e1c0c9898081012e087c05682b513de273c4c189f102260c1c6f78df11bca118426b89bf13ba0ab40fd92a70cb102b610f8dd30cde0d2c4f789f122d627aa04bd313012e02b44e78a271305025e13389ef0432254a040c70326261bfc37d8097043e020450388b713aa22ec35b804b138a03344c482b502260c1c6fa8dcb181e37bc6f887870a2e1c6c14c89e303ca19640fd81cc819b2754074866f07de057c4fc81a70c5902061f8821f0c3e43bc0a58167022a1a740258181019a0ba441581d50ff205fc04040cd930a277c4e08307019a0e8c1db819713ed07562cb85fc83031adc10f814b056a1b9c0c0809503aa07ec4be8113060e303c3b2878702be45e20fdca670199075699a89bd130211540898307172a379431a901b03a90606510815f05be1cc4442929906960a1208ac21f056a06044c581131bde04540668a67268219d44fd4167843e0ad44eb897f114a22844e6869f060e04fc0b38519137603341d183b7032e274a0b3cf291e5e2af423185a314b5052e10f8dd301d219bc1f7834b02be069c0b382df0c5a1cc40a589fa82cf275c8b589d0819b087c37384551fa23dcc19b8fb70f39025e04b8a0713aa255c025809d019a0ab411240cd940e1adc45d8957116e35746ad8d390e360c3442a8970812f0fc4989861f21de025c0fd82090a32059c04e8281055a28e2056d36116c2033400e9023015a107a0b3c959128e25344a8811302ce1efc4aa4167a6264d845b08a67019a408c7e88166812f0fc430f90ef04ce025c10582090a32083410cc09d050228ca106c267129a254426583af26820edc53388d302c61582105c267129e273404e8413099635746ad8d271376299c1e8874509ea34ba04bc2a71f56170c0b382e7012d) (ReplayFast.packedGroup 6 0x7d40f88e55014a392a053c0d3014d02a609a8331029a383c6e28d3301e2056c42c802709860f44053c5331cd902961208aea80d701ac585409391f610b2048c97d022626ea019c0e30065020e0a6921a80e7340c67a83d503f24b0c29d85390daa07e41ea85a680b71b2c15880a880a31adc34f830705361e0415f86f6807b0f442598218804702346f9401d89121aaa00bc0170e42275200bc017067e2cbc04680230a92005c005801d0c2a0cfc3b88025843e2bb498981ed0399008e00b801d067e08a404684df0e822b245b98b710d060c1c07680d5012d007604080178e3a276c00e8017004618ec30686ad051e0ee404680c900a2297c51d86a91759008e5b880f512a9007600b89cf012225545b980f307e229d45b28b710d6e0a042fc808d09820d2c94c8891110616242ca881922d2285c5a04017822a187c2f989cf13ae1adc34d859707721ea492485551096212442387f310163d842a789070faa0f340a484dd10121ddc00b81f10c3e17cc2a485390dc603cc18383f1107e064c07a81b0802f0cf4153873480171444205800b003a186c00b807f1e61005e00e80170a5a11f48af86810cf6144426f861b01260204266812d0262196c019929b23b2433200bc40b06421444049801d0c36457c341869700ea135404091990046185426f84e5057a029427380170102187c005816f0cb605cc0198285104e040c1a581971535008e8cc84df001618ec30a89291226196c041929b039a0a5498a401d8816002c049801d007a0cfc28880810dce05cc011808300fe15fc11f80d9233201d2011c6cd025a0cc42e380a5049208fc06c81c100ea016c27284e7055e06940ee8016803b00f419f80930a2202042058321001618ec03986cd02e604b419885c7014a028c01284950662171c36686e70dfa02a400e82f11216209200ec4950046113c26984e70a5a06e400e4073807a0cfc04985110102102c005807300ea4664041c17300fe1902039c03d01261444040840b0642002c039807f0c8215fc7ce80a30492029c2108e71010621c429680cb031a062c77c8daf1eb238f41fb8f4504fa0a0c05a83cd0e55032e041912b0f8a39f47528d8b1c32250c74481ef079a032c05a813d0e5504be37e817680e700f419f8172807b0cfc049851101020c8437383fd0a021bf4527868712160d5c01e402580e60092049c5110c2a04bc1fe816b1436140419f853301260e0a097c1470a6214cc04086a90a22137c8af840b0642002c0b7812f00fe20a443f902d0332069c42f80f2834f03cc31f897c8333273c0c28ad715a2135c3ed412f8d0219ec1eb84c9025e49340c780a5086906160898df482df262c07989f104fe217a0a3c33f010205cc0c4851108160c84005814702de0614401878112c1061631d816912f105be31d81851331051e4f8897704fe39c2023c34f134100960518249004a28d431c400b8016051a01ec3c9216e028c02380a9093605bc412400b807a0c84373833f131e18541fc80a5001618d405180a7049214441d0863b0dfa06641cb90dd2002437c037818f02f50666288898f067e028c05386150dce0fe4052800b0c6a0d5c31d85b312163cec09f827d06a23baa01ec51109be00f20a3c081028e18540cc833f043e0ab419b8aed040a069c9898cb1011a1ca20d3c199067e18542924199828e0c144bd81db132105ee1ab838682d71e943a04147828e02044bd4147856e051c19f821f056a26a40898de5060e26d20a3c9b9136a264425089a882570b943b341158e3a276a07ac97f035e2742079c9a90a22032407980f5129e10644bf40f58a22184c110899481e7275c95b9299110e1ccc546827d12cd032631d80c9042d03b61a58351223e285206ac6b7050209cc4a789d112fe408418381988193144426f8291129e259c30f81d506a2220c94c89d6816f187c0b54081811a1062003c3b7000e02042654007876e001a058c5e30bb6038406440ad81e60162048c271011b149c295852300e901ee20b807a8027004c04840758026069a039c013022901a6009814680bf004c034401b8026006a02ec01300e5016e009812a80b3004c3d5404780261dba022c0130f09010e00987948083004c2344037802603b201ac0130d6500960098024802f004c03a40158e0e00d400b801517721c1c086870704d61b1c31b81de802f00545dc8637002e25bc50280b11339005e215870704d600543838017006b00144b34017977218dc13e80b11452268200ac9c912ca005c4e18015138d005e4b286c70f3618cc1aa81df132500563118a2e802700d438e8013002e22aa009c041008e004c22a889f0082011c0098455002e016c02c805d00be4cc40468013008e01044618015035a135c45340358082011c0098455002e016c02c805d00be00dc01a88ab113e232c998901710fe1cb407a4035802e010c01a88aa808701040238013016d00d601b8017006a126400980470082232c45a85f5074a08040218f4b08c2226c28581fa8087004c023804101aa12cc1114017808e010c2658015802a227c00980470082148c1004015921e004e0f2805b00b2063c0bd8045002e005400981bd015a05bc26086c0815b05ec02280ad00b2017c2828a1b090506f60bd804500b600540098171037a08dc08d41bd80b6017402c805f037a4cc445588ad0a2e)) (q (ReplayFast.packedGroup 6 0x7d41e88049010e1b34001807908164da401480271a45000e257885907a2020c01c84c911de1254054839908164da400192968153020c01c88db1ad21f5c8c6408780fe4ca48258399010d012629580ff175a14c442c936708aa1c147b88079010e0dbc024408787a2020c01c88db231a422c3a3827d017501e642c83d1010600e4257934111b635a452d821d016100de08f8036801f14ac29880eb01ba01ac9b3815300e620740074073864e0d5a007cf03080a031405f800f0c76261c7708f271b3e3cb40fa80390455003e05f80c50e46137c007893d03a201cc1ce80b500f200e41e781f325c500560c780eb01ba03149b3806b0082029c7ef85310a561c7438f80a902a6101406080bf002a18f47988ee11abe3c9c6cf8f2d130e07d401c843f07a208749b4857b1e3900560a985310a564d9c035871d0e3e0304202879b010e0054064c43707760802043ca491df10056298852b0e3e4d9c035871d02a603043cd85bb00e602fc00a40739aa235d46bd87eb150d005603980151b5101ce38f80cb002a012e1ac8d98802b009c38f871d0e0e00e4039874b0ef2021c1358479019200544c484870d761b7c02540cb9e761e8c41e8eea81931d2c3bc84d7010d030678b8deb1e2636746ab8f151da63c0c21f814307a218f43cd8f090b76099478c897312e2168c05c40a98e3a14ac9b3806b0082047c64b80a8817f05240a08e06816b36ac6bf8da31b1a067c6d840b18946348a054c345072901260248398814f01ac18a408f8136033201dc1b51421007e01d88b08033006400f86cd011d0276507827f13e1021e4bf830713ad020e000861680cf1a6c27740578562007c08188e280930fe422b4037800223b2017c175036d00b60008c4f005e249466386dd18ce1bb4373804920e200b2017c53317f2340437585e90bbe1bb422c8cef087e021c4df402d8592280465140019ee6020c3ba802f0106391c11c802d0592396c0008fad06be28ea000c037005e020c11c802d0592396c1688e4b03e2391c6278fab000239bc033835f1caa037c0fe86cb260900de0178083047200b41648e5b05a2392c15b8d331c8e033c6278fab1c1e04e401d80271c9a06440548e6f02ae019c053843700ae39b42268e711cd612dc94881271ce61d8401b80c080af015c1e283cb1cd639a425f80b480af07c4067802700ae08cc3e4809d08cd029e7078e47019e04e48378e6d014e0f141e58e6b1cd212fc87c40a99c1e39340f88d331c8e033c09c8001015241bc73640a987a2029e2568fad1ca900066998e47019e383c09c803b004e10dc0008e6b089a39b473880d3041500b60418aa10106047404180ef005e34cc72380cf1f56009c0169199010500b67388e0f1c8e04e401d8e6f096600c43af87630a6a1f343de80e1078602fc73584cb086e11dc23883c709c226044d5802d0a3e278c82885910d720c2434f86250bee0a0c924402f8106032c11c8af301962ec449280a9010602c42ec8fab014e03dc09d802f1f5a28ec06881f520de288c06485350356019c28380d5095e12fc2bf80d7087604941e28fa10ebd035603f857e805f032c041892501623eac2ec85d5005e035429a821108a500be04180cb124a2ec40588fab014e04ec06c8437007617c411c802f144614d407187010e4618ec32b86070ca228ec068836d03ea0d7c751908a81c7055c2ed85d507c2284c222402f8106032c7d580d90a0a10dc05380f701520d2c087845f089a11dc23880d70afe12dc4d589e913ba04944f184ed0ebe1d8c3ee87cd074e10443f187e10fee3d8494c84e1005e273206cc4370196029c07b89250152020c38380c90afe113406b84b7172e049206bceab02fa35ba06ac44d20cd030694a8a3a816302c406589250152020c83780c1019314d438a80668183032c49280b120de020c2bf85350356019c28186cd00fd02c60658925018202c429a40c18196249404180670d9a030404140b181620412060c1571252213c08c40b582ae4d6a054c0831f56032405a80830196110c060875701aa2ec4054835b1a7d03560ff91ba818302d4064808301820b240ae40c1816a032406589250886030451d8359176103060fe8269048e0302054c083016a03240658bb10152029c07b81230eb204ec01d820d1446038406a81fd099d03560658386815307c40fa80a905b628ea069c3d10ebe1d64828820d01ae34fa064c0830eea08e205ac0830eea020c069823905922ec416880a903e202d415b8fab014e03dc064812306220d6c3b081110f061ddc0f3930302f215b42a4865d1d71034e0418f9d01a6055417c40d381063e7408d884f20360be2065c775010503260418d6502fa1dd474f40b5956639fa054ce7b02fa350a053cd2902fa385a052c1d713e5024e08b925081070cc404180a701ba024c6918dbd004e03dc1ca853110b20f940c78fb50c9614cc40380ff0966034c1e884c303e207d46eb80a51759024e053817f0662020c69480a901ba14c442c814326ce14cc40380ff007a128c6b48093268102a6053817f1ade0cc4298885916ba1d7c3b187dd0f9a21640bf8d6f096a04841e3814306624d9c29984dd100e132c07f84a308760bdc6b489bd06d2098c1cc40a7866203740c783311a6603240ac864b072a029c05a80a881930cc40ad8859029a383c2598e70816b) (ReplayFast.packedGroup 6 0x2344ac8221134220ec00789f1094e0df496a810713ca262c14085f90c3e00b44e380f90a36220c11390910f1a206422f8f79009e27ec04a8a5d0d5d00b6309883b131e0bb4016402f806e283431d808d003a283c205802f12b221f4140840d0f86268419e8a5f051e3542017c037141a00745078039011a187c040803d1316007c02389f1200e1ad4083812d1ff6124c7ed840913ae00bc08986fd004500e601b8a0d110621fc3d98039010200f44c589a1263625ca01cc8190f1a17dc2058037141a023400e8a0f0c3e256443e8039050227ec117814b0f8500f6040833f043e262c15a89d70226008a01cc8190f1a00e4205801d141e187c4ac887d050240741178aef0a96166a01cc01d141e1f847b08039020e173a01cc037141a007450787e11ec21f9c4288039138e2a644b940398d9a299400389f11406007c81c834b0086011a01bc63b003a061a000d0d9000100ce34982af02120112018c6cd032900a628285352502131a00ec029003a1c1c002896700662294450816480531c74038401d8e0e0434006c00d060a093438e86c706aa0234374801d00622ae402c931f038600a2018c3550f360d54363800d060a093432a871d011a007464b917100de45ba00ec655049a1ed40988fab05661e6c8228c9705a647642ab81c50baa19a40fe825504a1003600e82a706aa374c029800d0f3614c429983170e3e023438e87070d8e2ee48228c9705a600e414785d505de480c202936700d616ec018824d11c60b1c94d8243000a26a446a86530772026a018c4050776014c0a680ad22de40d403080c9027e29f453d8a6f07262a0a00ec00d0e3e1c748228c9705a617540358ee715c60d242ab824d0caa00740d1400d8062325c9738c9706aa00340468a371e0629841c340338e3e1ec2006c03100660d547ad85e30baa1e6c64b82ad0d8e023400687b5029e10cc014c07508be00a2006c05720362e840b8929b010a238c1c092ab001900ce01882d30e3a0d22018c031006600dc1aa8dd30e3e023410a828f007a3b8416481ba807b1e6c9279355059e14d40e78129007e233a01bc033006e093201ccbb921b100de153855080670d543cd8355038a2eec7eb82c70ca900c61aa91391ba61c7c046828f042a2ac41648ed280531c1c002871f0e3a09ac3bc89d512ce1a643118224803b040c019858e801f003c390801c8043267c25089d4803b007c007851100420e841be80290d6e00c44b886d111021fdc00e89d48063003c010801f0a22263c1d0837d00520c1c383800b040e0a3c04b835105da21bc6f040298d6e1c1c4c4861f0016251c14087a9130a257c26f86d103aa220a010c01f001e1444390840b004225f44c48519095621fc81681a68043007c0b480210a3212ac43f902d0c7e2654275801680431c1c4e2800b129a1d544b2400f803e003c044800f0142007a007c01f001e00842d487fd12d1008600f86b70e0e26344f3830709ee268c39183f90c62031c4ba885512b5003e238801f0d6e4524010898d140a0c1c34f862501f618c41c290b30c120e8c83585890b1a003c4fe4021803e46143fe895f10f21ccc439880b08e21adc7b484d500ea06240018ee709b205341a58020803f007c50689d70b52279442289c7000e19940e4401f811a262c27589d70912044c00f802902e62a444d080471b8a0a6c21e91990d52111c13f4029803e1c1c01487210016281a014c01f13ae12244c5870709d625640148095131e271c04e86292076204c40888190fee1aac1be8a85086a186450340299316275c08980291be60bb46af40298e0e00b497386a905da00a44c780d4805b25644c589d702261c845038281051e3782014c7d30dfa036a00fc98b13ae044c37384eb136a1c84503876b13ca1b3400f802712b221f414087c3025e208a013c6150ee20cfc1488024803f13ac54889a104b60b7a00ac08d0539003e3668663026e037c33e868d0aca158c101889d09ce097a004d2d50806142c307905308e210c41cb8f7300a9000e2958531002a063c06e936700d601040538fdf0312000c7ac80091e2e35e477c8daf02920f440fa81610eb2003c7ce811b1c7a03bc091400f8a563be44038f3100e62922001c52b0a6200540c780eb01ba03149b3806b0082029c7ef8003001e054c00f8df91e6e3c246d08f351aca3bac014814107a200e421f81f5017209f4845401f9fbe029c9b3806b0082063c06280dd01d60054298852b0006003c0a9801f095e008408190f1005a012c01688f3017e009c1ac8d50804f10fc01c8175004e4cec3a4874d0e8e0dfc3de851d09d605cc94d91d902e23dfc19482fb06b23bd477d820d0aee22240a8824b00c900b66f58f131b3a355c78a8ed3087e0f440a182651e064cec05c8749111207dc0f4880500ca092c78c8ec909ba068c2ae8ed080431b348d682fc803f45c400f80211bd63c4c6ce8d571e2a389c21f933b01e212cc7c98030804302fc1ac88f303b2388c77a8de11302044c01e401f803e37e47188f371e123cd44958eeb005203c425983d103ea434a007c02d006e012403c8455001e3e7408d810100420ef41c8805a80f301fc02c811f0b96242c48d4049801e3e74049400f8afa192a001c52b0a6200540c780eb01ba03149b3806b0082029c7ef800f006e047c325885901062eb407f80bf0072))) (q (q (ReplayFast.packedGroup 6 0x1140c083a300550106020803f0032011c35b8ac50091010600c80490c56013c02380030fda011201ac62b009100b602980448007000c0164015802a00b2013c027005900be3e7802c80570e140164029816600b2013c0290a0a022c47540258a32203a011c50b001201ea010c15f011a1412007c00f008d007e1d2801680330074020400f801e283c08381ca801f00045074003803a0c84001808d0a0a3e1c0b680288007005c314800f0352124c366804d0002000c024803900320d4426a8166801f18ec00f800f009d007e00f8017202e22043ff851b0086135c3e783d90079007e31d800e80370e9414f8042802f00744e589bb138e1adc0a2804a8003000400880010027124c0d492d50dd61b34493802b00d2000c011808d005a3f6c00b8ffb1f0e030c00c85e1012206747b980e70f9613940f180c92036009a000c6cd000e06a424980ab00061a5c37a886d1ec200b4017801909ca14b404680131fb63fec9948001006a006c33280c9013d006e2d582a28033006c012400f820e003c4ea818312e1003e00f81070ba200640078006803f001c0838707062e023c00c851b001f003c43f872d0666459403081331375006608389cd030625a2007d017230a21dc3b4887310161fdc3688007001e40e41a5805902be259c0df841d06fa0d6c252896512c604cc7af805e801f405c8c2887310161fdc43a878d0fca1b440038967037e16dc04c841d0f260df408783050b1212944b7896512c6257c29f813300be18144784007801e1ff4003896b0b5225a2003c00f0d32004437a886d1ec21ff400f834b000e2594422896a800f0ab436680210d321bd4439880b000e014400c805788ee00b2028c6990c6225c4036896e8043017402840198d9a106c24b81030032042c219401f8d6e40e4803862912de001c4b2400f802227c400f82a70b522794422800f13ae271c00a86a322ca122400389b510ea21b4501860100420d847b09039041e086a008c01100ae02340b9803f0e0e0d3c1ab8e668023018c008899910f625aa008c01113421ff44b04063939e00444ca406180be00744ae405f928a256435b8183129d00a623b86310efe00a449480bc80771adc4398881221a4c62005c00b0075016e00590c080af002c05240558016075a029c00b015d0136005804c80a3002c155402d801600b2027c00b13cd012e00589c88093002c4ba404780162832022c00b13e5010e00589d88083002c508403f8016268a01ec00b140900e6005898c806f002c4db40338016256a018c00b13f900be00585928057002c1a240038006139c03e402780161a0c2c982ff0c0e0b542d581e1051623dc2b3402580ea4ca402f40218a7618943f4400b80160016002801d13b5005e7ed80330061002e0058721001f003c503400b805e0c1c390808d0072009c3a0868309be002c20c80370c2a1adc010803d0ee2087c0d982b5004a4c4c00b834b007e43344408887014619a43d3880b0e6605c436c86db0616107407783d5151a25c4089827b04f236d4160802b098500f60138039005e1c84046800b0832008418b821f056a026c0c289d4805f1c8404680270832002c4c440278e4200bc4ab800b803a00e4046800b069e0c5c1ab8f1a8017023401c803d0e821a0c30a841909be00740058041043e06cc1a5802722d64a6429288831032010c52c8ac315322afa021d299110e1ccc546827d12d901064cd8a5312c100f6046803909be00bc4aa8a53128900e6017808d0e0200e4040883b129200e43908081005e255c00e80390e420234380883b01020a3c1ab834f040e3baa01cc03d004200f401c890b060e187c94c8097110209f43d3805112c100e601e8043008200e44c24043869e25e2020c041003a002c01e87010dfa023494c8883110221fc3fb880b205a1ecc4bc897b095206844c1804312fa3e1c4bf82311301010e2fb843912bd01061a1803d8dfa00bc390808d0e5200f41a88944807b255c4a38307012e09f44a240378d361a7c56f402f84521adc390808d003a00bc01b828f12e221542ce8305031205ea010c7210042262201bc02f0e42023401b8971007a1d544c4403d855a08a435b827110760cf426085d50be2184c01e803f110614543c6858900822ccc18c8aa880831b2c2c18581025500fe35b86d112e100f61148aa3174a01dc36581d30b02161c2c1934b05ad00de156802f04521adc390808d0c4a0a3c518827110760cf426085f10c260d2c80388830f1a15b42d98037161e04fc18c8b2a806f3b9428a8275154500be11486b7011a0a042fc803709be00bc19e803f06960d4401e85910336212c4058a8112bd00f626f833d055a1ab430f86b70dce257c4b783070d3e1b2c92480e50b124004944803d0b0900fe19e82810c3e4a6404b8883060e07544af402f811a00dc26f82810c3e242c94c8883005e07541098960807b03f40314037806e00f45298597016e258201ec0370bf20a0430f86b7007a2b5494c8891110621fc443859110321ecc399900508be071c3c685f9011a2bd44ce89610d9608245348095240500f6206899a806f1c840468037050208a4147833d1dc100de01b81af0073294c4af4037930a1d544b6402f8bf2058a016c01d0e45003e01b8a0d005e26d431d808d003a002c4ac8281148e00dc506802f136a184c00e800b141e) (ReplayFast.packedGroup 3 0x5a00dc013007200240d480450092220c3c680190632014c00ac015006d004e0238049001600fc44387331102202c00c86b706a23da426a80130006015c0164013808e13640c480748017002c18b80110031002e00c8013001206a401c80470d6e002c37b4013862e004c18b8054802700240098044801700d400c4009803200d40278019008e002400b805b202e2204005803d005e010a005c019009e002400b901711021ffc02d801b008d002600480210081002600480370032013c3ec804480130024018804f008e007400c804309ae008c022800b20922204405802f00ce00f2004c009009e011c02184d70032)) (q (ReplayFast.packedGroup 2 0xe0068003001d002e005831700220012005c009003a003c046800b004e001400b86290d6e1a82005c00900020012004c0090032011c35b86d100910026005803f002600e4004815f01d2006c019400980920064005803f002600e41a8800900861b3408584850352011443f902d008e1adc01282df002a) (q (ReplayFast.packedGroup 1 0xc4d0801d134a02340048997132a19e44cc80050a36009c00b40058016002433c899900761ffc14f802f07462674014801e8007000c00480070009) (ReplayFast.packedGroup 0 0x1800b001200744d280010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30790 : (runProg 6 (evenMask 217) (s30790,get4 s30790 0) p30790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h111 h112 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30790 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R (R Z5047 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),Z6106,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),(R Z7154 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3883,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u32 Z1197 32),(R Z5264 u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2076 112),Z6406,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2933 121),(R Z7424 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4387,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1392 91),(R Z5556 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2342 u111 111),(R (R Z6692 u46 46) u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u128 Z3199 128),(R Z7692 u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4943 u15 15) u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1717,Z5794,Z1717,Z1717⟩,⟨Z2660,Z6910,Z2660,Z2660⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),(R Z5072 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R Z6156 u46 46),Z1963,Z1963⟩,⟨(R u53 Z2809 53),(R Z7228 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z257,(R (R (R Z4081 u15 15) u79 79) u106 106),Z257,Z257⟩,⟨(R u57 Z1254 57),(R Z5298 u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2140,(R Z6478 u46 46),Z2140,Z2140⟩,⟨(R u57 Z2951 57),(R Z7458 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,(R Z4566 u106 106),Z493,Z493⟩,⟨(R Z1471 u30 30),Z5678,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2491 112),Z6743,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R u128 (R u112 Z3304 112) 128),(R Z7749 u30 30),(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u106 106),(R Z5832 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2683,(R Z7005 u46 46),Z2683,Z2683⟩,Z3559⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,Z5168,Z1113,Z1113⟩,⟨Z1992,Z6250,Z1992,Z1992⟩,⟨Z2871,Z7295,Z2871,Z2871⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R (R (R Z4111 u15 15) u79 79) u124 124),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R Z1314 u30 30),Z5362,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2224,(R Z6546 u30 30),Z2224,Z2224⟩,⟨(R u57 Z3013 57),(R Z7542 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4691,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1544,(R Z5711 u106 106),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6790 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,(R Z7809 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z901,(R (R Z5006 u15 15) u79 79),Z901,Z901⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u53 Z2722 53),(R Z7058 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3860,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,(R Z5223 u87 87),Z1134,Z1134⟩,⟨Z2033,Z6326,Z2033,Z2033⟩,⟨(R u128 Z2905 128),(R Z7357 u30 30),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4178 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1368 91),(R Z5405 u124 124),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2267 u48 48),Z6630,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7648 u30 30) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z605 14),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5750 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2606,(R (R Z6845 u30 30) u111 111),Z2606,Z2606⟩,Z3428⟩,⟨⟨(R u91 Z958 91),(R (R Z5024 u15 15) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1859 68),Z6022,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R Z7114 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3730,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),(R (R Z5052 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z6121,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2782 117),(R (R Z7167 u46 46) u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4050 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1221,(R (R Z5273 u87 87) u106 106),Z1221,Z1221⟩,⟨(R u57 Z2089 57),Z6425,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),(R Z7431 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4406,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1409,(R Z5574 u124 124),Z1409,Z1409⟩,⟨(R Z2347 u111 111),Z6716,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3232 u64 64),(R Z7701 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4948 u15 15) u79 79),Z758,Z758⟩,⟨Z1729,(R Z5804 u124 124),Z1729,Z1729⟩,⟨Z2666,Z6940,Z2666,Z2666⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,Z5106,Z1076,Z1076⟩,⟨Z1969,Z6182,Z1969,Z1969⟩,⟨(R u53 Z2820 53),(R Z7245 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4087 u15 15) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5303 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),(R Z6494 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2955 57),Z7468,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4578 u106 106) u124 124),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1479,Z5693,Z1479,Z1479⟩,⟨(R u112 Z2495 112),(R Z6760 u46 46),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3321,(R (R Z7756 u30 30) u111 111),Z3321,Z3321⟩⟩,⟨⟨Z873,(R (R (R Z4992 u15 15) u79 79) u106 106),Z873,Z873⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨Z2691,(R Z7023 u46 46),Z2691,Z2691⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3827,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1119,Z5183,Z1119,Z1119⟩,⟨Z2007,Z6270,Z2007,Z2007⟩,⟨(R Z2883 u64 64),(R Z7304 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4115 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1326,(R Z5376 u106 106),Z1326,Z1326⟩,⟨(R Z2236 u111 111),(R (R Z6558 u30 30) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3039 121),(R Z7584 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4907 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5722 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2560,Z6818,Z2560,Z2560⟩,⟨Z3385,(R Z7819 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z911,(R (R Z5010 u15 15) u79 79),Z911,Z911⟩,⟨(R u4 Z1828 4),Z5974,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z7070,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3621⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3866,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1150,(R Z5229 u87 87),Z1150,Z1150⟩,⟨Z2053,(R Z6338 u111 111),Z2053,Z2053⟩,⟨(R u57 Z2917 57),(R Z7373 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4221 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1374 91),(R Z5412 u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6646,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7655,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z4928 u15 15) u79 79) u87 87),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1659,(R (R Z5758 u106 106) u124 124),Z1659,Z1659⟩,⟨Z2610,(R Z6859 u46 46),Z2610,Z2610⟩,Z3456⟩,⟨⟨(R u4 Z976 4),(R (R Z5028 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z6050,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),Z7122,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R (R Z5056 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),(R Z6130 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2786 117),(R Z7192 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4058 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1231 u87 87),(R (R Z5282 u87 87) u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u57 Z2100 57),(R Z6453 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),(R Z7441 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4491,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1418 u27 27),(R Z5585 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2388 112),Z6725,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3237,(R Z7709 u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4967 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,Z5809,Z1738,Z1738⟩,⟨Z2671,Z6966,Z2671,Z2671⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),Z5114,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1974,Z6210,Z1974,Z1974⟩,⟨(R u117 Z2835 117),(R Z7261 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z281,(R (R Z4098 u15 15) u79 79),Z281,Z281⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5309 u87 87),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2194,Z6510,Z2194,Z2194⟩,⟨(R u121 Z2981 121),Z7477,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4604,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1495,Z5697,Z1495,Z1495⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6774,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3337,(R (R (R Z7763 u30 30) u46 46) u111 111),Z3337,Z3337⟩⟩,⟨⟨Z885,(R (R Z4997 u15 15) u79 79),Z885,Z885⟩,⟨Z1799,(R Z5861 u124 124),Z1799,Z1799⟩,⟨Z2699,(R Z7032 u46 46),Z2699,Z2699⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3831,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1123,Z5192,Z1123,Z1123⟩,⟨Z2022,Z6286,Z2022,Z2022⟩,⟨(R u128 Z2896 128),Z7334,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4120 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1331,Z5382,Z1331,Z1331⟩,⟨(R Z2240 u111 111),Z6582,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3061,Z7638,Z3061,Z3061⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4912 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1562 32),(R Z5729 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2585,(R Z6825 u46 46),Z2585,Z2585⟩,⟨Z3413,(R Z7834 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z916,(R (R (R Z5015 u15 15) u79 79) u106 106),Z916,Z916⟩,⟨(R u4 Z1836 4),(R Z5990 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R Z7079 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3875,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1154,(R (R Z5248 u87 87) u106 106),Z1154,Z1154⟩,⟨(R u112 Z2058 112),Z6358,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2922 57),(R (R Z7392 u46 46) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4238 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),(R Z5416 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2318 u46 46),(R Z6662 u111 111),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7663 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4933 u15 15) u79 79) u87 87),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5776 u106 106) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z6870 u46 46),Z2634,Z2634⟩,Z3489⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z6077,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,(R Z7132 u30 30),Z2753,Z2753⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1039 53),(R Z5065 u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1954,Z6145,Z1954,Z1954⟩,⟨Z2805,(R Z7199 u111 111),Z2805,Z2805⟩⟩,⟨⟨(R u14 Z242 14),(R (R Z4075 u15 15) u79 79),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1235,(R Z5287 u87 87),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6459,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R (R Z7450 u30 30) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4511,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1459,(R (R Z5669 u106 106) u124 124),Z1459,Z1459⟩,⟨Z2415,Z6734,Z2415,Z2415⟩,⟨(R Z3263 u111 111),(R Z7728 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4971 u15 15) u79 79),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1760 u106 106),Z5823,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2678,(R Z6978 u46 46),Z2678,Z2678⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,Z5137,Z1105,Z1105⟩,⟨Z1981,(R Z6224 u111 111),Z1981,Z1981⟩,⟨(R Z2857 u87 87),(R Z7275 u111 111),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨Z304,(R (R Z4106 u15 15) u79 79),Z304,Z304⟩,⟨Z1291,Z5332,Z1291,Z1291⟩,⟨Z2210,(R Z6522 u111 111),Z2210,Z2210⟩,⟨(R u57 Z3001 57),(R Z7484 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4638 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,(R Z5702 u124 124),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6783 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,(R (R Z7791 u46 46) u111 111),Z3352,Z3352⟩⟩,⟨⟨Z894,(R (R Z5001 u15 15) u79 79),Z894,Z894⟩,⟨Z1813,(R Z5869 u124 124),Z1813,Z1813⟩,⟨(R Z2716 u124 124),Z7046,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3840,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1127,(R Z5202 u87 87),Z1127,Z1127⟩,⟨(R Z2027 u111 111),Z6306,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2901,(R Z7343 u30 30),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z353 4),Z4166,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1337,Z5392,Z1337,Z1337⟩,⟨Z2256,Z6610,Z2256,Z2256⟩,⟨(R Z3074 u64 64),(R Z7644 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1611 32),(R Z5740 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2600,(R Z6840 u30 30),Z2600,Z2600⟩,⟨Z3422,(R (R Z7843 u46 46) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5019 u15 15) u79 79) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),Z6010,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z7107,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3879,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1187 32),(R Z5257 u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2065 112),Z6377,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2929 57),Z7406,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4290,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1388 91),Z5536,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2326,(R Z6677 u111 111),Z2326,Z2326⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7682 u46 46) u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4938 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1703 65),(R (R Z5783 u106 106) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R (R Z6878 u46 46) u111 111),Z2647,Z2647⟩,Z3496⟩,⟨⟨(R u4 Z990 4),(R (R Z5043 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),(R Z6088 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),(R Z7141 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1911 117),Z6110,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2762 53),(R Z7159 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3884,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1200 32),(R Z5266 u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2079,(R Z6410 u30 30),Z2079,Z2079⟩,⟨(R u121 Z2934 121),Z7428,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4398,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1393 91),Z5560,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2344 u111 111),(R Z6693 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u128 Z3200 128),(R (R Z7693 u30 30) u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R (R Z4944 u15 15) u79 79),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1720,Z5795,Z1720,Z1720⟩,⟨Z2661,(R Z6913 u46 46),Z2661,Z2661⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z5087,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R Z6158 u111 111),Z1965,Z1965⟩,⟨(R u53 Z2810 53),(R Z7234 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z264,(R (R (R Z4082 u15 15) u79 79) u106 106),Z264,Z264⟩,⟨(R Z1256 u27 27),(R Z5299 u87 87),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2151,(R Z6480 u46 46),Z2151,Z2151⟩,⟨(R u57 Z2952 57),Z7462,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4573 u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1472 u30 30),Z5679,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z6744 u46 46),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),(R (R Z7750 u30 30) u46 46),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4977 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5836 u124 124),Z1765,Z1765⟩,⟨Z2684,(R Z7012 u46 46),Z2684,Z2684⟩,Z3560⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3809,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,Z5171,Z1114,Z1114⟩,⟨Z1995,(R Z6254 u30 30),Z1995,Z1995⟩,⟨Z2878,(R Z7297 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R (R (R Z4112 u15 15) u79 79) u124 124),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1316,Z5367,Z1316,Z1316⟩,⟨Z2225,(R Z6550 u30 30),Z2225,Z2225⟩,⟨(R u121 Z3036 121),(R Z7562 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4698 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5716 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6802 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,Z7810,Z3373,Z3373⟩⟩,⟨⟨Z903,(R (R Z5007 u15 15) u79 79),Z903,Z903⟩,⟨(R u4 Z1822 4),Z5962,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z7063,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3861,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,(R Z5224 u87 87),Z1135,Z1135⟩,⟨Z2046,Z6330,Z2046,Z2046⟩,⟨Z2908,(R (R Z7358 u30 30) u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z371 68),(R Z4199 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1369 91),Z5407,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2268 u48 48),Z6634,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7649 u30 30) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z606 14),(R (R (R Z4925 u15 15) u79 79) u87 87),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5751 u124 124),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2607,(R Z6846 u30 30),Z2607,Z2607⟩,Z3430⟩,⟨⟨(R Z966 u87 87),(R (R Z5025 u15 15) u79 79),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1860 68),Z6030,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R Z7115 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R (R Z5053 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z6122,Z1924,Z1924⟩,⟨(R u117 Z2783 117),(R Z7168 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4052 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1224,(R (R Z5275 u87 87) u106 106),Z1224,Z1224⟩,⟨(R u57 Z2091 57),(R Z6434 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2939 121),(R Z7434 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4410 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1410,Z5576,Z1410,Z1410⟩,⟨(R u112 Z2376 112),Z6719,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3233 u64 64),(R Z7702 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1734,Z5806,Z1734,Z1734⟩,⟨Z2667,(R Z6943 u111 111),Z2667,Z2667⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,Z5107,Z1082,Z1082⟩,⟨Z1971,(R Z6194 u30 30),Z1971,Z1971⟩,⟨(R u53 Z2821 53),(R Z7250 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z277,(R (R Z4088 u15 15) u79 79),Z277,Z277⟩,⟨(R u121 Z1271 121),(R (R Z5304 u87 87) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2161 u46 46),Z6502,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7470 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4582 u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1481,Z5694,Z1481,Z1481⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z6761 u111 111),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3327,(R Z7757 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z877,(R (R Z4993 u15 15) u79 79),Z877,Z877⟩,⟨Z1789,Z5858,Z1789,Z1789⟩,⟨Z2693,(R Z7027 u46 46),Z2693,Z2693⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1120,Z5188,Z1120,Z1120⟩,⟨Z2009,Z6274,Z2009,Z2009⟩,⟨(R Z2884 u64 64),(R Z7316 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4116 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1328,(R (R Z5379 u106 106) u124 124),Z1328,Z1328⟩,⟨(R Z2237 u111 111),(R Z6562 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7601 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4909 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,Z5723,Z1553,Z1553⟩,⟨Z2576,(R Z6819 u30 30),Z2576,Z2576⟩,⟨Z3386,(R Z7820 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z913,(R (R Z5011 u15 15) u79 79),Z913,Z913⟩,⟨(R u4 Z1831 4),Z5978,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z7072 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3868,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R Z5230 u87 87),Z1151,Z1151⟩,⟨(R Z2054 u48 48),Z6342,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2918 57),(R Z7379 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4223 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1375 91),Z5413,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2295,Z6654,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7656 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z644,(R (R (R Z4929 u15 15) u79 79) u87 87),Z644,Z644⟩,⟨(R u1 Z1663 1),(R (R Z5765 u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6860 u111 111),Z2611,Z2611⟩,Z3458⟩,⟨⟨(R u4 Z978 4),(R (R Z5030 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,Z6054,Z1865,Z1865⟩,⟨(R u117 Z2750 117),(R Z7124 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R Z5059 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),Z6134,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2787 117),Z7195,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4060 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5283 u87 87),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u121 Z2121 121),(R Z6454 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),(R Z7447 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4499,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u91 Z1423 91),Z5658,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6726,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u128 Z3242 128),(R Z7719 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4968 u15 15) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,(R Z5811 u124 124),Z1741,Z1741⟩,⟨Z2672,(R Z6967 u46 46),Z2672,Z2672⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1100 u30 30),Z5127,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1975,Z6214,Z1975,Z1975⟩,⟨(R u117 Z2843 117),(R Z7262 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z291,(R (R Z4103 u15 15) u79 79),Z291,Z291⟩,⟨(R u121 Z1279 121),(R (R Z5311 u87 87) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6514,Z2196,Z2196⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7479 u46 46),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4609 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1496,Z5698,Z1496,Z1496⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6775 u46 46),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3339,(R (R Z7764 u30 30) u46 46),Z3339,Z3339⟩⟩,⟨⟨Z887,(R (R Z4998 u15 15) u79 79),Z887,Z887⟩,⟨Z1802,Z5864,Z1802,Z1802⟩,⟨(R Z2713 u124 124),Z7038,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3832,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1124,(R Z5194 u87 87),Z1124,Z1124⟩,⟨(R Z2024 u111 111),Z6294,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2897,Z7337,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z347 4),(R Z4122 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1334,(R Z5387 u124 124),Z1334,Z1334⟩,⟨(R Z2241 u111 111),(R Z6590 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3062,(R Z7639 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4913 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1568,Z5730,Z1568,Z1568⟩,⟨Z2597,(R Z6826 u111 111),Z2597,Z2597⟩,⟨Z3415,Z7835,Z3415,Z3415⟩⟩,⟨⟨Z917,(R (R (R Z5016 u15 15) u79 79) u106 106),Z917,Z917⟩,⟨(R u4 Z1837 4),Z5998,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z7086,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3876,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,(R Z5253 u87 87),Z1182,Z1182⟩,⟨Z2059,(R Z6362 u30 30),Z2059,Z2059⟩,⟨(R u57 Z2926 57),(R Z7393 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4242 u87 87) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1384 91),Z5524,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2319 u46 46),Z6666,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7674 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R (R Z4934 u15 15) u79 79) u87 87) u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5778 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z6871 u111 111),Z2635,Z2635⟩,Z3491⟩,⟨⟨(R u4 Z986 4),(R (R Z5034 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z6078,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3753,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R Z5068 u87 87),Z1044,Z1044⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨Z2806,(R Z7212 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u14 Z243 14),(R (R Z4076 u15 15) u79 79),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u57 Z1242 57),(R Z5288 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6462,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z7451 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4514 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1461,(R Z5670 u106 106),Z1461,Z1461⟩,⟨Z2418,Z6736,Z2418,Z2418⟩,⟨(R u128 Z3292 128),(R (R Z7737 u30 30) u46 46),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z833,(R (R Z4973 u15 15) u79 79),Z833,Z833⟩,⟨Z1761,(R Z5825 u124 124),Z1761,Z1761⟩,⟨Z2679,Z6980,Z2679,Z2679⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3800,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,Z5147,Z1107,Z1107⟩,⟨Z1982,Z6234,Z1982,Z1982⟩,⟨Z2859,(R Z7280 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4107 u15 15) u79 79),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1302,Z5335,Z1302,Z1302⟩,⟨Z2212,Z6526,Z2212,Z2212⟩,⟨(R u57 Z3002 57),(R Z7502 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4678,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1531,Z5704,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6787,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,(R Z7792 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z895,(R (R (R Z5002 u15 15) u79 79) u106 106),Z895,Z895⟩,⟨Z1814,(R Z5870 u124 124),Z1814,Z1814⟩,⟨(R Z2717 u124 124),Z7048,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,(R Z5203 u87 87),Z1128,Z1128⟩,⟨(R Z2028 u111 111),(R Z6310 u30 30),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u128 Z2902 128),(R Z7349 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4167,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,Z5393,Z1338,Z1338⟩,⟨Z2258,(R Z6614 u46 46),Z2258,Z2258⟩,⟨(R Z3075 u64 64),(R Z7645 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4919 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1612 32),Z5742,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2601,(R Z6842 u30 30),Z2601,Z2601⟩,Z3424⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5020 u15 15) u79 79) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),(R Z6014 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z7108 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3880,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1190 32),(R (R Z5258 u87 87) u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 Z2070 112),(R Z6386 u46 46),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2930 121),(R Z7407 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4298,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1389 91),Z5537,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2328,(R Z6678 u111 111),Z2328,Z2328⟩,⟨(R u128 Z3196 128),(R Z7683 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4940 u15 15) u79 79),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1706,(R (R Z5786 u106 106) u124 124),Z1706,Z1706⟩,⟨Z2648,(R Z6879 u46 46),Z2648,Z2648⟩,Z3498⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z6090 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),(R Z7142 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R (R Z5049 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z6114,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),(R Z7160 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3885,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1202 32),(R Z5267 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z7429,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4401,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z5561,Z1394,Z1394⟩,⟨(R Z2345 u111 111),(R Z6694 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3209,(R (R Z7694 u30 30) u111 111),Z3209,Z3209⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R Z4946 u15 15) u79 79),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1723,Z5802,Z1723,Z1723⟩,⟨Z2663,(R Z6914 u111 111),Z2663,Z2663⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z5103,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z6162,Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R Z7235 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z270,(R (R (R Z4083 u15 15) u79 79) u106 106),Z270,Z270⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5300 u87 87) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2157 u46 46),Z6486,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2953 57),(R Z7465 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4574 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1473,Z5682,Z1473,Z1473⟩,⟨(R u112 Z2493 112),(R Z6745 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3317,(R (R Z7751 u30 30) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z859,(R (R Z4978 u15 15) u79 79),Z859,Z859⟩,⟨Z1782,Z5853,Z1782,Z1782⟩,⟨Z2689,Z7017,Z2689,Z2689⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,Z5179,Z1116,Z1116⟩,⟨Z2000,Z6262,Z2000,Z2000⟩,⟨(R Z2880 u64 64),Z7302,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z334,(R (R Z4113 u15 15) u79 79),Z334,Z334⟩,⟨Z1319,Z5369,Z1319,Z1319⟩,⟨Z2230,(R (R Z6554 u30 30) u46 46),Z2230,Z2230⟩,⟨(R u121 Z3037 121),(R Z7568 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4904 u15 15) u79 79) u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5719,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6803 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R (R Z7812 u46 46) u111 111),Z3375,Z3375⟩⟩,⟨⟨Z905,(R (R Z5008 u15 15) u79 79),Z905,Z905⟩,⟨(R u4 Z1825 4),Z5966,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R Z7064 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3862,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,(R Z5226 u87 87),Z1137,Z1137⟩,⟨(R Z2051 u48 48),(R Z6334 u46 46),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2914 57),(R Z7360 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4206 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1372 91),(R Z5409 u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 Z2273 112),(R Z6638 u46 46),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7650 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z607 14),(R (R (R Z4926 u15 15) u79 79) u87 87),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5755 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2608,(R Z6852 u46 46),Z2608,Z2608⟩,Z3451⟩,⟨⟨Z970,(R (R (R Z5026 u15 15) u79 79) u124 124),Z970,Z970⟩,⟨(R u68 Z1862 68),Z6034,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z7118 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,Z6126,Z1928,Z1928⟩,⟨(R u117 Z2784 117),Z7181,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4054 u15 15) u79 79) u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5280 u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u57 Z2093 57),Z6442,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2940 121),Z7439,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,Z4414,Z436,Z436⟩,⟨(R u32 Z1412 32),(R Z5578 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2377 112),Z6723,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3234 u64 64),Z7703,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R (R Z4950 u15 15) u79 79),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1735,Z5807,Z1735,Z1735⟩,⟨Z2668,(R Z6955 u46 46),Z2668,Z2668⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3782,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z5109,Z1088,Z1088⟩,⟨Z1972,Z6202,Z1972,Z1972⟩,⟨(R u53 Z2822 53),(R Z7252 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4092 u15 15) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5305 u87 87),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2162 u46 46),Z6506,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2977 121),(R Z7475 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z523,(R Z4586 u106 106),Z523,Z523⟩,⟨Z1485,(R Z5695 u124 124),Z1485,Z1485⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6767,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3331,(R (R Z7759 u30 30) u46 46),Z3331,Z3331⟩⟩,⟨⟨Z879,(R (R Z4994 u15 15) u79 79),Z879,Z879⟩,⟨Z1790,Z5859,Z1790,Z1790⟩,⟨Z2696,(R Z7028 u111 111),Z2696,Z2696⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1121,Z5189,Z1121,Z1121⟩,⟨Z2010,(R Z6278 u46 46),Z2010,Z2010⟩,⟨(R Z2885 u64 64),(R Z7328 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4118 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1329,(R Z5380 u106 106),Z1329,Z1329⟩,⟨(R Z2238 u111 111),Z6570,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7633 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4910 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1555 32),Z5724,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2581,Z6820,Z2581,Z2581⟩,⟨Z3390,(R Z7824 u111 111),Z3390,Z3390⟩⟩,⟨⟨Z914,(R (R (R Z5012 u15 15) u79 79) u106 106),Z914,Z914⟩,⟨(R u4 Z1833 4),Z5982,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),Z7077,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3873,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1152,(R Z5233 u87 87),Z1152,Z1152⟩,⟨(R Z2055 u48 48),Z6350,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2920 57),(R Z7384 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4230 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1376 91),Z5414,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2310,(R Z6658 u46 46),Z2310,Z2310⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7657 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z645,(R (R (R Z4931 u15 15) u79 79) u87 87),Z645,Z645⟩,⟨Z1680,(R Z5774 u106 106),Z1680,Z1680⟩,⟨Z2613,Z6861,Z2613,Z2613⟩,Z3483⟩,⟨⟨(R u4 Z980 4),(R (R Z5031 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z6062 u30 30),Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z7129 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1036 53),(R (R Z5063 u87 87) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1949 u46 46),Z6138,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2788 117),Z7197,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z228,(R (R Z4068 u15 15) u79 79),Z228,Z228⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5284 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u121 Z2123 121),(R Z6456 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),(R Z7448 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z464,(R Z4502 u124 124),Z464,Z464⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5666 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2412,(R Z6727 u46 46),Z2412,Z2412⟩,⟨(R u128 Z3244 128),(R Z7723 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1744,(R Z5815 u124 124),Z1744,Z1744⟩,⟨Z2673,(R Z6972 u30 30),Z2673,Z2673⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1101 u30 30),Z5134,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1976,(R Z6218 u46 46),Z1976,Z1976⟩,⟨(R u117 Z2844 117),(R Z7269 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4104 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1280 121),(R Z5312 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z6518 u46 46),Z2198,Z2198⟩,⟨Z2999,(R Z7480 u111 111),Z2999,Z2999⟩⟩,⟨⟨Z546,(R Z4610 u124 124),Z546,Z546⟩,⟨Z1497,(R Z5699 u124 124),Z1497,Z1497⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6776 u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3341,(R Z7783 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z888,(R (R (R Z4999 u15 15) u79 79) u124 124),Z888,Z888⟩,⟨Z1803,(R Z5866 u124 124),Z1803,Z1803⟩,⟨(R Z2714 u124 124),(R Z7043 u30 30),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,(R Z5199 u87 87),Z1125,Z1125⟩,⟨(R Z2025 u111 111),Z6298,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2898,(R Z7339 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z351 4),Z4134,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1335,Z5389,Z1335,Z1335⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨Z3072,(R Z7640 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4915 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1592 91),Z5738,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2598,(R Z6829 u30 30),Z2598,Z2598⟩,⟨Z3417,(R (R Z7837 u46 46) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5017 u15 15) u79 79) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),Z6002,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7087,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3877,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1184 32),(R Z5254 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2061 112),Z6370,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2927 57),Z7399,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4246 u87 87),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1386 91),Z5526,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2320 u46 46),(R Z6673 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7678 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4935 u15 15) u79 79) u87 87),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5779 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,(R Z6874 u46 46),Z2639,Z2639⟩,Z3493⟩,⟨⟨(R u4 Z987 4),(R (R Z5035 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z6082,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2755 53),(R (R Z7134 u30 30) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z5069 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,Z6150,Z1961,Z1961⟩,⟨(R u53 Z2807 53),Z7220,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z4078 u15 15) u79 79),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u57 Z1244 57),(R Z5290 u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2131 u106 106),Z6470,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2949 57),Z7456,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4520,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1469 u30 30),(R Z5671 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6738 u30 30),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R u128 (R u112 Z3293 112) 128),(R (R Z7744 u30 30) u46 46),(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4974 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z5827,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,(R Z6988 u46 46),Z2680,Z2680⟩,Z3553⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,Z5163,Z1108,Z1108⟩,⟨Z1984,Z6238,Z1984,Z1984⟩,⟨Z2865,(R (R Z7287 u46 46) u111 111),Z2865,Z2865⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4108 u15 15) u79 79),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1310 u30 30),Z5339,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2213,(R Z6538 u30 30),Z2213,Z2213⟩,⟨(R u57 Z3010 57),(R Z7508 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4679,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1533,(R Z5706 u124 124),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6788,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3355,Z7803,Z3355,Z3355⟩⟩,⟨⟨Z897,(R (R Z5003 u15 15) u79 79),Z897,Z897⟩,⟨Z1815,(R Z5872 u124 124),Z1815,Z1815⟩,⟨(R Z2718 u124 124),(R Z7049 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3858,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1130,(R Z5204 u87 87),Z1130,Z1130⟩,⟨(R Z2029 u111 111),Z6318,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u128 Z2903 128),(R Z7353 u30 30),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4174,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1339,Z5396,Z1339,Z1339⟩,⟨(R Z2264 u48 48),(R Z6618 u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3078 u64 64),(R Z7646 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4920 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1614 32),Z5743,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2602,(R Z6843 u30 30),Z2602,Z2602⟩,Z3425⟩,⟨⟨(R u91 Z945 91),(R (R Z5021 u15 15) u79 79),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1854 68),(R Z6016 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z7109,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3881,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1191 32),(R Z5262 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2071 112),Z6394,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2931 121),(R Z7408 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4302 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1390 91),Z5553,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2330,Z6682,Z2330,Z2330⟩,⟨(R u128 Z3197 128),(R Z7685 u111 111),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4941 u15 15) u79 79),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1712,(R (R Z5787 u106 106) u124 124),Z1712,Z1712⟩,⟨Z2649,Z6889,Z2649,Z2649⟩,Z3500⟩,⟨⟨(R u68 Z1002 68),(R (R Z5045 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z6094,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),Z7143,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z6118,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2780 117),(R Z7163 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3886,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1205,(R (R Z5272 u87 87) u106 106),Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z6422,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),(R Z7430 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4403,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1407 32),Z5572,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2346,Z6713,Z2346,Z2346⟩,⟨Z3211,Z7700,Z3211,Z3211⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z4947 u15 15) u79 79),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1726,Z5803,Z1726,Z1726⟩,⟨Z2665,(R Z6928 u46 46),Z2665,Z2665⟩,Z3521⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3776,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1070 u87 87),Z5104,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1968,Z6174,Z1968,Z1968⟩,⟨(R u53 Z2819 53),(R Z7244 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1268 121),(R Z5302 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2158 u46 46),Z6487,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2954 57),Z7466,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4575 u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1476,Z5686,Z1476,Z1476⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z6754 u30 30),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3319,(R (R Z7755 u30 30) u46 46),Z3319,Z3319⟩⟩,⟨⟨Z864,(R (R Z4991 u15 15) u79 79),Z864,Z864⟩,⟨Z1787,(R Z5854 u124 124),Z1787,Z1787⟩,⟨Z2690,(R Z7018 u46 46),Z2690,Z2690⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1117,Z5182,Z1117,Z1117⟩,⟨Z2004,Z6266,Z2004,Z2004⟩,⟨(R Z2881 u64 64),(R Z7303 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4114 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1325,Z5371,Z1325,Z1325⟩,⟨Z2235,(R (R Z6556 u30 30) u46 46),Z2235,Z2235⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7574 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4905 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5720,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6814 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,Z7818,Z3382,Z3382⟩⟩,⟨⟨Z908,(R (R (R Z5009 u15 15) u79 79) u124 124),Z908,Z908⟩,⟨(R u4 Z1827 4),Z5970,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R Z7065 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3863,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,(R Z5227 u87 87),Z1146,Z1146⟩,⟨(R Z2052 u48 48),(R Z6336 u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2916 57),(R Z7366 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4210 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1373 91),Z5410,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 Z2275 112),(R Z6642 u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7654,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z608 14),(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),(R u14 Z608 14),(R u14 Z608 14)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5756 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2609,Z6858,Z2609,Z2609⟩,Z3454⟩,⟨⟨(R u4 Z973 4),(R (R Z5027 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z6042,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),Z7119,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1023,Z1023⟩,⟨Z1937,(R Z6129 u30 30),Z1937,Z1937⟩,⟨(R u117 Z2785 117),(R Z7184 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4056 u15 15) u79 79) u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5281 u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u57 Z2095 57),Z6450,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),(R Z7440 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R Z4474 u106 106),Z440,Z440⟩,⟨(R u32 Z1413 32),(R Z5581 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2382,Z6724,Z2382,Z2382⟩,⟨(R Z3235 u64 64),(R Z7708 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4951 u15 15) u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1736,(R Z5808 u124 124),Z1736,Z1736⟩,⟨Z2670,Z6965,Z2670,Z2670⟩,Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3783,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1097 u30 30),Z5110,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1973,Z6206,Z1973,Z1973⟩,⟨(R u117 Z2833 117),(R (R Z7254 u30 30) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4097 u15 15) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5308 u87 87),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,Z6509,Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z7476 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4600,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1487,Z5696,Z1487,Z1487⟩,⟨(R u112 Z2498 112),(R Z6769 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3333,(R (R Z7760 u30 30) u111 111),Z3333,Z3333⟩⟩,⟨⟨Z882,(R (R Z4996 u15 15) u79 79),Z882,Z882⟩,⟨Z1796,(R Z5860 u124 124),Z1796,Z1796⟩,⟨Z2698,(R (R Z7031 u46 46) u111 111),Z2698,Z2698⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1122,(R Z5191 u124 124),Z1122,Z1122⟩,⟨Z2013,(R Z6280 u46 46),Z2013,Z2013⟩,⟨(R u128 Z2890 128),(R Z7333 u30 30),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4119 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1330,(R Z5381 u106 106),Z1330,Z1330⟩,⟨Z2239,Z6577,Z2239,Z2239⟩,⟨Z3060,Z7634,Z3060,Z3060⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1557 32),Z5727,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2582,Z6823,Z2582,Z2582⟩,⟨Z3412,(R (R Z7827 u46 46) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z915,(R (R (R Z5013 u15 15) u79 79) u106 106),Z915,Z915⟩,⟨(R u4 Z1834 4),Z5986,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),(R Z7078 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3874,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,(R Z5247 u87 87),Z1153,Z1153⟩,⟨(R Z2056 u48 48),Z6354,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7388 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z387,(R Z4234 u87 87),Z387,Z387⟩,⟨(R u91 Z1377 91),(R Z5415 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2316 u46 46),(R Z6660 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3158,Z7658,Z3158,Z3158⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4932 u15 15) u79 79) u87 87),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R Z5775 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z6865 u46 46),Z2623,Z2623⟩,Z3488⟩,⟨⟨(R u4 Z982 4),(R (R Z5032 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z6070,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),(R Z7131 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R Z5064 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1950 u46 46),Z6142,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2789 117),(R Z7198 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z237 14),(R (R Z4073 u15 15) u79 79),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R Z1234 u96 96),(R Z5286 u87 87),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2125 121),Z6457,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R (R Z7449 u30 30) u46 46),Z2946,Z2946⟩⟩,⟨⟨(R Z487 u78 78),Z4509,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1447,(R Z5667 u106 106),Z1447,Z1447⟩,⟨Z2413,(R Z6728 u111 111),Z2413,Z2413⟩,⟨(R u128 Z3246 128),(R (R Z7727 u46 46) u111 111),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4970 u15 15) u79 79),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1750,Z5816,Z1750,Z1750⟩,⟨Z2677,Z6973,Z2677,Z2677⟩,Z3539⟩⟩,⟨⟨⟨Z88,Z3795,Z88,Z88⟩,⟨(R Z1102 u30 30),(R Z5135 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1977,(R Z6222 u111 111),Z1977,Z1977⟩,⟨(R u117 Z2846 117),Z7272,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4105 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1288,Z5329,Z1288,Z1288⟩,⟨Z2207,(R Z6520 u46 46),Z2207,Z2207⟩,⟨(R u57 Z3000 57),(R (R Z7483 u46 46) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4612 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1498,Z5700,Z1498,Z1498⟩,⟨Z2507,Z6781,Z2507,Z2507⟩,⟨Z3351,(R Z7787 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z890,(R (R Z5000 u15 15) u79 79),Z890,Z890⟩,⟨Z1808,(R Z5867 u124 124),Z1808,Z1808⟩,⟨Z2715,Z7044,Z2715,Z2715⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,(R Z5200 u87 87),Z1126,Z1126⟩,⟨Z2026,Z6302,Z2026,Z2026⟩,⟨(R u128 Z2900 128),(R Z7340 u111 111),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4143,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1336,Z5391,Z1336,Z1336⟩,⟨Z2245,Z6606,Z2245,Z2245⟩,⟨(R Z3073 u64 64),(R Z7643 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4917 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5739,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2599,(R Z6835 u46 46),Z2599,Z2599⟩,⟨Z3420,(R Z7838 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z940,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z940,Z940⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R Z7091 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3642⟩⟩,⟨⟨⟨Z175,Z3878,Z175,Z175⟩,⟨Z1186,(R Z5256 u87 87),Z1186,Z1186⟩,⟨(R u112 Z2064 112),Z6374,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2928 57),Z7403,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4251 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1387 91),Z5527,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2321,(R Z6674 u46 46),Z2321,Z2321⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7679 u111 111),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4936 u15 15) u79 79) u87 87),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z5780 u106 106) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R Z6875 u111 111),Z2646,Z2646⟩,Z3495⟩,⟨⟨(R u4 Z989 4),(R (R Z5042 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),(R Z6086 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2756 53),(R Z7135 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R Z5071 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,(R Z6154 u46 46),Z1962,Z1962⟩,⟨(R u53 Z2808 53),(R Z7224 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z251,(R (R Z4080 u15 15) u79 79),Z251,Z251⟩,⟨(R u57 Z1253 57),(R Z5291 u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2138,(R Z6477 u46 46),Z2138,Z2138⟩,⟨(R u57 Z2950 57),(R Z7457 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4542 u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1470 u30 30),Z5675,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6740,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R u128 (R u112 Z3298 112) 128),(R Z7746 u30 30),(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4975 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),(R Z5829 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2681,(R (R Z6997 u30 30) u46 46),Z2681,Z2681⟩,Z3557⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,Z5164,Z1110,Z1110⟩,⟨Z1986,Z6246,Z1986,Z1986⟩,⟨Z2866,(R Z7290 u111 111),Z2866,Z2866⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4110 u15 15) u79 79) u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1311 u30 30),Z5357,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2223,(R Z6542 u30 30),Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z7518 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4682 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1535,(R Z5708 u106 106),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6789 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,Z7806,Z3357,Z3357⟩⟩,⟨⟨Z899,(R (R Z5004 u15 15) u79 79),Z899,Z899⟩,⟨Z1817,Z5954,Z1817,Z1817⟩,⟨(R u53 Z2721 53),Z7056,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3859,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1132,(R Z5207 u87 87),Z1132,Z1132⟩,⟨Z2030,Z6322,Z2030,Z2030⟩,⟨Z2904,(R Z7356 u30 30),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z366 68),Z4175,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1340,Z5404,Z1340,Z1340⟩,⟨Z2266,Z6622,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7647 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z599,(R (R (R Z4921 u15 15) u79 79) u87 87),Z599,Z599⟩,⟨(R u32 Z1623 32),(R Z5744 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2603,(R (R Z6844 u30 30) u46 46),Z2603,Z2603⟩,Z3427⟩,⟨⟨(R u91 Z952 91),(R (R Z5023 u15 15) u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1857 68),(R Z6018 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),Z7112,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3882,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1196 32),(R Z5263 u87 87),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u112 Z2073 112),Z6402,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2932 121),(R Z7419 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4379,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),Z5554,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2339,(R (R Z6690 u46 46) u111 111),Z2339,Z2339⟩,⟨(R u128 Z3198 128),(R Z7689 u30 30),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1714,(R Z5793 u124 124),Z1714,Z1714⟩,⟨Z2658,(R Z6897 u46 46),Z2658,Z2658⟩,Z3501⟩,⟨⟨(R u68 Z1004 68),(R (R Z5046 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6102,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),(R Z7148 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30790 ok30790)
