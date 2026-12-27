import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s30284 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424565) (lf 90119) (lf 90119)) (node (lf 122606218076311) (lf 102262635085882) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200551768223) (lf 7674566187574735667212) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500755045) (lf 7674701315354766327856) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1384601) (lf 3408231) (lf 1384601) (lf 1384601)) (node (lf 3825541157) (lf 138554572210288) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1153022669206519822) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 140750239793214) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 963869285364187188) (lf 14026940557) (lf 14026940557)) (node (lf 131403519221927) (lf 1022425977131155478) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794259) (lf 999887088273063958) (lf 1794259) (lf 1794259)) (lf 2007157)) (node (node (lf 12416458905) (lf 7895990176750040891422) (lf 12416458905) (lf 12416458905)) (node (lf 16577405079) (lf 140752723574840) (lf 16577405079) (lf 16577405079)) (node (lf 122610245001371) (lf 999900283083882528) (lf 122610245001371) (lf 122610245001371)) (lf 3162371))) (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 2214846481) (lf 1135026966555738188) (lf 2214846481) (lf 2214846481)) (node (lf 14161633475) (lf 1153035863212032012) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404841) (lf 1153049059767681072) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476885643) (lf 3506545) (lf 11476885643) (lf 11476885643)) (node (lf 3959808043) (lf 1022431474018287628) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 972855591012335630) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974385) (lf 140752388145222) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1035940073541779532) (lf 12013723795) (lf 12013723795)) (node (lf 7583703087) (lf 1022408385615937568) (lf 7583703087) (lf 7583703087)) (node (lf 118761350267028) (lf 1153025968278323222) (lf 118761350267028) (lf 118761350267028)) (lf 17114783975)) (node (node (lf 12550627467) (lf 1135026963468730398) (lf 12550627467) (lf 12550627467)) (node (lf 3825639449) (lf 1044959921273897028) (lf 3825639449) (lf 3825639449)) (node (lf 139652943790238) (lf 1153025968949411872) (lf 139652943790238) (lf 139652943790238)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 126451891093582) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369609413) (lf 7969669057857863204878) (lf 15369609413) (lf 15369609413)) (node (lf 614443) (lf 999917876880801848) (lf 614443) (lf 614443))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684976293) (lf 1022424877082640398) (lf 12684976293) (lf 12684976293)) (node (lf 1062962225558880396) (lf 1153009475469443092) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132506789224625)) (node (node (lf 12147957909) (lf 1035945571099918422) (lf 12147957909) (lf 12147957909)) (node (lf 12148170915) (lf 1022413883442593828) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 7010483408616565243930) (lf 122610110881943) (lf 122610110881943)) (lf 2089211)) (node (node (lf 12684796045) (lf 138550142681134) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029098) (lf 140752723771472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 122056528855072) (lf 1859747) (lf 1859747)) (lf 3293461))) (node (node (node (lf 598033) (lf 3473755) (lf 598033) (lf 598033)) (node (lf 10847144904496058220550) (lf 1135039062123348058) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 7969714093854136991758) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 118759873019992) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 86870479274014) (lf 1140973581) (lf 1140973581)) (node (lf 1062952877965000844) (lf 124807187431444) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 7583965201) (lf 140752387735572) (lf 7583965201) (lf 7583965201)) (lf 679987)) (node (node (lf 2214797335) (lf 138553901228134) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447589) (lf 1044959919260631078) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120901719) (lf 7010501426313609642016) (lf 8120901719) (lf 8120901719)) (lf 141304358756543)) (node (node (lf 34636696870927) (lf 138550545334324) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 7674485122781442850828) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798886) (lf 999900283486535718) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 105014031999119) (lf 1135032462905999418) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228259873) (lf 7231862344203410636812) (lf 4228259873) (lf 4228259873)) (node (lf 62129454243913) (lf 8560172052492199690288) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 7046897705) (lf 1022398488668962828) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 7674701296663068655630) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 999913479639531588) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 138550545801268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015105904783) (lf 124809469149206) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 7010555464011580047382) (lf 14430134467) (lf 14430134467)) (lf 16980549861)) (node (node (lf 1269787) (lf 1135006072747491358) (lf 1269787) (lf 1269787)) (node (lf 12819161239) (lf 124809066807384) (lf 12819161239) (lf 12819161239)) (node (lf 1126021967331803290) (lf 936852087324147744) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3293443))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 10805829785) (lf 1135032464113958988) (lf 10805829785) (lf 10805829785)) (node (lf 55530505183301) (lf 1153049057351761932) (lf 55530505183301) (lf 55530505183301)) (node (lf 1049465172316979368) (lf 1044938479991849016) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1206973497100812292) (lf 3473779) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1433771) (lf 1044959917515800588) (lf 1433771) (lf 1433771)) (node (lf 51132458639373) (lf 140747018567694) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510795824) (lf 122059750080592) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 138552155930629) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702697) (lf 1022421579755667488) (lf 11879702697) (lf 11879702697)) (node (lf 134154915709076) (lf 999907978994302998) (lf 134154915709076) (lf 134154915709076)) (lf 2023655)) (node (node (lf 102815008776331) (lf 1035914783767707678) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 124807858061382) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6241787937) (lf 7674737335355692335136) (lf 6241787937) (lf 6241787937)) (lf 3293453))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (node (lf 10773348927599102173188) (lf 16912416846) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 56630151028807) (lf 5903651735997144842254) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056429) (lf 1044957171689521208) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590043142) (lf 3473791) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879620749) (lf 1022435872199081998) (lf 11879620749) (lf 11879620749)) (node (lf 12322920481182758551566) (lf 999900282278576148) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8892402629997261095088)) (node (node (lf 10256524826167014998022) (lf 1144031962157006934) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466515) (lf 936838890701586468) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 1153009475872096282) (lf 122609976631447) (lf 122609976631447)) (lf 1153060609606975724)) (node (node (lf 103364831690892) (lf 1135032462100693038) (lf 103364831690892) (lf 103364831690892)) (node (lf 12685107381) (lf 1044959922616074328) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 140752387833888) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227927))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745435815) (lf 1135033565236215908) (lf 11745435815) (lf 11745435815)) (node (lf 7047028807) (lf 1153009475066789902) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 17181409372) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 138549069406238) (lf 2214731789) (lf 2214731789)) (node (lf 26941189349391) (lf 124804502618132) (lf 26941189349391) (lf 26941189349391)) (node (lf 131955422757064) (lf 7305604289999667413014) (lf 131955422757064) (lf 131955422757064)) (lf 2007251)) (node (node (lf 3825410069) (lf 138554572316784) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 1022431476434206768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 846773497706709024) (lf 14564384969) (lf 14564384969)) (lf 9445881521099734106334)) (node (node (lf 88521357615255) (lf 9371972909123995729972) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705583) (lf 6493920523659648335884) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777063) (lf 891803991859052582) (lf 131407277777063) (lf 131407277777063)) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3506491) (lf 548883) (lf 548883)) (node (lf 7010483411371519295630) (lf 1144052856300486714) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 175926021586976) (lf 1153018271025725452) (lf 175926021586976) (lf 175926021586976)) (node (lf 66527500738633) (lf 1153030368069730352) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2885804043) (lf 3506539) (lf 2885804043) (lf 2885804043)) (node (lf 15637749927) (lf 1022407284762116108) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1153029266276384782) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 140752388128836) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 138550947823621) (lf 1812127763) (lf 1812127763)) (node (lf 7010555477762724118670) (lf 1022405086678351898) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352197) (lf 999900282412793878) (lf 14564352197) (lf 14564352197)) (lf 16443547829)) (node (node (lf 10404224882845061103626) (lf 918821190637289502) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855785096216887446) (lf 17181925564) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 191321265094732) (lf 140750106132512) (lf 191321265094732) (lf 191321265094732)) (lf 3547567))) (node (node (node (lf 106501) (lf 3342663) (lf 106501) (lf 106501)) (node (lf 2617548835) (lf 1135039061183823948) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512599404548) (lf 5682272792713718054926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 893027) (lf 999906881764360248) (lf 893027) (lf 893027))) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 11745452195) (lf 1022401787338113038) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 5903633724897170210836) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074417) (lf 140751984623704) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243022085866012676) (lf 1144026464598868044) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16174686353) (lf 1022431475360464928) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788950) (lf 1153035863883120662) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 13872496543863466164280)) (node (node (lf 10805797005) (lf 1144052854421438494) (lf 10805797005) (lf 10805797005)) (node (lf 1531963) (lf 972891875365814352) (lf 1531963) (lf 1531963)) (node (lf 193520221159456) (lf 8560181050895361425440) (lf 193520221159456) (lf 193520221159456)) (lf 3244303))) (node (node (node (lf 1630343) (lf 3178841) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 1135032464785047638) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 1153006176531857422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056431) (lf 140750240579646) (lf 2056431) (lf 2056431))) (node (node (lf 96217938927759) (lf 783713205641134110) (lf 96217938927759) (lf 96217938927759)) (node (lf 15906250893) (lf 140752723230734) (lf 15906250893) (lf 15906250893)) (node (lf 5436465229) (lf 7969849205141493235732) (lf 5436465229) (lf 5436465229)) (lf 974965)) (node (node (lf 10256777031044682629126) (lf 1035953267681312868) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339638464533) (lf 140752723410980) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 999913476820959258) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703804)) (node (node (lf 18144022454295) (lf 1144052855495180334) (lf 18144022454295) (lf 18144022454295)) (node (lf 1548469) (lf 127558584352872) (lf 1548469) (lf 1548469)) (node (lf 128108474179749) (lf 7674701308757696561188) (lf 128108474179749) (lf 128108474179749)) (lf 3162395))) (node (node (node (lf 1646727) (lf 3473761) (lf 1646727) (lf 1646727)) (node (lf 15503581351) (lf 138553766903908) (lf 15503581351) (lf 15503581351)) (node (lf 5973352521) (lf 7305658328797149446158) (lf 5973352521) (lf 5973352521)) (node (lf 1974509) (lf 1153030369009254462) (lf 1974509) (lf 1974509))) (node (node (lf 5436088337) (lf 95666571952174) (lf 5436088337) (lf 5436088337)) (node (lf 34637770711055) (lf 140754333892628) (lf 34637770711055) (lf 34637770711055)) (node (lf 131955422724240) (lf 6493974572352735019030) (lf 131955422724240) (lf 131955422724240)) (lf 2023635)) (node (node (lf 5973155865) (lf 16912539768) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 140749300326448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51133398278171) (lf 792721501521838112) (lf 51133398278171) (lf 51133398278171)) (lf 9408965512754617893054)) (node (node (lf 88521357582479) (lf 138550545678388) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325087) (lf 1153003977374351372) (lf 12819325087) (lf 12819325087)) (node (lf 135805189808295) (lf 846777896827027504) (lf 135805189808295) (lf 135805189808295)) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843072142) (lf 112158239735884) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13356277955) (lf 140750105968652) (lf 13356277955) (lf 13356277955)) (node (lf 108807456308923179341512744) (lf 972874282710007856) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 12416589993) (lf 124807187365900) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 7969930266636251168782) (lf 14698504387) (lf 14698504387)) (node (lf 16175194287) (lf 1153035867104346182) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 112159246368844) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715618958) (lf 124804905271322) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564237461) (lf 140750106050582) (lf 14564237461) (lf 14564237461)) (lf 8121147479)) (node (node (lf 12550660251) (lf 138549068939294) (lf 12550660251) (lf 12550660251)) (node (lf 1107989974287171734) (lf 1022425980218163268) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 140202699579551) (lf 7969849211738563002400) (lf 140202699579551) (lf 140202699579551)) (lf 3227913))) (node (node (node (lf 1155205) (lf 3408207) (lf 1155205) (lf 1155205)) (node (lf 12013838499) (lf 138552827101262) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 846759202847375374) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 8560181064089500958776) (lf 909387) (lf 909387))) (node (node (lf 13758505101) (lf 3539321) (lf 13758505101) (lf 13758505101)) (node (lf 12550758539) (lf 1022413881966198798) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 6789122476433113088020) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347153) (lf 140753058463836) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220755) (lf 131950455947342) (lf 1220755) (lf 1220755)) (node (lf 3557187619) (lf 1044959918857977888) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 1044957169407819798) (lf 119311441748167) (lf 119311441748167)) (lf 1040507)) (node (node (lf 12684845197) (lf 918829986730311726) (lf 12684845197) (lf 12684845197)) (node (lf 11585104751532957843482) (lf 124809469624400) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811043) (lf 999913477223612448) (lf 811043) (lf 811043)) (lf 3178773))) (node (node (node (lf 598023) (lf 3342681) (lf 598023) (lf 598023)) (node (lf 8412526037914533249156) (lf 1144052858179534934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 846764700405596174) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 972891881338503248) (lf 1859755) (lf 1859755))) (node (node (lf 783705509597364358) (lf 963857190736281630) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 15906349197) (lf 1022407285298987028) (lf 15906349197) (lf 15906349197)) (node (lf 62127843434569) (lf 999913476418306068) (lf 62127843434569) (lf 62127843434569)) (lf 974931)) (node (node (lf 14429708439) (lf 138553767026788) (lf 14429708439) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 1022425978204897318) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 140752387784730) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1720444884832141374)) (node (node (lf 34636831121431) (lf 1135019268363616308) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 140753059471464) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 792724800056721446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408159))) (node (node (node (lf 1646725) (lf 3391845) (lf 1646725) (lf 1646725)) (node (lf 3288670247) (lf 9372026979807314968678) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 7674638246268285353998) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 1153035866567475262) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 138550142418949) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155307) (lf 1022408384944848918) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107586627) (lf 7305631311597431685142) (lf 6107586627) (lf 6107586627)) (lf 1859795)) (node (node (lf 14563877015) (lf 139654889250942) (lf 14563877015) (lf 14563877015)) (node (lf 12819308695) (lf 1022431476971077688) (lf 12819308695) (lf 12819308695)) (node (lf 12765696388745191374874) (lf 7010591498306157215776) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17249059068)) (node (node (lf 122606352326799) (lf 8855355991966666555450) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551866527) (lf 6789122472035066576908) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076843046387410583718) (lf 1153022671488221232) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506479))))) (node (node (node (node (node (lf 155655) (lf 3473717) (lf 155655) (lf 155655)) (node (lf 105014032031887) (lf 138550947987514) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196232862) (lf 999887087601975308) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273498697) (lf 7969849220534656024624) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1646745) (lf 3424615) (lf 1646745) (lf 1646745)) (node (lf 7046766629) (lf 1144052859924365424) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 855787292823371790) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 140752388079678) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 1026919677798285319) (lf 11879587985) (lf 11879587985)) (node (lf 105015240155279) (lf 1022431474689376278) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728707) (lf 8560009908611962896406) (lf 1728707) (lf 1728707)) (lf 8121131109)) (node (node (lf 14563942553) (lf 8486285987109820284958) (lf 14563942553) (lf 14563942553)) (node (lf 12819259559) (lf 140754334187576) (lf 12819259559) (lf 12819259559)) (node (lf 120410684874907) (lf 8560118000500578123808) (lf 120410684874907) (lf 120410684874907)) (lf 3195139))) (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 270367) (lf 8486529206778466173004) (lf 270367) (lf 270367)) (node (lf 8338874188302428700867) (lf 1153040261258608652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110461640) (lf 855787295641944120) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624369291) (lf 3359091) (lf 13624369291) (lf 13624369291)) (node (lf 3154468875) (lf 1022435872064864268) (lf 3154468875) (lf 3154468875)) (node (lf 44535388872717) (lf 999917874062229518) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 1153049061244076102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 1080976069815566412) (lf 14161207443) (lf 14161207443)) (node (lf 7583703081) (lf 1022413883174158368) (lf 7583703081) (lf 7583703081)) (node (lf 134154915823764) (lf 7674728322658879438870) (lf 134154915823764) (lf 134154915823764)) (lf 17114783959)) (node (node (lf 14698111115) (lf 8486529181489698734110) (lf 14698111115) (lf 14698111115)) (node (lf 8120639541) (lf 140752723673156) (lf 8120639541) (lf 8120639541)) (node (lf 139652943757470) (lf 7305793446681575456800) (lf 139652943757470) (lf 139652943757470)) (lf 3195149))) (node (node (node (lf 122887) (lf 3211601) (lf 122887) (lf 122887)) (node (lf 10773132748219717271556) (lf 138553900974158) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412634141899923931268) (lf 675618015605342222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 1153040264211398712) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11476967565) (lf 1022425976594284558) (lf 11476967565) (lf 11476967565)) (node (lf 1062963875027648652) (lf 7674638249566820237332) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 141303419117745)) (node (node (lf 1482901) (lf 138552827486294) (lf 1482901) (lf 1482901)) (node (lf 12148170899) (lf 124807187562532) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 7305631313796454940698) (lf 135804250415303) (lf 135804250415303)) (lf 2056411)) (node (node (lf 846764701211852940) (lf 1135024765519183918) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029082) (lf 140751448006736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1044923081460252704) (lf 1876069) (lf 1876069)) (lf 3326229))) (node (node (node (lf 335897) (lf 3490139) (lf 335897) (lf 335897)) (node (lf 10847144907794660253702) (lf 138553095815258) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4899528773) (lf 720654011879129102) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 122060287737944) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 138549068546053) (lf 2214731791) (lf 2214731791)) (node (lf 1062952877562298508) (lf 1022424877485293588) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 101553901283135817486237712) (lf 1153049057888632852) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 111830139851395718072385586)) (node (node (lf 3825410071) (lf 138553901244518) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447573) (lf 140752723427366) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901705) (lf 6789149504627947126816) (lf 8120901705) (lf 8120901705)) (lf 140204310388959)) (node (node (lf 34636696838159) (lf 1135024765921837108) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 1152999579327774732) (lf 8523341871) (lf 8523341871)) (node (lf 108203214755541699262988326) (lf 8560118003799113007142) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227941)))) (node (node (node (node (lf 286731) (lf 3391803) (lf 286731) (lf 286731)) (node (lf 122606218043535) (lf 1135033562417643578) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825606689) (lf 6789149493632830849036) (lf 3825606689) (lf 3825606689)) (node (lf 66527500754985) (lf 1153029268558086192) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 11342766245) (lf 1022399588180606988) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 855762000700489742) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 8560226106682844512324) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 102263641718842) (lf 1204243) (lf 1204243)) (node (lf 105015105872015) (lf 1044959918186889238) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1153018271696814102) (lf 14430134419) (lf 14430134419)) (lf 2072821)) (node (node (lf 32437673615379) (lf 837756397344473118) (lf 32437673615379) (lf 32437673615379)) (node (lf 16577454247) (lf 15235530940) (lf 16577454247) (lf 16577454247)) (node (lf 1126020317460381850) (lf 972880884343177248) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326211))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 10805829777) (lf 8855473095452583051340) (lf 10805829777) (lf 10805829777)) (node (lf 11953832472922519257092) (lf 5903624714399380570126) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1080992019110232232) (lf 140750106329144) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1400995) (lf 140752723214348) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 1044957168870948878) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312605488242360368) (lf 140751447752784) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220629) (lf 138552156397644) (lf 1220629) (lf 1220629)) (node (lf 11879702673) (lf 1130507970812559392) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1153030366324899862) (lf 1761367) (lf 1761367)) (lf 2023639)) (node (node (lf 120409073901723) (lf 1135033560538595358) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 124809469542470) (lf 12416622761) (lf 12416622761)) (node (lf 5973352481) (lf 7969885240535582031904) (lf 5973352481) (lf 5973352481)) (lf 3326221))) (node (node (node (lf 1171591) (lf 3424599) (lf 1171591) (lf 1171591)) (node (lf 11342749859) (lf 139654889193550) (lf 11342749859) (lf 11342749859)) (node (lf 47834057990211) (lf 7010456380421731205134) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941707) (lf 140752388030520) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723245044522893318) (lf 3506559) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15906250917) (lf 124804099964942) (lf 15906250917) (lf 15906250917)) (node (lf 12322920480632667160590) (lf 1153022669609173012) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 9445818464107209818288)) (node (node (lf 84023517438318590189256710) (lf 138553095938138) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 1022435873675477028) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1153018271965249562) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131196)) (node (node (lf 103364428988556) (lf 1135033561612337198) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685107381) (lf 15235530844) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 1153049058693939232) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277079))) (node (node (node (lf 1187975) (lf 3375457) (lf 1187975) (lf 1187975)) (node (lf 15503532199) (lf 9371981942711529554020) (lf 15503532199) (lf 15503532199)) (node (lf 5436416069) (lf 7674584203072756809742) (lf 5436416069) (lf 5436416069)) (node (lf 16175177957) (lf 17181687996) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 1144001175697211422) (lf 3288473613) (lf 3288473613)) (node (lf 26941189316623) (lf 124809469132820) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912656949392) (lf 999883789738131478) (lf 114912656949392) (lf 114912656949392)) (lf 2007219)) (node (node (lf 5972893717) (lf 138554572333168) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 124806381666352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 7010555469509138186272) (lf 14564384921) (lf 14564384921)) (lf 9445881521099734106302)) (node (node (lf 88521357615247) (lf 1135033562014990388) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705567) (lf 7231790286609372577804) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288199) (lf 1153030367398641702) (lf 135805324288199) (lf 135805324288199)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 963882476215320652) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1597507) (lf 7305739392490930634764) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 7969930285327948841008) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597722763) (lf 3539307) (lf 9597722763) (lf 9597722763)) (node (lf 11879653541) (lf 1022408384273760268) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 7674737325460087685134) (lf 13758980291) (lf 13758980291)) (node (lf 7449731119) (lf 1153049061109858372) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570224147) (lf 138550948438074) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 1022424877887946778) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352149) (lf 1153022669743390742) (lf 14564352149) (lf 14564352149)) (lf 2007221)) (node (node (lf 10404368998033136959498) (lf 1135019266887221278) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107989974287270054) (lf 936853182742134846) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 140202699612375) (lf 7231979448788838760480) (lf 140202699612375) (lf 140202699612375)) (lf 3383707))) (node (node (node (lf 172037) (lf 3391821) (lf 172037) (lf 172037)) (node (lf 2886000675) (lf 138552156291148) (lf 2886000675) (lf 2886000675)) (node (lf 11953940561512800755716) (lf 5903633721598635327502) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1007725) (lf 7969885253729721565240) (lf 1007725) (lf 1007725))) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 12550791339) (lf 1022405085873045518) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 6789077440436839301140) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363537) (lf 140752388292696) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1243022086067363844) (lf 117656804573262) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1080961229026295952) (lf 1022435873407041568) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419557713690646) (lf 1153040261929697302) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 13872496543863466033208)) (node (node (lf 12684894363) (lf 1135006073821233198) (lf 12684894363) (lf 12684894363)) (node (lf 34638576050203) (lf 1022435876628267088) (lf 34638576050203) (lf 34638576050203)) (node (lf 193519952724000) (lf 1153030366995988512) (lf 193519952724000) (lf 193519952724000)) (lf 3260687))) (node (node (node (lf 139271) (lf 3211609) (lf 139271) (lf 139271)) (node (lf 12148088997) (lf 1135033564296691798) (lf 12148088997) (lf 12148088997)) (node (lf 98531217821732469624815622) (lf 6125039686479826386958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 140750643232836) (lf 1958091) (lf 1958091))) (node (node (lf 96217938911371) (lf 810734803405406238) (lf 96217938911371) (lf 96217938911371)) (node (lf 12684927117) (lf 140754333843470) (lf 12684927117) (lf 12684927117)) (node (lf 62127843434573) (lf 1153025968144105492) (lf 62127843434573) (lf 62127843434573)) (lf 958547)) (node (node (lf 10671546515) (lf 1080989262411497479) (lf 10671546515) (lf 10671546515)) (node (lf 11363446580124630417428) (lf 1022413883576811558) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8191327264458147414166) (lf 1153035864151556122) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089087)) (node (node (lf 18144022454287) (lf 1135009372758818868) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980091061) (lf 17181687907) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229124) (lf 1153035864822644772) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195163))) (node (node (node (lf 1187973) (lf 3490145) (lf 1187973) (lf 1187973)) (node (lf 8486285992611741450374) (lf 1144039658134372452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 7674593210272011567118) (lf 7047094345) (lf 7047094345)) (node (lf 16980484325) (lf 7969930293024530235454) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219409) (lf 963865986829303854) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122169894) (lf 1022401787874983958) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080978823225868432) (lf 6789122477532624715798) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2023603)) (node (node (lf 10268893333) (lf 139646903238776) (lf 10268893333) (lf 10268893333)) (node (lf 12819308723) (lf 140752723509296) (lf 12819308723) (lf 12819308723)) (node (lf 51133398212635) (lf 999895885037305888) (lf 51133398212635) (lf 51133398212635)) (lf 141304359002353)) (node (node (lf 105014166282391) (lf 1144013269855305780) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114325179) (lf 1153006176397639692) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 7674674293757002055728) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244331)))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 138552155947084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13624713411) (lf 1153029266142167052) (lf 13624713411) (lf 13624713411)) (node (lf 108807751488355205487591464) (lf 1153040263674527792) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 15637815465) (lf 1022421578413490188) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 936826793993306126) (lf 14698504331) (lf 14698504331)) (node (lf 17114718439) (lf 999917877820325958) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 963882479503720524) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 1044959918455324698) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449493) (lf 7305766419586253045782) (lf 16443449493) (lf 16443449493)) (lf 8523800679)) (node (node (lf 14698143899) (lf 8412679154799943008286) (lf 14698143899) (lf 14698143899)) (node (lf 1107989973884518550) (lf 1022431477776384068) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 139652943790294) (lf 855771896305139744) (lf 139652943790294) (lf 139652943790294)) (lf 3260681))) (node (node (node (lf 1220741) (lf 3440975) (lf 1220741) (lf 1220741)) (node (lf 12013854883) (lf 138553095569486) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 7010438366023221690382) (lf 15369543875) (lf 15369543875)) (node (lf 909355) (lf 1153030368606601272) (lf 909355) (lf 909355))) (node (node (lf 1679501) (lf 3187075) (lf 1679501) (lf 1679501)) (node (lf 11879669925) (lf 1022418280012775438) (lf 11879669925) (lf 11879669925)) (node (lf 1062963875027697860) (lf 7010483405318030360596) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303419347121) (lf 140753059430504) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12147925139) (lf 16912523342) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 140752723378208) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 140752387751958) (lf 119311441748119) (lf 119311441748119)) (lf 1007707)) (node (node (lf 10805747853) (lf 8486421103894734667822) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124557991190806554) (lf 138003609157712) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876195) (lf 1153035864554209312) (lf 1876195) (lf 1876195)) (lf 3195157))) (node (node (node (lf 598021) (lf 3359067) (lf 598021) (lf 598021)) (node (lf 1368103) (lf 8486529214475047567450) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 7010483402019495477262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 114361826508880) (lf 2056395) (lf 2056395))) (node (node (lf 783713206245908614) (lf 981871589245796382) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 846773498378748044) (lf 1022408384810631188) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 7583965263) (lf 1153035863748902932) (lf 7583965263) (lf 7583965263)) (lf 974899)) (node (node (lf 7895918115861830975622) (lf 1144039658604183652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447603) (lf 1022431475763118118) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798001593970114710) (lf 1153049058291286042) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884832075838)) (node (node (lf 34636831121423) (lf 1026919677798498356) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341807) (lf 140754334580840) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 8560081975002093977638) (lf 1892455) (lf 1892455)) (lf 3490079))) (node (node (node (lf 1253521) (lf 3424613) (lf 1253521) (lf 1253521)) (node (lf 3825541159) (lf 138553901121638) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1153018271159943182) (lf 14564270279) (lf 14564270279)) (node (lf 2072813) (lf 972881979291402302) (lf 2072813) (lf 2072813))) (node (node (lf 14026940559) (lf 138550143131694) (lf 14026940559) (lf 14026940559)) (node (lf 97318524510351) (lf 1022418280549646358) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586579) (lf 7674566193072293806102) (lf 6107586579) (lf 6107586579)) (lf 1859763)) (node (node (lf 10805780629) (lf 139654889267326) (lf 10805780629) (lf 10805780629)) (node (lf 16577454265) (lf 1022435875017654328) (lf 16577454265) (lf 16577454265)) (node (lf 12765696388745191309338) (lf 7305739403486046912544) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 141304291885296)) (node (node (lf 122608365609119) (lf 918836586618650682) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 7010483400919983849484) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 855787295105073200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873))))) (node (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (node (lf 122606218076303) (lf 1135024766324490298) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228325425) (lf 8560009903114404757516) (lf 4228325425) (lf 4228325425)) (node (lf 57731273498665) (lf 1153025970023153712) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1646761) (lf 3457383) (lf 1646761) (lf 1646761)) (node (lf 3825606697) (lf 139654889193592) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 122058408312846) (lf 14564335817) (lf 14564335817)) (node (lf 7584211023) (lf 891820484533469252) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 98964099989511) (lf 14027071633) (lf 14027071633)) (node (lf 131404458762415) (lf 1022435872735952918) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728659) (lf 1153009475603660822) (lf 1728659) (lf 1728659)) (lf 8121131061)) (node (node (lf 14564139161) (lf 1135002774212558878) (lf 14564139161) (lf 14564139161)) (node (lf 12819259543) (lf 124807724630084) (lf 12819259543) (lf 12819259543)) (node (lf 1126021967331868874) (lf 1153022670414479392) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227907))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 270361) (lf 8855464088253328293964) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 140746884349964) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 936852088934760504) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959775267) (lf 124803965747212) (lf 3959775267) (lf 3959775267)) (node (lf 51132727140365) (lf 1153040261392826382) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510992464) (lf 999917878491414608) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 112159112495180) (lf 12013756563) (lf 12013756563)) (node (lf 7583703057) (lf 1022418281220735008) (lf 7583703057) (lf 7583703057)) (node (lf 1098997070428668052) (lf 1153029266813255702) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2089207)) (node (node (lf 14698373275) (lf 1026907584512950302) (lf 14698373275) (lf 14698373275)) (node (lf 8120639529) (lf 1022431477910601798) (lf 8120639529) (lf 8120639529)) (node (lf 6241853521) (lf 8560172043696106668064) (lf 6241853521) (lf 6241853521)) (lf 3244301))) (node (node (node (lf 188423) (lf 3342675) (lf 188423) (lf 188423)) (node (lf 10773348921001831055364) (lf 1144040757645852750) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 999881590177972238) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 1044936275599786040) (lf 1958125) (lf 1958125))) (node (node (lf 81605370651179753903570950) (lf 3408255) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12684976269) (lf 936826794463068174) (lf 12684976269) (lf 12684976269)) (node (lf 44535523106831) (lf 1153018271562596372) (lf 44535523106831) (lf 44535523106831)) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 138552827101191) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 936838889090973732) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 999887088541499418) (lf 119311441649815) (lf 119311441649815)) (lf 2056379)) (node (node (lf 87971266199692) (lf 1135026964542472238) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224218816401005428890) (lf 140754334384208) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 59930430971941) (lf 140748226527264) (lf 59930430971941) (lf 59930430971941)) (lf 3162391))) (node (node (node (lf 598041) (lf 3539291) (lf 598041) (lf 598041)) (node (lf 10847144907794593103878) (lf 1144052858447970394) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416071) (lf 999887087736193038) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 140751985410136) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 138549069389854) (lf 3288473615) (lf 3288473615)) (node (lf 1062952877964951692) (lf 1022425976996937748) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 132505178579145) (lf 5903651740395191353366) (lf 132505178579145) (lf 132505178579145)) (lf 2023669)) (node (node (lf 5972893719) (lf 1144040758115811430) (lf 5972893719) (lf 5972893719)) (node (lf 101716973625493) (lf 1022418282294476848) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901657) (lf 7010510433512864399392) (lf 8120901657) (lf 8120901657)) (lf 140204310257855)) (node (node (lf 10551816850933027127318) (lf 1135026964945125428) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8523341855) (lf 5903624713299868942348) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563297027211302) (lf 1153022670817132582) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260709)))) (node (node (node (node (lf 548875) (lf 3440955) (lf 548875) (lf 548875)) (node (lf 122608365592727) (lf 1135039059975864378) (lf 122608365592727) (lf 122608365592727)) (node (lf 175926021652528) (lf 7674638245168773726220) (lf 175926021652528) (lf 175926021652528)) (node (lf 66528037642341) (lf 891809489417191472) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812045835) (lf 3391851) (lf 1812045835) (lf 1812045835)) (node (lf 11879653543) (lf 1022401787203895308) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 1153025967741452302) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 1153035866970128452) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 963872583899070522) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 140752723296278) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569923) (lf 7010591492808599076886) (lf 14698569923) (lf 14698569923)) (lf 16980549813)) (node (node (lf 50031738740763) (lf 1135009371282423838) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577454231) (lf 127558584074344) (lf 16577454231) (lf 16577454231)) (node (lf 9224371956382669815962) (lf 103364831182880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3416479))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 88521290481808) (lf 1035940072535146572) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681079912863791333380) (lf 999880490666328078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992018976014504) (lf 7674701319752812838968) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1207006482449645572) (lf 3375481) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1532075) (lf 1022398488803180558) (lf 1532075) (lf 1532075)) (node (lf 100344827939109294114947084) (lf 140752387686414) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312604388730732592) (lf 140752388227152) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1243006692703223812) (lf 138552155930631) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16174686383) (lf 1022424878290599968) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 936831192039817238) (lf 48934106488855) (lf 48934106488855)) (lf 66527500640313)) (node (node (lf 8043618172539877081226) (lf 1135039058096816158) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 1044959921408114758) (lf 12416622745) (lf 12416622745)) (node (lf 193520221225040) (lf 891800693324169248) (lf 193520221225040) (lf 193520221225040)) (lf 3162383))) (node (node (node (lf 1237127) (lf 3473751) (lf 1237127) (lf 1237127)) (node (lf 12148056227) (lf 1135026967226826838) (lf 12148056227) (lf 12148056227)) (node (lf 56630687948871) (lf 7305604285601620901902) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 1153049060304551992) (lf 1941675) (lf 1941675))) (node (node (lf 87420906365067) (lf 3539327) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685025421) (lf 124809469083662) (lf 12685025421) (lf 12685025421)) (node (lf 1712209) (lf 140750106034196) (lf 1712209) (lf 1712209)) (lf 9445818464106941382832)) (node (node (lf 10256777027746147745798) (lf 1144034161180262490) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 124805576359972) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 140750106083354) (lf 122609976533143) (lf 122609976533143)) (lf 1153060609606975676)) (node (node (lf 103364831641740) (lf 1135039059170557998) (lf 103364831641740) (lf 103364831641740)) (node (lf 1548475) (lf 127558583386204) (lf 1548475) (lf 1548475)) (node (lf 130307766132933) (lf 1153018272636338212) (lf 130307766132933) (lf 130307766132933)) (lf 3293463))) (node (node (node (lf 1253511) (lf 3408225) (lf 1253511) (lf 1253511)) (node (lf 11745419427) (lf 1135039062794436708) (lf 11745419427) (lf 11745419427)) (node (lf 5973286981) (lf 999889286759481358) (lf 5973286981) (lf 5973286981)) (node (lf 16980517101) (lf 140753059151976) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 1144001175831429150) (lf 5435957261) (lf 5435957261)) (node (lf 34637904994319) (lf 1044959918052671508) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080978823225868432) (lf 1153006177068728342) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2056439)) (node (node (lf 3825475609) (lf 16912416773) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 124809469362224) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 7674638256163890004000) (lf 119311374549144) (lf 119311374549144)) (lf 9445881521099733975230)) (node (node (lf 105014166282395) (lf 9371981916323250487348) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216607263) (lf 1153002877862707212) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 1153035864956862502) (lf 128108608413863) (lf 128108608413863)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843104918) (lf 1026932871938031692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 8560117989505461846028) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 936845485690978352) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 12416524453) (lf 1022413881831981068) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 891790797719519246) (lf 14698520779) (lf 14698520779)) (node (lf 16175194343) (lf 999913479773749318) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570256915) (lf 138550947823623) (lf 5570256915) (lf 5570256915)) (node (lf 8781442908838841073806) (lf 1022425977399590938) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14161584277) (lf 855787293360242710) (lf 14161584277) (lf 14161584277)) (lf 8523817079)) (node (node (lf 10671579283) (lf 1035914782559551518) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974287270038) (lf 1022431477373730878) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610245099679) (lf 7305766425083811184672) (lf 122610245099679) (lf 122610245099679)) (lf 3178761))) (node (node (node (lf 303109) (lf 3457357) (lf 303109) (lf 303109)) (node (lf 87650737709102135901454371) (lf 1144052857508446284) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13490495683) (lf 6493929531958414721038) (lf 13490495683) (lf 13490495683)) (node (lf 893003) (lf 891813887463702584) (lf 893003) (lf 893003))) (node (node (lf 13758472331) (lf 3473785) (lf 13758472331) (lf 13758472331)) (node (lf 11745452171) (lf 1022407284896333838) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 1153003977911222292) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347177) (lf 127558247841884) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268876947) (lf 126452897726542) (lf 10268876947) (lf 10268876947)) (node (lf 1466419) (lf 124805307924512) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 122055857766422) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 13872496543862660726840)) (node (node (lf 10403094669) (lf 1135009372356165678) (lf 10403094669) (lf 10403094669)) (node (lf 11585104751532957909034) (lf 124808529150032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 827491) (lf 7969930276531855818784) (lf 827491) (lf 827491)) (lf 3293455))) (node (node (node (lf 204807) (lf 3227993) (lf 204807) (lf 204807)) (node (lf 15369314469) (lf 1135039061854912598) (lf 15369314469) (lf 15369314469)) (node (lf 127008023044291) (lf 6493974567954688507918) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 122059079778374) (lf 1958059) (lf 1958059))) (node (node (lf 6420178585566483398790) (lf 837756401169678366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 15906349221) (lf 1022399588717477908) (lf 15906349221) (lf 15906349221)) (node (lf 44535523155985) (lf 999906879348441108) (lf 44535523155985) (lf 44535523155985)) (lf 1007735)) (node (node (lf 118208171532435) (lf 125352379449351) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363716797751741530148) (lf 124807187578918) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798002144061571222) (lf 1153040262198132762) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1720444884832141422)) (node (node (lf 34636831121435) (lf 918833285265195060) (lf 34636831121435) (lf 34636831121435)) (node (lf 16980091061) (lf 17181728990) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229092) (lf 1153049058962374692) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244315))) (node (node (node (lf 1253509) (lf 3514795) (lf 1253509) (lf 1253509)) (node (lf 1384489) (lf 1144052859119059044) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1153012773601722382) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 936853182272372798) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 1035923580867362862) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122169870) (lf 1022405086409916438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 846764700942467094) (lf 1728595) (lf 1728595)) (lf 2056419)) (node (node (lf 10805780631) (lf 139646433427463) (lf 10805780631) (lf 10805780631)) (node (lf 12416606359) (lf 140754334122032) (lf 12416606359) (lf 12416606359)) (node (lf 50033349713947) (lf 1153018272367902752) (lf 50033349713947) (lf 50033349713947)) (lf 141304291885296)) (node (node (lf 122606352326807) (lf 1144052855897833524) (lf 122606352326807) (lf 122606352326807)) (node (lf 105015911243935) (lf 6125039685380314759180) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870068535266394278) (lf 999900284157624368) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 8855401037858544992332) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1153030365653811212) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404901) (lf 140749300269104) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 15637881001) (lf 1022424876948422668) (lf 15637881001) (lf 15637881001)) (node (lf 981896882577490058) (lf 999913476015652878) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040911023) (lf 122059078991942) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 1026932874287022156) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 140752723329050) (lf 1450033) (lf 1450033)) (node (lf 16443285653) (lf 7674701301061115166742) (lf 16443285653) (lf 16443285653)) (lf 8523800663)) (node (node (lf 12550627475) (lf 963857189729648670) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 124807723843652) (lf 1515577) (lf 1515577)) (node (lf 122610177982622) (lf 999903581618815008) (lf 122610177982622) (lf 122610177982622)) (lf 3293449))) (node (node (node (lf 1351813) (lf 3457359) (lf 1351813) (lf 1351813)) (node (lf 8338730055520019054755) (lf 125352379449422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758963909) (lf 7305586271203111387150) (lf 13758963909) (lf 13758963909)) (node (lf 811083) (lf 999913478834225208) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 12685025451) (lf 124807187382286) (lf 12685025451) (lf 12685025451)) (node (lf 936861435992506508) (lf 720657310414012436) (lf 936861435992506508) (lf 936861435992506508)) (lf 141303419314385)) (node (node (lf 12147957909) (lf 16912539726) (lf 12147957909) (lf 12147957909)) (node (lf 1482931) (lf 140754333990944) (lf 1482931) (lf 1482931)) (node (lf 122610110881991) (lf 1153049058022850582) (lf 122610110881991) (lf 122610110881991)) (lf 1007675)) (node (node (lf 12684894357) (lf 1135019267960963118) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559963) (lf 1044959922079203408) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 999917875270189088) (lf 1892579) (lf 1892579)) (lf 3227925))) (node (node (node (lf 204817) (lf 3391835) (lf 204817) (lf 204817)) (node (lf 10846892702916925472774) (lf 1135032465053483098) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035945575462789254) (lf 7305631307199385174030) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056363) (lf 122059750867024) (lf 2056363) (lf 2056363))) (node (node (lf 783713206178758790) (lf 1035914784774340638) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877965000868) (lf 1022413882368851988) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 7583965261) (lf 1153040261795479572) (lf 7583965261) (lf 7583965261)) (lf 811091)) (node (node (lf 1253401) (lf 1144039658738401380) (lf 1253401) (lf 1253401)) (node (lf 103915996995749) (lf 1022435873809694758) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 6493992592248802672672) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086)) (node (node (lf 17044242358287) (lf 1035926877187457076) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 5903597691702104670220) (lf 4228341791) (lf 4228341791)) (node (lf 57731273252903) (lf 1153018272770555942) (lf 57731273252903) (lf 57731273252903)) (lf 3391779))) (node (node (node (lf 1384593) (lf 3457381) (lf 1384593) (lf 1384593)) (node (lf 7046766631) (lf 1144040757646000230) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 7010591488410552565774) (lf 15638012103) (lf 15638012103)) (node (lf 1941709) (lf 1153040264614051902) (lf 1941709) (lf 1941709))) (node (node (lf 10805715085) (lf 138550143148078) (lf 10805715085) (lf 10805715085)) (node (lf 105015240155303) (lf 1022421579084578838) (lf 105015240155303) (lf 105015240155303)) (node (lf 12470404365078690807826) (lf 7969714098252183502870) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 1728691)) (node (node (lf 12416393365) (lf 6862972508620426952734) (lf 12416393365) (lf 12416393365)) (node (lf 12416508055) (lf 124806918537272) (lf 12416508055) (lf 12416508055)) (node (lf 12765696388194831515674) (lf 7674674284960909033504) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17249059056)) (node (node (lf 87421577519247) (lf 1135019268766269498) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 7231844329804901122060) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 122058408591408) (lf 1908841) (lf 1908841)) (lf 3375413))))) (node (node (node (node (node (lf 548871) (lf 3309881) (lf 548871) (lf 548871)) (node (lf 122608365592731) (lf 1135026965347778618) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228325409) (lf 1153009474932572172) (lf 4228325409) (lf 4228325409)) (node (lf 66528037642343) (lf 7305793455477668479024) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7379454317793767374980) (lf 3211625) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7046832169) (lf 1022395190134030348) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 140750105985038) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 8560181070686570725444) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 138550545784884) (lf 14027202705) (lf 14027202705)) (node (lf 131403519221903) (lf 124804636835862) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 7305658333195195957270) (lf 14698602707) (lf 14698602707)) (lf 7852564533)) (node (node (lf 7969822190145161576596) (lf 9371729702649489375262) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12013854871) (lf 124808529936464) (lf 12013854871) (lf 12013854871)) (node (lf 1126021967331868826) (lf 855787294031331360) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260675))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 270353) (lf 1026932873280389196) (lf 270353) (lf 270353)) (node (lf 55530236715075) (lf 140752387670028) (lf 55530236715075) (lf 55530236715075)) (node (lf 8855486620552901755048) (lf 122058408656952) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 124809469067276) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59929625468997) (lf 122055320895502) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577312605488510992432) (lf 1153040265822011472) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 112159246712908) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795094032) (lf 124807187529760) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134154513055892) (lf 7674737329858134196246) (lf 134154513055892) (lf 134154513055892)) (lf 16577781975)) (node (node (lf 102815008776339) (lf 1135032461026951198) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639513) (lf 1022435875957178438) (lf 8120639513) (lf 8120639513)) (node (lf 6241853473) (lf 1153029267484344352) (lf 6241853473) (lf 6241853473)) (lf 3260685))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 88255274414891845003001860) (lf 138554572144718) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 1153003977508569102) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941731) (lf 140749837140024) (lf 1941731) (lf 1941731))) (node (node (lf 81605370723237347941498886) (lf 3441023) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685025445) (lf 1022431474152505358) (lf 12685025445) (lf 12685025445)) (node (lf 12322920481182758551622) (lf 828743701471100948) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 9445818464107210014896)) (node (node (lf 47830836387863) (lf 138552827502678) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466531) (lf 1022431475628900388) (lf 1466531) (lf 1466531)) (node (lf 135804250415255) (lf 8560009910810986151962) (lf 135804250415255) (lf 135804250415255)) (lf 141304224719037)) (node (node (lf 103364831690900) (lf 8486529190285791756334) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227823600260169882) (lf 124809066020952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 1044957170078908448) (lf 57731139018789) (lf 57731139018789)) (lf 3211543))) (node (node (node (lf 598057) (lf 3244381) (lf 598057) (lf 598057)) (node (lf 11342766243) (lf 1035953266674679908) (lf 11342766243) (lf 11342766243)) (node (lf 5973286983) (lf 8560009904213916385294) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 14899707996) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957263) (lf 138549068546055) (lf 5435957263) (lf 5435957263)) (node (lf 1433647) (lf 1022431474555158548) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 7010456384819777716246) (lf 132505178579089) (lf 132505178579089)) (lf 2007267)) (node (node (lf 2214797333) (lf 1144040758250029158) (lf 2214797333) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 124807187660848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900403601495359512) (lf 6789194540624220913696) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 140203773386943)) (node (node (lf 10551816850933027127310) (lf 1135032462503346228) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 34638576082975) (lf 6051198665889813790732) (lf 34638576082975) (lf 34638576082975)) (node (lf 131407277777095) (lf 140750106181670) (lf 131407277777095) (lf 131407277777095)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 122608365592719) (lf 138550948331578) (lf 122608365592719) (lf 122608365592719)) (node (lf 175926021652512) (lf 999895883695128588) (lf 175926021652512) (lf 175926021652512)) (node (lf 62129454227529) (lf 8560181059691454447664) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812062219) (lf 3457387) (lf 1812062219) (lf 1812062219)) (node (lf 12416524455) (lf 1022405085738827788) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 7674728318260832927758) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 140750642446404) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 981886982408585274) (lf 1812111379) (lf 1812111379)) (node (lf 131404458745999) (lf 140754333909014) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 7674674279463350894614) (lf 14698569875) (lf 14698569875)) (lf 2007269)) (node (node (lf 50031738707979) (lf 9371783745845017919518) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577257623) (lf 17181728956) (lf 16577257623) (lf 16577257623)) (node (lf 6241869901) (lf 122058408460320) (lf 6241869901) (lf 6241869901)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 1135033563625603148) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 1153002877996924942) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909421) (lf 1153025970560024632) (lf 909421) (lf 909421))) (node (node (lf 1207006482650996740) (lf 3408249) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1400971) (lf 1022399588314824718) (lf 1400971) (lf 1400971)) (node (lf 100344827939109294114897932) (lf 1153049057485979662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419363561) (lf 1153049061915164752) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182836929063844724740) (lf 138552156414028) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16174686377) (lf 1022425977802244128) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713788998) (lf 999913476552523798) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 13872496543863466164312)) (node (node (lf 10805797013) (lf 138549069283358) (lf 10805797013) (lf 10805797013)) (node (lf 101716906541208) (lf 140752723689542) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520221224992) (lf 999907979665391648) (lf 193520221224992) (lf 193520221224992)) (lf 3211535))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 15369281699) (lf 1026938370838528086) (lf 15369281699) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 999883789201260558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 936853188714823742) (lf 1958115) (lf 1958115))) (node (node (lf 96216999387275) (lf 126452897726469) (lf 96216999387275) (lf 96216999387275)) (node (lf 15906349233) (lf 1044959917650018318) (lf 15906349233) (lf 15906349233)) (node (lf 44535523156041) (lf 7305766418486741418004) (lf 44535523156041) (lf 44535523156041)) (lf 9445818463007429755056)) (node (node (lf 10256777031044749778950) (lf 1035953267547095140) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1482805) (lf 1044959919126413348) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1153025968546758682) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609606910140)) (node (node (lf 1302559) (lf 138550143025198) (lf 1302559) (lf 1302559)) (node (lf 16980091067) (lf 17181728860) (lf 16980091067) (lf 16980091067)) (node (lf 134705812644005) (lf 140750106165284) (lf 134705812644005) (lf 134705812644005)) (lf 3326231))) (node (node (node (lf 1384583) (lf 3440993) (lf 1384583) (lf 1384583)) (node (lf 15503515811) (lf 9372026978707803340900) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 1153011674090078222) (lf 7047028805) (lf 7047028805)) (node (lf 16175177933) (lf 7969885257028256448574) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 810743599498428462) (lf 3288604689) (lf 3288604689)) (node (lf 34637770743823) (lf 140752723279892) (lf 34637770743823) (lf 34637770743823)) (node (lf 131955422757008) (lf 6125039690877872898070) (lf 131955422757008) (lf 131955422757008)) (lf 2023651)) (node (node (lf 5972959257) (lf 16912523384) (lf 5972959257) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 1044959919931719728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 7969786161343779700768) (lf 1794139) (lf 1794139)) (lf 9445881521099197104318)) (node (node (lf 122606352326811) (lf 1135039059573211188) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325103) (lf 5903633720499123699724) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 140752387883046) (lf 131407143297191) (lf 131407143297191)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104910) (lf 1035940071326990412) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5570617411) (lf 1153022669072302092) (lf 5570617411) (lf 5570617411)) (node (lf 66528037642281) (lf 1153035865627951152) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 15637749925) (lf 1022418279878557708) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 1153030365788028942) (lf 13758980235) (lf 13758980235)) (node (lf 17114734831) (lf 8560226107782356140102) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 138550948454458) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 1022431474957811738) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443449541) (lf 122058408378390) (lf 16443449541) (lf 16443449541)) (lf 8121147495)) (node (node (lf 10671579275) (lf 86869472296990) (lf 10671579275) (lf 10671579275)) (node (lf 1107986675349635222) (lf 140754334236734) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 140202699612319) (lf 7674701306558673305632) (lf 140202699612319) (lf 140202699612319)) (lf 3211529))) (node (node (node (lf 565253) (lf 3359055) (lf 565253) (lf 565253)) (node (lf 11208532131) (lf 1080981565829988430) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 6789077437138304417806) (lf 13758931139) (lf 13758931139)) (node (lf 892971) (lf 999907981276004408) (lf 892971) (lf 892971))) (node (node (lf 1187981) (lf 3506553) (lf 1187981) (lf 1187981)) (node (lf 12550758563) (lf 1022408384407977998) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 1153006176934510612) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856689) (lf 17181687900) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147925139) (lf 131950321729614) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 124809469231136) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 140747555438614) (lf 122610110882003) (lf 122610110882003)) (lf 13872496542763149099064)) (node (node (lf 12684845205) (lf 9371783754641110941742) (lf 12684845205) (lf 12684845205)) (node (lf 11585104751532957909018) (lf 122059750137936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843875) (lf 936836689597956128) (lf 843875) (lf 843875)) (lf 3326223))) (node (node (node (lf 335879) (lf 3277145) (lf 335879) (lf 335879)) (node (lf 15369412773) (lf 138552827379798) (lf 15369412773) (lf 15369412773)) (node (lf 963880284776317062) (lf 6789122473134578204686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859787) (lf 140750777450566) (lf 1859787) (lf 1859787))) (node (node (lf 711647915559436422) (lf 86870478929950) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 15906152589) (lf 1022405086275698708) (lf 15906152589) (lf 15906152589)) (node (lf 5436465225) (lf 1153030366190682132) (lf 5436465225) (lf 5436465225)) (lf 974947)) (node (node (lf 14429642899) (lf 138553767010404) (lf 14429642899) (lf 14429642899)) (node (lf 11363716797751741530132) (lf 1022424878693253158) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076770979996205891734) (lf 140747823874074) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902529086)) (node (node (lf 18144022421519) (lf 8412634130898297126964) (lf 18144022421519) (lf 18144022421519)) (node (lf 2072765) (lf 17181925598) (lf 2072765) (lf 2072765)) (node (lf 9003056068993060733092) (lf 6789194543922755797030) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277083))) (node (node (node (lf 1384581) (lf 3375461) (lf 1384581) (lf 1384581)) (node (lf 2751782949) (lf 1135039062928654438) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 7010555459613533536270) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 999913479236878398) (lf 1941733) (lf 1941733))) (node (node (lf 10805715087) (lf 95665565057031) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 1022407285433204758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107619411) (lf 7010483406417541988374) (lf 6107619411) (lf 6107619411)) (lf 2056403)) (node (node (lf 12416393367) (lf 139647037456504) (lf 12416393367) (lf 12416393367)) (node (lf 12819308711) (lf 124807187726392) (lf 12819308711) (lf 12819308711)) (node (lf 12765696388745191374922) (lf 846777895753285664) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 141304291885296)) (node (node (lf 105014166282383) (lf 918836583800078394) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866543) (lf 6493974566855176880140) (lf 140200551866543) (lf 140200551866543)) (node (lf 8781695141208057757862) (lf 8560118009296671146032) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457327)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 2214846489) (lf 1135024767532449868) (lf 2214846489) (lf 2214846489)) (node (lf 14161600707) (lf 999913475881435148) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404873) (lf 140752387964976) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 3154468899) (lf 1022425976460066828) (lf 3154468899) (lf 3154468899)) (node (lf 1679437) (lf 1153035863346249742) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 140750776664134) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 1035940073407561804) (lf 10403111059) (lf 10403111059)) (node (lf 3288719401) (lf 1022407286104293408) (lf 3288719401) (lf 3288719401)) (node (lf 134154915823812) (lf 855766398747000854) (lf 134154915823812) (lf 134154915823812)) (lf 7986798679)) (node (node (lf 14698111123) (lf 1135024764445442078) (lf 14698111123) (lf 14698111123)) (node (lf 3825639465) (lf 124809469526084) (lf 3825639465) (lf 3825639465)) (node (lf 1144036915530088606) (lf 8560145022098342395936) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3326217))) (node (node (node (lf 1613957) (lf 3490127) (lf 1613957) (lf 1613957)) (node (lf 1351717) (lf 138553766740046) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 7674521152677973508110) (lf 15369576645) (lf 15369576645)) (node (lf 811051) (lf 1153035866164822072) (lf 811051) (lf 811051))) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879669901) (lf 1022421578547707918) (lf 11879669901) (lf 11879669901)) (node (lf 1062963875027697804) (lf 8560009907512451268628) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 141303419314353)) (node (node (lf 1253525) (lf 139647037456462) (lf 1253525) (lf 1253525)) (node (lf 12550840499) (lf 1022408385884373028) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 6125039693076896153626) (lf 135804653084887) (lf 135804653084887)) (lf 2072827)) (node (node (lf 12684894349) (lf 1035923578652573742) (lf 12684894349) (lf 12684894349)) (node (lf 105015911276699) (lf 140751447810128) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859779) (lf 1153040262600785952) (lf 1859779) (lf 1859779)) (lf 3277077))) (node (node (node (lf 335889) (lf 3440987) (lf 335889) (lf 335889)) (node (lf 88859811084653856798556166) (lf 1135033564565127258) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 7674566188674247294990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1663147) (lf 140751448539216) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 1080950781048127518) (lf 1187857) (lf 1187857)) (node (lf 1062946280492531852) (lf 1022418280415428628) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 7583965257) (lf 140747421220884) (lf 7583965257) (lf 7583965257)) (lf 811059)) (node (node (lf 1677910037) (lf 1080990361923141639) (lf 1677910037) (lf 1677910037)) (node (lf 99517816152213) (lf 124805710577702) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401673) (lf 6789140497428692369440) (lf 5973401673) (lf 5973401673)) (lf 141304358887647)) (node (node (lf 34636696870935) (lf 98964100202548) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 6493893502061884063756) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798918) (lf 828753597075750950) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178789))) (node (node (node (lf 1646737) (lf 3359079) (lf 1646737) (lf 1646737)) (node (lf 3288670245) (lf 1144052859253276774) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 999900281875922958) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 122058542121022) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 98965106835508) (lf 11879456909) (lf 11879456909)) (node (lf 97318524477583) (lf 1022424877619511318) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 720658409925640214) (lf 1761491) (lf 1761491)) (lf 9224480056518695862450)) (node (node (lf 14563877013) (lf 783713201815928862) (lf 14563877013) (lf 14563877013)) (node (lf 16577405095) (lf 1044959920468590648) (lf 16577405095) (lf 16577405095)) (node (lf 122610245066907) (lf 828750298540867616) (lf 122610245066907) (lf 122610245066907)) (lf 17249042672)) (node (node (lf 105014032031895) (lf 1080966172667134010) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325151) (lf 7305631306099873546252) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 140750106263600) (lf 62129454243941) (lf 62129454243941)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p30284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107c37f50258dfe04a481045098a12142c01750239b22397c2d58e64a043196432b80a51ea9407e6c88e2b081637fa80ec0fb2031406e20e8458a033027c06b50178096013c18a50158e761cf45035013868a0fc47b450118e761ce4532500f891a1344264500d9c96102c6e4500b8e361c74529500988f61204211500780de007c12c50059b2a316c2628d96a007373c66683511c55400603a807304593ffe01c803d05c53b36766840e9dbb0a8476e42bd857a19827fec6950d8d3fee27b8578907b227c41e4ff9866e0d527fbc2df0cbe13027efc039007a3f7a7fac039007a0cb415482de9fe719543654ff18e7a0a841da82f50fee203a3fac8c30fe93fbe13b8b6097072e0c0344fed85f60c0c1e34feb80d22e0c0574fe98d320acc1f7831a9fbf0ab47ef4fe78d2e1daa7f2c6950be93f8e40488169fc31404293485b90b6230c43585ac9107220c459883a9fbf0f341714fdd844637227edc039007e130243ec89f10f93f6634485de8f3322ac3cc80689faf0bf413947c591761f127e3c1811f8d229645f88a50dc53f5629689328f371e6c0344fd385d614b447947bb917a1eea5c1c7a30f2d2cf65c18b7508162cf27e8c10d02953f2e1ef8fca9f9f0134027839a9f9b1c1c453c8b3114e1b8a3ffc8bf0ffd215645588548f5b22ec3d6475d8e361a242ab84450eba3d642ef4f3b8e3e14bc79d85de9f970f6c4e847a3917a1e8a7e4c1831f8f040c0434fc5820a021a7e1c7a3117a1f1a3f0c069048a1f843cb479b8f3604b444a87be9f83012c18d47e391561f8a7dfc95b12ba021a7dec0fb010d3eee766840c9f7306140434fb1865a1a6418b4ec98e7e3b22374c3b91f6215f2294c507083e115a290c5210dd214a27dbc41f0832147a7dac105045a020c2784fb3869a0d2c7ad4fb19026207c4324faf8e821c8434d876a8f1b1e3442d4f358e7e3cd27a6c1030459212e459884a9117190c3528f4d11153eb674685c71ba520fe43a883e9f57207c4094fa9890a154a442c89f11091d5e39c87570db60ed27d3c7390e3a0f7c3ab4fa589ee15da7d1c73d031a15ea41bc8c3106d3cf62db8f3c9f431c6c34487549f3f03e406b4f9d8cae1be42c54f9b889a177a7ccc437005d3e5e14c83ae9f2b15341cd4f5d8906021a762c4951d893b1e3a28ec3078a3b1c1a5834d1eb93e4e336877c8fa322ec3e84f2d9e5a01a2761c7450cbe0adc15c8ec29f230a5c315480790d2201a7c7c4f70a613e363418754911f223c3214f8b8d2e1da27c4c5010b093e1e39187689f071d147c185869f0b1d140d285890b0e197c7c1c6fd078d3e0626986a89eff0d147a24ed58e8a3b527bec2b30cc13dee22084ba9ef31bac37e85229ee719f47b94f77902e10427bac2ad079a3dce05d82e09ee3230c42d475b8e721d6a7b7c2230b6121ce347875a8f1f1e3c4394f6d83323d5e1f887451ead3dae2818505005d3da6395815907353d9e44b86a88ab31cac1cd45538ab21bc42a94f658e721c6c34487568bcb16dc2f24f6387fa1daa7b0c5bd0b8209ca3c9c7931116190a431c78f10c53d7e45f885c9ebb126c24c802e9eb7125c249802e89df13bc42e442181461084093802e9eb33cfc4634f57868a0f1a7aac5bf0b8200ba7a9c71d0ea920d644f88349ea3230444b4f4f89fe155a7a6c8c3112d3d2e39c87569e630d143a283f105663cc27a4c3f11e8f0ab41a287451e613d16395815907293d0e05d82de9e831bf42ad4f3f9166220a446c88d0c853cf622685e49e77221444f884c9e7302ec1714f378c8213223aac7390ea93cd638587489e6706141d74f3183320f1a3fbc89f0fed3cbe39c82a107d20bdc3ae87f7113e2322796c8950f353cae1a486ff02460e52794c41908b10c0602785e9060209ca1b8c03d051608dc12c436786ce1bac1b84f278a0e161a08dc11d02361bfa792c33f07813c8e395815a9e430cf41ca4ec18e523b026dac5370a7e1bfa6d4cda91b5611946da4da988ce11c46d44f1f807605f404345ef8b7a17bc3304f1d8e260daa78cc0511e313c6e6ca84691b3d369678b86610e8606b26d1cda31b62118c6d24da388d211bc6d14f19883a115a75fcebf08ba11dc23c84ba9e2f1d1415686609e170aa47854f15809e0a3c0434f13855219f4788c4950cc13c3e23c84f09e1b1af42794f0b8d3a0c52784c05108fa021a783cdcb1e0b1a8c6dd4f03890e1af431547e1917a1f82780c181045920b645d882c9017202c45f87d89dff0f9c06081e69dfb121c0434efb8c6218dc37183b5114e22cc4064809918620223c6c8c310d513be3c688c489d313a403f84ee9df313442d84ef782b2155277aca771de71c2c77947518e7e1d42779c67b1de31cfc1eb87508ba716ec2e94eef8f9222ac3d84eed8e561bfa40ec743092a162a3c8c79110393bae0c683ba9dd323044354ee78b7611042ec4ee58e8a0ab41e24ee38e8a0d141e04ee1918a3b7e45f880a9dbb0cdc1da4edb8cf61c2c3a54ed984460e8c2074ed78e7e1c2c3be874c9dab0ab41e683450789223645f888c9da7158438c8ed18e0a0e8c3994ecf8e7606341dc4ecd902e230646188c09d97050c1b54ec98e161d42763c58b0dfa0f12762c5010b153b0e2c5850d0a1e00ba760c5bd0d3a09c42fd4ebf883a117a75ec7250ee11896246844d098d188e31180850c49) (ReplayFast.packedGroup 6 0x435e244862c87db0fb4348875a8e971c343a548a38e4a1a7c45150d5868e09ca454c3e7054222a2869c2a905c143461548316a19f0aa433050cd81d202ba865c69f07ee1dc2864c25706dd0f0e1e583c2a18f050c78e50c589221a4c26550c38d3617ea7d1c48f1f45412e388904aa183095c2ea43c3867e0f0a85fc71302861492829c87f20a614c285ec0c10d260bd285dc0c10d26403a85cc65f05c142de03f822ca16b1c4c0a18522a167148c290870f088542c6320857ca15f13fc29150ad82860732855c78f116d42a603d84f2a14f0cfc1b550a587ca21ca772c3cd1dc90b5616a8660a147095c850c6770bb13b1e0d28ec6a13f1254843509d908a203284dc527030612042b65099855a0f0284bc33f0dfd425643188cb0eb1424e04e80dca1230ab4792508f856e0ae47b5508d849a0b72845c4951f114226390869b0ed1421e33e80bb097d16be2b085aea10b17f4841c4450be515e64318578a103140428f507f81f60c5a83ec41908ad3e660a183411f32149a83dc69b0e4211ec24485f2a0f31a6c39085fb0be641de148862ca0eb13fc28f507383a23482067c2b5019e0c5a838cdbb20df36cc2628c689e47047c791506d9ebe15da835c42b105601a2834c7030b91419e3978847908e22b2832c8a51189418e1ce8368a0c3026c06a505f853a189a82ec7030c021cc282dc29d0c554166422885ea0af1e5c3f7825ca0ab14bc829c84b10bd414615983c0a09f0cdc1db504d813603727b1c6751ec5412e12b8368a0931fa421550478f061eba822c14d20871f143c550418e1e174a7bdc6751ef540fe04d8f9ea07b026c06b503b892a161243fc58f091e21fa81cc69f1f0d40de2c78fd6a06b19d47cd502d8cf23cd2312c4d10c493fee07d80da9fdb20f44304feb8ac23aca7ecc53d0ad93f5e24785769fa331a40ec8c469f8f0a6c3134fa5892215da7cdc70f1ec711042e94f3b8a0e161279cc5610e5d0eee15083ba9e5f0a6c3154f0d90763bee425852e9dd703e406d4edd8832116a75fc6010e5d1d7639c875c918700c47f546e98e7a1ba245fc04b205922f62db8f3a8c6718cc77d48bb8e3e3e6a459c6911e5d22c62428f0c9157014475f48a98e7a3baa312c68b0c49228e3a08f62913f1d147f6489d8e7a3b7244ac0451fa1224e2db8fd89123013c7eb488f85323f1a444c7391ff521fe39d8fa490f719f479c4879890a13aa2f1c5b70bc50ee639e83b88b9316d42e445df8b6e177a122c0350489091e01a8246848700d41214431806e10c2216c037085910ae01b842a885f00dc21740ad806202b2054c031015102ae01880aa815f00c4057414d808a05320a5c045029505460228150829f01140a74149808a0522097c033025d030e02180c2818f010c06340c580860312065c0430195032602180c884bf011c12f4261808e098212ec04704b909960238264826700cc0994433806e10ca124c0350491098e0238262826300cc098412d806604b2228c04908a1114e0248452889f012422747598e721d622f0c5b70bc108d645f8234906722fc4194875917e21e23cfc8c30f3d211e461887e905f230c4234787912a1e1a413c895104d1f9644a87e48f4f22543d347b3912a1eca412c895105d1e164558784903f22ac41247ed91561fb23e4c8ab0f911ef645587bc900b207c402484f90ea213a3edc8750fb521a644f888e90b3227c44e4845916622c2400c8b310012056459887a89fb205427e482b902a20aa418c81510b1208e40a88308ff721a444447f390d21fea3f7c8690fdd1f9e43487e68f0722f43c147e9917a208a3e9c8bd0fa51e0645d87808fbb22ec3f446e391521b8a3cfc8a30dc5190e44986428f3b224432144fd908a13f2153c7f3054d08d63ee823480d31e7c03447978f3a01a23cac79700d11e2e3ca806880271e2c00947878f0e004a3c4c78900251e163c280128f071e0c00948139026207c4668f4aa0670fac0c683b70dc21ce41dc86410db618ec7a5885d918a22fc42e857c90e71ce443943b58e7a0ed21ddc73d07750ede39e83b68af71cec2bd457d8e7615f22bbc73b0aed15e639d85788b9716d42e5501b80a2406a80cc04b203140262df90089fcf1d047f34f9f80963e7a7f2c5bd1fc93dd633e8f748a5301442944fb185523ec27c5c7411f153e1e3a08f869e4701347914301851a0c0276dc73f1db53ca60288f28a0631a3c7a94f278e863c9a792c7451e493c0e14e8f0284e7013c139445b80a2116a22fc05108bd1166028845888af014422b445d80a211723b6c7410ed91dae3a0876a8edf1d043b747698e821da23b8c7410ee13af63a08ebc8b131d0c2c445878e86161a1e3c745078d16363a1858c8b0b1d0c2c2458b8e86162a7c4c7431f111d3639f874c847b170411e44238b7e108a06cc04b01b1037602580dc8bf716f42fd415b809a056a06dc04b01b5035602580d481af012c06b45d58b7617522ebc5bb0bad17e62de85f88bef16f42fb45f58b7a17d22f9c5bd0be5096601e8258888700fc22143c18e8a0f021e1c74507850f163a283c48bb316ec2ec474f8e7e1d3a3a5c73f0e951d2639f8748a03b012c80e4ec58e863b12803c03d200d3fd63388ff49f3b1d0c7ce4f61809e3d823c0c781002540be2058dcaa05b035404e902b813e1982814ccaf03a6356a813c45b0b7e)) (q (ReplayFast.packedGroup 6 0x2cac008878108621bfa3c0c41f0a72115a218c0591ac210a61ae8d86802301646b08297096236645948b2b0022364c28885d10dfe016e11c8258802301646b08297225e00f4784805b197611ac6cb80fb18b610a412c85c30116019403080a90f4a1ef440f812d002210c42548d9a8853022c02c8d6109623664030806708c22ca4595802d045e08dc11c8d650dfe0bac29c8d9b08b612a42ed914e884f1744316405b80b2358401e84b11b3244bc030806708c214646c98d9b08de118c23584a91b3e36546cb82971e1203ec62d808b01561e943f6881f00b6176c2f68d6505d6098a02dd15d0b8610c4209845880b345146c984631b2a450c3c08429197645041488d65046212c46cc806100b6016403384611b3612a405787a50fc61fb412284271b0e06dc6a0808d0f0a044467b854504c2176c22e5145885232ec25885191b31450601d84b11b3244bc7848d9508c614646c947a980ca018403382430fce1f043d48d9d825e00240544429a2861e0489791410bce10a46ca84631b263d74026804b19ee316c086808b1b39179e03280610016003c2f344298f02450c897805122823d746c98461010e005c00c84b11b3201940308067228a1efc0968133001204340878351015233dc6a08d790f4a15143f1815b08b60df412281fd0bb635942149151a2a2316a8a2c06100ce1e9c3f280af085209128a0c06500ce0a4414e8d651af208c41a881332282090a8a1c78109623664032806100ce11846cf8f1b08de364c20c85191976450c3d280a9015e0024005849f025a110c3df85c30fca09128a1c4b11b3211bc6c98519197600fc897806500ce11843de87ed025a04cc004800f06a245146bc86031e2a09846b247818f02367c78d847308de365c6c980fb18b6022c2588d9908c214646ce8cbb021a33dc2a2907c8f0345646c9846b1b2e03ec62d808b00c2450c03e91591b2611ac6cb80fb18b61e0400784631b2a019c23082450b8610a48ae85db0bda45446b2515d80fa18a23c0c08b08c63654030806708c202a43d287a90f421f8c3f98781048a08bc1188d650bda09cc17383270d4218aa3c0c4631b2a018402d805900ce11842e184270f0208bc1188d650bda09cc31382e70d420c9a8acd1590012022c62d80fb1b2e12c46cc806500c2146465d8d9b025a12948adc7bf0f4e02ba8acc4b11b3201940308b291656146428885171b3a32ec08680a919ee1e943de813306a235e48abc38106ea1bfa8a3c3870dfd451603080671b3a003c12291438fc644ee3d280a89b3b12c46cc806500c2146465d85e7815212d6875812c896311c46cb913b01f6316c8a184711b2e44ec0808bfb01f6316c04581071ad601f46ce8cf708da364c01f84671b2a106402884751b3e0194030846116522cac24f84b1096a115c22c852b0e4e176c2f385ed0cc235948a880ab045e003c11887a51ac21f242e8825902960abc38981dd09fe00bc37f81251a8144ee6ce8cf708da364c2338d95083201442388d9708ea367c897806500ce11845948b2b1eba0a4414b829b1aca35846b58231228a127c25b84b1096a2fec89d8c5b08ae116429585db0bce098433087ef013a1f3406b81cf029d44ee030806705d6022c89d825ca28b10648a3514388ea367c2368d9308ce365420c8461088617446b085c308e2365c0338459228a176c2f681071aca35ac11882eb228545561188244a2a7043c096514384be450c122515180c2019c175808b229f097c89dc0ab0f461faa6cec4671b2a11842368d93083236742a68456a25f11848978d9908e2365c03d84752275453665d8351048d452e44a87c722931eec09651478886451622c861d09d9091e0328067048e450409951438fba1f7a8a0c7e70f8144a60459128a27f1e8c3d7513d99760194030849f096e2fec045812d21d602aa897c56b00f6118489a8d97225e364c237913ba262367a89cc12f21e2052a897c4610ad644d46cb91370ad644d46cb846120fa3c6c0408441225e18b289bc07b09d544d6230846508d6365483e8d92a2670d0c017513189e244be35e8da0a21344243d85129818a44a43d747d58222064c0a587c90fa944b6230846508e236546cc841908ae44ae29e8d9ca2531e8c0555127832644963e887a0a247024c07a80d6a2431bec37783968eaf1cf48908869101e23243ab51218dae1b7c88fcf4b1dc20ed288ec29304b1446e0818f00a233075c0b0910d02221ec43e4814a9ebb00fc7ae51178a0e155245bc8450e61213e42788b6a22b1c642b0852e8a4b1c4c7b585248db71b6c1da511382220522888c0e501c635b2887c17d06c60eba886c08f0189442e07880e718a944263e48148a20f0aa418a51058e5217ea881cba716ba17745e451018fce1e5a6b8cd711c3216ac70a50ff825200ba17ac2a105e93b7623b8edca1fb211446350fb8462090a405c3e705423bfc40583b8a1f3088c3ad8ee99dd216c287bc745068a3bb2873c34521cd43d607b80daa1e704bc878c7bb0f8d43be3488f4aa1db077462d4a1d89a2287286ec2831e59436e1a283f321b64372875c7a70f7d43a603d8332a1cf0fbc15983c6a1c73cb487150e58e2a1d62871c8570acd4386138839aa1bf047c0ad43c1868a0ab41e683c093ff1d4c2d049f993fe13444fc50dd8e4a0fcc3b550db8caa0f1a86cc7130dfd) (ReplayFast.packedGroup 6 0x15c389804718ea012464b8ad315a20e3c1c386ff0a06115a02bc1430092325c23e8caf08f632941a7804718ea000c02a8057185e04bc3e0880706fa0ea464049558e5a171c4aa4857904e215a47bc3510b8e240a2a7c04718ea012464b85ed04e232bc396897507c623da2a5c54b0a9e1bfa8e9cc7b0816320288ac4f72229474612c8371052e17d28e7c5d9052e174a4dcc4dd09b626e28e6c67d05c5472e07e84be8ff703dc830421b809a012c10d461b8c361fec3e051c9892a16228e3c4f70af947161f98ebca31b463445651c38b7a1c9c86c51c18f661f5a86cc4ff21b11b3e2be8863119640c2366c6cf0c8a1b3245dc5b7117531660f18c588aff1bf42bf8ec3078d1f7e14187dea37f164c3b84d7d9ada365c2028d7ca37b123426351bb918e2114397513385560abc8994ee78e1e3b9a423c72f108e177a8dccf4b0c760ed28dbc3a31ff146d630e86950d891b8e43486e2a3670e8c19b88a5115e1cc28d8c483088546be2269031119246b641e84c6a357063482751a9889a22f28d3cfe3081946963a0872523470cf437f51a18d06199c26e86a4a33f17f481a519d8e521bfa8cdc4950932110a831c8c9118e21f442285cb0e6208fc831518fa31e232245bc8b7118d3d8e2208f630a42149c244919989fe15b243ac875115d465e0c19195820a08b209bc343026e0daa214c2e505c2093421451938a0242d28c8c14306cd463e42c86a6a31b23043aa4f519ea21d528c5c4410a4d4626283881ca18319dc86051879ea21a928c2c1dd2251460e178825ca3030d4412141218246048437f47b790461eda8bfc69d0625035606a878aa2fb05e42a2815a8987043409744bd8986192c25e517b86960adc1e2517988c61054096914d0855097e2ee825ea26b19dc2ea512b839e448a7d4c00101551fc641187f081ab1f143ee814904ba073c17380d49e3703a40188045021a1e6a6cfc64d0cbe12fa4c1c4890c52176431589818cd618a24bfc8230f9d1fce34d8770864f1e5c3f983268edf42246cf8fa91b92088c3b78f1b1c3e0c842048e8311460ffc4c0898312fe136c2268ead08f23a8278dc76f010a01fc35088a306651dbe7d48dc91b3e4224350912b1d5a16ac75991750ada3aec89a808100f6061470f83331c961a7c144876f05fa3c6a895c6a12256387c3f0c10709e11f7e023803504621f8412f87dd0fbe1e2c3078244a2573ea46e4822704460c84895512fa25e37228bbc42b0f5720ac3d551758c5645ce040856ca2571a84278912b09d145c639283ff0ed945be08384f2a2db01ec2b6516b820213c2874c08121d145a60839167890a13c28b2c0fb09e1458e8a6812ca2c30c8470e515f8f5e1e8c054515d8a02066c2c34fa99f52367c350915d0306451403f8085091208b489a91510666387a8aecfa91d5a3acc2d28eb6a2b31b943788522a2a31a7c200876ea29f191432984bea19f19f4867514d90561f0a8a2c1830ad940360b591529f533ea4392876c9f531a841ff8fb49b3f1a84391876d201a367c7da810503e613c423c8fa89b3f3ab46cf83211f0e194c81c84db09ba421c4dc51439012450640b840ea27b06fc16f51359d5a44c63518eba8fc300d430485ff0fc140366e4900d225f3ab42d48eb6a01b40346e4512d810a01f4278500d9b3e088c35084e9064a0c84391876d225613c423c84850aa60de4806512b820244b4895808b184d44b607d8caca257040424f80c30f5e1e8c0578c269b3f40e43508d9f1b2a387a6cfd0390d42387c6cf8dc920721c8c3b68103066602041ff822c9b3f387c11382230d42367c1998275051a3c6a7a0c4690f313c6e11382251d5a37bc26e84df008e230c73582cd184d367e07f80f91d5a309c65684db09ba44a26cac10709e2364e04283329acb1cac0ac8f411ed12fee394869d04e217d2595c67b0e1b1c343a84399809e05cc134808687230e64379839091630a7486b478182d60434296814c87531cb41d442478a22145c37f4011802235ac12381071b2e11ac8968d92848f00446b58461048e364c237846b1b3e365c36084f0896319f42604247802235ac897803f048e365c23284731b2a367c14d8f08848f00fc0088d6b096236648978461048e0a6c3608087009a012c67b8c5b0a3232ec086913d09e5091e78d88b1093e00446b58461007e44bc0288087052635841468d6504620a646bc878117f6367c2588d9900ca0184033851919760d4412381330c061ee43df87dd0f4e097c05582e70112022c06c8c5a916300446b58461007e44bc0288087052635841468d6504620a646bc84190962366422185190b864532008cb2b1b2a11946cb801117f6118c6c984b702021e042588d9911623682595c4b11b322cac6cb912b22692cae0088bfb0f02040423091308f0311846cf847308de365c6c981010bd712dc2754125825a1ef43d84059824a1bfa008c01100b110c6086812c80b33c6c6cf846f1b26118402c907c88530abc0174059896244ac6cc401180b2358401e84b11b3244bc230829700221c3c28b87130c52364c6cd900704b20dc42ed846b0952021c1178d651b2e03ec8a8401180b2358414b84b11b3244bc2308b29165600446ca84631b2614442e884310dfe08e42148258886318a4393856c802312c46cc8461002217ac2a1845c802312c46cc84611652))) (q (q (ReplayFast.packedGroup 6 0x4b86322865505b90916032806104894b7e01084429dfb0a6c77e52dd8146028433052db8e1e4aea96cc10509e54b5e1a0802ea5ab03ec27552d38cde19823fec337247a1ff41ab4fc582ea3f1284bc745212d4b4634f84010ed54b3e7728f17034206747aa48bf81f222fa8b6c47908b11b5e3368f348dab49340889108863301fc8b643118632195418846438dae1b5432152cd8b6e1a043c952cb919a1d6a964c5890b16141c2d15051868a4142963c0f720793a6e6518ea5098a3a6a962c6950be54b0e22686011179484e0869212a583057c21852bf8a9a056a95ec7a325154aee33585d4a573020403e822c824f1ec49134059824e016295bc4a5256b022c95a4ee78cea3b9a920c2f124814ad607080aaa5670d2409442c385861982958c23104b94abe20a846308554ab623d8086a557023c92851f7806203c40b081d1008a47dc3c552a9894a4612953c1e124a14a961059122a54707e489152978d4213a2920c5dd04c5467623d81831fb145de2519177248d0b96244919c85b70b6c32682e48a4b008c00e8017005214923c0c415252e1e028cec183248145260148273069246722f4c5e904e61a6431548538ace452442952a18ba218a294fc47908ad4a760c29268a53712242b6529981ee035a94bc7c70fd210ba94ad1d504b148de3899236a523060c9485293821a057c295914aa52303dc947c1f90459491e0769246a51b03b4252928b811a02aa944c29d010d4a1e280858aa50b060c941c0f704594a062b7859ca4ff060c116521382be484a93ec1e921bd49ee0f7822ca4f3022c07080c4a4ef04840ad5275830a3c52939c385071a1bfa909c12d0f721f14909527188f6115a937c1170412056a936c37b06e61bfa935c2971e1123b6280858691d723b44758086a4d30a741d75267890a15b2932c5130a36455a7a0c0491e81498e00b801d010d498600a801b010d49161009244a4bf12a4055525d80f601fc8cc525b890a041427548818836110a2f2c8a51102179292cc4850a7a115a92bc049082a41aa122c0670bce09143f187e50f4a1efc05480090259495614e86288133059c8a94097812e026433052458a824912929c2f10185494626280c4a49f077417580c2a49b0774886479b80661e6a925c03302d611c43cd506184064182924c08b248f128c055524582f2437a921c4ff0ab5490601c80fd010d48fe24284f2a47b0f6c44e4b2b87a62caa17dc2fb060e198291dc20121bd48e6296814a884f120c21352378b9e0dc23f3c1790a82056a121c2310fce090a3cbc04708d217743cb92358fde0982919c03502ca011423a90dc8a931524091815aa16f060c85b9144a4630a7414a85d4a45f13c4275922d8cde130283ec47720f93bf60838efca4570bfc139802501b148a601b846d1e59489e04780c296cf2d9c2058b76a44b026c7aa511981c6446290cc6592431488e0269221809e448290fc04b00d60c6c199521da4122dda90dc0e3158d4866171920d05c1485e3518b309de319ec3738ef0a42b057c909c10d0291481e0a99020945b17fc5164fefa40e2e842358bbc967f2cfc7f78b4ea42303a4907c08d015148362dd85c12239482e07980e5158d4826570835116852cfe141827d167d481e239846f1735480e9018794a40b03a40788aa09b3b1e643ca87a50f763672901c7bb026548061818332a3ff0d944824b61812603625a9cb5316de09e45b04b53850e09f45a951e188f647828fec07d00f60eba8fdc083010a0eba8fcc0e11e5947de3e28148a3eb16ec2de829d0c52020c1d749058b76170448247fd90121ff28f9c5c7165947c60b0814aa3df209c3e551ed8092011458051eb82ee47a637786f90b7a16fc22c855693af0e8c4eb51e7a3ce16ac2d48bc6a3cf2ed42d38bb2a3cb16ec2e0829704b1478e14b82dea3c316f42df853d08b5477e23f8442a3bb0cbc14e86c68fc300ec3f051db969e2bb41a88b7ea3b316648ebc48522da13c28a3c47f020212dc27950c1918a3b7c1db4b818b7616f4038806f0c4d2b4e59a8b7d08162daa4bac185010e0a6414a82de92ab04042754905852a0962481cb25163e0d4456b48f796762e042058b72900f0cb436347e1823202547aa4709890e1b043f045f187ae1c243a8454f8346067c01743a98d061c547a5438f8e22430202bc045188e2b44569804718ea012464b838f0be2201c2f68057075232941c3824723a90ea60238c7506fa32041c78389191a3ebc2a7405780ae011c63a837d19022b445698049192e0e3c2f888070bda32bc1b88c6f075232944aa872d120a0d446178515228d0ea60238c7500ae0dc46378ad115a6012464b838f0be2201c2f68caf070e1bfc12385130751201e0248c97008e31d41c785ed195e17c402b8ad315a21bac387837d06e232046378807194a091c28d83a9992223dc617438f80ae011c63a8049192e01345698ad1071e0e1c1be8c81075215142a58ca50e1e0dc44ba8c6f100e32ba1d4cc81008e31d40248c971dba32448eb870f06e231bc4ba8caf100e171c65289030a360ea24bac29112e9475e0248c971dba32040238c7515a6409c23d847d194a25541b891d58cee174a4aaccaf192231bc2eb895492eb11f431448078e1e25543968c91120a14741d4c351185d015e0238c750092325c5698ad10e26015c1c3854a80af) (ReplayFast.packedGroup 6 0x3bec46353e38caa0b822e9c66b0ba54f8633882de887310e421151b9918220248dc53df8346126c2c653dd84da4cda9edc68f0ea94f6633882e0a1df0fa487753d78e4a3e4a915c28d24554f561a293d3834a3b929e8c2390dfd4dc61a39370a797066c9e553cf9cca39b43968e2aa79b1c8c37f53cb8b2a3c9a1aec35d0dfd3e4e3b68f930ee14f267668f64a64b00f401d836ea37f1c8c8df4f938d2e1dfa6b5c173264934261f190ee98ef35ac68481d718ed1d363a68f930ea118fe457873d1dbe18fa444d09511113f963948fe4a78f0a2c13953c5901a231c8dc53c3837212fa7bec6991ef94c6634c9318a78337149dfce4708163872918c5b7092248c29dec5972759364e03f8d929e271d0434f8f128e9f16643b646798cf20f3c3a753bb8b263e1a9dcc3ff276f1c943b553b58e4a0ffc7f3463f8c7e22928d5c3dd23554ece1e893aea763322c68f81d71b354ebe19682a91ee54eb61ff8ebc893b115424e53ab87fe4ea62cc8ebc9c2716a470953a784221d841095379821a057c9bc53a5843a07129d1c2ad25ad4e8619e813d075a0daa9cfc69b0be54d0e1909342a73b0f6c1d1914324794e66391869f27314e6e190939aa6270e8c98953998b324e629cdc6870d513d1e10e81c287f30fe47a3539988021dc210cc3ff02b2166410c5397816e07324c3c3dd07b6261a9cac33d0dbd4e4e15490d1266e448c11b82dea723055c2858128a09705dc7cb43c383320f0a36fc3d1209518fe31f86df07694e3e0a2825b07354e3601c803b03894e2e239879884c31fb413053898d2621a29c3c5fd17f54e1602780510bf54e0e32f82de87730c8434383b905ea074c20850bd87c242f29c0c237072d4dfe11b8272a6fb1c5c2f0537b87e642429bcd0f302911a9e34286a68f131fbc3c450e187f643827a2c3fb1e890ee61ed82a107714dde0688108a6eb0f4405d8d9f1ee5172633485c8a6e7141c37f52318d161e4a388c3d10e22428c1c782572192412c918848305b602dc78f5371869200ba9b7c7290bf14d963429364a6db1ca41388396a6572fec9958ec0a6d719e41ea536986ee0c5a9b3c083010218b29b2c4d30d494c7e2fe838e86830d0498f53638d361c842fa5361849e0b7298fc2ab263d4d7e325865f05c54d7601e803905b54d6e34f83fd1d794d66333866514514d4e9a9898d07b626129abc02b03594d5602c81aca6a70f741f089b4a1931c4486453518e2e2fec53f4f118cde3c429a7c0c118fd4d360da82e2a69709341715349836a0d9416d441b88361272988c9ad06422612642cd1703ae3212688cd8126223442848c3c921213e063428f8094ef2a04536860114ed4d1e3068a7a86b308fc1ac53458c8a194c25d53438d0e1a9a828c3ef20a14d060288455005d4cfe1478272a67b05e40ad533b84e245fa870c72921c14ce63038a6a9f07013402582188b133e0c32f8588a66f0c4c7cf831aa66b473c31585d2a66712f425f803f1eb547168e286551ed94cc615983f5078d4cbe1f2875aa0db3d4c27b906d11894cb63c98896a6570a7423e862ca65319c4365508d85564232993c17702b5463e190918ea64b045c0ad45298a523c642c5450fa642153c2c385890a1e126c017532384de08f2990c50d09321612258c495017612c298fc24d04794c760cc931b867e3b9245bc8b70751463e3418665075218348c75319855219c43305317831a1d6c3ac863b0c721b64374530d9d822fec8e6c47d08ad447633e91cd223a0b822f2c5b70bc91d762db875c8147196c05142438502090a429c16b10a5495e23192568f2f09f43cb521f80de487a7b1c70f1ec5409e028902690af119c42b52ef88ea4bba36ac1dd0da9490613e9240a54f039c95351499ec245223c0c4670f0147de08891f6a553039c954524f811e493a8c2c0e123093c6e0b08f1aa35f1a3c8d74983853a260a8bac48922e90e6601d8398a5fb19b498652f782ca4bf2973c16925cd3f160268fc4a557039c955525181ce49422f4c2910bd148e60b29238a493039c924522b81f248aa8eec67123b946060b3812ca2530384894425f84fa097a82ec281230116e638b905c846b16e411a52a1852e4a82978c47d25ed1c3614b92f087ab0f5438653158306499a292c13b0a4949be0b9926e884f0a5c21350fb84ee43ea2f8c6730be14866323921891771a2c45d51b58cd646d2888c0e72221442e079910a912b057c44a48938e36224a448c28d1121015e021805696c303d45b047f38e421fca851c71121453ca623b8f288147016405181aca6270c848d3531183ae31fa96bc3f31dc50d0e1a192d6a61f3d6c7d9819d078946de38291b6a34f0f6c8d3923ca1a70cb4869530d87ae1dcc3a7474b845608a404343d387a61d2a985c8850bc14c263178637223d3e5676082711f293ee614c8fb8a60f121c3609305853618b242bc165082a14b421788570acd4c0e38785d6910f1fa4443530188f21172950c48325414bfe28a851d0dfd4bf6296811102994bee39385f8a5f3082c7fd5155808a05943cc47ab84fa171c8aa406780ce017c05787ab08590c3615a830d20554bde2f68458a5eb03ec979c20520794bc62e88258a5df0a24976c1710f314bae33886c8a5d300dc40f8799000e10aa3d4c5e70f514b9e1a88132a5cb127c2755079a0f2188a971c1d3244d)) (q (ReplayFast.packedGroup 6 0x29bea638a6e94fb191c37381bf0ea129be2dd85bd0c4629bc53e8bd8a9af0a447b04a7d8b7a29f2a6ac54f1f394ce60db81390382408253ed3390c1a17fc53e53398b7616f499c8a7296e71a8c5b954d3a59e100aa68c6ef0df616f42e08273072652a420154cf8dde1bec18182ff0725533637d86e707a20dac32c864705c206ec5b38b26a42f2ce490b8b22a997193c32b86fb0c8e4b3aa64c1f30459531e778877aa98b1be437391818902148a53cc009230129be2dd8a6f0b7a29e454086011de21ddc9f5522581623d5287bc11f2449419e38b87030c02419c2f049f38b7643da4f6c487293127a64f989e90c0227b27bfc64d0caa1b1a15ccf7f057143de27f870f21ed3ef62428fbc9d63371475885ab1d55404e2d485a71d4d3dfe03a901307e23dfc147931d075d0ae680983f11efe0a3c39583451f9e056498e819923f647f499883c70e960ae406c82109ddb4dc477654c38c4a220c45d4e9d9d52329c2628e9ca9833ab475084c5195952fe283903aa97b01b4038856d0e4613fca5b54bb9de6245a8ddc71523761d5275fc7171d7d1d563478754a97301b4038856ca70b1a6c39093849b6f40a46e54dad83ae36b42628db6a4d700f493554b7809a01442ad4937927224dc01754b58e560d1c37f54b38a5a34eaa58c1650fa952be2048e50a55b01449564fdb8cbe19347ed480b8446202a9f4c25b27d152b60bb923a95033bcc54054ab855a0f3496b54a9872607fc1cb54a790024f1279ec71f1e7952967ce87430b0e162c24c849b0b464dc439286fea9471a6ca50c26f2209527e1ed8e04a93b14147b58f5b095f02cc26044ab895e18d4255549ba47a51049a154998b7a16ec31448659f5e09ca334c5b50cd212343ce46db90c6232c4328fab0db510762fd85f5083a47321a5cef30efd0ade1a582b7078d345624994729907320c6c381d71a29525e6428761292b34640eb8c86a89710ec2934f3d8d163cf2848c4910af50dbe98d81a1033a3d541e49091067e1c4c3a2944b02860dbc1268f6b24d9524e04a802ea12b42542bd53738e864dca961c6a10ef9204e37086d907d2204c1dd47118cee1c4267ecc6103c633f23c2c68b258501563de878500aa04baa48c5990efe4222a47c6011175523627b818d0af93d0e33e8f4291533bfc454548b87ce088c3ec4eff8dc215f23ecc18d09223bfc3ec8f5f1dbe15f437083ba908f1c64226868b108d3ce638c8f38a1a719c48695489844616ca9b6d36d0805521e36286c7020e13aaa42ce0b0b8e3732a41c1eb258d36f606d8c64994736f487a8ca2a71f17f4222939e9127180444948478c02211a3acc27128111b6e1ef863b8eb61d6431d86da8a6b4e3c29a548185424e22a3fc07f010608b2a3ec8c907d951ee33892e10d9543ce086815f21e551e62ff89a8a8ef1a0c3ad5475a1d23d32a1bc5ff286d1ade35b866084d35024338832d04d21b1c36584870c5151ce3378f7ca0db124483654718c0e17fc538546f8106056aa36c1db19514d861559360a8d711ec22d4ef984463be2a34c3211f01519e21b84b09f1b1a0c8c38f8ca6ab4b749aa5465837a148aa31d0eb2581518604d81aca8bf13146985289890e4a22a2eccad03ae34eaa2dc3a30e0a1cc2836c68f20d951660cd8ec4a7af0ffc9eb47558e2a1d52a2bc70f0ba9282e7798a0aa8ab3bcc3bc54538116030aa28c481007e012c07c8fb89c5f1024717544f8ef21b1a987c7870fae06427d9c66f26621bec7d98f7c90f719f415683cd10f602ec220824f261e1302a26c71306dd512e1e58143214f1c4c853544989ee3e92a20c859101d44ce1e8814321465104864843b2265511e086879a8cdb19b4764544589b638fa819c3eb2065477619791dca7d716ec9f552318e7648c27bec7451ef93c463a18f10a31f0f8c8c752a7811e4a9a927c0e5249d510e38e94048e9f1c8c3a75323868e4c8a82dc48920b5035602380d4a0c71c0c8314f998dd63e62a20c67707a2050c851825705c6432421d80b1068550fe247858f095921d630088750b7150f633786c6a877187481a4f358cf63cd29cfc721273d50e634284db0d4950de34086a48ff320fc3fc542d811e50b2a1ac9ab0c0e26b289cc10d2271503e15083b49f03199c7c0474d8e161d3243ac875281d50ce19692eaa863106422151d58e1e4752a17ce471c7e16a46c248078ce21a64403542d83ba1f52a15c48528530c6427546dd8dba40daa13c6d3206d509626d86a8a847137433386a8a843136c51851bd89a246f2a09c7130a3e148c21e9412a83f08dc386541d8ca61302a0dc73d0d220a8443453f9a7f22032a0cc8452789505e26d84dd1429275626e89d4a82b120429354138282021aa08c4250a4d503e38186690b950f4e33d83d2a81b0f444d953178ac216b2819d0331dc24c5aa05cf4b1eca1a3c521540985521a641968312a80f181c45d54058d1e3d2aa01c64b0ca61b1a165c2bb059619822fbc6950bed500622284c6a7ff02cc24b84bea7fb197418b53fb8ce21b1a9fcc80106a94fde322914f09824fd623f84f0a3bb0a5497091dca10b12343529085098d4fce1488310a7e3121c27553ef8e2a3e32277c4ef1ea54fb63418f52a7d716f43118bd8a23f0fa434882a1223d4fa605e831aa7cf1a4c2468792a71312449c453e58e4a1db62ce876c9df7) (q (ReplayFast.packedGroup 6 0x210442187ad0f464aac95380ab039e06345cd8a7d15362a9c5558b9f8ec2168253ec6590df606fc53e83c514052e6e0e7922516662cdc5ccc5410b392dde0ba94c896e716f47944b5797b22dcc5e04b2d8ed6166a589c5bb0b7e11fc5bb495b87d2256a57fcbb9098a2eaa571c17524f92b06026811f29252a7623d8972919f233ca6c499d8dde1be44c1c04d00a2155a467c9830a562e7c2de91e10a822e648f68aff153a012c0278ac116ae2b8c5968161133a038c5cd8ba108d2177413e88cf11ba1e2ca7f87c516262e76088814a97372a745c2c06f00e25262571ca9d009e2d5c0378071173e47845cc94e915c6191c2de86e7037a1d444b185dd29322e8254ed4e915c6050c54e8b2d037606f490c4a9da9d22b8c01d81391eaa02240a18983173e150457f8b9d0a5605844ce8b85162604443ea814b0f8e1e8c5cd8a9d01d2163c0554b9b93062e7c2a08aff02c214ac4ce94e915c6050c01d81391eaa2e14589811102961f2c3d984af0ad247845cc809315824aac4aa8b9a970b53a457181b7036a48624c1cb9f29d22b8c37786fb170a35aca81839b130654045d1859e93072e7ca6c91e11732540c5ab86e729d22b8c5c28d6b224247fc2de89831742177457f804b00d6237456081d71e022cb2a81cb85173e013c2ce9501a9d22b8c01d94d4970b2e7ca748ae30076195c32c8b85009a05cc08b923b04163d54a8080a4970b2bfca7f8b85162553fe5cf94e915c600ec37786fb0232065c1038fcf1ea92e16a748ae329fe06f45c254ffa9d22b8ca7f950183822e12a7fc1cf165a2e740b08111153a023407481490f8e1e8c3e980ab0b1e064a8b7c6c322dd26a60bf9266933b53a457181d103ae2c4c9118ac0932f26a44ce844d132d53f608b8f54a9f71bbc37c85a10b36082c2ab54f982864862911c04b2445524e2e085bf0072524aa7bc28d05fe3d82a7ac8af0e5d53ce1438f40a0c30c0c83054f181d6483aa77c7bb013153b604580a8a997043ca6554eb81ee4bcaa74c12b14e52e8e3b08ba2a9cf07c411654e586063baaa71c04704fa1e52a6ec1432419534e00580a886d71bec37382c706d64832a68c1630da9533614d86bf0c4d532e0b3812ea953065c7aa4ab981c603bc55c544f80765372998c03b26714b3e30085ff1501489691281d103a62aba7e0c04b009e0c6a0d3c1a7009e193c32c83f51f82069e37d81a6a44b2bd40ee8ab2a44700ec2e085bf01360464017520995f22c2c2ee8b00a3d72cdc5758aa71e362c225d2d1eb17492ebe5d78b2e979311a42338bc8a3eb03ac46151eb977a17745ad4baf9642177459c4b6397b22d8c2ee8bae834f069c9984b518952230a0d4cbd91746171c5a841a7834e06a47aa513d83ee3c024bbcbcd0c8e3b245de86f90dce16a42d28b39179206f453e8527090225da813c489204d23de32786470d8e1b2c47b89ed853a27b2813c29b2931256e778895a92ef195c2dd86470b7e12fc221495d8746469a4adc77912ba256c5ec495d92ba0a742de85bb0c5212247df897723e92e361668b8c9f7f16ec2de829d090618a24bbc6f9217d0b861b082e092bb25dc4ae877911ed2e3e32c864705bd29be148827292bb256c5378b8f079a2572535c48929312576537895d12f229aa5c4c28d1ec125de53785bd0b822e244bb8fbe971f2e3435f8b8e9f7f2e24a6f895d244629bc377864f0cae196437d8647072607cc7df902708063ffc967502794de0cb45c44fbfa9be07cc91181bf03663b542018ff529a12e26323895d0cb22e2416e4ecb862a100a5c4c95d1711259e140828516812576537895d241a47944b3495d807a488c53786ef0c9e195c37d8647299a537c149832d1ec20e4c4ae815929a52e2632c864722792dde25b844294e71be4373852693d32ea42d48ba492ef0a34196827292e716f42df854508b5259608194c892bb16f42e0889129be488c37786fb0dce483416382c906d6045c6b5926f295240824adc5fd14de259c4b985bb12ca29bc4ae895b14e6488c32786570df6191c4bb872d16ee0b1c9678a6a92ef29bc2dd85bd16f62e241d182c714d60f244f449738b76259453785fd12ba537c0bc897312ee0cc47df49778c9e191c24287790d8925ce1978a6e92cb25744b986fb0dce259490682c71d9525964bb8b4312ba25cc2de896514de29ac4ae85bd12ca488ca65497792ba488c4bb85bd12ca532a4bbc23f12ba25cc2de94df12ca488c537897714d7488c37786fb065a0cbc1668f6129a20e4a4bbc23f0b7a259432c86fb0b76191c373836916ee27a49048117244a0b8a4b9c97714dd25964b2860112e525de2fe89678c8e193ca27495d8bfa29bc3278647289e1de44ae85bd12ce29bc2fe86470c9e1b145c7810705321be437382c7221e2d442e38ba3007e11fc7dc852292bb29bc2fe86470c9e1de436282990b7616f42e08a6b12ba2ebc2ee8b63100e09ca4aec5bb12ba256c08382990dde1bec37a85bd0dce11e47df8fb923d6409a4b3c9670c0225daa70c6f90dce148aa6fc6ef0df616f42e08395112244828f9d1f3163d53760dd81af2041536e2c78a64a9a31bbc32c86fb0c8e0b7ca6d832d065e0e5c20194d102a6082481054db8cb2191c16f832d065e3d82257c6570c8e12baa6ac5c10b7e5352522c6810d0a2912a6cc6f90dce147aa63c0f5010d) (ReplayFast.packedGroup 6 0x11d40b8872d24462c44762808d015a1e9442a85670a562cdc76e8b2f0b3a14b41058af482ab031c0aa8b3a96b70a7478f4b2d962611fc3608a8f164603ac2dd85bf0886127c28c89ed15ae2c940b480af0f4a1ef4099834f23ca240a594c44315ff195c3238105239529062e085bf0096024c5204a979e52156a520c02f0df21bec0f881eb0251276e24180c98cae1be42dd86470b7e1b9c0644155919e05545208ad108fe04142dd85bf08861be4373852302f616f4794803f0096276c5ea4a4182aa16f47948183020a4c545208ad094fb16f4025804f15862b3c55b85dd12c5290637786f9045a07e40f8855a82ab00fc32b86f90df6191c2e085bf02aa146450a84bf15a2012c891809303e207ac87f415595a203dc37c86e702aa05ec2914155845a07e45ea40c98886148c0dd84be818f233c06381550191276e377864f0df208b406581f503f620742ab8b2c82ab233c05e815512ee1be437385230b7a3ca457f803f0cae16ec32385bf0902110c25f81b113b527765de84c51759276e37c86fb0cae162c4ed81290c8e12fc07e85c10b7e4ffc017927f0dde1bec0fd8fce937f12045e34155919e26fc37c86e70a4605540828183162616f479489dd045a073c53e81cb03de290253ec06f0b76170453e83d104b129f637c86e70a4604140c1822d009e1bbc37d922113da2cfc53e81fb073529f60218b09154e2eac5758bd101c211a43da4a419612484c57549df82be44e24eec6f90dce148c0c180bd007e1bbc37d86f5204a032e065822c82ab11fc0828183162605540f4822c82ab01340c180bd007e40848a281550459276e0fa8b98937f233c5898995837a53e2420c14304b103262de8f29165e13145988b370b7616fc23f8443093e2c4c54792b50f4a1ef437c86e701922b5c29181c52582491457a40c996262a3c070803108fe00fc2dd85c10a32050c599846701922bd48aa827504b22c7ca4c8283167103260a180bd009a2102063c8cf0b7a031c0648f29165d210699c92188193233c2dd85bf019211fc5898443093e2dcc54f9129039e04144208b0102ea08b2420d2b50f4a1ef48c292c1162a06bc57244e380a21bbc37c86fb0dea1b9c81081390a4625cc81240cb832a52a2064c8cf017a25dc53e80bb1429031e05e88cf09c6210406480c7019625de0dd8976819703240638bbd08d2111432780bd0cb216f457380cb172a26544ed8ba516b60c6c17889be93b70df458181e3242526565ca8b79132a10145b4499596f22b9c5de86fb0b7616f4373836b168e0db41a889dd13b618044ef40cb95ce1bec2de85c10dce032c4488ba5132a2de41b58b4706da0d444ee49958b7a24d401f94c5111d032e5de8043017a193c32386c916d2482c14380cb0f6a0de458140cb977a0a1c32b85bb0c8e16fc06584810306110c25f87b501fa532458140cb96f22ef42dd85bd17661cb452092cf1479031e37c85bb0b7e1b9c23f81050886127c0639129039e032c93f8522819705ec06385bb0b7e11fc221849f2252073c8ca40c79626010c554846901962a540728287018e26540ba81e9232926565898a8b035e2a243dac15f288d031e072847f162600fc54680c71516077492687b10f7a1f2489040c7951a023c14380e508d2041402180bd009a3f140ba90210216045c544879b02d22a5c78a829515262a441758231018e097c3f787b481972c4c554847f017a00fc5948a8d011e2e8c065805d018a1ec43de87c922422a2c0269021111e045c54b81691511032e5898a8d174600fc2de80cb05ce2e2454985dd05e22a6c7e381f313293f1e5468ba3017a1bbc37c86fb0dea16f43738aa703f623747a6817b20492ca65898b2903de2a9a065cb13017a00fc5468ba3011e032c3d887bd0f924484545804d2042042c08b812d15112e8e08281e103ba2a6c5bb8a8a965304148c040c98906032407080e51f8e2c4c3608a94819316ec2df84830886127c59487a50f624ad47e3810516261b0454a8ba3018e032404781cf151a460637c86e7045a06bc82fc1830a452e8e17382eb29ae2a4a594c5bb0b7e120c221849f0086417c0e7912917462c4c59486bd155544869608111151248e4890505f8b76120c2de8fc7020a08b4040862896531ef42dd84830b7a189c82f8275052e2a5c548803525ce2ca454491218a322a8a7e3c5bb0b7e120c5e3c4431747195c84346c18b7616f43604ba1820a3c02594c46725d921062dd85bd0b7e2cc423f8b1308862a3c24f80310116038405587a50f421eb406382e71082535c59082eb16461b063608fc690831ef40218b3908d22104599851915ae4b0457a8b29164a05a4144879896530df459082f106f22ca2420c4690fda010c37c86e70aba4bbc2918b2523fe2c7c141915515ea0de41be8b2924822c82271c4e3166a21044674b9b978e14b45834841817a1334420897694fb02f44bb48418cae29f2271c657017a133446784e3108225dc53ec1bb142f421c50ac6f90b7616fc3739181088525de32b85bb0c8e16fc25f844300e25314421c139289d21065888841099a195c2dd86470b7e12fc22184810b4a2cca420c1b9164d138e37c86570312162c2718ef11475138e2d286f90cae06242c584cd08ca039c2c7884109c6421c2dd85bd0b7e110c50b8a151436120c2ff89769083023c0c480bd01ce))))) (q (q (q (ReplayFast.packedGroup 6 0x18c240803f12ee032ca288fb900a2013c020804d018e03544f48b87018e16a42328b4d160e2d7c13b87b48197031c4bb8167119e018c28c82c90196487409987bf13b629042d48b4d16fa2f2c14091e1175201242328f2c9483233c5898b86942f11a479649db844e031a4bbc8cf00c61464570490596a60b2459f42e18cb2191c5a082e11209259e777921492a703e48304903a57a1e5242ac0f925e5210e53c80aa8deb043c3cd4627850e09fc1428b4f23fe2dfa005c00b04b90e6614e8f5c84c3193c32c85bd0b820a3c1398f1506ee041c83f424385120a0c5bc91ff168d055602694fc819f074c9554063818e233c0318b1323cd018e03186f9216a479446784830c8e16ec2df84430cae12fc360865905bd018e06388cf007e1bbc37c86fb0b7a1b9c37a847f1626148c09f80cf009a055403180df01de03a40438a87152a3ca4a7b82990726533c93792f90aa1018e467803f0dea2c4c37c86e708fe148c09c80cf0b7e1704026802f011216ec221849f018e16f4121806302de189c55191ff06fa3ca40558b4b16ba440c3d2823104c1090e467803f0dea1be43738523027e04e40678155009a535485a80c710aa090c9118842848716fc2e088cf007e013401780890b7611fc221849f0df21b9c2918b13018e1bbc32786590df616f481080fb1e52021c4818275048635ac2a892f907320e4c14c8312848716ec105896706e2090c4a98049174e169c5d449678dde1bec1c991ff04861f044a9c7950f4602ac5534855809a233c09c8b13007e1bbc37c85bd10aa4084794926f0aa24be41fe94fa90ab488c0db8abc82ab233c37a86f90dce148c067804d216a2c4c05e93312431033e46786f508fe1be43738523027204fc85a85bb0b7e110c589803f0cb217044bb80bd019e401c99c911c819f031c2de88cf08fe47a476e890310aa47b45898953119e2c4c12180c701c616ec2df847f0886127c01f864f0b82022c95a87a50f421e643d68275167e055402782e7005e021c0618107019e075c4b3837715f525de37a86f90dce148c09c813f018e233c589847f0b7a47a476e890312a6210c06380e9006216f4467847f23d23b748f685bb0b7e110c24f8b13007e170402580fb005e021c044827512ed26fe07780e9152925de42a87950f4602ac4a9caa30b4e2a92481cbc9174e11d45d6485582de058458248439592169c56547c18092011c5ac475197362ea237ad1e7018d189e0b7816d16f5090e01a80311521055613a8f61167d0356078921a819700cc01a8ad88193102c5bc40c7919e055406a80c9018e032c12181bd03761be485a921889c712944614243a9c2032e07b8183019608b209acb0b08d22c02065c183009600fc07b8481010e09d428c8a150cae191c2de81f103f2290425f8f2923da13c43618bab16122f445758aa716da11a407587b4818f032406a80c7119e04d406586f90dce417a065c243155a08b40e780cb009a484c55740cb848608b401f86ef0df21bec37a86e70196138c0df92072049138e50a803f0df21bec0e580b31eaa04a40fa8acc848716ec2df807f165104d601f86470dce25dc0de81af037611fc3a8884309c629f2064c0d502aa233c064813512ee210c35e8b80826b233c06380d5019253842418fbf0b7e16ec22185bd03062bfc3148291045a04d40fd8acc826b1bbc37d83928193233c24185bb0b7e110c06a803f0cae191c07b81350192090c0c184bf148208b2121c8cf01aa04d44ed40c989061464064413581aa03dc0aa88cf09061af427840d582aa031c46786f90dce2acc42a80d51f7e04d45968522827716ec2de94cc826b233c0aa80c71566035442a848329322c9456b81690b7e16ec2418443009600fc32b86470b820a4414b8b21163e240c25f8093005e042c09782430f8103562dd85bf10aa120c221804b007e195c32385c10a322ccc3138b31097e11c407a8093005e042c08b813502762bd47ae91e502ca09d4148829b163e2c845918035046203cc06a46278b7e16ec42a85191666120c221849f0b7a2c4c35e8f291e061b045478627165e2c9459182750092119c0b891f490ab21544a986c312bf11fc8b249539626257a42ac8550a322ccc59885a51669215659c8b3108e62b5c4a98a8f01da26fc42a816902d62c94a288b3290ab215458f94f7164208c40238b39050600d401f87950f76285c8a98b10942f53dc59080f9009617042df809b21ee00bc57a810b01a926fe4a9895f90aa2e3a4a9cad70b7616fc4a9816b137e2cca4a9cb3112a603cc59182cd164d254e59c8855163e0a0c598847312a6012c2df85c1007e024c017810b0f362b5a4a9c6f90dce01240228b2f15ea11dc4b9852290ab2ce4025803f0c9e195c2dd86470b7a17042df8855166211cc50b8b2505122cec56b836b142a05a459192170d9212fc0798093005e042c3cd895f259e254a59dca17164a2ce442a851924462ccc3968b3b05920b1c0e44b3b8c9e191c90b86c91501285e59c885523fe195c50b4b37809600fc32b85bb0c8e16fc24081850886531c25f4855809600fc37c85bb0b7e11fc07d844310aa0a544828087030a504a42acb25051216f47948b2f08d201242dd85bf08fe110c24f8b13151e215428c8ad706d605a48fa8b2290ab16ec2df847f0886127c5898a8f0df216f43738b330a46) (ReplayFast.packedGroup 6 0x3a406480e3150e53dc5498a9100c6481406a8aa90b8e098454f85dd0b7616f40658a9b03aa268c1058aa681970c0c97c8aa680a703c402980c9059a2e1a029c5c1019216ec16480e300c616f406a8053159e2ad42e382611586032c5648135009e224455f813b15820df45588abb01fe07543968a3d134a11340ac8a4e82772afc5648ac3043a018c37786f90b762abc2ab852d0f020764556899b0fc2084209ac0e300a6032c1308ac300c6032406a8acf05922ad42e380df156e177407f82990c9e196456886c306663bc418d83fd0eed03fe5648acf0b7616f455d872d14cd032e071805304c22b0c03180c901aa2b3c2dd82c9156a171c01c80df0b7a121409a80ff156e17744a880ca826b121403180e300a6098456184150192035456782c9156a171c01c806101be01340bc8087051a2adc2ee8135105210ba09ac23100be48d207fc04f01973ee4a6f405380a61b9c031842500961f8437c852680a7012c01c80931eaa0324a7b80d50592014c06f86fb01960364173889f026a098409d810b00c6195c37c85bd15e62bdc57c8b01241208c420a825f1416162c07f87ea84c316f42df916c8277032495282cd171504d606480d5171903fe03180370b7616f411885c70f06063c52d40d5890e1b02065d12b0126037c06580d8819f105422740cb8126012c01c8f550df21bec0a281290196042c02ec05d0291032e06482e7038253dc164805f0f9a1fbc5aa92b1168503264df8ab9009600e40498f55018f018c21286f90dce04e42934063919e031c0658063137e2c4c09d4063818e233c03185190192191c50a8657097e03540b380cb093e16ec2e080ff026a09d406789db04c20dac3d287bd02664b041a787c104b2087c59f91db06fa2c2a130c28705120a0c1708b64819f191c46780630a32285432b84bf01962a5414380ce81ff032406a88cf00c6146450a849f018e03fc4ed8aa723c22a7a07fc0c7119e018c28c80c904c21f1c3238a150cae12fc06a849f0b7a03fc421810d2582075c3df91f10f4e14ac95a8edd153d210e46780630902210c5d589731611210e8f08b01248a2c5209ac0c7119e018c28c80c904c2191c50a8657097e03540b38033093e0124222879508d2033c4ed836b0f4a1ef496087c1043e2c6c5e8924502691f065ea8b0d248a2c721b5c0c7119e018c28c8a15093e191c32b84bf219a033a10fc5bb0b7a0daa067c5bb0b7a2aac1b58aa88193031c06a80cb119e018c2408b13043e25cc56089e91086012404c87bf019e16a40648b68819f233c03180d5018e2c4c10f8ac1108602643df82610f5e12044b989e9009205e40268167006600fc5da8465019e3cb45658275298d087e4678b13018e03540b380330196018c3e087bf043e2ed45b58b07008a2f2c8f089e908ca3cb41438285179a3efc5be421f919e2c4c3e087bf018e032c03185a916d22c0c5dc804523c227a4064c0c9018e03540b38033119e3efc5de821f142d1f0606a80c70f8216a49608b028f8303549608b0684c3233c03180d5018e1eec04c8519142a127c13092c10f822c4c4218ac1160616a45834843818e2c5c2d48b188f83018c5468a8b248a2a9a1b5c6bd0c4509863d187bb1085087e0658063119e193c32c85bd0b8209d45a98b3726d209ca09dc0cb018e03c40778b6881ab233c2de8f29119e018c28c80c715d22b9406a80c70196233c031851915ba04ec57689ed08162b7a09dc8cf00c614645898a890062031c02480cb15ba03bc50a849f090200fc143846906d62b7c0c2826102762b6c07d8aad256a0bac3d287a10f321eb410f945286d7032c46780630a322b7420580c6827711a406588cf00c6146456e828716262a24063804901de285424f821d007e04ec556804b118607140b090f715a904ee46780630a3212040c2803f1e2a2b6c2ee8a8901962b7450a849f0c9e19642de80bd256a0bac18a87a511ea1fb4043825f052a08c456c40ff80c6233c2de813b1e5203fc58a413b9586478456640ff8b7a3ca497a8baa8197233c03184810c8e146450a8657019612fc36080c7043a00fc2de80ff00963ca4a7b945106d62cfc3e092f521ee2f445d5846923d503fe07f813b0f81276e074809912ef43ac94547c1919e018c28c80cb274a031a07fc647119e018c28c8a150cae032c25f8107090203fc5ea413b8276233c03184810c8e146450a8657019612fc3608107018e00fc8f092450f822a1c5678ac3155e11a478d828904fa2aec93a8ab68f8304ec46780630902191c28c8a150cae032c25f8107093e1f044bb92b50f4a1ef427892c10d862c324bbd21315151f0606380e302ce00cc46780630902191c28c8a150cae032c25f86c1093e16f42e081d703b62a2c09a8b0b15fa4ad444887a329c62be209dc647119e018c28c8a150cae032c25f810709022bbc07fc6c309e1032e46780630a32031c58980cb15d203562d48ae68197032c0dc88cf1626018c06380ff01aa16a45658b19179602648f087b913d21eb406740d5818e233c58980ff01aa059c06581b90592018c2408b47158e2c5c0218bb91782478409d89e9177a0a0c23486f481ff031c0b380cb037203fc4678b1300c6120428c803f0df21bec025809329ee3d54085812902f225cc04387c113d209d414d89db0f3611942348bbc819703fc16488cf1626)) (q (ReplayFast.packedGroup 6 0x25cc49949378e2a296c027801d0036007c010804b11821ed41f693ef121623c47f4893694fb01b4038855d0ada1c544f9890b0f6a296e4568ed092e7141c52d47558eaa231c42287151482014402685f1121229f4283897314b529f60368051009601c42d189470ada158474d4a79845a28f2339c67307a9135624684d5017e1322539c50700a2013484086e50aad296e3958556948316845204a4f80da01ac1164a4180da01ac779822d127a27b451e88e9009601342d48c9d03ae34ba51ec051009636e463284c51b5d27b6028804b1d3927a643f8fed0c49276e17d8eea93a30e1437f436d8e260db22a4d1fd045905de0bb854922ad271e9ad872504160e6a4afc4c112be12fa4b0c33d12c125e63108ffc92df407406d80d709e213ac04e869925a525a600a928892c31cac86c403d88d200f2481c0311205113e0e8814a801b1ecc41280c5001a113a217c41508c610ba4adc03101c21e2a2cfd3e50b3d255e3a2833f2385254639585510aae05642d0494f889a4452315c07f00fa18aa4a1c7190d0a113430385df8bbe220c263493b872243541ca492b84463ba4a3b4925890a45ba48fc0e92515244e23584731d0d23ee019803117c923963428859107a134c842475987fa1d62435c48d0d0a131a276cef30ef50bbe77989d085c3137443f8f7110d64c5a03cc0791b4210146c24079881638ba03bc46d085501ce33e82af016a0b7a01ec03521b900ee0f492c6807305940a5401998ae358c1758d66802f06f40db8210802b24944a880151256005c039807700320ccc01c803d0cfa3f6c16f4015802a254449d4015802e271c00c895112d201cc03c8019093e13b41708015002e03644a8803d09a600ec5a28b4918d60304472807507fe374203ac66705da0bbc7c093e7112d00ee00c8075002e01cc01d807706660c84661407591f6006400b807300ee0d4403a8333064237ca03ac07500ee0eba170c2e112b5241e0ed81e319e1006600c88fb92a2241a00cc95105c225e44a88019129e255a00cc95112de0e8c382801711f6247c48983db247a20344228809102e1a5c4a885b9081e258411188e5003217f479c93ab128500663908697003201e42f993ab08ad26fe19b93f924790b8600b807300ee0b8419989bf05c225a44ed832113da28f44b7807500ee4d744f489130792241c1d783a31bf128f6170801700e601dc19949ed85c21d4c3bd495d866e447a170c9db13da3bcc4b7935d0ce20c747ff82e1055a241c4ae891293db0f5c4f6896e942b3eac96549ed8ce2276c01c803d0e2a27a448982ad07920b7c48383e31a120c741d18fba93d31c544ed911f066e0f4448349db802e271e77988fa937f0f5c9ae49738aba3b42492c3d105c1247e3388fde8f6b202446083eb0c7500fe02287b4802f01dc03c89bf0b86005c7fa862c802f25cc01f89bf124a005c38a8bfb123e18044e38fa0807f254401f49b7808a411201fc9bf124a00fc30085fd136d00fe4df85c312e6005c3a9807300ee01e47fa862d09e61df401c803f18523a4c2518eae938f1c0c01d803f118e2114397855d0a41249600b875312e626fc4a88ff5124a170c039803d007e01dc03c8a810c5a13cc3ba84dd1f5a3aba4dfc03d007e26fc38790a0937f25444ab49b797f625824cdd22f097925ce7fa807900e600e401f84f10979005e00b895b92f2254603a803b007e01e438585212332149a4a7c03d007e1c3c2ecc66b0bb1230e2da8fcc8fd7158438c8732802f005c01d803f0e163f84385803b007e230c3f588cf89fe149a461c075007600fc03c88c2802f005c03a803b007e01e447288c3a73215b4290484383ba340200bc01726b50fde37e8526802f073c01d803f0a4240041fb807500f215b40e78017002a164c0d6938c87ef1a7c03a80730076005c00a803f00f20acc1fb85211086432c3f3856d09fe035c29383170dd61c4c7cb8394908700ec01f88298dca1bc429347eb8b3a4d6a3e0cd4121da33da3c0c22307ba40123bbc2210f951cb639191168d83022c070915f28a5171e22c855a86d71cac389833d26e50b86389833d26490a0e027804d0dfa1bc41cd4261809e012c32f86530635097e23b9430844300c402191f882ab0f941ee89b6826b144c28d86fe8193014c06480cb0376070459340c981fe04d406480ed01d62da40708ac729ee014c59880df0dde1bec0aa913d0735055606480ed01d6537c5b4413581be018c2128657026904ee32b8647098103fe031842529b1035623d845881930324065c063084a29ca064c0c915422a9c0738a8700a62a3c0bd80df251d03260298a8f00c6109432b86f90c8e1b9c260925b0a3d014e03080df00c603a407180c900a6481454380d529ee2aa45498261153e10542ee80cb151603fc546811103a204ec229897f23e104ee1308a9f00c6109432b852d154604d6242922e81ff4bd455340cb81d2014c064920501aa2aa40718a8729ee2a4c1308a9f0bba03fc02590f7019503fe03185bb0b7a00f407f894e8197014c07480cb153103fe2e38a908197032c01d815500a603a406480e3150e53dc549920501aa2aa41308a9f0bba018c2dd85bd058e2a442e380ff041208844d140ff951a1bbc32786590df616ec2de8a9b078e075450589a30416034c3b8895b138d032e0748053151a03247a382c700a6) (ReplayFast.packedGroup 6 0x43d25ccd46301512bd61788af4972b05a43cd44a3972a128c61284a11835128e25184a51d1d2e567468c2109523aaa3b4c76903f61daa5c6cc7b098a38425c5cbe3098a30725c4cc2f098a335a597ce171842327c73c8b2f1aa51d2633d8748970f0a041428dcc9703332c6178cb729a232d25bfd2d122e20ffc0fa893a96fb13442d6886f10da21147af94270e65216e2b0885b28910a6e14d889e96f7163c7d14b738e7a0a84343932d27351e4e150879296db10dc0174b6b913650e25b4c68b23512d9627b905528912d760c68f71101242c47674b598e2616f439491a296ab0604082896896a716ec33b866086bb1c4c1ae4b4f8b1e4ad236ec73b09ba123c35488991ebe1b744464015809600522f5c6eb0dfa147a228c4c5254e1edc22845d180663672180c10108fe17aa165c2370602013c24185d105962abc4404b4d823e4c9a5a5c52d021a214a44ec3db11392d268d786a315ad210e0e98842968f191c3a44b4581f2021a5a1c04d009e0e425a0cee128ed2cfe0278291010d27e64fc8b3b89ba136c4fb4b379a96354c3518d5a966719343228fc0966300dc01a803118112cbe1768af4965b35e46b0835119752ca667581d7189d0c26184901d0cc12c9e247858f0af52c8e2fe8b218e2a516a58fc499093600ba55acab528992c768a1904e9637165c8ae4b1783364a1a58ac33707692c4e768909d209d2c4633384dd0d591e4e3438792961b1a7415983ef04e2439c99b809b06352c2604190a886db0a5c14e836c960b0e745804b038c3a174a580c3d1218d2bf657e8aff155a065c05881ca95ff50542914afd8e964e5c04340558b3639aa003c3df1e963b8482740058e561ca476e400385320a5416d4001800e0014001800100aa44ea57dc4430e1e148a57cc03101d63cb257bc04525ee119c8214af583c21b02579c11103ba064a2bcc57914012bbe2a08aed83ea35aa575c1fb1e99280646590e528ee28045404ae988f24b52573c53d0b35280650088cb21ca1d6c3478a48940319b4465887321ca204431d83cf14012b9637083b695c3281452b89c32626278a4cfcef3133d2b7e145937e95bb3bbc93c426b84d618847f2489d88223f8c44e4a599de629623c4c0470f122a4a56dc3c926360ab419f90c90cee095c9a64ad981764d7c8434ad791763d64818475d89fe1d7256ac3cd20a101760ee81110f5a1f1402e922695a31c7c226868b092213dc78684c6802b00547de41a7802a069a566c01529a91d2e00a874a959700549564ac9802a3bb2563c01529492b1600a8fb290f7005443d4ac3802a44ca560c01526e12afe00a93408a1f00542874343802a0d0a55ec0151f712aee00a8ec68a9f00542a74ab9802a3bf24bac01512e915fe00a857e885300542144ab7802a423a284c0150a112ad600a8f98884300542104ab3802a3f22447c015111d2ac600a8ec2955f00547ad4aad802a3daa555c0151ea9276e00a8f14913f0054784402f802a00ba043c015010d1bee0b189228df31be4a0880628d771d049e6431385661d1499b831b0626026c04f86bb113e1bec4ed436f802a0dba553c69f0d3609ca432c8a310c92a8e7e881e303b6341254fc1630291015601980548a9306042a447d987ce1f62423c703108d2a6e39d9480807b012401e486b89a621aa170c58f05c12a6607b913c883b194c20e4a958b8252d2409c6911025130e0af84c28ce71a7c33940cf88c6033a549c27725611cb62c9872c9523038c9714a8f8b7e3452546c0e128a52a2e1a4939095131c4c9d04a878e26425a09bc713026d29f638991a486d31c4c1b447fb83d61fea1dcc3e7077129e6389906294e700949c94a5b8ca64fda520c73b2711271e1e8934892e71c549a848b78e2a22da051c657014524de2438fd892671ca47ca4923806e495a48dc04f243d23fe00a848905363f22433cdc91d06076c65647f19b22101c7154755802a1104a4e4673868e0ffc158826d138e0c6a091c39b0726048c99345f79a6e077465445918b2217c6779897a8b23164477988e88b23290484f89370b22136c3f885f114820084038891d0886248c33987550bee168a3aac0510096013469484c5188919ce3f889370b22136c49180710be20084221891d148201b403586730b5217dc499467380da01ac0258673045a088c63145f780a2013c53989270aba1c0c8dd85fd0c0217dc490459180e217c40108a5b088624dc47f87f1148201343aa85911a451d5603885f10042296c22189730fe224dc520805103ae078c43988cb0f1e16cc2ae8a730b461d5448d45918ade01440268d27082a118c215881f10ce164252dd09f148128f60ed81e319f525ce0258937193a168c52090a511961e3c0288507009a1cac2ab855d29111fc649b868f0be21ce45208051009e00840258071093e1344246844311fe25cc8078c9d192631cc5628c8f107220f42d184a7082a118c44688c90a5608cc1f68fa108a61fc4132497389a201344b98a4f044633ea4b9c4d10d1e075c0f188731192232c41e878f237a16cc2ae852d1de629cc4a348ff8096013447f49379de624f2499c5a314f123fe6968c9b0ce701b40358051045a36b22f8c5f10ce616ec52088e9127a01b4035822d044628f41b585a28eab14b474a45f18eaa17c44b8475594820144026875511ae23fc53e89370ac2))) (q (q (ReplayFast.packedGroup 6 0x2b660199202956b332c2038cd292371a845ef473f85e21b0237cc0f119d514462359176898705a40b3815f19e50d9e61094ed193d07a619e944c826731a4603808b0a2104c60258b44815f013c043403d9e324e7a010cba5174e076c0ec8c30800300f46fa803d015e0e3c1e881430d42000485a8521156a1bf42818133289a431c0c0824d07a2050c389802126ea110c038807f15fa08b2010c24d02860f440e587131e9a0aec0f68afd123601c48a78442800300f40c183d10e26050c37c80011ba200846628131039630440f4822d01ee2c0439f8dac83d300046e88021026230440a183d10396331401e81eb03d236b2098c143000202bc6e88021198a335c01e8183071e0f44389834f036203f459b822d06ce043c126813115fa1ee402587ad1819008666b8dd1007a060c057838f07a2050c38986a102060ccc7a68acb055236bc0e581eb03de07b41b3824d15fa01c4010891b229e110c261436787a2050c56c83669b5f0f440a180bb05920d9a66bc3d11bad00f6057838f07a2050c35081cd017602dc55a923f00792ad605880bb07a2050c85a85210a061414678844300e22ad201ec3d10286073405b80bb015e0e3c350834b1c020f44057800102860d3c12981331b5e335c6ba8e171b9a38446628e2102ce03c401e4e0186ce0b241e880011bfd0d9e389944d06ce1bf40c2852715fe4b7c0434df79bee3abc2348e989bef11cc2328ea29beb37940a1852108fe04146f9c6a109e1379608286a122cd31e607080ed18f136b66d687a50f7a4b046854de388e60a2401f4ddb98f644a46084dd7867a04ca6d7c29305320d9a6d6cc7b1c2e4adc70e4c0d83062b2c11681cf1c2e31ec9558e1097ef2fdc07480f118192fde5fb80ed1ad91ab63568c5501c22fda5f0cbe11b5e36b24c8c4dd09b626426a2cd4518bd36be07680e717b936b660080e118bd2f8607480f101c62f825c4cdf3080e38025c0cb8917012fbe6a48c6903ba34125e3c04300662fbc6818cff19e64adc0b48bc69a8b28f46cb4b83a56e11cc022816305122e0a6a0cc9f03ae34c2659c16d02c232ca675c0e3193d339e888910b18f12f7e5d5860d282d22c64588e131c3122c62d585a71c2904ce0a18dd7218d00f6099803d0f7d1ab607480e317bd11de6628d0b18222e640458c7a815f050c35083d1015e11dc458833d21911aae356862f0d55330e6fc8d75080e381260bcd7517b738745eac5a91c2d11de0a18713218e0d9c37e84768a23301c6608b991a0900060008b010d422f545ed88b10a22428a5edc0010d420f440574bd5867a00040a187130d42149c2138d44978b0cf46a24b4d8c92196c25f47a99996344c60b8d15190117460b18cb489873a447508cad1d5a309c20a8bd4896f354c6dd81d11a6111de213852686c338fc2058dba862b0ad481583148493039462f40af828642d429086fd084e5132000c31d02860d3c25b80af1ba22cdc00082490d46336c08781310f7e1e9c6754249869e30a46618ce2800309243518dd1096e00040df8e5e8493374400081bf1cd909160288477010d02be5808001030212dc0a1871303621be46e880af0d460a1c66d8c21178a03ac1248d31007e2e6423084690c1e022c74c8245193e01446e980f7052a021a057c7130df20d3c6148ce301d63abc75c8bdb094a02bc3d287bd098634f4124c96115c5000625b8dd1063a000459b8f0701de2c040a1834f04921a8c1438cdb29961efc3f285d106c2374c3d48d3119ce00fa3d4c40906f239e22e8c4b71ba236b4124c7a91e0d000625b8dd11e0e03bc5808143069e2d342e886a3050e336c610816702661efc3f290ad06c2374c12480011a811746783834f1b5e0d842e84b4d896e37440dc8dae8f533abc2d48eb88e7f49145a6873f12c117460778c2919c6059c19180010ba21ea46ea4dd7852a51326e8c6a1069536be7368dad8d46397a6cec20528c133c60278cf09ac3050c6a2c3d12899350630785d09a7305bc23a8b829a5b010c61e4d2981ca03ac5ee44b787a212da0a6c10d0299349e66e85a719bd348e69e81d7195d34560458b9899f7075c69c4cf1868600bc11b944c956b0d040588aac896f2c040a186a119e2060408284b7039633ec24289db09e63c040f681ef032e065498a84ff1a2a01bc14a8ab49a2b2b2c6b24d0199c6324c69e4cfb828604149fa8520896f041467d8143216a1484281847f096e0e3c2214cf182861a840e6810119e233ee24280bb09e533c60a181cd216a148437e850308fe12dc8648442942f012450b4ceb8d460c7461094f1166d339e307824899af01440a181cd038e1bf40a18713012a149c20c8342998703ac6614b01867a2c02661d20f021e1e943de8130978f2f1c3d24c93a52615b2647c89521e24b02639c47b0a8a31ae0bc856c989f00dc835473f97ae1d0439f8778989730947478d57011a10548bb4c458ec21de23dbc38d070a04d2067c4c525561edc0674c3b9876311414382791bc5311661d8dd704fa37da61dc27b05120a146ed4c099bca09e46fc4bd588d6022c8bb4bc9a29a10ba5e3c28927152ee623c85f2976737d471e86a31c912eae5408a1989ba136c50c4ba799ce35040eb8c4a974b2e940f081d503be30ca5d2c7c103a6074461d49d18a762742421cba3108607446224ba39a8a210c6324b9b83ee) (ReplayFast.packedGroup 6 0x3ebc0008e9702b649146714fb99e2a30c46594fb380023a5c0ad92451ba2081c7d78ce39c12338a7d6cdcb123636ea7d4c0791f293e8e6038dc5094a36ea618ccff1a4630c43518d409f33038c0748be29f2b342c7c8d21319890b461688da48e6b3e4439a4d419a8236ea777cc9f1842022c7774f91892a16727b8c15f02d2344a681cd031c413dae2038df89e8f228c5b04f03935220a628c84bc82b7056c76288290b3934a60778d2890530ffc0ad86a123b237447818829090245145f74829a68a20a43b54f038a324d149dc4db79a7a351e6858d1d8d4634c2681cddd0bba38425f7c0bb03892d1633e82ab05bd2a5e322941c84932a5c124478984621e224dccc671a8e077468147698fa6064a2fbc7c114ce2fba0adc15b1ec2071c4dc8d6b02fe15b483d929b063214643508b091ba23b6c78185f7250e347432590410ed212dc5a247699322246c6db45f79d2e0c646e886a1197248048ea8f470bee1da27a3cf47196532e678a8c0d196526e60ad8f61038e05fc2b6929b0a321a8458480011ba232e42008d93137132e67048dd123aa2f7e65c8bdf1d5d3d868a2907b1d2e0c640008dd11c1249fc0fa81fb19c53d764c88e5e9eb724bc2c7894a9373397c4dc83211bfd3d6664f8d5303ba34c22fbc5f71aad3d1ea4b8bee981b33fc59b81d1096e30343518d3c9e3f2dfc6a48d0503be3682625cc4b1d3d3c0e2ce8d1d250e0084325899120822d163e08eae8ed31f0475c415b8ed2056a3a4ce490946247a0adcdd102b62d1428d87489c93304461486a31841338e451893a968b056c3508b09037a374474b910f168a3bf25bfcb7f1a9e07646764b7f83aa41ca3b4cdd10d42228c724476387fe3eba162cb7f1989056e3508dd102b637d4162869f1c910b168a28319090220a43b4927e82b71a84584815b0dca1bc457f914510521c843b1874122ea0b140e24b09890a2c242b64b7f99c61a8c66d476d83a632320adcb7f063237443b6927f0002032c7048f47250e3c0c60b8f551e0e05e40ad838925361c3c20e8f1e9eab26441b04f4796fe167278fccff14ce40a23b6c76b0eda194c9434b7f96fe1a8427480011c120ffc6e88079182d2dfe74b8dd100021da48a2869b23f62dfa78aceab1c3a1a8c75c4f0797de3c1c62881d719d93c36a428e209e133aac8b089b89e0f074c0e88c46996732cc4c94f03a246071407b8d1c9bef34c466d8df7007d3bf61b08e169ddf34c466d8b9918413ba6660840b199530366068d4a88ef3ba423b4eed864223f2774c13308161ea267fcf071ae930e60ec81db187133ee67f81e318c532ae67d8caa814b125c052458da032163265cc91b19713b863238657097535a62028d689dbb2abc5b68e00870f0e1c18d4ecf86863c722f7c2bf05a217ba763c76100413b0e0e681cb1d47060c93d4cb1808a32c274ed32112252a9e11b8aa6859f459c25e42bd859e0af201ed07b00790d761ae805a82b705e40ad4e97810a45ca749c677266938260c28e08997332e46c44e8f857e0b44330415b8e82056c39281209d1729f48fe4e878c9642e2727c64527c538965568e2489871c1445294f488bb18343038a2285b30b6426142d588f61172160c2c105a9110e24084429c9343a46c9856c8e6f0aa484947358cfa12fa368c7350da21cda717c09f01b929163418a449c4b1c3ca25802e9c33498c93081ac9c2b1c3c89a42d7955e421a161c2d70585384e32593829c1f0c844dc489d86422272704d1fb0ad9381e0bc91fb02b215b2700c02f155a108a6bec0b702112e266be8b890816102471642e985d21b026fac1c5059a071a6d6d471268e29a237ac1670de932e665c8e2498e30124023804318e134b60c28295075d00a6012802897d712247c84be7806600dc0188bea80b74a5402d8dac94cf088c3e0460f97ce299a304c6090c1e3a5c2318e8a9973101c7274c8983b2075c6444cb1809234b2261c4c31962058c65c4de3850a00fa68ec59d20324a1a4eac4db13a9343e244862d20f2020430a4ce78b32164c0d64bc781f204c419480d891f72f1c47d4c018952375a5fbc20301360c2c06e4be781de2fda533cbf701e603ac60049a587ee0e5a4d1c033006a00c45f34913804e4d5a3e0cce7134a181c4d1461588f63f62307c4651225182630786150c12299a010c0210f81339e306947899cb0b2485043f78dd60fda014c029035932ce2c789a0989305840b68d0e92771c9449d4c3f9aa207446974c3397ca0e4251ecc3f147a34725d2c04518652a5e0778ce68f831f045d28c4903c63392124c24919cd220639187f3152d0b660b38cb2858b109403182d305b20b142ea88810cc1357e13f82851abd092607982489baf4ba45a887a51f51370e6e18e0908c6383a6e1c46f08d2381a6d8c4651b6136be96e802e9b5b170437f4d0788de44043d54cbf87fa0e42619c049008e341a5f2c04f051a021a5c1c4df007d23ee6198cbd11f630ac6588be519722e0c65f4c3381ce03c46154bc7899a2f845e392c10f7e1e9c6198de31afe2fe495b8c569867370c63392b718092f1e2668be1178e30ca61bcc7d03b230da675c0f702ea539a66bcc7b1a9607746854c319aea31ec0eb8d0a981b35d40e88d0a95472a8c6468da103ae34825efc91b1cd92e9e67092131a752d1626e84db14352bf607680e1193d)) (q (ReplayFast.packedGroup 6 0x13fc6e885190a362cc4981912d0c1e33fc5ab8b37097a1d243d1820924da085429e92fb174a1824251879508ba058469e42098c9219744ba41fd8d42016c104856903fa06140e782170002381c93482c51926351c68042178d42359a104c0cb09fe1d1c3be85270b321aec1ad83731c0e22020fec05b030a37440008e0724d208242b481cf03fa3e52104cde500b61a841048217000215a40c281cf1c0e49a467f8f15058a324c2d48d3084372bc44ef8b0e842f0004350805b23fa459a104c2190ef901e6a5f84e880b7016c0e0805b037e01e20fec2c51a1e324c2a0861680f337449e08dd1042e15a42b581fd1a52073c03c8ee90412324c682840b1a2507f60fe8dd1042e016c1018d2906c202ec1fd8e0e842f1a8402d856922d5016e10b81bd00b637440ac821b0a7e44ba10dc05b0436085c28c8dd10a3605fc2b4912f1122183c251853d0df64efc5ea86770dce17ec59f810926ee083c7078b888dcf1a747078efc8cef1a844cb86770c451a8e2a08d0e8cb70e8ca1744198dce2d1a10dc05b1052085a02dc6a109d21a846b38159042e07f410d84ff0a36146409d86a1152e1dfc0de8203090a2cf4109853f0a7a36d489683830bf6357c749862300b50efe324865b0981086e6e8902c842f085c6e885690ad607f40e7821b0456106435183bf03e22e9a1dfc159077d2cbe7078b2e877f07f42b585691ba2085c10d822b08321a8c35092d9077d2a2e1628977192634c2351c6a125b2073c2a081fb03f2371c7ca8d2305a2021c70793f312ed10666e88f348437085c6e885690ad6073c3508a8b043607c416886a31f29086e2b585691ba2085c27f8a8b03fa36cc25e84370a2e2d346cf80cb014a106410d8ac888332a2c6cf81fd014a15ac2b48dd1042e13fc672849f176636cc25e8517083136ce24f81cf0d4214f42a081f91b660b44351c6a31bb52ece350807d01be435c59b8e49058a023405587a50f7a454c7b8816903ea2eca545cde5042d106627f81f30e562a2ca5b924308321ab40434dc79952309478482e70d81085e0fe81c4840708442a0821683fb06dc6e381fd03d6374410181cf1f51376e6558d009b8f06e40db81b31ba2371c6ed81ff1ae5376e6e882e29b8f37440db81ef248a0b8a56ecc2519be32a469b8add112936ce70b8b8d1bb5369e1038cc380f2330a6b9c0791ae63dac7024d6781f6459a3a3c7470efd357e33e8ff695e7023c5794d5d9f46357237dcd851aea34146d98da7050a1bea6aecc692252301a694cbd51ae925de1628b371c923dc48a984a501da25da687cead2262387a26cccad2252309a168c2d119b50efe6878ce1184e392c69d8e1f1d5a13641df8de29a47013c1888eed1f293476a608d0f9a76309c6ac8eb7195a4aa4756441980a200bc55684190a4d3396387918a99c744b4274903504b1288e6af8d5d0502359a22ec45d1445331e28c91470389095612a8e14995719f425e8d9f084e0b7a051c109014531e607880e3193930c60b38cc6963f2c7c9434bdf8e3a257211dc04f04763b725b1cf510d512d166e48d5903a234ea516c1c1203d288e5168a26932f122499a862291233c5467f85a91df91d9665989911d551cd608291668df3122479746ef81fa49fa079c0e701e631ea356c24b168917be6558dc68baf39348178e2088ef03ac0768e16807f00fc5ca8d12877f03ac63c42e385c611da1afca430922297a171cd290d590afe0b38161196908e62518e3f19b63a64746816922f100f601e815b9ba21dba051d1e3010d00f60ad803d036a028c781803c8147056c01e81b502b6028c18c92f2814700f43508b0902b605fc9228dd10146165c2b6929b20f606bc11c85bb0bdd08e60ad803d0146165c0d7817f0ada41ec94d851b0a321a8458492451ba208e42eb85ee847300f40bf80a30ada144c0ad8581201252e43a087250a26146c37f82390a9d028e01e85190d422c246e882bf0b8216f42dd864f0dde4784566876b16ae224405194dd16ad0afe392803d0a26146c0ad87410dfe06dc01e85130a3614640ad817f1ba21d0474b929b0b3a081c3b586450caa4104171805b86be016a0d4d4951b21028e25181a916c6288a01ecdd10e6a3d1c06586a11ba2056c01e86f909121cd43a087651e5e0afc9828faf0d361c845a9870f0b02028c67283bf048d1d9601e815b0e6a1a840dc809501961d04a5c8d0f22ea1c3c33b872100b24d8471246f9840e3ebc8ba46179a3a34f2168d2131a6100f601e80bb0e6900f60658bdf02b61cd492286a1161206e40d886170ece00f42c0819f05a237446188f5c85a3025415f82d08bdf3eb42f787c1123635022f7cd2313223aba01ec73502b606c46e881b91db61a845848bdf248a1d0437c803d273e4d8c2f78fb88df3185c3a0815b0e6a0254a5c87650df237440dc8edb1b5a39b237cc0cb0e1e01644cb46178e6a056c0d881b90d422c245ef92451ba23ebc16a8d910df2185a5efc735017637440ad820729723a5c35091d903de1cd404a81b9032a00044cb8f3317bd265e70a824f1c491cd635091d7132e338c39a4dcb9a46372a671c9971ba21a8418c8a5b27712b362449078932f00047048f6119c61d9c7d994b906321a84584815b248a37443a0859d207a16045668ec317c20af423b46179546264474c8eaf1bee185c4cb4ce39ba2) (q (ReplayFast.packedGroup 6 0x12ee25d81d903ae322a25dcd1f03b6310a25bcd2f03b239da213c48525a90f5e24484850d990cbe031846f08c62eb2183c80d100246da182ce47080e3a0216bc32f0662021a168c3e504461ed47bb4219817a087410c425587be0f8c4be41f18e721c6c8328fa081a30344868413187b6503a02dc05b1de2016c32b864709be018c21284bb0b761a843bf93eb12362f0203cd01905f5016e1eb805a80e74ad489f8a8c80b71a843bf84df00b604c429f825500e6012ca728f9f207e0c1c3b5802500462c7c2d0407380b6137c09882550bee15042b580011f2e1a843bf852b03e206e40db8be105ae06dc02d81b90bee14f429f85410ad600047cb856909be1a842938f6300f201cc2f98d411b96299c47d41f18bee00047cb86a10efe3c1c0f889911b76327c6a98d311892023c3ea856f0ec907c62fb81f084ab15042b5805b00023e5c2b4825501f2083c6194255839e14f42a086a10efe14ac12a81b9036e06cc18285e70b520b4212ac1cf0a7a14fc2a0856b00b600047cb86a10efe15a412a84b7037a0b442708bab084e2e049098d12896f1a843bf856b00b600047cb82cd17c20b5c28c84a313b2196c51942d78d421ea47778427175509560e786a10efe07c408181bf037a2f947b180791a0217e46d641f1859a20a46fa413180b604c42fb86a10efe137c897413189be04c402d860f037a073c350877f0ad615a40f885470e4e1be47568d01058e385448d41f18ad215ac02d860f02062f940de80011f2e13fca5b88ff156605642ad825504be2692098c56b0ad2137c02d8131037206cc0cb85cd0a2e10dc5e386a1093e1dfc26f81f10a86151ca6084b683e3137c31541318ad613fc2b484df00b61a843078103037e06f45f28a5b097a367c7b18437260a19dc025813103e20a4c2e386f3025208f416b45c78bea171a33bc6a10efe137c33b85430a8e347233bc4df1b3e029425e84370a2e18ae5a684ff296e2b22307c6a10efe44ba183c3071dd517de0c18f4c8bcf32a474f8eab098a2b722ebc1d51d0517360dc84bc8a4f194c32293c2860b36ec8378d5c85f30be4182866089bf1a848b4805a89b3370469a81d7194d12de0e7821303721362228c6eb0725113e23284508833106422781df03c2311a227cc5103c633b220ccc8d1a4207746a7435d882a118c22942e3905a114a167c2cf18ba33e40ee8d42859f0b3c62681d719d10b3e0e981d118790b1633b8b2917450b06a1a89ae801b225400687ca84771e8c48f42398222113a051c34f13bd016e02d8dd1083216ec2de86a11b5a4faa050d45d1b9101e68a78f630c5a188c14885fa80e714f429f856b0ad240d43a485f9273e17cc2d08651152e068c0cf823b048d016e11c805b0a8202846e88c7300e601e40df82c10d42151c000929d2246305c7aa8bd710ce27443878623159a3b041e68402814308e42a0817900e631cc2a3853b009a1a8416082c50366047c0db80a10b0a143c3298e1329422faa050c56900b61a84050862d0c4601f414885fb0c8a195481e80a281431c3c4f9852728c206b42e680a101450b1611c854100e60b0403c8c731ba2016c35082c5250a49fc03e862b21ae422476089f308062cbc70f42c580024a740e28bd70f6e35ca160cdd100e61a8c11c4079847201cc05d85470a76013425e8b4d0a2e048454a82d680e71a8427480bb047205e43508c7300b60b040db80731ec61d1a039c2390d42016c63985410582047c03c80010d420f3401481ad19c601ca160d1970a76013466381c5077e2a5c08b851b152a3b7455782c100e508e66e8805b059e0b8c11c81bf250a49fc0de81b30002037c8fe82c51eb21a845d584270f510b164c882d084730b8c1678dd100b60f5c16284890ad6000494e8239037207041ae91231e0d0d761ae8d371926337a1aecf551a5108e6000929d1ba2016c1ae81b72782374494e860f0d4208e42d48d051aea361466082851705109e1d189d484734a746988e171c7e30846dd8cdb050a3ab408692c11e3614f43df82390fca109c6e985e720b90d7630781c50a32128c4c984b7168a14f437d84df0b52312a162c2cf1ba236dc2b4856b06ba0b3c17183d71ba236dc02d852b1c920b1465c856f19fe058459b8c0d011a1f52162c1b7058a4b043dc87c502990b8e1678dd100b61a8417181bf250a060c93f81bd036615a4000807d23fa3d8c86b8f15151625dc7ac42e3859e1a8417180bb19550b8e1678dd11b6e15a42b582e306bb06e40e08c0d19260b12171c49f0c1e12f47248519058a456c96042cf80b61a848cb84e9090a1a8417181c109fe146409c851b077e0d743a386751dce0b3c260933500d62abc39393d086bb121417190350a3614640a184ff036e07046e8805b0d4213c48968d6723fa175c2fb83bf0e4e0d746af47498f823402171c00117de06e42428dd10d4213c46b391fd05c51d1e89690d68e7f0f9449541238dfa048a373cc851b1d19de0c48842889f058422746178086256a0a6c15f029910e624984388c1305d44b2428b85162a9a134c69904d1177e34585de87d703a448143b788e636c21b0ca0b0bfe282210bcc77120e30d40ec8c5483fb0fac0fe42158e7e3812104c5a117ad05561f0815483fb2d041db405b83fa016c0e081bd036e0d8c0c286a1221e47ec703926923fa01bc13a8295051e) (ReplayFast.packedGroup 6 0x171a064c0530082032c0da8ef11f3a3d6a020c0530ea20104063c52b297101960298b8500a20134064806b009e01c403184250cae2f345858bad09420584275922f093e24144914041970a0144197804d0192013c0208063006e2c1c5af8ba9179a058413e84150bba0b8c3c5405380c6109402984af018e2aaa029cce900a6032c0a180ff243232f4065405382760194065814301fe05fc2fe8063084a193c2dd864719d2171c22e86c91f2e483402991f30a8e2c92029c5c700c611bc02985a904862a845bc816d1bad019609d80ff00c617042df80cb01aa26a410f8b3900a604e40178089052e2aa425480ab0f4a207c0328bd917a224948f0854116de0cbc8f6862716a10196031806502c210ac5858415153a2eb214bc5c10b7e331a10fc0ff01aa16ec2de90270c46087c47b40d581fe032c32c86470b8216fc06a8b39204e29ac14b8139005e02c416f40d58196018c21285bd0b8216fc3f08fef177a04e4017808901622aa48bb841501aa2eb23f0c0cb0b7616f4813848914d6495414b8b8f03822d9a09dc0ff00c600dc2128b3500a6032c0bf891d179a11bc4908ee1027612144d481010fc214ac0438b1904ea249c583804502c2410c11c49278a822f2a490c0ff019617042df89211282338c4934941924a2f3a493c0cb171e47fc569492180c603fc065891d179a11bc2e085bf176a04e40178089179647845d4841522ee02c4552491d8b7616f4813848924aa2b4a3a8c99d170a0144027804d0b7a2f345af8ba90ea2250248cc5bb0b7a249c490860112391286025805100c610947708b85177a2b3c25089dd123111762de85bb08ba28949678a2a820f041c2428abc99f70a748874cf98532443a674c0cb0b8216fc671c139198f02c40174cbd890a018c2128657245e109c0359330997309fc3cd4369852e0da2279c07100d613ca655cf2123220e4439493c6928317744a04ca788ea4552650c291072d326e1068d6a9917140484d8bc6990b123c84a46b79cf216ac73e46b18d621ada604caad0a450e2e201838b220d24ae4eb8c088d5f1abc35a809683ab24ac0ed81d518a131de2d091890b45318e717866096832d041ca4c55820a3c3a509c561142531367348e650b4a397a4c0c6cd13021b2a625c5012165312636586cd0d2a18a2621d0b309061482620c05b00792b2e27f92431596155261ecf7f27c130d613e8a168ba33dc42e84c3385020a246ea4c31841a330a54dca9b101d305e7cc858b180d303670b8e1118f6382c0678d4a980b19347f94a6f8bda29ba5facbf502da30c25facd7f02d232f25f5cef117d51426155850897d70ab433d8e4f1d0e19825e3c5010a452f06731852d1a2d2ece2cb877f22a10a2e145839a96d7427491e4a378e2a0e8c19b83df2372450250ec06f00da0ebc5a146fd9e7e18d45b543f58dfa13d4226871f10963cfc1fa4a13943a284c26e8a36943b136c50e4ba5a71e3ce20a9c15325650fa61f48a15281d2e8e268942096af0b545ab4b83891a199c4344b4d8bfa2d32277c4f709dd217627b885c97030e6c1ca91fb13b52db6016845a96af3edc22f4b4da06a29da5a3c68b089a20f444284cb27d23cf20f8c5b703e11b6e24886da968b51049cd475785420fa43ab4a779b5a29da36dc6db1dfe2a9a562c2f12189130e19b84c28eab19f43aa40d18d3a03422e9c705236514d638785d287eb14d479e41a7834e0fd4a39826115892d0699f839a91cb199c47245df889a177a59ec6950e52187c975847925892cde3a1850116b12cc619e839a965f17f4368485d89222172594c17f0c292b760bf856c959b3b142cd4ab38d320cb49944aa787be43043ad4a7994f2363a545c64b0ca61b1253cce27081637f24d2c9a509d1299e07086d494b736fc513ce7d080e390a4ebc27b050a37722c5cf9901c231a22bfc57f0b15274614282871c5126967898d94932f020c03d84f08007000c16d899186ca0eba2ebc5d71b9125f6046808f17c525de32586530d91029615a80a492df41f478c922c92cb0cf478e4829905233f24adce4f25d524ae6a48c6903c2368248dc04900863172489cd871ad235da483d4af1bfd240e125823c91f7183453c44bb897633ec9d848b185123d0244acca1193616ac63146cf89ee124436747e597ea1f9460243bb87d20eea448c67d1d0e3dcc26082af05562db23e0c8b11ae21f046b64881892a13a23e0c5a51add1ede3e087b70b4a169c6cb48438e26468a414c1d903b631023f2c5dd17fd1f063db8e730b5236623dbce7b1cea16ac6cd47b58e2a463439847a98602148233bd1b123be1b22277c68309de15f2336c6770f5118ae315866d1dad196e32d8e668cdb19b431546fb8df63ac2351c6a31d6d1ea67308d8d0b56396a3bec4e709ca021a3b2c083226d1be68e08af28cef19dc2d385a91cb118ae31586f88e930aac01745878a02168c2c347479cfa169c6d046fba02636fc2d28dba8df31de473446f389222174a0246a39b92169c75946779b1616946c4465b9b1e169c731462b8ef239942d38d908c1f280c26889fc860f0c1c82745cd8c96194c36544bf897e1acc33045c780c612a42508aa08a8f275c513454380c6109405d813a8a4f1c541ef833728323b4228bc0fb12dd047e0c28f96805300a4489811f1b5d1386234846f1d09137e24484850d91)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19603281eb1ae9019603280ab815631ea032c047000a342c0b1803304ea01f404281cf1592304454f8a670f8e1f2c3d1822109d64ad42678e16807f15146ba83eb1c3e00c40238e110a8a35d42398d4b000a342c08886190f961ecc01f8275039e07e463d80e12556019470b925b1c3518660028d0b039e2a7a2a2c03f03d701f404281eb09d6385a239c4730a8900fe01f8477800a011c1ce842d9862387a01fce11085a387c0e78047073a127c70e8d0b02c635d42a28d4b007e31ec1078cc2807f342c13a80e3007e08e43e38bd50f46248c48f8e0b0602304201fcd0b0222012413a852d1c36248c70584770a321ee466287ad007e111c8864545808e0e746d38e1e885b10b46a5847383de387a216c0ab18f6342c24f8047039e044454f87c70f464ad41f5cac9182108c65c680ab83f2387a023cdf9015635d40238bda83d716a470e40479bf20a740f58231015635d414a8dcd006a01f4042808113b6377402382750602382c786895522d6127c25c86a1287a38744bc869916c231ec07183eb22da22ac209842d0b4e1fa470d87950a8a058468543eb9c42384468184150c32221c21642319c4211cc2378e170602382a0f5cdf9015635d403e80850102276c6ee8047053a388460881eb0462387c10682071a16352c1f5847508de11a455043eb84ea01f404291f707d64b9470b42319aea05841bc8d0a83d702ac6ba8c11052a373403e80850102276c6ee823104ea073c70281eb18f624ac685820b1c3d24ae0e7827500fa021404089db053a0a546e68ddd046202ac6ba8c111c0a07ac63d80e91c4205844958e1b24661f2c8898aab1a9524ae0b08145182203a414e8e2100fa021404089db1bba0a5413a8f951b9a00d402385191a0e382a2cfc519198908569088c1083d703a46ee808b24a61ec43f69182815701f4042808113b637740e780ab03d606c40f68c7b042a3042055c07d010a02044ed8ddd1a9637fc0de81bf198a30440468e1f000a342c0fc81fb18f638140708966806700146858111021a2b146a5400596163314019817516ea33ac02b8c7b015607cc5bb919501be03f41bc8e17182237e40b48e1d07120e1495b892b0f4a00143cc40ab99d631ec05581f51c3d02ae05e8e05161633140ba822d232a03f470b8c111632352c08781e11c3a129405591291c3e15bc5c6854d0b3d2c660d98dfe961706f46ff4b07a53231ea57bc2f11bba0df46614ae5890e2cfa569c289142d2b3e042827508ae104c6274ac9837e37fa562c1af198912d625a92b688ef14649608cc4815711dc04684a5224e02aa55ece1b1577169c70e4aab840a387a554c2071c3d2a96662822324252a8670d8e111c1614ee29e907c81af037c06b437596ea05bc0b6816102ce386c6fc8d0b198a35ac1c083750a3614ec22e489f853a227a54ecc7f1c7a131471b487b953a21ec1e6917b03322aec73593a30b412a761e693a328a92a1e2d28eb294fb16ac7204a6b81063d32515c43d097921ee15683cd017621ec88e4a259de628ca4eec69f0ed5002e3d687dd0016030a4b3c1e312ce494a4d2c561150122a60c684911151267684e945a8e1713fc3858660932b0f6c7f84961899220f4a3e45e58e3e17924a0cc77239110e6404818d07ba2b945ae43bf8cce4d9205cc4ff0e1e33942208675206a473c09f90750912021c29e80b908720efc26084970cad222e0ac86dd161e277c0a18af08fc33bcc50f46e3a1261f822f2c44d0b6e1cf427b8491114a17943718839158a18ca238c5611d4d04a62da860d1115046e08d8128848f1c747a984f71df50016238846508d6386c7088e0b000a091a493cec5033e519c3a4c2af0e910e1e1718386924b0594086914a92434de467045d78bae356248ec44d16c90be617c86ca923319c42a149058b8240747d848f787be0ea245fcbc11ca9210e523832113810c3e38f85de86133fec18783088d6303ec81e404180821ac2357c0410d5d1f860208c628f1301044d2475780823a3a3a8c041108500a6020802885f3010417c44bf808212fa398c04124ed0af602082bc8dff010474542c380820b0a18ac04106290c260208308859701041654177808205da36ec04112c11aee02094728a2f010428b46918082455a330c0410d7504d6020813486d701041b546598082499232bc0411591193e02093548c8f01047be462780824b722ecc0411e25174602088be8b8f010478845c180824c62186c041061916fe02092fe8b7b010454340978082025a17dc04105f5016602080588b770104936454b8082152a2c5c04121b1048602081208b130104867457f808229f2123c041048d046e020811a8a8f0104795454380823c5a257c0411b491286020866088bb010437f42518e2609442ec4453882a114a1f4c64d0caa1b121a0ca7b089a295a197c69928650cae0ed8d0c830f1c5c1d2860b0e6105060a0818681f333c41a040799dd6010407c807886270e24883840285c7010493941d587b2075214bc6910ead090e34883e8843f15fc2c4413b873a1742068c32b01a1048e053858a81ff1bc409140d58b1e2df2065c6670db9032634c831280cb059457b406388ce2d2a029c0350f11010602080cb03762652020c5bd00a6013c0288b8500822ebc77889628083150c020805300ca01ac0388063084a195c48c80c9245e) (ReplayFast.packedGroup 6 0x6bc0d88cc51822064463d808b01c22e620c8c1351aea003470e928525ea386c2d28e16806704d46ba80051a16064470d8165006607ac6628e1f0462387419a8d4b036253ac60882d504290cd609a8d75000a342c0c88e1b02ca00cc0f58cc5025a1ee43e882310a56387c006859d0ade064c5798089160d08c60f58cc5026a35d40c88e1b000a249468541eb826a35d4006817b046207aa16ac1351aea04140028d0b0a5614b4708847920fa3c6491742319c3a06442d28e1a8323387409a8d75030600348ca8231026a35d400681911c2e387c25282d50a7a0cd463d8b8d22510cd609a8d75001a4a1216ac1351aea08c400683191e01098e7d782d4846337fc09a8d75000a342c6fc8163026a35d40c1800d037a06fc8ca9285198a304401982159c2e12d463d41eba32a385a0c8cc1101fa3c0209acabb1c3601746a582231c3e49146858f9100ba352c55d8e1b043a2dd40db8907203e146c28985ba81af05fc79180c5870a04d2040c48500cb02ec4aa405d80ba2aec70d8e1d17aa121455d8e1b00ca062428c8e0b0a2638740408c7b011e00345ea8e1f018a35ac685928115e61f5c2ce87a7103a497c4aa8c10818b387470f8abb1c36019428c8e0b010231ec047800d06ea088c29585410a7a342c708811102961f5420a84630f8e163c824408197b62aec70d800d16ea121428b4065998a043c04c87b90f8a1f4470e8abb1c36088c0068b7517aa121470f851718f6023c0c9856f0b3a15040f5405d81d2304400680e318f6024c06b403f95d24a7c24f841300ed0036040800d1aea2f6c006805d18f600fc00a81851986017463d820f1c3d017602e8d4b155201746a580651a16080470f406580ba352c0068d7500ca241a040c00d157a35d202ec05d0286031202ec00d1aea08c402e8d0b031202f410980810157073c1ff80ab008d02060c480bd001a017410985991a16044404781cf1aea14ac11c87c70fa60644118808102c250b42ca80c5007e098c80f8df90e560a84685852b04721f1c3d1911909221a4c3e5816107b2038c5b884ff042a0cd41c183b513ae203c41e8a4106a6146429e8e0b1c223874253892286a7386c4a885ab280108566fc8d0b02c2038c0218b750b7e117410a8e0b0a362e1c9148e1a84c705f41d7405d80ba08c60408189017a00347028af704210316040808f039e331408782311a1603143dc87d11c3e0644106949e846333140068d75046253bc3e34231801a35d40e78046842b0b4c10a41eb808e342a079c7bd0131031600681eb1ae902060068d751522073c3d887c9008e342c3de808107b2330c0f5800d1aea2dd432c8abc8103073c0068d7515221ec43e480471a16381402ec20d1c3d011e0b09112801b073c0028d0b001a1ec43e4921516163312006c1cf000a342c70f81f903de352c0fd8e05001a011c6ee805d1c36060c63d82f10a56489c07992671c2d017663d82f10a56059429691131c221f343e587ef0f66489c02f80f304c6385c2ed9300808f013c01f874b008e0b9c00680051a16387c0f78d4b022207e463d81cf00ba386c0b2852d1c2211e470b80f32212489a02ece1f03f2011c451800d0a5607bc6a58c7b011e00146858111039e121423d8e171c224aac2cd87af0ade1da2023c04f1c3e07ec70281f918f607bc6a5803f008e386c06282730bb60174242848108f60202062c0471c36013c006852b000a342c70f81ef1a9604440fc8c7b008a00fc0e7802d045e08dc6e6803504de51ac708874b011e12142408e171c164aac20a90468103384470b8e0b082a113a023ce1f03de352c0028d0b0222073c0b280470f960522023c00d0a560014685852d1c22011c71081651c3e07bc6a5811103f607e463d803f039e020423c8e1701e648cc6e682370189020608881fb039e0204062c865029202ae3e387d30b3615bc5794081805a09bc22d404788fa29bc2f68b6c801b387c0f78d4b039e00146858111001a386c01c87c7008e385c0fc8c7b0f961ecc04780f3018a1344055405d807e1d2a023c1cf000a342c70f81ef1a9604440068e1b00721f2c41287b30f8e1eec0fc8c7b011e011401f804708c2121c23f84791c16384401b841508a61e1c2ed8d03045e09cc1738a8d07d63042023ce1f020a073c0028d0b03de352c088800d1c3600e43e384eb093e02aa006c0051a16387c0f78d4b022207ec70281f918f6087401f81cf16ea15740c18047001a13340828087015e377418882f111e601740a885b30a7e14dc3dc8b431ed21d443e6886f073a0cd447787ef10024b045498352801b073c70f81ef03f2011c01f800d00a21d2a006ce1f03f2385c07980051a1607bc63d81cf1c2230341188465001a167a023c485090211ec606403f88ee342c01f8d4b039e011c0d78f90808f011c1ce803f1a9635d480f8065836e2a9201fc03f00fa02140e78065085a02046ba80051a16133c0dd84731e3214644cd44738a7a387a040c42d00ca062401f808100fa11cc10e8e1d038a2f5428c8e1f152e3c3c49b943c899f02040428c93198911ce05d8064885b011c1ce84731a1600142164473808e386c032849f073a133c6ba84730f461eec48f8c11201a28b46624473808e04440e78472899f04440e780ab08e71f1c54f40ab8f461eec1f58c11256a02aa1f5c1bb201a33120f5c0991989)) (q (ReplayFast.packedGroup 6 0x18ec048893f2982136c01982330b2a1864475423380a23a64385806d00e22524296856d1d4d00ce064826100ba01440258091127e530431d84db006600344a685a1039e1b0461080bb066624c2048c0910176012c0288091093e08cc064826100ba18ec019800d205a24f4a6086470b42073c039423380ba1564048c0c901223cd449740918192098431d80330122199c3418051009e23c426e8ded1d3208cc18e86a9112e23047608fa1126908ce341804f00963c2c188893507b23d942ee918681230324130863b0cce00cc025800d00a2013c2f2848d09a62efc74c80911f024d9416985fd0bba4dbc47a40918d061ce444c8897111a2304048823328ee3e8413283df0fda0a9a169c0c904c2014402594c10c76134c2f2870b0cce00cc006804f063a0c9418883d9026a51dc2d5907111921b040b088590c8e397c9b282d30d6f1f7c6e9464780a2012c5c58c208c773cd44b543338b1e3aaa02ec2610192017431d864712721dbc36b86b706651b5e2cc88d68d6f01b4035822d0b3200f4028804d026a34847388fd51cf9191e2ab806d00d6007400d804b009a073c116893901423c1c6738333807a1bea02ec0c90c760174028804b001a16aca6081350dad017606482610c760144025800d0dae191c0258051298204d4838870b0bca136c02e80331146234202ec0511d32012c006806b00de081c2cc84011aa600f4199805d1fa63a9a323c3ff11bd155e39283f30aad18ee1ec82830afe28722cfc14319a5098613080c90c7516461ef891684c3164439f8b3304c2191c064804b001a014436b870b03c6167c4748917276a0f7c35b473f80a203242c8804b001a1b5c2f282f10b3e23f2385c04b001a0144026945f1a551b5e73c84c51ce1164606485910c771b5c49e45918b221adc064859f276a18ec47446b781921b5c4bd463b80da01ac30cc22d0b551796025800d00a2013c6f584c51bd916ae025805120e200340268d4103ae1314695459181921b5c2c8459f81921b5a2c8c0c9009600341ec806f00e224f443988c9110a16444b88959097e18a44b1860111261314757459187b221cc4638845019225c42d5859f0e0a2424028804b001a16444b891b512c60f641bd931f009a1b4456b855d0eba251a2d5c39d07464e54484459f8d1e012c006806d00a21ed42c885fd0d9a0e3c7cb45919c7e131471d4559a8b216422abc3451f9d144e1e088d48a13169441443c389fe260a064c5090a263bcc3bc877f0aae01b40358761078608b4474822311d20144027804b127a032480283e111f90f0e9c2896300da014403780710b320f0c2b68947127a24241d78561089a0e8c7194557922e1de49c2876112c6155c4a585590b32251c49e856109ee2b44268868b089a1e1449788bd12b219bc2fe8f9a8ab301b4035804b009a01bc038822d11d23864010455780da01ac028804b0b2e08b44748781127915463b08a1c8a970cdc1214545912e508a289cef312e11426779893d28aa01440258509297a3a6a284cef328aa1424028804d0aba154c4a34509a70a014402589ed12c61134a5e8e950b4a3a6a267c6e50dd61c4c5c044bf80a2013c34a9104859f0144025804d059d0b16025804d00423c1c62282c480671a84035806f05ce0c8401944a78d0a5092240d159215e14842a8825f8e1e097a23bca3314ae21fc5314473933a48f2230c7050e0600044f343438e260d0c22e445b8cfa1284157850888a7199c26e844f968a48f2216c685091a134c26443eb8d1e03044b04391854217921c6c68109b648c47b34385901e232431d43839de627c2062c38d01890dd66a28c8914790d8e111939c86a71d3476487230e16191492183851d7902d624b80230e9202d425f433587ba413a16ac6b71b4109de26e873e847736843b68d4e8463071c0e5821581fa08b20f5c5010afd029605980a480cf152c2ac400d801a019c0c8c1cf149d019e0068c87009a311c0de9213185d0036643800d1902014464b804f18ea0134623805718d205840f58231042a30bc1b181c1036e2f8c6288191008e00c403387cb18de09dc79642319f3203bc1668004842b01349098c4683d7088c634414d979204b2033d0070b860134623816100ce324428c81239952169c652406780a2325c0c8803100ae105421787e90f2a019c2548ca8818f0b240e6400d809a311c063814d02460034617419188c6119c64885191949048e0a1814d018e013c0268c7504f6311c0b1839d00a2325c036806b00de24041c8872b09fe155c5658519192232a4231819117c63004075812315d600120c8c1c1190d05360c88c6f029a0b4c643414d869e007c0c88c6f018e013c0268c7504f6311c0b18051192e015c5f1803103d630bc0a687cb190e0b1c00280eb15f2285c2318caf0e1a32420f5c1eb18d206f464341eb990e0644637839d058e474a0c8c0c7009a311c0b18351185e321c0de81c1036e31a45f18c511e0e32a44be82390faa1f1c2c7823a818f01346238051192e14b40638ca4826b07ec527403386660012006d0f3029900160c8800d026a35d40f580050066335c07b817b045907ae09a8d75000a00cc0c88cd71c3e07ac9518c1083d7331409a8d75000a00cc0c88d4b19ae03dc0068b7524fe38741168e1b201a020c3df85170f4e4a3470b41919c3e04d46ba80051a16) (ReplayFast.packedGroup 6 0x30843608c9e80df0fcc0378ee2895b41d47948f4e85d312343428667106a20f442c8869095a403c17484a68bbf17fc2ef45f187420894207431b8d3a09c476085510636115406982608bab2d645fd8ec10aa2107c8e6429f8b1e0a7a2d5c70507be0e8c45b43ef81820c8434284db094e225c3fa88371e6e42f21b8c66511f5069e05d940906e20fba0ccc199034d0fbe19682a927c1067635d8a8f0566439c34c83ef092e06749ee802e809b013464c85a918c1135625f85c686b3136c38d8f8c830f3bcc0c3400d8a0e4f7c00641878be2281c5078619140a4e644c68a03093e183c2c7848f122a1d0477c887110de21b441e8801108a3d7c2bb86d30db21b8427d88a30dba1dfc4e985ab0746516c2b285630bfa2fec505868b030e16e426a8a090f361c3c33583590ba9186624f860f140618462c7885a8be3127c58d935b0b263bcc4c68a0f140a183c38c856103d616ac4e945e5910618922d5c2231da242ac2d945a59d2e15fc799459f9de626d20f8c4f703e1099e133890281630aac9a54071804e008c058807082531a1c1508128854705ec7a6429f89ba3dbc3c68b7a8197199c26e939b11421e3c44c8f5f06421a1c24780cb1fae15ec7b7829f054613e427d930e8b2305d47a645838eca46522bcc4031955012e0258d808ab31cac3a845578d82403a2a9c78d1df109060ba919482df1c0c38a83df066e0e8c51b852712ba46e42a7816f102e22b4120840d28b603bc30883268aa30564870454f866e0f7ca538ff88a273ce487e8fa08a1f10ec01744f380ba16221a1c87f20b23b4a006c00d0685116e006845a816b003405a40b9801a02e2278c00d10f512fe0068926885300343a44107801a041a210c00d16a90fc60068c08843f003410f43d5801a1df21e9c00d112100a6006802885af003416b43cf801a2c7a1e1c00d26650ef60068ece87330034700436f801a38921a9c00d1db90cce006839885cb00343aa42d3801a0dba167c00d11fd0b160068968858700345ad42a7801a1d2a141c00d0cad09960068ac684c300345604233801a1c4210dc00d15850646006850e826b003417240c9801a153a048c00d1571021e006897480e30034214406f801a2ada036c00d084101ae006888e80cb0034558405d801a2aba028c00d155900be006802e809f0034043404d8b4e169462f404b94fa38f2019c6970941007e3418b62803b1994a1b401b81923aca006cef30066003400e89630122006c00f805c803700cc00e896300da006a00fc71b1212014447e8d09118a3b7c91e891707e2287200ec06b00e2019200dd19511d2017400d87530066013c025804d1e0e0b3c111877b0d7a26e42ee8cef18a6077469f400d8066006c02e87530ef201bc19e800d0e56007c1e1400d8066006c02e87530ef201bc4748971003a01b49338233128e00346aa406f80da012c02681cf232a3c1a00fc34f00da0134038856d0a56050c10d858a801b012c006804d1fd6158409a8dbf015634ca00ec01d00ba012c3a98779069e006c02684191a424de42cf401d80ba164498d801b8322006c00f801d04c201b403583d10176050c0e6822d033252ea00ec01d0065007e00f801b00ba1d4c019806d00d601bc03884f109d60ebca5d81a503320f3c33c91950b421b0c53c401f803606441308917017600cc00f82ad079a3dd488e8709206909867ad81a5122d006e0c4805d006601ac03883df00363bcc484904f1f5623347b2896300cb12fc278405185520cb434c9016803b0f4c9b583d50d7213ca00dc3d103222cac1d8818900ba0144027801d003601940a182651eb606b405d81cd04c207b46b2894684cb00cc0358071211613aa032c26507a200cc038814300ca0732130c28307be252c130893c8507243c367890a84c32174a214191832206640cd818900ba3bcc4a5891707be28044318282832309840c8805d0ea616840c4805d034a23541ef88e9054e3eac46690e511c10996036806b24f50986036806b039e08b40e7805d0ea60144025804d04c2069425d83d908063b0402e8033099a43e43478689126909860c881cf13fe01720c8c04b009a098426c819104c301b4035826104ca39fc0f6822c84cb09840d9805d04ca066c0cc83d900a2013c1ef890f1aca242c836890c84cb0f8c1ef88d120a22352130c05d04ca09841ec83df0a250986132818900ba1d4c028826111b6069446a8e7f08063b0446e8f6511d2231476f82a78cf6413c1ea88d284c309940c4806d00d601bc038856f1c3209841de8e7e84c30174028826111b20d4c4744265833252ec0cd81891f060174779826512950a0e848893c84cb0f642bc83fb102623f2130c71d111101762f8855700ba0984048c091006509863b9826527ae09842a8426580d609843b9803300e20994275855121150996036806b045a007400d81ad058a23a2130c261009e013439283ff1661098601986c307a21dcc359874100da01ac028804f009a08b4392857f067a0a0c1cb8761297a154c13082c5117e2362130c3d100da01ac03780711c32271c2c1944d05860732064d4b31d410176064805c8467251c2b089708193012c006803300d601c427880c9127a4ed447480c1114623f2064c03300d601c497e84f0812301ac03884f080bb3cd44bd403380da01ac028804b00de01c4064826100ba))) (q (q (ReplayFast.packedGroup 6 0x34642b780eb2552008a075c093015e03646438077098a16742cd8e5703f6098a06cc0af0016346409a8d4d0222133403b80931cd239ac0fc81bb0a32306472984bd09460234076846b248e1f843d087a30fa203640c9856f1db632ca06cc09303763064018817b00163464022814703be1e54728827515d62a64027800509122742057c4cd1899003ea72830b001e001203bc093035e39ac0058d191a9a044408580af1ca614ac049817b00ee395c0dd8c19011a03ac0e780d881d739a4732800b1a3200e43e38c4d0f4611e408c925e80ef3534005810b015e394c20a8d19022239942958093037639a460c80eb095200e48f78076821702bc72980930ad239a4735853d1cae06bc0dd8d4d18320234254811901eb03d492f40af8a3239ac0518c191cca14ac049810b189a03bc23f800b1a3205945c88111011a00e43e387cb0f461ecc05785171cd2321c5a7942c815f024c0bd81f903f6321c72880e1151a494c1768de71bfe040c14680af048a11fc72b92511cbd04d60d780928217024c07580ef835e3532075c1cf012605ec0058d1901b307749418c86818706c46a640a38376024e7358d9101b239940bf85191ca639a42d48e5f012611bc2318e6d126e395a049c0d91cca05fc0498d911cd216a472f8101090a013c13a85191ca600dc735803b001634640b0804500d220ac051849f255e10ac72b841324b1028e06c8e651b2239a42d48e5f090a2554049cd911cd2024c2d38e64812739ac0bf85191ca6364473485a91cbe306425481c925ea321c95a87a5103e4abc30a8e56807703c472f8b9101de03a40718dff1832321c0498b61096612e417d400b801639aa011c1bb1831003e13c8de68017028c0fa8175001638ac0078aef0fce33340858169233a395c024803b1cbe119401180c30dde3062011ce2b04f60a1414482810056379c6ff8e6d1b9e008c72940c381da1e6a01dc54124cd003e0518c4d03ea0902005c37d1bce0de4728803b190e003c6a681e1011e0bc405181f5026e030c3d887ed01d6015c57a8c190376333408781351cda002c3dc900d248239946398e56826f039488d8dfe826b3334210829d026a397c73280e7249503ae05181f5172205dc389817504fa49a4736400f8076321c02b80a303ea2e440bb871302ea2b8c92281af036215341be8e65199a306472b8de702d6119c0078275075d003e07086170f361f7400791828077028c01d81f5172205dc38981752246072c82580028147364407580a31cc903ae0759245038d0486205800481d703ac5c88c9b1ca219643f8402b9c560a040158dce81eb1e9440f92ae81d7150473280d99b22028e2d38e6880c705942968e531cda11a4018804501b237fc031842f10ae2084415882d06ba176c2ee860b1bce03ac0344063808a39b4729852d02ca03646ff855d082a11a401880f5105a21442b393cf0c261e2c0748d910146018a07ac0d91bfe11a4018835d0bb6177430086051bce438c075d22b01c2321a06cc469006203ac14387950f16438c3f4882d085e18041ae40a382ca394c88d81cf035e39a46a684a9022210ac8f7814a80c703642968ccd00c6446c14c83af039e028a031c55d279e018a06cc55d030205ec9e780631999033e0ae816302be013c7158ccd052a033a049c09301ea0364090880709d1048607a93f0805738ac5c8827b050a0a246f38dff005639b208ed07d1cad04665c880ed01c2397c643811783f2145a067cdcf051e379c14e8e6d010a01ac002803504ea06bc0dd8d4d183203aca7887a50fc61eac729851d019e346428c8ca71cc9033e5c885148057507c09b82ca804748dc1498b9102060b3c732802b199a008c715818106ee227c7288e5706fe01640908d4d1a3214b40ef80a3075d00ae1678e65020648dc1498b9102f6045c08c811d24d6024468c8d4d2292395c72f82ff05fa14b46438419019d008e1678e6502e20e74236810b004600ac11b8293199a0ef412c82c90b86306421984a91cd110ce8b184328a2b1454348448189fe120222cd23912fe14b41ae43298202013a181c4ff0aaa156c2b48458844b0cb42748ef31e620ca43bd82250766283477981cf065a0b9c5418a470d1e13441ef8ead1cf21d6c17e830303f6081c4628ded193e183c6dd8d531dbe0b2454885571ba61ec458a87e321f50ece7798a30844b0ecc7988ef3039e0cb4173831d13fa191c51a8a1b07be2e8c73c875b1d5a0bf418181fb119237b43078dbb10b20b2411282270d6e1aaa1d9cf311de6198c44b88370766280c0e784dd0c310ece7798f310cc6226432384dd177e2f0c33381cf05ce195c73c8679091a22341d98e5f1aa60b340d981950336183c6ce912e8cf30f7c5254663863a508c58893871489195e26e81cf05ce0c0c30782cd1cbd191e34186851495155e17383b31cbe39e416683030c1d0ca6779832d09d2073c194831d273210045d985571462287c50d803d09b6191c25386ab0cc64d642fe945720820b1c21f82a70cd9191e51886851442124444b8837098e11142268ec1145d155e18e85571472291c51d887f10c22164a118b110d0217f45fd8a428aaf0b9c18e84d10aae2954530858f10b62a022abc4d10cce1a142538899112e20cc41b86470aae50fa323ca4d0c4a297c31dc77f1f5d18661738e5f059a183c05e842c8c1f) (ReplayFast.packedGroup 6 0x2ec709406f80c6031c042807b010601bc602816302aa0502042c33f00c601bc3668085018e0cfc0318c05078a1b342e68adb0ce24ca4a3d8e4f211a1a5495080950c52149423e8398810b021403e813d06d9031e0a180c6827b013c1618368818f01bc1eb833f00c6301479286cd0e261d1478e836d030a013c92e85ba80df050c19f80c72899018e09e806f00c618aa09ed31d020a4654780813c80df1c9419f87130e8a01bc22e41718ef22a8a0b1cf2506f205cc853413d827a429a031c485067e050c78e8185289a0a540278101020e018a0aac3ab075a013a0a6c38f0666428a0a5c1d50475028e05185511d820ac415a8349157d05260a1866f088240d467282510d7a4ffc028414784c216fa09bc4ff0cc104d63508996825f0ad418a830d062d04968458c4a823b05544c3898e80c70ab403193d92746043208cc46f1801045ea6d8a3480671d04019410d8eea002a085d035088219d47bd84c1090e45aa026c04d112903f62fe87031e7103c68ac85230a42097c2f940ef907e19a2076c5fb239a17d2075c07f00fa04140818c4881b31c4c2dd896481af0404162400d8e860032067c73d0f25030e9d981a6815f02ec1e940a387f60c6a049c33d0ba902463818ebe80e30f4403840898dee116a03bc1ff01ad01ae1f2825480c71d145f540618556099a023c1d1008d017e39e84c2807f1cf42e9403b8de20fd2001c17d000500ae5308a0d0fb2291a011c6e508a1002e015800b00763642005c02b01be39ac0058c8703f24bcc031400b801e39940058d19007e14b472b852b0056018402f8023199a057c07380e51cbe37fc23c8c55260201ac38486a10bb610c473693cf0c3500fe015800b1a3200fc03b8c8701c207740618c1880ef520c01f81cf00c7448c01181ca807f002c03b8d188057003c626803f001634640118ccd012200ac72b8479001e39940058d1900463334086815f008a2e440828c5509d619bc24f80630a56157c83e845726023c6472984130d2a2b3c627842b0942013c41581810f8638ac097828520060aec6ff40638056395c23c810509d6127c01f8c87001634640118ccd021a057c647812d03ba1efc6a687a7256a024a015c03f001e39940058d1900463334086815f008a119c296879b00c604140158e53001e39940058d190a5a119c0118ccd021a057c4299179029a127c30993f11cd9018e0118ccd001634640d48c8e807f00fc735402b88fe00aa01fc00f007e395c0318c4c805709d40158181009d018e0078e65001634642968b9125ea353404481f92246145c60c847f090e018a044c023199a002c68c80a31b2100fe0078023199a002c68c803f0112364481192f51a9a028e0e88c8e81132e440fc808908f2145a044c00f189900fe0078e65001634640118ccd021a057c295907d1ca604b43df87a7104e00fc72f9023254607e494c8c190112491a049c1b11831003e73580a31cbe002c68c8023199a04340af800f012602bc3fd81b1190e306425a8e68815f024c007800b01b2073c82681a88127002c68c8023199a353405780931b2102be6a6800f01b2002c68c81dd03be321c5cd8e50801f0b9c0118ccd001634640578d91001e3534049c1d12425003e17380cf012602bc6c8800b1a32081400780d8812702bc04940d98046333400592131a3102be057800b1a32008c666810d02be4a4464380d9039e07bc6a68125244d03660118ccd0016346493f80fd1a2a3062007c1d9001e3942067c0af0146397c0058d1900463334086815f008a1e6c232846b1cae14ec72940af8146397c0788d910146397c06f80e724fe07e464340a38146008c0e39197030612140058d19004633340e78c92814739ac05181051d45028e97a8093801634640118ccd012306a490940778046323c6664023812603bc04980a31cbe04140bd8023039e08b2011c00b1a32044401180770122394a03bc0770016346428c8e6524720472048c0930046002c68c81110146397c0828e6b0122399424280cf029102460518e5f012606ec60c8e690952041403b817b001634640228165247211b472b8479009e046456740238146397c04987c70f46008c73284850a32394c73481bb1832023406c925e80471f1c0058d1902ca024464380af1ca611b43e788310fd204440518e5f0046121c23c8e6d1cae14b422c842f0c02159a011c00b1a3205940488c87015e394c23680370f96024c0518e5f020a05ec022804f004609d479640238126008c06cc1191cd502be0518e5f01262e4423f81171cd50246049809101c2008a048c08f001634640b287cb0f661f1c08880930146397c082817b008a489c17380af1bfe024473692331b9e0a4c027847f08f2394c72b8037082a116461a87830bb6379c1178272815f002c68c81650f66024c0518e5f020a05ec9278de715ca39b423a82870442008a051c077012604d46a680a301be03dc07e8c87183202bc73280d9098a395c83e8e5301d61f1c3d1924881d704d46a680a3012603dc64380af1cca002c68c816503ba444a06cc00b1a32059436a40af826a353404980a301ee03f44be8c19190e133403b800b1a32146472984a3230a13142888e57082649c2051ce6b1cd2036464380e7026a353404780af0016346428c8e5301d6028c60c925f224a2bca075c09301b2321c09a8d4d0016)) (q (ReplayFast.packedGroup 6 0x327a194d19f01b10ace1e685be83bb0acc7b68b0c80ab0c6402a41bb9ab234ec0ee8cac80ab0ca40de817b0ada3a5c0a183af03764a6c98a927f0b860154a2a907b0a822bb44ad832d12750fa615183a3144901560bd929b037a170c98a81af15160fa494380550ce200ca2e1c34b00150ca60de83290b7f5154005432987fe49fa16dd2e105b651ec8ee93fb090e0ca20e5c627039516ee342887d10b2172c35286a7047e133418e807a8b5712240c2804e8b1b0bfc1d9835b069a27a477a45799de62b820d4cef30351071e77981c682ef3bcc0bb45679de618ea086cef30219157e779864680573bcc01544619de6118223bcef308ed156e77988428aaf3bcca0543419de60d022a8cef3174515367798a768a8f3bcc5a645459de63f2a160cef305810d86779836086bf3bcc1af41179de6045a2a1cef31965150677993d68a773bcca48452d9de65032292cef31f25148e77993108a3b3bcc4b945179de64d4a28acef32015144677990148a133bcc80844c59de6239a261cef311c512e6779896c896f3bcc47c44b59de629d2259cef3125912b677989c4892f3bcc4e544939de626ca23ecef3138511e6779894488df3bcc501446b9de628e2234cef31331119677989e088b73bcc4c244599de629c222bcef3149111467798a5688773bcc50744339de62812218cef313a510be779891488573bcc48844299de6298a20fcef3134110667798a06882b3bcc52644139de6297a1facef313dd0fae77989b087a73bcc4c643c79de626aa1e2cef314f50ef677989ce87333bcc542438b9de6290a1c0cef313590dfe77989c086db3bcc52943699de628421b2cef314fd0d6e7798a5486a33bcc536434d9de6291a19dcef313990ce67798a4a86673bcc51a432b9de62a0a18dcef314190c367798a3a86173bcc53242ff9de6298217ecef313e90bee779898885f33bcc4f142dd9de62792165cef313d50b167798a1a85873bcc4de42b79de6264a157cef314410a8e77989d884d33bcc4fe42599de628ba12bcef31251094e7798a5c84a33bcc4d3424d9de6272210fcef3147d070e7798a2882e33bcc4f340eb9de6294206ccef31411035e7798a68812f0d1c0c8406580ca0adc10f83c70932126c1a6802e80df07ec780406d924234ea031cef304ae19c404b83d100c6168c03689650ef201bc0758f0080df3bcc3bc869900de100c0358e8280db09340318699012e19541e883651ad632ac036840300df3bcc3bc806e80db05ec0dd8f4d27b1018e77983d1012e0934338833d01ae1d14156909900c60f142a1877900da173403782a301b1035e77983d1012e093412b8671067a1de40e180d712ca35ac2bc8269065a201c5598171090e09620b8c6ed06120e2a06bcef30386025c3bc83d1049a19c41a783ad06ca035c201806b04a2334c5cb83811a42094c994911b0ba205c49bc42539a42334c5d08da126f22a8c5bf92f51d05035e869880701ae2aca128c33d0e26100c035933f16822e5c07f869083873bcc04b877907a219c439481c3075a0d9412882d70c3e2ee436242519de6070c1d687290ef219c4389834f0d962cf45d08155020203ec2d190d317ae100c03587311a422a8c9bc8cd283871ca419e89651ad64db4790409787a215fc0e187250e8209343898a890e623c841b28097039a09343388f4d00e201420e1c6970afe1c94126825704a60f445448097038646547a6822d12b60abc03f896504a218a20e1c24d0e4a15fc9bd87410d2e0f4404b86710e26050c280864f0385025e34b87410ce2025c02842af82721c941ff8d6b037606f416d800305763a1c3a082af2572210215dc34727010abe1278b53055e10a43878051087642dc28f4061868e01820ced0f518f906660cc819c856b12341f541a183423b9214cc72b07121552148ca1317550a3e19280c682632a6c09841278ac21c6442688b5174a14ba063c4db0992131c0638126851b0cec1464153832a04e40a9412f8d3e04ba146c339261d069e48981a7080e102c6fd411d84c21154760406b80d60472143caa3209a3c7a142c681259a1512140c3750f6e142425d427b82b2028c25642738a820c62133d30d141506060c08cf318ae078c6bc402380464d6a131c18d04bf0f7458e416f82de18342d54259a4aa32843144255890641e2128c37701da107c2fd424b8d320be2122c71d003d02960cb80d30149019e19e809316b23b04138806701fd08ee86f8d6b038900b6366847d0bda0a449788981005a17a211bc71f1239088677989ae83ff169c7d241d981ee520c2c641d785ba35f4125804e83ab1a3c36d41d1866e1c144534187830e167a006c723264200320a3cbef210e02ec25e84970926051a0e3c9e5138a298c9898a068353278452489c12626280a0d3c9131c4610246f84181986e075c19540e798f236e40738c64818b061494d4009801244ea023ce5d177603146dc81b71aa23aa432c8d2f008e070460f40c59b722eec71e8e5d080e06dc73b8d510382307c7548047018a34ba023c08d01d2011c3e387a30a32497c7444177a7ae1de20b9c6a11b25058e389835b08b905063509076827b30fc69784b703ae254c64e40c7894e53cca1c409598fe30b41a88c6c810b19449fe408387ca51da011c7210e820ff4760827117f64cac65f802326ce151c95f407ba10e) (q (ReplayFast.packedGroup 6 0x439c18d41778546163c16e411f89ba136c1624105954649140a540c58d8a11fca4340859ab2077c69d406f8852163c512406583560192036ce83195a078c69d400f80de003c242806d228a02141a594550d664ea2042c00f0e6a003c24281050306013c14a8107084202140df8c3c810b013c14a82da80df465c007c08500de0f44007406f8a920214062806d00de05dc08f82b90d9a1d3c2ae85bf00b62a0418d832b0a4e0fd20bbc0c5045615a40aa40c59c120f4406285be820715142cf83e306d103de19583e306750316042806d276e1c948b881f51c12031419e828a818b01545e28e08810b01b40c1834b28aa175434b822d27520154704914520f60cf439293ad03ea07e41cd83d11f622b7c0f4406f809601bc036905b1f5e0a742d580f7018a0b3c94e86dd12ae2e5c042822b00d501be06282cf253a1b7432486510d9501b6081831900aa42dc704806f16ee073c1a7817700d9040e0d3807f00fa47f41538102834f07fc0e583d9073a060c10e822d07fe51542df81bf00b60f4408f83af052a30f40d3832a83ff1c9c0e5837726c617e42fa85bf08f614e432286510caa06fc0b191fd010d072e2958489253a012c1bc834f02aa1b740078103161e33ec0e789df15e1069e9e48ef482d70004704410382061c4c54c837306f60ddc85b925d0b7a162c09b86510cba3b2a097c34b0009047600683ea81cf0a544c8404b853a17542d54003839a000c0d3400d823a039c42c800d0096148c1c0846909b61aac2fe845b0d0e508c81a82b6823b0034025852301ce21641c0845b0d0e094433286a909b611a2073c80f0096116c006838129560f4c000923d05f5012e00680478696228a006c00d00961674023404b84421d040258705012b1b7417d404b808e012c073846929560f4c006841f0e821b7417d8337074604748db83570eb202541e3816b0e2e035415b80b9018504763a086dd05f60b9c234800d023a1d641e3411d900a22e4401883d106a0e8c38b85b90d16516c12885fd206a14d415b8543084a403c26886c1095502563a086dd05f60e8ca5583d3066e039c1738469001a107c39d823f023a22d445788ad110a1ffc1ab8759078e16dc38b868b0f3e13ec09687b90fba2a4c2f085fd0c02025208ec7410dba0bec1d187231fce011c0e585fd0d7e1ad4a2d812f0e2e0f1c08e893283972fec96d83c70b720942078c40d081e09fc11380f081cf003420f8469092252ac1e98741098a116c28b82a10d261b7417d83a30ffa2c549ce91a7137e20344088fab044e0c7c422886301ce158c078c5a70dea15ea073c23f07463b4436886430bfa171404ad2db04a1012e023800d083e11a4a5586970e820f643b083fd08b61b741e982a105f60e8c58a939d234e2034408831d108a218c9fd85fd08e61b4436c81fe808f52ac1e986970e820884023855d0ac2267c3918f8709fe1554292935b0dba0a64171837908b60bec380939d07461ff410e8de1234e26fc095804b05d608fc35c83090129011e023822101ce1c0c10d825081cf088402387410dba267c006841f29561a5c0a180e7115e3d7c43f82b70cde0f440e540e78dba267c38c833d160a1cca023c0e7044252ac1e982fb0e0a011c128935b0746116c91e89bf101a08fc4228b2f2575011e11082fb0e0a52ac1e9800d083e4d6c023845a81cf0884a5583d3001a107c37287010e261c3c29282fb04a2011c1fe845a808f16d41d182a1247a26fc407880d108a1b442e28a4108d10036285800d0d2e1352006c00d008e267c2c9848111da06bc0db865a808f11a4110800d056e0f4c34b8501232613bc17d83c707461c1419b8ed3116a22bc43e87ff06ae04ac5e380f10a421c3c2fe84250b920942006c00d0a02011c15b846909a21d041108319216e169443c87250ea20bec1d1942f0ec22e24716832d0a2d011e234899f056e134428084c526423e241108319216e16949388879203236e40238e95153a039c0b68cd9088e0e941d18ad8801b15741e986970b2646fc0068f3b1e4e08840c883d905f6197c0c48307162608fc38b9323078d13be268871f089a174ca61862504fa20ec41c883d1096211476f887102260882225d41b119243ba146c5a3133e0a3400082fb0e0a0882146c4690bca142426d86850d42131426183eb083e4fb438e84f70922232446284ef107a13242638001011e112c17d84ed17a6229419b828c8bcb11a4350908b09d2136c2edc6a109da3ab204cc3370746413c207809906ad142e0d283f387e60192118c1430e26140457f919315120dac2b641cb8e821c4c3928a890c9e08c207cc1430a06141407c8050816302c42bf40898a16017404440b1817602c40a181cb00a103ce07987a48bab497437f94548a271c0c30085128b671c7c2ef45338d1e3e9a063c641018d0f9e1f3818d191a41346a7425d9b8a51b474041138ac214bc29985b30da61b8408982230e662a7c20387cd281e0ed43f782a504b9174e2f28f3c80831934325864917f6010499d45d180ba13022e1c3d10b7d099e35084950ca617442e1818704ce27da2e8c6a10ca6262c133c5d104cd170e2e1846e8ba30d2c9dd45c389360b9c06e86a1110212544fc82670182164c64e4267886612544fc84990916170c2cf818713f6250c13345c3910212544fc83d309360b9c06e80c10696) (ReplayFast.packedGroup 6 0x150c22283c7051a1ca41f383f301fa09420a6c14d031200342c3414d933e13a44628f5f0792139c274899f029a08cc59b82fa8467267c27484e7029a0f4c4628edf118e211408e8221066e0eec22d8b2317f50536464888504420f1c0a6940708d1053608e868907a608842898251023a088438a800705f60f4419e86df04662a2413f814c89cf4f544cf84e9118a3d7c1e4c41f09ce471a1b8c345118e211408e82210e2a0b04a2d82fb15b60f241b844e9823a267c8188468878304741ec83df07820f4a273c49108d10fc61f880510272143c28f437186e20942272c49f023a107c2a18c84818b1a84a3a402b818a00aa097c6a1025d137e96d802a80830104015406380c600aa0ccc19900550cbe197802a85231a8414842558d420952016c02d00551356624802a80471a840114149829200aa019c0330055042e350810a89931a842b3410d8d420432061c0c30055131e48c802a804f009c015424b849600aa255c90500551226350855a88ff14d4015447b8d5e00aa223cc050055108661e802a881b4f6401543f58d42151a1f9d2c500550fae545802a87cf50ec01543e3967a00aa1ebc96f00550f563508788879725dc01543b38b9a00aa1d7d22d00550e9e33b802a874b0f5401543a189be00aa16bc2d700550e4e1eb802a87234ca401542c18d420b021c7c6a1161109ae135802a870f2c0c0154381a80600aa1bdc6a112bd0dde35d802a86e71d64015435b9efe00aa1a8d2bb00550d36350853a86975024015433fa76a00aa19dd3af00550cc69d9802a865b171c015432b8b8200aa18dd2eb00550c1e3508d9485ff1a8487442f78d423cba17acfb100550bae7c5802a85cb1a847da42e38c3a00aa170c62100550b6e30f802a859f1afc01542b98d7a00aa15ac69900550ac634b802a853b1a5401542998ce200aa14ac66f00550a2e335802a84ff0cc4015427d865a00aa13cc6c300550976273802a845b1a8431641ff8d42188a0f1c4e500550766365802a83a71b2401541838d8e00aa0bec3a707420e0a0a8c3bd095a11f417082c2826f136c2644125a6420492013c67d004d0096158802481f30f4407c40678e26019a073c17d01cd04ce0e78c8e8227305c09940ff8d260e4205ac6eb070d009e01380b4804b00949ee40f78b32150204cc72b1ded011e773824f05ca3392015c099070203dc18d804705fe03fc195802b0676522c1a6402b87fa00aa07fc04705fe03dc18d8113013300ac1ff802b01ee0c6c19584ed00160fec19d854b07a20fd2015c137039e2a0407b831b008e0bfc015852b069603fc3a78b97065643940ac834d118e23144668d2103aa200476f87910222054436e87c707ea1eec3828098826f0d2c07b8047005604dc195872313ba060a09bc04705fe03dc18d8113a0660e0207fc0f7063600ac1ef83db06564e6419d40f7a95603fc76a818901ee0e0402382ff06560f945008863164e13c41d940ff8796043419f8713026e00aa07bc2b90055011e0238381005603dc195834d022606241b583f507ca42944628edf209e03fa089c02b069a03dc0238381022646241d985510656439c15a833a822703dc195802b008e0e0418d836b07ea088c13c40ff834a0c6a07bc34d0056164c28380f720760eca07bc0470702088c01585930a0e127c26884e91b72076464e80c106760d2c81c4047a79600ae015818906b60d3407b832b008e1b3c17f4047808e069401540f7a956011e1a6802b03120d6c18d804701ee0bfc24891c710be218c42288cb0a660cac07f83f51da62a0207fc3ff06b615fc01d85671de903de0cd802a808f03dc19d834d03fe00ac02385a309da3a8474e930d08bd03de18d8381069a00ac0c4880a805703dc195835b00560bfc07f8ef50e3e0d342268ec50766154431285d329860fcc41d8839107a09f418d884b108a3b7c4388113150103fe01582ff06962cdc1a683f501ee0cac01582ff0d364ef41c087251146436c19d851706360a8491e80c10d26203c3fb883d05ee42ec12d83b301da143440e402b8ade03dc195802b07fe0d2c7d781e280570d2c1c082230ade03dc19588a321b600ac19d40f786b61c741a680f70d1e3d2c0e9833b03fe08b4464883d098e03fc1c083fb0ea615442768acd1d05074e3a9834d01ee074c18d868f06b61c747a588c51dbe48f42e183f483a703fc1c082ad1ead03de3a983df01ed03fe76a80ff067607fc18d868f06b61c741f28f4b118a3b7c464883d045a132c12e83f5209e074c13cca37150109761ad868f0e3a0f947a588c51ebe3b5418d822d291a0bfc4648885166e3bd445d85fd071e1532116c48d09220ecc76282fe83ff0d6c222844d1d823bd207fc31b0d1e0d6c38e83e51e96231476f8f5f119222143fb81cf0ea60b9c91e80c11152100c1fa88b305ea0bfc19e825b063a08cc3a180ff06a22d64540948f1de9017e38284f70e761c64452805f109217f4841911483d313dc38c839b072605141ce8531109e1faa0f1c35b134a3bd41a682ff0b1a13dc2a38b688357206442f85770b4e103a0b4cc6718a630ac5ee8c5718ba05a40d541df89ee414a0e5c74704b906ae01888b10f2e1e94a6940098f320022008c01119762cb448d8a2315b1039613c80e505d6415a0d3c4db061e1bf445d4183823a0cec18d834d05fe03041f340f781ee))))) (q (q (q (ReplayFast.packedGroup 6 0x218481b402ba95610ec214829f14490086a2a8dd100110066382870302e1004617082db009d002639280090e821404387845d00222c6c00c870f0a0209941a483470346160406483f106de402456e401980121d04280870f012e1172008c7410a020024387845d0b26025a004c2b1012a0ac40f580090b2e001c0108019005600b43a0858100aa0cac14c819f034612bc1d3843505561cdc2c9907d0a0201dc38680110ec20e443b2830121be088c0894011833e165c003859305621dac15c8249002248eca5687e702ba19b402687c10f6e06e402181db05da268c6d48a23064d004615c824906ea12ec10b82810b5215b4025815d00d21014008407785320ac418d8183273e1d94275876121be01f437f893a805b00241588021003200ac2c08741005a015615e8757039900b600480210a42164c280831910f20064015924507ee160402a9009084615b40c28395072e1d840164069856206043b0839080ab032414c82ab006500ae2cb80070b260ac47629287038a192c24c91231bea0e9c29083a106323a5c63584eb1d8e135200cc0090b2e164c01081eb056242dc7bc8521003215240158ae3072900ae76292870c9612648cd8a6b074d006601080090b26165c15890b70a4214043b080191d8a4a1c3258499188600aa00cc1b3029a0026010850121162c6c4768f89264200240d981b1003251fc85940198bee3a1a004c2b103d61dc4476819f264206447c48b1b21160084280805500f2110c8be94a326b641341fb865f071208f40bc933d0ad20de4325800903720b244aa81d6801345f4638933d0a5605e42b4822f00ee2f9c030862905ae037c61d800902d2368c00c80690f32208c3d294ed0fca2ff41ae8bfe80332fd40be8e311af6360c6b1801917f212a42ee89ba801300240b3816d199100265f38c71001201fc75a84e1010e37a464a80e51c19021e3cb840b1bb101fe71a8e450f2e377a004cc3b17ce0024664807f010e300466a407f88162fa2004cc3b18e201fc004840b181d002604380091729021e2058dc280ff38c403f81191802118c71c407f982630543cb8c0a80f342cc240946e80ef4cf42b4817900c2013a02ac2b103d61dc41758f890cbe192c58d8007032223b40108055037201dc03c91fd23f6021c092407989b23e2432f864b26420b6468882bb26460b7c181845f04f20b3c2f7828900f216a409e407997c232c46dc8c03076e138a03bc3fd2099015600381cd22461b9a010c055163604fc0038021036a06dc03b81910b2648ec03f40778562015401081b70e8201e48df8593035e01dc32d41af8a021d04396851b152901e62808055004206dc58d8d6b00f216140da800700ff01fc0f08855000501fe2808055004206dc58d8d6b00f205342c240799636001c15885810ee21b9c81e89530d622fdc03f807d079610743144021963604e402a82b10e824a1c47683cf0c96126c2c98d6b00421d840d74021800e008406e807914e506be6b580070e823c1c0bdc64b00f2088202ac1eb056205ec0d78ec516364a1c4768f4d0c9612642c983a71ad601542f58f4d232a15241d9876107290216a2a8007010a3a0a110d01d0765057e0b3815f19ed0416a2a8104841337bc74182f1195906b615683cd25ae0aca04dc09b1f1206b2094c04702e2004c33283830c1a011c23084f1017619f46e8820920d2172c212823f098212f42588d5f09161334288831d260e1aac44b88c108621194094852d114614749ed82fc841319943068877102a230444d8431268614b445188f705f9011e05d867d008e3b9c2208139049e1742068c2a91d822fec2f680d1053645fa0f0cc831872316467a41a19d060784656414d8ec2002a08ecdbb193e34c46a986f9152104560c3859f0bb209a207ecdd11145025625f832c80830f4411840139ba2002a006c27100823b045fd893308aa0b3c37583150505001e08e82210e2a053400383c11e95001e07e800707a61d1404a8221069e231c422811d07462c842fe800707a600341a288c7108a03f4395822109e24f4c0d089f304a216e41e3829d07e61274263400d800e0f4c0068b0d06e1003622d800707a603f408e8221231e27cc1284007800e003408e814d04421c540008012800f0454006814d023a088438a800707be0bec104845b023a088438a84e506620ada104c8c51dbe003408e83df022a107c110871507761b843798468822b00340a680fd023a088438a836b0027001c17d400d91920534110811d0e7208cc2fe824708d2003430682c104a22fec81a845b056e0a845c1400d841211a408e873904421c544638247046617f400681d1022a0cdc0c488c9107a23140a680fd0e5614ac26284c30ade3b1415b900f237a023c222841707e613f41e380130c0217741528251046a08fc26f4209823a1ce41108715118e091c119800d03a2107c2ba833704421c144668791118a3d7c4638801098a04741ef8527074646dc1ab847501e1003607e84ff001a0bec1b58208848f0474318863d046617f42db83c717f60a5c22d423381fa13fc0068233048e0bec104c55928aa0822123c11d118e211459082208467231c42280fd044204741b58b2105f505360a6811c81fb047407e814d8d1e11a207ec11d133e11a481888c51ebe231c422884b044200342b0814d083e13dc7d28247129e) (ReplayFast.packedGroup 6 0x1a1438e9031154e090c1ef88c9118a2334984883d10b23b7c3c88245162a17c419280c680ff04a4001407d9e92167a03cc19b0ade083c10681fb023901d61ec933a80d333ac0d0400b8006010426e80690016296494b8399258611c2005c0690006137402092c300ea4f2c0038223252e36ec018800a80eb010496181170006137494b8eaa80d30104034805b021901a600184dd00820e64961838f00020bf40b583a31c7d0106006800300c6047c94b80750b2e010407e81508083000c031811f252e01d42cb8041009e199c1ed806880eb0ffc75e935b0fe619fc03a838b163611bc1bf82a10e7a199c0278489050901d63f980750866282c58d89e9083101d624687f30cce01d423e836d0b6e2dca03ac7f3176e39dc03a8497163627a425640758e7a123433382a100ea1e7441f842c80d32dcc5df8b930ec22eda020c041030d018e07b800c809f1234247830c808310bc21584190b1e032a001c0410666000c006403d8bfa137a001c0410666000c3f08599007a0ac49d6403d80820ccc00187e10b324714134939905860c84343800105460cdc44e82191329000e03480410666000ca558269009e165c157852b007a1c94031406980820ccc0ad8002809f0104006833280070104199800d00820ccc00183f904d1000e020833300120abc27b82b10a560b142488069144a158400182590f0a253c2268ad1046e1a2c5b481c3109a212426685a90bfa0a2c41e8f5f03a61c3c26f90410996471c1498b57087e02f40c482a7274e31ac6d5400380820ccc295800303860a2c171939f20fa4102001c04106661c84512856100120abc16284f705621d042da870300be049c15187f7067a024c1ff826b03d20b0c12d83db05421a4c179831d07a20f8c54482a7009e02dc001406980820cfc1994063944a15840208333058a047c94b8ad11d4e3a945d8800104b21d7c151805f866e017a020c1ad00c60b0c02082a30a9609a2031c75300d24b0c03180071e620fec13483df00ef4a5c08f8e7880c701a411183e5010623343c8807704d2018c2084077844601041518a37144901a60348077000e0f94111804100f20b0c0ee825907d24f2203cc34500ee001c1f2822307da232c3ed8ee50312079c06082c480ef01dc7a4826880ef0ec4034ca2500820a8c134833707be12cc12b87150e0a0e8c0b791b90a9e070c456870f047e2c8c1a8404180d214ac02082af05a609a43a99455069e40cc445800680d30b4c134833d0fc20f4451283df21ca231c422821b218e070c1ce87030fd5018e1908ad5058501665f6813317e1015e0fc81fb062d01563a0869f0b11013615c8487028100d620182b504fa0c4c17a4025944a0efc22b402189ee163c7eb878d0b5d003600687410dba0cf4000814307a2018ca26400d806a0084003800d004a0b74256836308510096111802509261f642324025831a088c1ee91ab10221f6c0f3805508ae03041de400d800e00d4010804d00ae063415887410e4a228c1fe935b004a1674006846500ee0164151400d8a56063411183dd04c646ac21c817d07460e7c4078811102e12e422b888510c61f6c208849100ee15f40f381e5063a289427a86d909f602f405f8311017200344db825b08b20f1430184490bc5015e003822305620f743a0830d05ba10a41fe83a3081e0a6413e8373069612ac40d81d30826096c44285fd0d164df2026c021006a001c6e880231146088c1d881a9038e013424980558746098a010c03503d6001c1118020806314040d981bd28ca4a1c290870f28fe466a010c0090042002c620800707ba1d043b7859300aa140402b9297052236ec73c8549036606fc0de94650ece38fc9438d531842336c290870f02fa192c0c58031025a41f412a83fd0dc61efc74c8eaf15fa2b4a02bc4951d8a427c05d867d06f606cc0db81350476044a02ac0211b7e0b942a48ea7213e390c02a83a3143100d6034800900020024a55826700421d04005811518820b9c190812f07aa3bac0b980c505fe0af416382cd213e2f8402b8f970d362cec17b8e3f1ba636ec753836718663abc01a8d3880b309f415484ab018613cc0448f43065e173c02c834902ae046a034c1ad00d101de2c78553164d01a6003822300d21d0403b80790b3e061c1fe935b04d2167405c80c280f3001c111843b08de0b9c060807908621b742ce84330ac2328c85b83191b7901e600380c107c20b9c1a783a300f201f42a491fd01b6316a03ec19d1af101e600380c105ce2e7c03c934f21ea360203cc54923fa36f203bc72508de10ec1588741000e0bac451859d0b3e030436e843105320e8c3718c810a9231a2034d4ab1ba211bc451804d0b3d0156266909f13a901361f786350c5e18dc19080c1217a1fe409b402d8e0e16ea015c3ff0991008e214802b005a008c22b8491295610ec26d804d077a011c22c85b50cca2dca026c721008737449684023805a00ac21494ab0876001c22b8043008e008a016c0fd085200b400394ab0876010c22b401d90b20072021d48b077900b6015802d0cca011c22c402d8852115c26d8491078a00aca55843b005a0ef49cc845107ea0c3a016c491078a16dc067889707ea50e2015c429144a00ac003845709a600b41e2929713d211442cc8dd11d5900b6015800708ae289421487210d360d3422884f711ca)) (q (ReplayFast.packedGroup 6 0x41588009082a0c342098719108e1134129828b055200cc2458b47109a22d42978ed109ea15fc16e404180020a64004874104fa0cac038841b01f242fa01bc58f082900c6171838720fa0fca016c5610e32212445791150e5e11142fe83f280571464005c4bd0015009616b80ae8047078c515401fa0fa0f5c0f184bc803b02ec356401387fe0032005c4a3000500060128023002600040058753003a001c961801f119200ac42c82dd0252088c1688003021a468402d8031252e3c12015c01d000e088c00e8007004a231476f83350312004c0058753021a016c9618023146e10a40189189252e1bea012c1ad00020074003800b07ca1d4c218808928ee088c76640238046000c005801d000e1a0c99788cd0f22231476f800107ca1d4c111840f025246ac044402380160074003858f04ed007e04180068027000400e800700160f943a982b30026007c2fe80230752181c46488c5119a1fdc76f8791004a10c416583b917f614b2012c3e5075223343c88ed880470f941c1843b066e40cc0fe824308520e142808189077a20f440e8bfb0006115c1a0886a803f0f94341801f00460e0c21d8451066e1c740fe91b90a02062444b881d0049008e1d488c9118e21644228b210252000c1df8464803f0f943ad88c7108a007c81982dd164210a200fc43b164210c2005c001003a00340d682fd06d2002c00e800704464b0c00f818904be0e8c1cc401f800e3b14185818d0b42356200ec00100860074232838b003e52ac020807f08de18d4245810b043e17fca4d805506fd007e00e8057003a0ce404b802306fe010c1c5800108ca0cdc086803708d6007ca2c8047061a087c38381f0803f010c00e838b06720f7c7b288c51ebe025c011837f021a00dc23592c30006047c94b807710fe176c03c830c803b013c00e8f4906d20074027801f012601f200fc01f003a010c00080951e92282c0238fa101b20d8446486650059007e00e8003091a008c03e808709b6013c94b85db003a000c246802300fa199c021802b07b2043401b859b0a2a019400f8a0b169210ca015c01d00061234011807d009e4b0c1fd8076803b136c02792c3008600040e7873d003a0bf409482cb07be000c94b85b70e363e842ed80770cce123422588c900f205dc174401d8e7a0ec426d804f25861a140e78337003a000c94b800b08a62efc1ef8aa70bb60e1403b818903f60ba4107820d0b1e047200ec04f021a0ec426d804300025164023867d0056011401b810305de125c126801d07090116961859b1156011475080eb089a035a022c3370e7a136c34280a300ea011428a8eb707be2a9c9e28571118500de02d803680eb199403a8412814719941af849100eb17fc1ac830a809f0004a558041163601fc31a848b09220b7420c84db089e0154256404380ea122c58b804f000618d4000804308ca025c19c94ab08de0154843837f099a113a04bc00108ca025c02b404380ea122c58b84910086028c185404380ea122c58b849109b6000416e863529561c8420c844f008612b2051c00109162c5c16e80971e92106204bc6390c820cdc1ef8a150769018681a800280af3d24237404586ca29642d984b4806f374401b848b162e013c00180a500aa19f405d804709820fec21b843d04c201140ca802f00c209b41168f6917f60fd404b4045806e122c58b804f000619f405d84c1087a421c0008129008a47f46f9404589162c5c0278003014a374433e80bb098210dc13080471e8a4c341fa81ff008a356c75c83a30ae610a2022cdd107ea393402381fe806f374415480370336516494388ed252e089432980570df500de03f8045023e4a5c01b859b0bb501166e8807500fe0fd402381ff008a025e2cd8eba808b01d41fa8dd1008e07fc24f81cf05ce02ec6148073195e19f403f800109fe1cac4a8837b008a47ec80d404584f61bac7a2403780fe01d4961811f252e3a9c27f93cb0a56073c0ac89511a623ca4112804502ca053c746812f0f9600dc236832506463cb2043cf31001501d604b808700fe008c03a92c328b2166c05b80a3045244ba05bc13501470fec0684075a52e047c96182a9044a01d42ed807700f2166a04bc0a3010d02567988430810f01fc2af80230002073c177837f09263d2403e84b7066e040c043847d279612b443981d511922314466883d10b23b7c3c883b50c6e129c2f8828e810f01f425b81cf010d01fe6e887631ba2008c07b94ab0082228c1bf847d092e136c0d385b30bfa40d41264023804603dc03f809386420b9c00092c3000a0bfc18382b3012610c41d1843a81274b0c1598f97288a11ba044c3a3056610ea03fc00100fe4c4c19b8243073101fe1ed82fd01261192015c2e702060c8434382a1005601fc3ad402b86720d94005830b008e0e3433284b480471a1c000802b0046022404a833914b20bf41b2923d089a203c26d91ac812b0f6c28a855700ff231476f923d00fe1192011c02b2956010404a8b1b295601040008023262604a204ac46f0866282c26d871f0bbe0ca4187402b80560224000809508ca11ac5ef8338812b00ac044800107620b9c2bc807f0a660bf49898398812721cc03fc3db0542232446288591dbe51a458a807e81133d24237832105ce136c96180051e920c1c1b484330bb609142cd866728b2000a043c33709b6) (ReplayFast.packedGroup 6 0x515400081a503461604195840300d6037408281ca802700240098009001a00442d1850728aa00044a08583003206f40df92c9001612641d983eb0bee120c57d4019801216fa008c011001a23b40048013836616fa008c009001a001ca2a80010022219c0508013034a00d2009c8ed00190046004800d28aa000400894e504424a1c0d2819f0135004600385d71f0a067c81f82210135003600980090b42001ca2a8001004e0084008800d00da06cc1208591088e1032008c00928aa16840138bd7000e000400c82950052194c016802f03760664008402f8002090430481d8805b00240164029801200a4016c1ad080500a60048001052a51545eb800706ee092c00882410375009e00494550b422f5c00090f519d6520c94c809d056a021404f8019052a128200cc00928aa16845eb80010006160c7568019004e43d4a7282210495009e00494550042309c2528eb6804300240039455042a06c40ba81ba8033000414c4013801251542d08fdd000d00460048001056a001ca2a8295005200440d980a1061244ba008c00106750036004800728aa02142eb80691ab100260d6800d00020ac49d5801100260004004843b083210cc021846e80270034001801900020ac41ff93b70e4a4ea40018011001206b421d841908de10cc21885611da600cc4568a0b105e004c88a84452942430c9cf91d1059e013403d401980020a54158874107a202c2009c72100021c3c018401180020024031800d003211442148457002600441a083c513d2000c14a88ab008a0ef41ed802107060cdc07f80470e0e1162010c001001210a44f48003001a0ac49d681cf0286333c580921307560eb468d83a5040207d46fa937480230004158806300264edc00687250e8209ac008800100c6006401d83bd05420f6c13582b100264edc3928451001210a427b8457092200343a083830dd248f40c4881110c611dc05d802307ae0a9c9cf82b9028d00660108027003200b40008009007a12b4021800307ce00bc126403d804200ee0008372805f0004010826b0026009c2b08019005a1c8400487410b6a1c0c01d80670afe0cf458084ad0a0a140c1d6804303d2000c1378295074a4ffc017403b8002008400c802706e61584390800105620024256805f092500b6000837306fd006601380210e42018c00082b100120f6c00c830d09ee09ac01d87130afe00c42828503043e2c040768703075a09bc01680511ebe21fc0018295074a02cc1e140198542009c000800900421c84031873d0d2600641f9844520fa11fc01e8003008646f40778252807b1c8400083f30176007a00cc02100020b8400682db054e009c38c85fd08e60b8c1ed856100121c8403182b10e82004c9db82b9007a0b7400c8491008600b40018f5f238e06240a3403d80020ac400993b705720b3c16d8721028615fc58085030096055407691cd1ce639bc6688e0301be0df426b804902be0c7c56c402780421c84006800100c60ac43a08013276e09ac01382f90023050c2bf8503160203b41d6826f00a200f49cf82db059e0ae4008847b054e0334084403da0fa49c4290402780c611ac0008009082a124423c802107461c1401383db05421a4c91e89bf0ffa20344088fab101208fc4228863102e00f476886d10c8617f42e284df01d500f62b180f0804f00041b9847c804300340008063001200842b185650ac2105423c846b06da004c345802705f200fc27d804108fa0114001803d10c220f480780bd05e9010638283a3273a469c4df87fd044e32e201ec0010012018c0108561082a0db4235802705f200fc27c84fb07461a2c38b8b270312063c01e80eb0c0221d42dc8473116a014c985403d80c600842b08001001210541b6846b004e0be401f84f5066e1c141d1868b0e2e0104400884506aa516c11f803c8083018c39287410e1e11740008009082a163c23584d100260034158880d107621bc91e900f0b6211f405e821d055202d4108403f8e2e16dc39e803f03a217f4300885f01d640dc030402780c600842b0846b06da1574006802708fa011402040278afe13d400080090ac2105424883db043603ac580839d0b7221140d5402180c600040048021004e11ac186838b06fe13dc00983db0d1a00ec02780910436087a027c33d00020ac49db87250e32002418688af115a3d7c417887f1f1e000c0a281490736087c12d906680771c640278464804f018c01080010012009c20a8413095a004c423825300760b745b58ed28077000415893b70afe052401d800310761892013c0630042009c02a80430006000414a82b10e4a004c9db857f0292015c56884cd27fe03e202bc33d01ae1c0c0f48adf1ac1015627b87190066125c16583db009f3b4c38283370c7d00ce021800309ee1c64423894f16d220bc2fe88ad206a3b440b8402780c6008400082b106da11f400993b70e2e013c00180270afe0be45b58ed0804f0f6c38b85b709ea009c17c8705066e18cc098402780021d0401380f880430034019802108d60db402287170006013e268858f01aa16b41d1886d05f23d7c2bf84f5206d00860278719006600342008673008a000c0ef834300420514232821d0afe01440cb80d30421011633980010089013e0008033001a19cc0218003008b0a5445580a506a601440a9404389a21842019c00d0802))) (q (q (ReplayFast.packedGroup 5 0x39c67c8420801700240088013001e5154000851902fe002c242813905ae001400a8c5117c608e47e194f0802b121407d8427002a48bc00e805c802300240098007001a003c0a280bd04225154008852b002e02ac6ab85a71aa9005e4d4802a80230024a2a800f0026005c00381cf0021005e0b08c2517e6169c11c942d18461f1c2c78b290a321fa460e92af183500460718010802700240db85be8023022c0b080a90f4a1f240a7400f801200340039455001e004410080131a0a32d40da8bf11a6e022c00b40118012003c0069455002234140138d370b52169c69880811a65009e004800f28aa004465a8ced001a34145f8808d1a6e005e07485a71a662ca428c8d2b1a4a12a407a40118012003400394550002082c10680170022009c0ac859b0052289c016c5a7060900a60e481c5000233ec67c8381250d009e00494550002001c006820b041a36840ac859b00ca0bd4081401180120004a2a8007001a082c1068017004e33040e08010804f00240009455000e0034105820d002e00440e08d2680230024315400f8012001ca2a80110026003c0049455000e082c0068c690002083400b8122801f0024a2a80070022004c0068d05001e0024a2a800700220034682801319da2fc40798009002251540068d05000e004c9088cec802708041028c4680230024006800728aa004410382011a0a348420480051a6e0024a2a800d1a0a16a42d38d311a66041c2038d128023002405e812b001a001ca2a80010022004c00b87a90df500866fa8380802f0024108820302f2166c94d926707d62c5a009c12b001a0712008c009025600340039455041a34140e2800f801233b4087812b057e34dc2d485a71a6234cc180810110f21214692849f22f234ac573853d0a510036004800703ea07e40fd81cf28aa00342cd852b0022004c0078d21191e334a009cc47026630ba007c0090002515411481ef03ea14ac00981cf002e34dc65a80211a66003c68984050ad20b5c00240218012043c0479455201a1ee43df87d10f4e064c5a785bf037e2fc200bc00928aa07bc0fa852b0026023c0e781110b7e06fc00b8021296200e43e387a3004e309407080a8804f24945a78bec8043323c66e40178a5607d40fc8229039e003c29e801719be179c2428c92802f04440e78c8f00b2332c54f813b0f8e50b43d18b4e802733b40998cb6802300240de85be801b001c0fa81f903f6001c114822b099e00249e585bf002e322a003c1ad001200840098011001a1d0c00394550002009c0bd832b080601ac06d8ffb050e09cc16a40278012001c0008f07006a052a010c009002600440068743000e) (ReplayFast.packedGroup 4 0x29c0ac80991a7604cc67085190272146c7488a951d6e12a4001805d075d00360049455001a003c6038009001651543518081225d003e004800e802306f409c8024801f002ca2a8c27037e16fa006c00d00120874005800728aa44bc35184851a760564635400d8012002ca2a800d001e06d4613400f80125154005800d001e002410e800b28aa44bc35180810399003e0dc8c26801b00240a2821d001651542df800d0012002c003821328aa44bc35181c50176109a006c1c1184d002e004800f001a001c0e7945500160044009859b002a14fc29b85690ad6324c5788cdf0b52336c00c8713119e0c040e281cd040e058c55a40198012001c0e78c9328aa000400c8ccb1a5a3e5c8fe926906b63d0c275401980020b5c09040158012004c2cd852b0022002c0078007039e51546478d2680270024005800d000e5154000859503361404a2c8b17093200846fa8c43072650a41d940118012002c007800d000e073ca2a92131981002e007800d000e002c00494551b8a073c0088c07003206dc00a8d491b0a04440468a9f0f8e1e8c3e981930b1e02b2008c1c10031002e004800b038216fa005c0090026003400394550392004400a800b0a56005c00e400b801251540038013001a072400a801100160076091820f005a296a00ac00119f6)) (q (ReplayFast.packedGroup 2 0x146758d3b003624940088ce0800b3a0c656807305da08245f28004802b3a847598467039e07cc0f681f71a76006c6ac8cad02ca1ddc5ce40138012515405381cf002e31ac5d340038012003c003800b22ba0034a2a80031d6e00dc03784a51fd650ac756400f80120034005800728aa000427f852b17ae) (q (ReplayFast.packedGroup 1 0x34053800b000e5154000800f0006008c00f8eb7000a44bc7569145150d00160049455014e0004011849f039e09740098eb30d4608a41538275002a) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30284 : (runProg 6 (evenMask 217) (s30284,get4 s30284 0) p30284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h48 h62 h64 h78 h86 h91 h96 h103 h106 h110 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30284 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z744,(R (R Z5539 u103 103) u124 124),Z744,Z744⟩,⟨Z1599,Z6787,Z1599,Z1599⟩,⟨Z2668,Z7654,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z171 68),Z3786,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z984 4),(R (R Z5869 u62 62) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),(R Z6991 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2807 53),(R (R Z7793 u64 64) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4280,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1162,Z6206,Z1162,Z1162⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7199 u47 47),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z2946⟩,⟨⟨(R u68 Z589 68),Z4928,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1377 91),(R Z6530 u64 64),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2336,(R Z7441 u47 47),Z2336,Z2336⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z766 32),(R Z5685 u62 62),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1703 65),(R Z6873 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2699,(R Z7687 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z218 65),Z3831,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1038 53),Z6006,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,(R Z7027 u110 110),Z1935,Z1935⟩,⟨Z2859,(R (R Z7831 u47 47) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),Z4496,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1191 32),Z6298,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z7264 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z633 78),(R Z5034 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1406 32),Z6622,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7460 u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z879,(R (R Z5744 u103 103) u124 124),Z879,Z879⟩,⟨(R u106 Z1755 106),Z6912,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2735 53),(R Z7724 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z301,Z3880,Z301,Z301⟩,⟨(R u86 Z1107 86),Z6070,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1975 u110 110),(R Z7081 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2904⟩,⟨⟨(R u106 Z482 106),Z4604,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1270 121),Z6354,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z7298,Z2222,Z2222⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z695 78),(R (R Z5266 u62 62) u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1495,(R Z6670 u64 64),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7483 u47 47) u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3738,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z941 u27 27),(R Z5833 u62 62),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1818,Z6941,Z1818,Z1818⟩,⟨(R u117 Z2752 117),(R (R Z7759 u30 30) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4112 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1126 86),(R Z6130 u30 30),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u48 Z2050 48),(R (R Z7171 u47 47) u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z551 4),(R Z4702 u62 62),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1325,Z6442,Z1325,Z1325⟩,⟨(R u48 Z2248 48),Z7402,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3247⟩,⟨⟨Z719,(R (R Z5371 u62 62) u103 103),Z719,Z719⟩,⟨(R u32 Z1561 32),Z6725,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2635,(R Z7585 u47 47),Z2635,Z2635⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z748,(R Z5575 u62 62),Z748,Z748⟩,⟨(R u32 Z1614 32),Z6798,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2672,Z7665,Z2672,Z2672⟩⟩,⟨⟨Z175,Z3799,Z175,Z175⟩,⟨(R u4 Z990 4),Z5958,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z7003,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R Z7805 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,(R Z4308 u62 62),Z384,Z384⟩,⟨Z1169,(R Z6222 u47 47),Z1169,Z1169⟩,⟨(R u121 Z2123 121),Z7229,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z599,(R Z4950 u62 62),Z599,Z599⟩,⟨(R u91 Z1384 91),(R Z6550 u30 30),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2345 u110 110),(R Z7447 u30 30),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z785 78),(R Z5696 u62 62),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1724,(R Z6883 u64 64),Z1724,Z1724⟩,⟨(R Z2716 u124 124),(R Z7695 u30 30),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3839,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z6022,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1942,(R (R Z7033 u64 64) u110 110),Z1942,Z1942⟩,⟨(R Z2883 u64 64),(R (R Z7837 u47 47) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z436,(R Z4505 u62 62),Z436,Z436⟩,⟨(R u86 Z1209 86),Z6314,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7275 u47 47),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z639,(R Z5048 u124 124),Z639,Z639⟩,⟨(R Z1418 u27 27),(R Z6638 u110 110),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u48 Z2469 48),Z7468,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z890 u22 22),(R (R (R Z5750 u62 62) u103 103) u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1771,Z6917,Z1771,Z1771⟩,⟨(R u117 Z2739 117),(R Z7730 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z306,Z3884,Z306,Z306⟩,⟨(R u86 Z1114 86),Z6082,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2001 u47 47),(R Z7125 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2908⟩,⟨⟨(R Z514 u27 27),Z4620,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6379,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2228,(R Z7306 u64 64),Z2228,Z2228⟩,(R Z3205 u110 110)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5301 u62 62),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u86 Z1531 86),Z6682,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2581,(R (R Z7487 u47 47) u64 64),Z2581,Z2581⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u91 Z948 91),(R Z5855 u62 62),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1828 4),(R Z6945 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),(R (R (R Z7765 u30 30) u64 64) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4116 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1132,(R Z6154 u110 110),Z1132,Z1132⟩,⟨(R (R Z2077 u103 103) u112 112),Z7181,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z560 4),(R Z4714 u62 62),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1336,Z6470,Z1336,Z1336⟩,⟨(R u106 Z2270 106),(R Z7424 u30 30),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3258⟩,⟨⟨Z732,Z5407,Z732,Z732⟩,⟨Z1568,Z6736,Z1568,Z1568⟩,⟨Z2646,(R Z7614 u110 110),Z2646,Z2646⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z752,(R Z5586 u62 62),Z752,Z752⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6828 u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2680,(R Z7672 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z187 1),Z3808,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u68 Z1006 68),Z5974,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R Z7015 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),(R (R Z7816 u47 47) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4413 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1176,Z6234,Z1176,Z1176⟩,⟨(R u106 Z2164 106),(R Z7245 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z620 u14 14),(R Z4991 u103 103),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1388 91),(R (R Z6568 u30 30) u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2373 u14 14) u42 42) u62 62),(R (R Z7452 u30 30) u64 64),(R (R (R Z2373 u14 14) u42 42) u62 62),(R (R (R Z2373 u14 14) u42 42) u62 62)⟩,Z3339⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z814 1),(R Z5703 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1737 u42 42),Z6901,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u53 Z2722 53),(R Z7709 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3860,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u117 Z1062 117),Z6038,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,Z7038,Z1951,Z1951⟩,⟨Z2892,(R (R Z7845 u64 64) u110 110),Z2892,Z2892⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4512,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u86 Z1224 86),Z6326,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2212 u47 47),(R Z7282 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z680 78),(R Z5056 u62 62),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1447,Z6653,Z1447,Z1447⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z7472,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z899,(R Z5805 u62 62),Z899,Z899⟩,⟨Z1788,(R Z6931 u64 64),Z1788,Z1788⟩,⟨(R u117 Z2743 117),(R (R Z7740 u30 30) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z315,Z4056,Z315,Z315⟩,⟨(R u86 Z1118 86),(R Z6098 u64 64),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u48 Z2032 48),Z7140,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z519 u27 27),Z4676,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1302,(R Z6398 u64 64),Z1302,Z1302⟩,⟨Z2236,(R Z7385 u47 47),Z2236,Z2236⟩,(R Z3209 u110 110)⟩,⟨⟨Z706,(R Z5312 u62 62),Z706,Z706⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6702 u47 47),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2602,Z7533,Z2602,Z2602⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3761,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u91 Z961 91),(R (R Z5860 u62 62) u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),Z6964,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7781 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4212 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1146,(R Z6168 u64 64),Z1146,Z1146⟩,⟨(R (R Z2081 u103 103) u112 112),Z7190,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z566 4),(R (R Z4724 u62 62) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1340,(R Z6489 u64 64),Z1340,Z1340⟩,⟨Z2302,(R Z7430 u110 110),Z2302,Z2302⟩,Z3263⟩,⟨⟨Z736,(R (R Z5415 u62 62) u124 124),Z736,Z736⟩,⟨(R u91 Z1591 91),(R Z6763 u64 64),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2659,(R Z7633 u30 30),Z2659,Z2659⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z756,(R (R Z5660 u103 103) u124 124),Z756,Z756⟩,⟨(R u65 Z1689 65),(R (R Z6847 u30 30) u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2689,(R Z7678 u110 110),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1013 68),(R Z5990 u30 30),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),Z7022,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2836 117),(R Z7822 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4472 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1180,(R Z6278 u110 110),Z1180,Z1180⟩,⟨(R u106 Z2177 106),(R (R Z7256 u30 30) u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z628 78),(R (R Z5010 u62 62) u103 103),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u91 Z1392 91),Z6602,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2446,Z7456,Z2446,Z2446⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3682,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z845 65),(R (R Z5723 u62 62) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z6907 u30 30),Z1744,Z1744⟩,⟨(R u53 Z2728 53),Z7716,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3864,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u117 Z1069 117),Z6054,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z7071,Z1966,Z1966⟩,⟨Z2899,(R (R Z7851 u64 64) u110 110),Z2899,Z2899⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4540 u103 103),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u57 Z1244 57),Z6342,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R Z7290 u47 47),Z2217,Z2217⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z686 78),(R Z5247 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1471 u30 30),(R Z6662 u47 47),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7476 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3732,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z914,(R Z5816 u62 62),Z914,Z914⟩,⟨(R Z1814 u103 103),(R Z6936 u30 30),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2748 117),(R Z7754 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z330 u103 103),Z4088,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u86 Z1122 86),Z6114,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2036,(R Z7160 u47 47),Z2036,Z2036⟩,(R u57 Z2921 57)⟩,⟨⟨(R u91 Z538 91),(R Z4688 u62 62),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1312,Z6422,Z1312,Z1312⟩,⟨Z2240,(R (R Z7396 u47 47) u64 64),Z2240,Z2240⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z711,(R Z5361 u62 62),Z711,Z711⟩,⟨Z1553,(R Z6710 u64 64),Z1553,Z1553⟩,⟨Z2611,(R Z7574 u110 110),Z2611,Z2611⟩,Z3462⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z976 4),Z5865,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z6976,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),(R Z7786 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4245 u62 62),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1157,Z6182,Z1157,Z1157⟩,⟨(R u57 Z2100 57),Z7195,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z581 68),(R Z4730 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1373 91),Z6510,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2318 u47 47),Z7435,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z740,Z5528,Z740,Z740⟩,⟨Z1595,Z6782,Z1595,Z1595⟩,⟨Z2663,(R Z7642 u64 64),Z2663,Z2663⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z745,(R (R Z5540 u62 62) u103 103),Z745,Z745⟩,⟨(R Z1603 u96 96),(R Z6790 u47 47),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2669,Z7655,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z172 68),Z3787,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z986 4),(R Z5871 u62 62),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z6992 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),(R (R Z7795 u47 47) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4291,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1163,Z6210,Z1163,Z1163⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7200,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z590 68),Z4932,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1378 91),(R Z6532 u64 64),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2339,Z7442,Z2339,Z2339⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z5693,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1706,(R Z6877 u64 64),Z1706,Z1706⟩,⟨(R Z2713 u124 124),(R Z7688 u30 30),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u53 Z1039 53),Z6010,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1937,(R Z7028 u47 47),Z1937,Z1937⟩,⟨Z2878,(R Z7832 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4500,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1200 32),Z6302,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R u106 Z2185 106) u110 110),Z7266,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z634 78),Z5042,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1407 32),(R Z6626 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2452 u103 103) u112 112),Z7461,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3690,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z885 u22 22),(R (R Z5745 u62 62) u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1761,(R Z6913 u110 110),Z1761,Z1761⟩,⟨(R u53 Z2736 53),(R Z7726 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z302,Z3881,Z302,Z302⟩,⟨(R u86 Z1108 86),Z6074,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z1976 u110 110),Z7112,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2905⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4614 u62 62),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1271 121),(R Z6362 u30 30),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z7300,Z2223,Z2223⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z699 78),(R Z5283 u62 62),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1496,(R Z6671 u64 64),Z1496,Z1496⟩,⟨Z2560,(R Z7484 u110 110),Z2560,Z2560⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3739,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z942 u27 27),(R (R Z5835 u62 62) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1822 4),(R Z6942 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R (R Z7760 u30 30) u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),(R Z4113 u62 62),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1127 86),Z6138,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2053,(R Z7172 u64 64),Z2053,Z2053⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z554 4),(R Z4704 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1326,(R Z6446 u64 64),Z1326,Z1326⟩,⟨(R u48 Z2259 48),Z7412,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3254⟩,⟨⟨Z722,(R Z5388 u62 62),Z722,Z722⟩,⟨(R u32 Z1562 32),(R Z6730 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2637,Z7586,Z2637,Z2637⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z749,(R Z5579 u62 62),Z749,Z749⟩,⟨(R u32 Z1623 32),Z6807,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2675,(R Z7666 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z176 1),Z3801,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z999 68),Z5962,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z7005 u110 110),Z1871,Z1871⟩,⟨(R u53 Z2818 53),Z7806,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R Z4380 u103 103),Z387,Z387⟩,⟨Z1172,Z6226,Z1172,Z1172⟩,⟨(R u121 Z2125 121),(R Z7237 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z611,(R Z4968 u103 103),Z611,Z611⟩,⟨(R u91 Z1385 91),(R (R Z6558 u30 30) u47 47),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2346 u110 110),(R Z7448 u30 30),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u78 Z786 78),Z5698,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1734 u42 42),Z6886,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2717 u124 124),(R (R Z7696 u30 30) u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3854,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z6026 u64 64),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1946,(R Z7034 u47 47),Z1946,Z1946⟩,⟨(R Z2884 u64 64),(R (R Z7839 u64 64) u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z440,(R Z4506 u62 62),Z440,Z440⟩,⟨(R u86 Z1211 86),Z6316,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2189,(R Z7277 u64 64),Z2189,Z2189⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z641,(R Z5049 u62 62),Z641,Z641⟩,⟨(R u91 Z1422 91),(R Z6642 u47 47),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u48 Z2472 48),Z7469,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z891 86),(R (R Z5752 u62 62) u103 103),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1776,Z6923,Z1776,Z1776⟩,⟨(R u117 Z2740 117),(R (R Z7731 u47 47) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z307,Z3885,Z307,Z307⟩,⟨(R u86 Z1115 86),(R Z6086 u110 110),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2003 u47 47),(R Z7127 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2909⟩,⟨⟨Z515,(R Z4644 u62 62),Z515,Z515⟩,⟨(R u121 Z1279 121),Z6382,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R Z7342 u64 64),Z2230,Z2230⟩,Z3206⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5305 u62 62),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1532 78),(R (R Z6690 u47 47) u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2582,(R Z7488 u64 64),Z2582,Z2582⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u91 Z952 91),Z5856,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1831 4),Z6953,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2780 117),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4118,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1135,(R Z6158 u47 47),Z1135,Z1135⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z7185 u47 47),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z561 4),(R Z4716 u62 62),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1337,(R Z6478 u110 110),Z1337,Z1337⟩,⟨(R u106 Z2272 106),Z7425,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3259⟩,⟨⟨Z733,(R Z5410 u62 62),Z733,Z733⟩,⟨Z1569,Z6740,Z1569,Z1569⟩,⟨Z2647,(R Z7617 u64 64),Z2647,Z2647⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z753,(R Z5654 u103 103),Z753,Z753⟩,⟨Z1659,Z6832,Z1659,Z1659⟩,⟨Z2681,Z7673,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z202 65),Z3809,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),Z5978,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z7016,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2822 53),(R Z7817 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4414 u62 62),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1177,Z6262,Z1177,Z1177⟩,⟨(R u106 Z2166 106),(R Z7247 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z621 u14 14),(R Z5000 u62 62),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1389 91),Z6577,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2439,Z7453,Z2439,Z2439⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3672,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u1 Z823 1),(R (R Z5705 u62 62) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u42 42),Z6902,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2723 53),Z7713,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3861,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1064 117),Z6042,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z7042,Z1954,Z1954⟩,⟨Z2893,(R (R Z7847 u47 47) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4520 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1233 u96 96),Z6330,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2214 u47 47),(R Z7286 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z681 78),(R Z5206 u62 62),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1461,Z6654,Z1461,Z1461⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z7473 u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3726,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z901 86),(R Z5809 u62 62),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1789,Z6933,Z1789,Z1789⟩,⟨(R u117 Z2744 117),(R (R Z7747 u30 30) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z321,Z4060,Z321,Z321⟩,⟨(R u86 Z1119 86),(R Z6100 u64 64),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2033,(R Z7144 u64 64),Z2033,Z2033⟩,(R u57 Z2917 57)⟩,⟨⟨(R u91 Z531 91),Z4679,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1309 u30 30),Z6402,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2237,(R Z7387 u64 64),Z2237,Z2237⟩,Z3211⟩,⟨⟨Z707,(R Z5338 u62 62),Z707,Z707⟩,⟨(R u86 Z1544 86),(R (R Z6705 u47 47) u64 64),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2607,(R Z7556 u64 64),Z2607,Z2607⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3762,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z966,(R Z5861 u124 124),Z966,Z966⟩,⟨(R u4 Z1837 4),Z6965,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2784 117),Z7782,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4220,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1151,Z6170,Z1151,Z1151⟩,⟨(R Z2082 u112 112),Z7191,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z574 68),(R Z4726 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1368 91),(R Z6490 u64 64),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2304,(R Z7431 u47 47),Z2304,Z2304⟩,Z3292⟩,⟨⟨Z737,(R Z5416 u124 124),Z737,Z737⟩,⟨(R u91 Z1592 91),(R Z6778 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2660,Z7637,Z2660,Z2660⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z757,(R (R Z5661 u62 62) u103 103),Z757,Z757⟩,⟨(R u65 Z1692 65),(R Z6862 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2691,(R Z7681 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1015 68),Z5994,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),(R Z7023 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2843 117),(R Z7824 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4480,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1181,Z6286,Z1181,Z1181⟩,⟨(R u106 Z2178 106),Z7258,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z629 78),Z5023,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1393 91),Z6606,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7457 u110 110),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z851 65),(R (R Z5730 u62 62) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1746 106),Z6908,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2729 53),(R Z7717 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3866,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1103 86),Z6058,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1971 u110 110),Z7073,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2900,(R (R Z7852 u47 47) u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4546 u62 62) u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1245 57),(R Z6346 u64 64),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,(R (R Z7291 u47 47) u64 64),Z2219,Z2219⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z689 78),Z5253,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1473,(R Z6664 u47 47),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7478 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3733,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z917,Z5823,Z917,Z917⟩,⟨Z1815,Z6937,Z1815,Z1815⟩,⟨(R u117 Z2749 117),(R (R Z7755 u30 30) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z332 u103 103),Z4092,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u86 Z1123 86),Z6118,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u48 Z2038 48),(R Z7162 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u57 Z2922 57)⟩,⟨⟨Z541,Z4690,Z541,Z541⟩,⟨Z1315,Z6426,Z1315,Z1315⟩,⟨Z2241,(R Z7397 u64 64),Z2241,Z2241⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z713,(R Z5367 u103 103),Z713,Z713⟩,⟨(R u32 Z1555 32),(R Z6712 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2613,Z7576,Z2613,Z2613⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z978 4),(R (R Z5866 u62 62) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z6981 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7787 u110 110),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4246 u62 62),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1158,Z6190,Z1158,Z1158⟩,⟨(R u57 Z2102 57),Z7196,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z583 68),(R Z4732 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1374 91),Z6514,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2319 u47 47),Z7437,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z741,(R Z5529 u124 124),Z741,Z741⟩,⟨(R u91 Z1596 91),Z6784,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2665,(R Z7643 u30 30),Z2665,Z2665⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z746,(R Z5557 u62 62),Z746,Z746⟩,⟨(R u32 Z1611 32),Z6791,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2670,(R Z7659 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z173 68),Z3789,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z987 4),(R (R Z5872 u62 62) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R (R Z6998 u30 30) u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2809 53),(R Z7799 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4303 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1164,Z6214,Z1164,Z1164⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7201 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z592 68),(R Z4935 u62 62),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1379 91),(R Z6538 u30 30),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2342 u110 110),(R Z7443 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z5694,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1712,(R (R Z6880 u64 64) u110 110),Z1712,Z1712⟩,⟨(R Z2714 u124 124),(R Z7691 u30 30),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z225,Z3835,Z225,Z225⟩,⟨(R u53 Z1041 53),(R Z6014 u110 110),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1939,(R Z7030 u64 64),Z1939,Z1939⟩,⟨(R Z2880 u64 64),(R Z7834 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4502 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1202 32),Z6306,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2186 106),(R Z7271 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 Z635 78),(R Z5044 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1412 32),Z6630,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u48 Z2465 48),Z7466,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3706,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z887 u22 22),(R Z5746 u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1765,(R Z6914 u47 47),Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R Z7728 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z303,Z3882,Z303,Z303⟩,⟨(R u86 Z1110 86),Z6077,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1984,(R Z7117 u64 64),Z1984,Z1984⟩,Z2906⟩,⟨⟨Z493,(R Z4615 u62 62),Z493,Z493⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6377,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,(R Z7304 u47 47),Z2224,Z2224⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5290 u62 62),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1498,(R Z6672 u64 64),Z1498,Z1498⟩,⟨Z2573,(R (R Z7485 u64 64) u110 110),Z2573,Z2573⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3741,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z943 u27 27),(R Z5837 u62 62),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1825 4),(R Z6943 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),(R (R Z7762 u30 30) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4114 u62 62),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1128 86),Z6142,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2068,Z7173,Z2068,Z2068⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z555 4),Z4706,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1328,Z6450,Z1328,Z1328⟩,⟨(R u48 Z2261 48),Z7414,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3256⟩,⟨⟨(R Z728 u47 47),(R Z5395 u62 62),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1563 32),Z6733,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2639,(R Z7587 u64 64),Z2639,Z2639⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z750,(R Z5582 u62 62),Z750,Z750⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6823,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2677,(R Z7669 u110 110),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z180 1),Z3803,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1002 68),Z5966,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R Z7008 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),(R Z7807 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4388,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1174,(R Z6230 u64 64),Z1174,Z1174⟩,⟨(R u121 Z2126 121),Z7239,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z615,(R Z4977 u62 62),Z615,Z615⟩,⟨(R u91 Z1386 91),(R Z6562 u30 30),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2347,(R (R Z7449 u30 30) u110 110),Z2347,Z2347⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5699 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1735,(R Z6898 u47 47),Z1735,Z1735⟩,⟨(R Z2718 u124 124),Z7699,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3858,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z6030,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1948,(R (R Z7035 u47 47) u64 64),Z1948,Z1948⟩,⟨(R Z2885 u64 64),(R (R Z7841 u47 47) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4507 u62 62),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u86 Z1212 86),Z6318,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2198,(R Z7279 u110 110),Z2198,Z2198⟩,Z3072⟩,⟨⟨Z651,(R Z5052 u62 62),Z651,Z651⟩,⟨(R u91 Z1423 91),Z6646,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z7470 u110 110),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z895 86),(R Z5794 u62 62),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1782,Z6925,Z1782,Z1782⟩,⟨(R u117 Z2741 117),(R Z7732 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z309,Z3886,Z309,Z309⟩,⟨(R u86 Z1116 86),(R Z6090 u47 47),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2030,(R (R Z7136 u30 30) u64 64),Z2030,Z2030⟩,Z2910⟩,⟨⟨(R Z517 u27 27),Z4648,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1280 121),(R Z6386 u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R (R Z7361 u30 30) u64 64),Z2233,Z2233⟩,(R Z3207 u110 110)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5308 u62 62),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z6694 u110 110),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2598,(R Z7511 u64 64),Z2598,Z2598⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u91 Z954 91),(R Z5858 u62 62),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1833 4),(R Z6956 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2781 117),(R (R Z7768 u30 30) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4120,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1137,Z6162,Z1137,Z1137⟩,⟨(R Z2079 u103 103),(R Z7187 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z4721 u62 62) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,(R Z6482 u47 47),Z1338,Z1338⟩,⟨(R (R Z2293 u112 112) u124 124),Z7428,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3260⟩,⟨⟨Z734,Z5411,Z734,Z734⟩,⟨Z1573,(R Z6747 u64 64),Z1573,Z1573⟩,⟨Z2649,(R Z7622 u64 64),Z2649,Z2649⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z754,(R Z5657 u103 103),Z754,Z754⟩,⟨(R u1 Z1663 1),Z6837,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,(R Z7674 u110 110),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),Z5982,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),(R Z7018 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2833 117),(R Z7820 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4415 u62 62),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1178,Z6266,Z1178,Z1178⟩,⟨(R u106 Z2171 106),(R Z7248 u30 30),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z626 78),(R Z5007 u103 103),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1390 91),Z6578,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2440,Z7454,Z2440,Z2440⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z833,(R Z5707 u62 62),Z833,Z833⟩,⟨(R u106 Z1740 106),Z6905,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2724 53),(R Z7714 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u86 Z264 86),Z3862,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u117 Z1065 117),Z6046,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1962,(R Z7052 u64 64),Z1962,Z1962⟩,⟨Z2896,(R (R Z7849 u47 47) u110 110),Z2896,Z2896⟩⟩,⟨⟨(R u106 Z470 106),(R Z4536 u103 103),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1235,(R Z6334 u110 110),Z1235,Z1235⟩,⟨(R Z2215 u47 47),(R (R Z7287 u47 47) u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z683 78),(R Z5233 u62 62),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1469 u30 30),(R Z6658 u110 110),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7474,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3727,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z903 86),(R Z5812 u62 62),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1805,Z6934,Z1805,Z1805⟩,⟨(R u117 Z2745 117),(R (R Z7751 u30 30) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z328,Z4068,Z328,Z328⟩,⟨(R u86 Z1120 86),Z6102,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2034,(R Z7149 u47 47),Z2034,Z2034⟩,(R u57 Z2919 57)⟩,⟨⟨Z532,(R Z4683 u124 124),Z532,Z532⟩,⟨(R Z1310 u30 30),(R Z6410 u30 30),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2238,(R Z7391 u64 64),Z2238,Z2238⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z708,(R Z5352 u103 103),Z708,Z708⟩,⟨(R u78 Z1545 78),(R (R Z6706 u47 47) u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2608,(R Z7566 u64 64),Z2608,Z2608⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z970,(R Z5862 u62 62),Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z6970 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),(R Z7783 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4236,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1153,Z6174,Z1153,Z1153⟩,⟨Z2083,(R Z7192 u30 30),Z2083,Z2083⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z577 68),(R Z4727 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1370 91),(R Z6492 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2313,(R Z7433 u64 64),Z2313,Z2313⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z738,(R Z5417 u62 62),Z738,Z738⟩,⟨Z1593,Z6780,Z1593,Z1593⟩,⟨Z2661,(R Z7640 u47 47),Z2661,Z2661⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,Z5676,Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z6868 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2693,(R (R Z7684 u64 64) u110 110),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),Z5998,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1919 u103 103),(R Z7024 u47 47),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2845 117),(R (R Z7827 u47 47) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4492,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R Z6290 u64 64),Z1182,Z1182⟩,⟨(R u106 Z2182 106),Z7259,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z631 78),(R Z5026 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,(R Z6614 u110 110),Z1394,Z1394⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z7458 u47 47),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z859,(R (R Z5740 u103 103) u124 124),Z859,Z859⟩,⟨(R u106 Z1749 106),Z6910,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2731 53),(R Z7720 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z3868,Z281,Z281⟩,⟨(R u86 Z1104 86),(R Z6062 u30 30),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1972 u110 110),(R Z7078 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2902⟩,⟨⟨(R u78 Z478 78),(R (R Z4548 u62 62) u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6348 u64 64),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2220,(R Z7292 u64 64),Z2220,Z2220⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z690 78),(R Z5256 u62 62),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1476,Z6666,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7480 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z938 u27 27),(R Z5826 u62 62),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1816 u103 103),Z6939,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2750 117),(R (R Z7756 u30 30) u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z333 u103 103),Z4104,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u86 Z1124 86),Z6122,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u48 Z2044 48),(R Z7166 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 Z2926 57)⟩,⟨⟨Z546,Z4692,Z546,Z546⟩,⟨Z1319,Z6430,Z1319,Z1319⟩,⟨Z2242,Z7399,Z2242,Z2242⟩,(R Z3237 u47 47)⟩,⟨⟨Z716,(R Z5368 u103 103),Z716,Z716⟩,⟨(R u32 Z1556 32),Z6716,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2623,(R Z7577 u64 64),Z2623,Z2623⟩,Z3479⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z980 4),(R Z5867 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z6983,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7790 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4248 u62 62),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1160,Z6198,Z1160,Z1160⟩,⟨(R Z2105 u42 42),Z7197,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z586 68),Z4923,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1375 91),(R Z6518 u110 110),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2321 u47 47),Z7438,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z742,(R Z5530 u62 62),Z742,Z742⟩,⟨(R u91 Z1597 91),Z6785,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2666,(R (R Z7649 u30 30) u47 47),Z2666,Z2666⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3586,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z747,(R Z5564 u62 62),Z747,Z747⟩,⟨(R u32 Z1612 32),(R Z6792 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2671,Z7660,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z174 68),Z3794,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z989 4),Z5954,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R (R Z7000 u30 30) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),Z7801,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4306 u62 62),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1165,(R Z6218 u110 110),Z1165,Z1165⟩,⟨(R u121 Z2121 121),Z7220,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z595,Z4936,Z595,Z595⟩,⟨(R u91 Z1381 91),(R Z6546 u30 30),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2344 u110 110),(R Z7444 u30 30),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z5695 u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1715,(R (R Z6882 u47 47) u64 64),Z1715,Z1715⟩,⟨Z2715,(R (R Z7694 u30 30) u47 47),Z2715,Z2715⟩⟩,⟨⟨Z228,Z3837,Z228,Z228⟩,⟨(R Z1044 u22 22),(R Z6018 u47 47),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1941,(R (R Z7031 u47 47) u110 110),Z1941,Z1941⟩,⟨(R Z2881 u64 64),(R Z7836 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4504 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u22 22),(R Z6310 u30 30),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R u106 Z2187 106) u110 110),Z7272,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u121 Z3039 121)⟩,⟨⟨Z637,(R Z5045 u62 62),Z637,Z637⟩,⟨(R u32 Z1413 32),Z6634,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u48 Z2467 48),(R Z7467 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z888,(R (R Z5748 u62 62) u103 103),Z888,Z888⟩,⟨Z1770,(R Z6916 u64 64),Z1770,Z1770⟩,⟨(R u117 Z2738 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z304,Z3883,Z304,Z304⟩,⟨(R u86 Z1113 86),Z6078,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1998 u47 47),(R Z7124 u110 110),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2907⟩,⟨⟨Z500,(R Z4616 u62 62),Z500,Z500⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6378,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2225,Z7305,Z2225,Z2225⟩,Z3197⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5298,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1499,(R Z6674 u110 110),Z1499,Z1499⟩,⟨Z2576,(R Z7486 u47 47),Z2576,Z2576⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3745,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u91 Z945 91),(R Z5854 u124 124),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1827 4),Z6944,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),(R (R (R Z7763 u30 30) u47 47) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4115 u62 62),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1129,Z6146,Z1129,Z1129⟩,⟨Z2072,Z7179,Z2072,Z2072⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z557 4),Z4708,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1335,(R Z6454 u30 30),Z1335,Z1335⟩,⟨(R Z2266 u42 42),Z7423,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3257⟩,⟨⟨(R Z729 u47 47),(R Z5406 u62 62),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1567,Z6734,Z1567,Z1567⟩,⟨Z2645,(R (R Z7596 u30 30) u64 64),Z2645,Z2645⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z751,(R (R Z5584 u62 62) u124 124),Z751,Z751⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6826 u47 47),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2678,Z7671,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z186 1),Z3806,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1004 68),Z5970,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z7010,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),(R (R Z7814 u64 64) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4392,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1175,(R Z6232 u64 64),Z1175,Z1175⟩,⟨(R u121 Z2128 121),Z7242,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z619,Z4978,Z619,Z619⟩,⟨(R u91 Z1387 91),(R (R Z6566 u30 30) u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u48 Z2350 48),(R (R Z7450 u30 30) u47 47),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R Z5700 u62 62),Z811,Z811⟩,⟨(R Z1736 u42 42),(R Z6900 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2721 53),(R Z7704 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3859,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z6034,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1950,(R Z7036 u64 64),Z1950,Z1950⟩,⟨Z2890,(R Z7842 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z464 u42 42),(R Z4508 u62 62),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u86 Z1221 86),Z6322,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2210 u47 47),(R Z7280 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z679 78),(R (R Z5054 u62 62) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6650 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z7471 u47 47),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z897 86),(R Z5804 u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1787,(R Z6929 u47 47),Z1787,Z1787⟩,⟨(R u117 Z2742 117),(R Z7735 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z310,Z3954,Z310,Z310⟩,⟨(R u86 Z1117 86),Z6094,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2031,Z7138,Z2031,Z2031⟩,Z2911⟩,⟨⟨(R Z518 u27 27),Z4674,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1288,Z6394,Z1288,Z1288⟩,⟨Z2235,(R Z7369 u64 64),Z2235,Z2235⟩,(R Z3208 u110 110)⟩,⟨⟨Z705,(R (R Z5310 u62 62) u124 124),Z705,Z705⟩,⟨(R u78 Z1536 78),(R (R Z6698 u64 64) u110 110),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2601,(R (R Z7530 u30 30) u64 64),Z2601,Z2601⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3760,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u91 Z958 91),Z5859,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1834 4),(R Z6958 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2782 117),Z7777,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4192,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1143,(R Z6166 u64 64),Z1143,Z1143⟩,⟨(R (R Z2080 u103 103) u112 112),Z7189,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z4722 u62 62) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1339,Z6486,Z1339,Z1339⟩,⟨Z2295,Z7429,Z2295,Z2295⟩,Z3261⟩,⟨⟨Z735,(R Z5413 u62 62),Z735,Z735⟩,⟨(R u91 Z1590 91),Z6749,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,(R (R Z7631 u47 47) u64 64),Z2658,Z2658⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z755,(R Z5658 u103 103),Z755,Z755⟩,⟨(R u1 Z1674 1),(R Z6838 u64 64),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2684,(R Z7677 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),Z5986,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),(R Z7021 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2834 117),Z7821,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4416 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1179,Z6270,Z1179,Z1179⟩,⟨(R u106 Z2176 106),(R (R Z7254 u30 30) u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z627 78),(R (R Z5009 u103 103) u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u91 Z1391 91),(R Z6600 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2443,Z7455,Z2443,Z2443⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3680,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z840 65),(R Z5721 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1743 106),Z6906,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2725 53),(R Z7715 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3863,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u117 Z1067 117),Z6050,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,(R Z7067 u64 64),Z1963,Z1963⟩,⟨Z2898,(R (R (R Z7850 u47 47) u64 64) u110 110),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z472 78),(R Z4538 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1242 57),(R Z6338 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,(R (R Z7289 u64 64) u110 110),Z2216,Z2216⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 Z684 78),Z5234,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1470 u30 30),(R Z6661 u47 47),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7475 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3729,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z908 86),(R (R Z5814 u62 62) u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1813 u103 103),Z6935,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2747 117),(R (R Z7753 u30 30) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4080 u103 103),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u86 Z1121 86),Z6110,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u48 Z2035 48),(R Z7157 u64 64),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u91 Z535 91),(R Z4686 u62 62),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1311 u30 30),Z6418,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2239,(R (R Z7394 u64 64) u110 110),Z2239,Z2239⟩,(R Z3233 u64 64)⟩,⟨⟨Z710,Z5357,Z710,Z710⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z6708 u47 47) u64 64),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2610,Z7567,Z2610,Z2610⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z973 4),(R Z5864 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z6973,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7784 u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4243 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1155,Z6178,Z1155,Z1155⟩,⟨(R u57 Z2095 57),Z7193,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z580 68),(R Z4728 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1372 91),(R Z6494 u30 30),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2316 u47 47),(R Z7434 u30 30),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z739,(R Z5521 u103 103),Z739,Z739⟩,⟨Z1594,Z6781,Z1594,Z1594⟩,⟨Z2662,Z7641,Z2662,Z2662⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 Z765 48),(R Z5678 u62 62),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u65 Z1700 65),(R Z6871 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2698,(R (R Z7686 u47 47) u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1036 53),Z6002,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1924,(R Z7026 u64 64),Z1924,Z1924⟩,⟨(R u117 Z2847 117),(R (R Z7829 u64 64) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1187 32),Z6294,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7261 u110 110),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z632 78),(R Z5027 u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1405 32),(R Z6618 u47 47),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2450 u112 112),Z7459,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z864,(R (R Z5741 u62 62) u103 103),Z864,Z864⟩,⟨(R u106 Z1752 106),Z6911,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2732 53),(R Z7722 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨(R u86 Z1105 86),Z6066,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1974 u110 110),Z7080,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2903⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4552 u103 103),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1268 121),Z6350,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z7294,Z2221,Z2221⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z692 78),(R Z5263 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1485,(R Z6669 u64 64),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7482 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3737,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z940,(R Z5830 u62 62),Z940,Z940⟩,⟨(R Z1817 u103 103),Z6940,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2751 117),(R (R Z7758 u30 30) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,Z4108,Z334,Z334⟩,⟨(R u86 Z1125 86),Z6126,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u48 Z2047 48),(R (R Z7169 u64 64) u110 110),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z548 4),Z4695,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1322,(R Z6434 u110 110),Z1322,Z1322⟩,⟨(R u48 Z2247 48),Z7400,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3245⟩,⟨⟨Z717,(R (R Z5370 u103 103) u124 124),Z717,Z717⟩,⟨(R u32 Z1557 32),Z6719,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2634,(R Z7584 u110 110),Z2634,Z2634⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3784,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z982 4),(R Z5868 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z6989 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,(R (R Z7791 u47 47) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),(R Z4272 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1161,Z6202,Z1161,Z1161⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7198 u110 110),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z587 68),(R Z4926 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1376 91),Z6526,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2334,(R Z7440 u110 110),Z2334,Z2334⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z743,(R Z5538 u103 103),Z743,Z743⟩,⟨(R u91 Z1598 91),Z6786,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2667,(R (R Z7651 u30 30) u64 64),Z2667,Z2667⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30284 ok30284)
