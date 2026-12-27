import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s41236 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 990879885126238240) (lf 90117)) (node (lf 8412490009117514285188) (lf 1035947770123173978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 1080966172667281466) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 6051207673089068548108) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1646761) (lf 3408231) (lf 120957419880486) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 6862999537914772619308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131955422724240) (lf 9372063008604333998182) (lf 131955422724240) (lf 131955422724240)) (node (lf 7315693613) (lf 720654009731645454) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 94566926254124) (lf 122058542137406) (lf 12013723795)) (node (lf 33538661720085) (lf 125351036895278) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 10067140630) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114357) (lf 90169885884436) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832378005) (lf 117656804573238) (lf 14832378005) (lf 14832378005)) (node (lf 9224227823600260169882) (lf 1026919677798645812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967062742) (lf 1022435875017654328) (lf 14967062742) (lf 14967062742)) (node (lf 3227907) (lf 101165136543766) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3350935) (lf 8191327234213792120864) (lf 1204363)) (node (lf 92370185240710) (lf 131950321729632) (lf 92370185240710) (lf 92370185240710)) (node (lf 614467) (lf 9150566962934502342742) (lf 614467) (lf 614467)) (node (lf 132506789404873) (lf 91268860657676) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 114361021104176) (lf 9887652990688889487364)) (node (lf 26941189349415) (lf 1116987273641377836) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973368901) (lf 1044959917515800588) (lf 5973368901) (lf 5973368901)) (node (lf 1040495) (lf 91268994875406) (lf 1040495) (lf 1040495))) (node (node (lf 84023517546404981246148614) (lf 8925921326) (lf 127556637229126) (lf 84023517546404981246148614)) (node (lf 1098979476296204436) (lf 119853210615854) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1794139) (lf 1022413883174158368) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 9932603412) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612431) (lf 131950455947318) (lf 6375612431) (lf 6375612431)) (node (lf 8523341871) (lf 981886979388424246) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517664) (lf 990896378270679102) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260685) (lf 118757322850326) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3391829) (lf 101166076067876) (lf 1105927)) (node (lf 11342766245) (lf 1144039658604183652) (lf 11342766245) (lf 11342766245)) (node (lf 15906513093) (lf 1026940568519573594) (lf 15906513093) (lf 15906513093)) (node (lf 9150666052578913616040) (lf 114358605185036) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9664848006) (lf 3506553) (lf 127555697705016) (lf 9664848006)) (node (lf 11215841098488869093392) (lf 981879283209945132) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 9530269710) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 1044913185855340558) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5973155865) (lf 131950321729582) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 1117019159478976558) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 124805576097828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136904835801273) (lf 7010456384819777716246) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1318945) (lf 1035930177802911802) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1080983764853276726) (lf 14161584323) (lf 14161584323)) (node (lf 13134568224772871192612) (lf 1022438075651555408) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522847) (lf 91269800181786) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598057) (lf 3473755) (lf 8117396146029278461990) (lf 598057)) (node (lf 3154468875) (lf 1144046255673950320) (lf 3154468875) (lf 3154468875)) (node (lf 5033746447) (lf 1080989262411497568) (lf 5033746447) (lf 5033746447)) (node (lf 1941675) (lf 7010438366023221690382) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 3539327) (lf 999917870841004092) (lf 14026940559)) (node (lf 3691405347) (lf 9150620983040286703660) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631495) (lf 15234924564) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 8191327224318187470862) (lf 2056437) (lf 2056437))) (node (node (lf 6107389979) (lf 98964972765236) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 837768493180338228) (lf 1531963) (lf 1531963)) (node (lf 6510338135) (lf 1022438072832983078) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 87970996813846) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 1035945570965700694) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 1144046255204073526) (lf 6912925767) (lf 6912925767)) (node (lf 108203214782563847118798918) (lf 14898978910) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359023) (lf 8191327230915257237530) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 7969849211738563002400) (lf 286731)) (node (lf 1368103) (lf 1117012563281772634) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 8855464078357723643962) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227529) (lf 82472767504396) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812045835) (lf 3539303) (lf 101166881374256) (lf 1812045835)) (node (lf 97318390292621) (lf 8412526040109193527340) (lf 97318390292621) (lf 97318390292621)) (node (lf 680003) (lf 1022399588180606988) (lf 680003) (lf 680003)) (node (lf 16175177901) (lf 8117288046444081840142) (lf 16175177901) (lf 16175177901))) (node (node (lf 7748434236364146507923) (lf 1035922479140667397) (lf 108864805060676) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 139646432886830) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288921) (lf 1022408385213284378) (lf 6510288921) (lf 6510288921)) (node (lf 8523817079) (lf 7231871355800711905300) (lf 8523817079) (lf 8523817079))) (node (node (lf 120957017735316) (lf 6442893319) (lf 120957017735316) (lf 120957017735316)) (node (lf 4094074925) (lf 1144013269855109172) (lf 4094074925) (lf 4094074925)) (node (lf 139652943790294) (lf 16845832248) (lf 139652943790294) (lf 139652943790294)) (node (lf 3482023) (lf 10066821142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3260741) (lf 8560289137286418513952) (lf 1597587)) (node (lf 126455045701766) (lf 136347495694343) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663171) (lf 1080981565830070358) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 8191147079233580695564) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11610988683) (lf 3359091) (lf 120958090969136) (lf 11610988683)) (node (lf 34637904994319) (lf 837764095133827116) (lf 34637904994319) (lf 34637904994319)) (node (lf 6241853509) (lf 1022399588314824718) (lf 6241853509) (lf 6241853509)) (node (lf 17114734831) (lf 7674638246268285353998) (lf 17114734831) (lf 17114734831))) (node (node (lf 117657945956486) (lf 117656804573230) (lf 8191345275000580702288) (lf 117657945956486)) (node (lf 34638441930791) (lf 1117012562409111598) (lf 34638441930791) (lf 34638441930791)) (node (lf 50033349713947) (lf 1022425977802244128) (lf 50033349713947) (lf 50033349713947)) (node (lf 2039929) (lf 107762072190996) (lf 2039929) (lf 2039929))) (node (node (lf 6375563287) (lf 136348502523958) (lf 6375563287) (lf 6375563287)) (node (lf 12819308705) (lf 1080966172666970166) (lf 12819308705) (lf 12819308705)) (node (lf 827491) (lf 1022425980218163268) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 122055857782806) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3408215) (lf 11006345252) (lf 581639)) (node (lf 11879653541) (lf 1080990363466727526) (lf 11879653541) (lf 11879653541)) (node (lf 15906414733) (lf 1144034160576036954) (lf 15906414733) (lf 15906414733)) (node (lf 892971) (lf 122055186694156) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3391869) (lf 990896377800671292) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 9150566939844758159404) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511405016791359471638) (lf 1022401787740766228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587536) (lf 8191210130727875624974) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563877015) (lf 136348502523950) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 1144050653250650158) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510321755) (lf 1022435873675477028) (lf 6510321755) (lf 6510321755)) (node (lf 9187586568371679461560) (lf 8191048005539336503318) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1319065) (lf 1080966172666970119) (lf 1319065) (lf 1319065)) (node (lf 8338874188302428700867) (lf 126450683084854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 16846028880) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522851) (lf 101165404979226) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1253511) (lf 3375457) (lf 891803990382575654) (lf 1253511)) (node (lf 11611234443) (lf 1144050653250650119) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879407022094) (lf 1117019159478976608) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1958059) (lf 8191029986742780477454) (lf 1958059) (lf 1958059))) (node (node (lf 11879587985) (lf 126452897726469) (lf 14898937916) (lf 11879587985)) (node (lf 12148170915) (lf 9372062976718496792620) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 1022407285433204758) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056439) (lf 122055320911886) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 1026919680147488820) (lf 14698111115) (lf 14698111115)) (node (lf 11584834534455804051498) (lf 9371783757939645825076) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6376087639) (lf 124806381404208) (lf 6376087639) (lf 6376087639)) (node (lf 1720444884563509310) (lf 6494001593950499291158) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88255274378863047984037892) (lf 1117010363385823237) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 8412679170193105797178) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 15571116136) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506479) (lf 8560289133987883630618) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 8191237162221244547104) (lf 1138821)) (node (lf 56628003266595) (lf 1144034161046044762) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638012103) (lf 9150620990736868098106) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 7674566187574735667212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3359083) (lf 11811651632) (lf 10403029131)) (node (lf 130304007577741) (lf 9371756731943835041836) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 1022408384273760268) (lf 6107586579) (lf 6107586579)) (node (lf 1957999) (lf 6493992582353198022670) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 1116987274514333740) (lf 122058944790596) (lf 12147925139)) (node (lf 134702591025317) (lf 1026922976333217838) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043081) (lf 1022425977399590938) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800679) (lf 96766955749396) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214813719) (lf 125351036895239) (lf 2214813719) (lf 2214813719)) (node (lf 4228341815) (lf 9371972909123995729972) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018385) (lf 124809065988156) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 104463671476246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3227975) (lf 7010510435711887654948) (lf 106501)) (node (lf 3825541159) (lf 1035953265466703877) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 8855464093750886432854) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899561) (lf 855760899175579660) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187981) (lf 3506547) (lf 12348522552) (lf 1187981)) (node (lf 91277957943850287122169870) (lf 9150422824656682041388) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1531274456747098180) (lf 1022408384407977998) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 62129856716849) (lf 7010591488410552565774) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797335) (lf 8926265390) (lf 8191345279398627213400) (lf 2214797335)) (node (lf 34638307680295) (lf 131948912312366) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765561280206010400794) (lf 1022439171941974048) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1693419988264353848) (lf 114359142055956) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 4228046863) (lf 963872583899070522) (lf 4228046863) (lf 4228046863)) (node (lf 12752191664) (lf 117654187327542) (lf 12752191664) (lf 12752191664)) (node (lf 1876195) (lf 1022435875957178438) (lf 1876195) (lf 1876195)) (node (lf 3326229) (lf 7010483408616565243930) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1630343) (lf 3539287) (lf 118758262374436) (lf 1630343)) (node (lf 15637815465) (lf 1144040757645852677) (lf 15637815465) (lf 15637815465)) (node (lf 1062963874826322060) (lf 9371972930014716657754) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 811083) (lf 8191020979543525720078) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 3506557) (lf 972885277557686332) (lf 3288473613)) (node (lf 16174686381) (lf 1080958476085887020) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 1022413882368851988) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367650955440) (lf 8191237152325639897102) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12416458905) (lf 98964972421172) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 98962489393204) (lf 12416622761) (lf 12416622761)) (node (lf 1810651) (lf 16845668388) (lf 1810651) (lf 1810651)) (node (lf 2056411) (lf 6789122477532624715798) (lf 2056411) (lf 2056411))) (node (node (lf 87650737709102135901454371) (lf 1144016568860000314) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13490495683) (lf 1035953265466703926) (lf 13490495683) (lf 13490495683)) (node (lf 9003074085041039229092) (lf 1044959922616074328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309861) (lf 7969849208440028119066) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3490145) (lf 7231979452087373643814) (lf 1253509)) (node (lf 1417261) (lf 837764092583591980) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 1144050653250650208) (lf 7583965257) (lf 7583965257)) (node (lf 2056363) (lf 7010456380421731205134) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 810742499852582956) (lf 108864402407486) (lf 1543675923)) (node (lf 837768498751226002) (lf 98962489376814) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8191327264458147414166) (lf 82470016352278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056419) (lf 8191029990041315360788) (lf 2056419) (lf 2056419))) (node (node (lf 981886983751221386) (lf 1080962875541815348) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11584834533905444192282) (lf 9150548929844295155764) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 778331) (lf 15235153968) (lf 778331) (lf 778331)) (node (lf 140204310257855) (lf 8191102048734865047574) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99517413499043) (lf 1144031962022789206) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575462789254) (lf 981886979791339578) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870068535266394278) (lf 6124958620587021942796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 7010510433512864399392) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3195197) (lf 8117504229121800667168) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 125353386082400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 9372062984415078187066) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404901) (lf 8191093036038052151308) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476885643) (lf 3285391) (lf 8117450194722365145136) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 94564442882092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 1022421578413490188) (lf 14698569923) (lf 14698569923)) (node (lf 7584210991) (lf 90169483231246) (lf 7584210991) (lf 7584210991))) (node (node (lf 3691192343) (lf 98959536537605) (lf 118760544075846) (lf 3691192343)) (node (lf 1098979476296319140) (lf 981902372551442478) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354006220952) (lf 15234973722) (lf 136354006220952) (lf 136354006220952)) (node (lf 7986798647) (lf 882786895388966932) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214780943) (lf 126452897726518) (lf 2214780943) (lf 2214780943)) (node (lf 8523341883) (lf 9150666023434607001652) (lf 8523341883) (lf 8523341883)) (node (lf 53332555800609) (lf 1859644) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 7969930271034297679894) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3244369) (lf 8191147092427720228900) (lf 1155205)) (node (lf 7046766629) (lf 1080989263955099748) (lf 7046766629) (lf 7046766629)) (node (lf 14832722117) (lf 9150621006130030886998) (lf 14832722117) (lf 14832722117)) (node (lf 9150666052579048063144) (lf 7969849200743446724620) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 122891) (lf 3408249) (lf 118759604551736) (lf 122891)) (node (lf 26941189365777) (lf 8412679162496524402732) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 1022431474152505358) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510795824) (lf 101164599672846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410069) (lf 126450682675205) (lf 122060555403356) (lf 3825410069)) (node (lf 93694038668630720082395158) (lf 1080989262411497518) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610245066907) (lf 16845635616) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775325369) (lf 127553281785876) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10551960982613844508694) (lf 102263507648570) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12349472928) (lf 1117010363385823286) (lf 12349472928) (lf 12349472928)) (node (lf 1876069) (lf 13288366150) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 8191075029336124031002) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3342681) (lf 8117360117232259432486) (lf 335889)) (node (lf 3154485291) (lf 1117024657037197317) (lf 3154485291) (lf 3154485291)) (node (lf 5436432399) (lf 9150666044325327929434) (lf 5436432399) (lf 5436432399)) (node (lf 1958125) (lf 5903633721598635327502) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 3408255) (lf 999907975236206652) (lf 5436219409)) (node (lf 1466419) (lf 8855464070661142249516) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1022425976996937748) (lf 122610110881943) (lf 122610110881943)) (node (lf 811091) (lf 7969930266636251168782) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 837768495663366196) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 1116991671687888948) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825498701915) (lf 1022424878693253158) (lf 69825498701915) (lf 69825498701915)) (node (lf 25502253116) (lf 7969714098252183502870) (lf 25502253116) (lf 25502253116))) (node (node (lf 11476983971) (lf 117656670437462) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 1080990361923141686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1044959922884509788) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 108861986488346) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384593) (lf 3424613) (lf 108862791794726) (lf 1384593)) (node (lf 26941055082509) (lf 1080958476085477420) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 9372026978707803340900) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194661) (lf 84671925010446) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 8117540274411494113342) (lf 10403094675)) (node (lf 33538661834773) (lf 102258474139694) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 1022435872735952918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 8191075026037589147668) (lf 1859763) (lf 1859763))) (node (node (lf 10403094669) (lf 1144013270325116980) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998078634) (lf 8486484157588052852788) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523604055) (lf 882806688678707256) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443547838) (lf 8560081966206000955414) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125905692598437) (lf 1026940570734198874) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 9150566947541339553850) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 8117206980551277395980) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 96767761055776) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3178809) (lf 999887084515196960) (lf 286725)) (node (lf 8412526037914533249156) (lf 1080983766262743130) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1116994970223116346) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243881) (lf 6124994649384040972300) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7379454317793767374980) (lf 3424615) (lf 122056931524646) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 7896017206044386557996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 9372063014101892137072) (lf 1728595) (lf 1728595)) (node (lf 892973) (lf 7010483402019495477262) (lf 892973) (lf 892973))) (node (node (lf 14161207443) (lf 94567060471852) (lf 127556100358206) (lf 14161207443)) (node (lf 11363464596172608782372) (lf 126450682740782) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 53332287348761) (lf 15234940950) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 6789149498030877360148) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832377997) (lf 119855693643830) (lf 14832377997) (lf 14832377997)) (node (lf 33539064504365) (lf 1035926877187604532) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943790294) (lf 1022439173552586808) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260675) (lf 855766396733718550) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3547567) (lf 118757993938976) (lf 1335435)) (node (lf 1035920284480454790) (lf 131950455947360) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 745547) (lf 9371927891819419615318) (lf 745547) (lf 745547)) (node (lf 132506789404841) (lf 6789194529629104635916) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1206973497100812292) (lf 3482023) (lf 118759067680816) (lf 1206973497100812292)) (node (lf 26941189349391) (lf 1144008871808253996) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973368853) (lf 15234859020) (lf 5973368853) (lf 5973368853)) (node (lf 8523735087) (lf 792711603769704462) (lf 8523735087) (lf 8523735087))) (node (node (lf 83573018345606) (lf 9060139054) (lf 8117540284307098763344) (lf 83573018345606)) (node (lf 34638441930803) (lf 1026940568519524398) (lf 34638441930803) (lf 34638441930803)) (node (lf 51133398278171) (lf 1022418281220735008) (lf 51133398278171) (lf 51133398278171)) (node (lf 17114783975) (lf 104463537258516) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375858209) (lf 136347495350277) (lf 6375858209) (lf 6375858209)) (node (lf 17114325179) (lf 102261024309302) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600452128) (lf 12751495230) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293453) (lf 8191345243114743496726) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122887) (lf 3424597) (lf 855774093315112996) (lf 122887)) (node (lf 11879653543) (lf 1144039658738401380) (lf 11879653543) (lf 11879653543)) (node (lf 14027366541) (lf 1035947767908532314) (lf 14027366541) (lf 14027366541)) (node (lf 909421) (lf 118756651761676) (lf 909421) (lf 909421))) (node (node (lf 9597698182) (lf 3187075) (lf 882809985133166652) (lf 9597698182)) (node (lf 11216124826914795126824) (lf 8412697176895033917484) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 52232641372183) (lf 15234875406) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856689) (lf 9529950222) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893333) (lf 131948911902727) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136309) (lf 1144040757645852718) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224362949183415074970) (lf 1022421580024102948) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1121531563521933528) (lf 7674539171474529533974) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6509830169) (lf 1035930177937129530) (lf 6509830169) (lf 6509830169)) (node (lf 13624729795) (lf 1117012562409111606) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 1022439175163199568) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211553) (lf 7010555466210603302938) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 101166210285606) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 1144046255204073479) (lf 3959775267) (lf 3959775267)) (node (lf 6375923727) (lf 1117018059967332448) (lf 6375923727) (lf 6375923727)) (node (lf 1958115) (lf 7305586271203111387150) (lf 1958115) (lf 1958115))) (node (node (lf 10805715085) (lf 9060139013) (lf 14496235580) (lf 10805715085)) (node (lf 3691405331) (lf 9371981911925203976236) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631447) (lf 16845537300) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 118756785979406) (lf 2007267) (lf 2007267))) (node (node (lf 12550627475) (lf 98965106982964) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 8412553066105004310580) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523620447) (lf 1044959919260631078) (lf 8523620447) (lf 8523620447)) (node (lf 69826975227967) (lf 6125057705276382412822) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 29140078370853) (lf 1035945571099918422) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 1144050653250650166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 15235530846) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 118757591285786) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 8117423164328507850784) (lf 286739)) (node (lf 30239724216359) (lf 1117012562409111559) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 9150611983537613340730) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227497) (lf 84671790792716) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5033271307) (lf 3211625) (lf 882802288551755824) (lf 5033271307)) (node (lf 95119232770189) (lf 8486313016404165951532) (lf 95119232770189) (lf 95119232770189)) (node (lf 679955) (lf 1022401787203895308) (lf 679955) (lf 679955)) (node (lf 1941733) (lf 8191075022739054264334) (lf 1941733) (lf 1941733))) (node (node (lf 1220629) (lf 1035922481221517356) (lf 8191291225207982391364) (lf 1220629)) (node (lf 101716973740181) (lf 963872580610506798) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901705) (lf 1022413882771505178) (lf 8120901705) (lf 8120901705)) (node (lf 8121147495) (lf 8117315071340380995604) (lf 8121147495) (lf 8121147495))) (node (node (lf 120957017735308) (lf 9060483126) (lf 120957017735308) (lf 120957017735308)) (node (lf 1423171021246464044) (lf 8486529193584326639668) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690051161) (lf 104460248924220) (lf 53332690051161) (lf 53332690051161)) (node (lf 3514795) (lf 7969849206241004863510) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3342661) (lf 122056528871456) (lf 1597603)) (node (lf 1384489) (lf 136348502524000) (lf 1384489) (lf 1384489)) (node (lf 1794251) (lf 1117010363385905238) (lf 1794251) (lf 1794251)) (node (lf 132506789388489) (lf 96766418878476) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155211) (lf 3391859) (lf 122057602613296) (lf 1155211)) (node (lf 25841409253391) (lf 8412553061706957799468) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241853461) (lf 1022401787338113038) (lf 6241853461) (lf 6241853461)) (node (lf 17114718439) (lf 8117360104038119899150) (lf 17114718439) (lf 17114718439))) (node (node (lf 117657878806662) (lf 119855693643822) (lf 120960238452816) (lf 117657878806662)) (node (lf 34638441930775) (lf 1144034160575987758) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765570287955625001034) (lf 1022431475360464928) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 66527500640313) (lf 8191246162823429537812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228079631) (lf 139646903238710) (lf 4228079631) (lf 4228079631)) (node (lf 12819243169) (lf 1116994970222805046) (lf 12819243169) (lf 12819243169)) (node (lf 843875) (lf 15235317828) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 127553416003606) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1171591) (lf 3424599) (lf 8117423166527531106340) (lf 1171591)) (node (lf 12416524453) (lf 1117019159478976517) (lf 12416524453) (lf 12416524453)) (node (lf 15906611341) (lf 8486529214475047567450) (lf 15906611341) (lf 15906611341)) (node (lf 909411) (lf 127552744914956) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 3416479) (lf 999903577189630012) (lf 3288473615)) (node (lf 11879686313) (lf 9371927868729675431980) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215052822) (lf 1022405086275698708) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085498367919587504) (lf 104463134605326) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805780629) (lf 139646903238702) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289750364184) (lf 837768490630168628) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6510321755) (lf 1022439172210409508) (lf 6510321755) (lf 6510321755)) (node (lf 1121531562716496056) (lf 8559982887014198624278) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1319057) (lf 1080966174210916410) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 131948912312374) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 990910671921840216) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 855768595756974106) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3408225) (lf 990883183661121574) (lf 1384583)) (node (lf 12550758563) (lf 1144050653854679160) (lf 12550758563) (lf 12550758563)) (node (lf 12322920488879004368910) (lf 1144040757645852768) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1859787) (lf 82472901722126) (lf 1859787) (lf 1859787))) (node (node (lf 14027071633) (lf 136348502523909) (lf 15570108476) (lf 14027071633)) (node (lf 12148170899) (lf 98959670804526) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 1022408384944848918) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023651) (lf 127552879132686) (lf 2023651) (lf 2023651))) (node (node (lf 14698373275) (lf 1035926877187244037) (lf 14698373275) (lf 14698373275)) (node (lf 11584834534455804051482) (lf 8043744285419708792884) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 69825364451415) (lf 1022424879364341808) (lf 69825364451415) (lf 69825364451415)) (node (lf 1720444884026638398) (lf 747680005542428694) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88255274414891845003001860) (lf 1117010364258517078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963880284776317062) (lf 8486466146488078221370) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608413863) (lf 16846225512) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522863) (lf 122056126218266) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 107762877497376) (lf 1204357)) (node (lf 56628540137507) (lf 1144034160575987719) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399365) (lf 9371981919621785370682) (lf 14027399365) (lf 14027399365)) (node (lf 108807456308923179341512744) (lf 87970325725196) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 3391851) (lf 8117423173124600873008) (lf 10403045515)) (node (lf 130303739076749) (lf 837764092583657516) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 1022413881831981068) (lf 14698602707) (lf 14698602707)) (node (lf 7584211047) (lf 738668408241160206) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147957909) (lf 1116987274648551468) (lf 114362497499206) (lf 12147957909)) (node (lf 134702591025301) (lf 1080966172666970158) (lf 134702591025301) (lf 134702591025301)) (node (lf 136903762043033) (lf 1022431474957811738) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 8117396136133673811988) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214813711) (lf 125353386082358) (lf 2214813711) (lf 2214813711)) (node (lf 69823216705591) (lf 8855473082258443518004) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 124809468690492) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211529) (lf 107762206408726) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3408207) (lf 91270471270436) (lf 172037)) (node (lf 7046766631) (lf 1035953267547095140) (lf 7046766631) (lf 7046766631)) (node (lf 14027415749) (lf 9150611998930776129622) (lf 14027415749) (lf 14027415749)) (node (lf 136905372803273) (lf 999876089398919180) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11611021453) (lf 3539315) (lf 104465953177656) (lf 11611021453)) (node (lf 91277957943850287122137102) (lf 9371783753541599313964) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1531274456747098132) (lf 1022413881966198798) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 62129454063665) (lf 8117396132835138928654) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410071) (lf 9060483118) (lf 120960775323736) (lf 3825410071)) (node (lf 34638307680279) (lf 136347495694382) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765570287405265141786) (lf 1044959918857977888) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 13872496543862660726840) (lf 118757188632596) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6375530511) (lf 981886982274367546) (lf 6375530511) (lf 6375530511)) (node (lf 12752191648) (lf 1026938369496236086) (lf 12752191648) (lf 12752191648)) (node (lf 1892579) (lf 1022438074980466758) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 7674566195271317061658) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598023) (lf 3211609) (lf 120957285662756) (lf 598023)) (node (lf 15637881001) (lf 1144040758115811430) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472298791052) (lf 8855473103149164445786) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 811051) (lf 8559955861018387841038) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 3539325) (lf 990899676335603772) (lf 5435957261)) (node (lf 16174686377) (lf 1116987273641721900) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 1022418280415428628) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085497268139327664) (lf 107761669537806) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14563942553) (lf 98959670804487) (lf 14563942553) (lf 14563942553)) (node (lf 12416622745) (lf 1026919677798301748) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1022418281623388198) (lf 1826911) (lf 1826911)) (node (lf 2056379) (lf 720658407778156566) (lf 2056379) (lf 2056379))) (node (node (lf 11208532131) (lf 1144016568994218042) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 1080989262411497526) (lf 125907571876035) (lf 125907571876035)) (node (lf 8707908163813707907236) (lf 14496325720) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162407) (lf 8191210137324945391642) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3514795) (lf 8117423167627042734118) (lf 1384581)) (node (lf 26941055131685) (lf 981879282806931500) (lf 26941055131685) (lf 26941055131685)) (node (lf 7584096337) (lf 8855473108646722584676) (lf 7584096337) (lf 7584096337)) (node (lf 1663147) (lf 7969687072256372719630) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 810742499986800684) (lf 7969930293024530235454) (lf 1812111379)) (node (lf 1482805) (lf 1080962874132037678) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 124804636573718) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056403) (lf 82473304375316) (lf 2056403) (lf 2056403))) (node (node (lf 10805797013) (lf 1116991672560844852) (lf 10805797013) (lf 10805797013)) (node (lf 105015911276715) (lf 9371909858729212428340) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523604059) (lf 16845766704) (lf 8523604059) (lf 8523604059)) (node (lf 140203773386943) (lf 91269531746326) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692565667) (lf 1144031962157006934) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575395639430) (lf 8412697184591615311930) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8781695141208057757862) (lf 6493893502061884063756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 91270202834976) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3244349) (lf 8191291205416773091360) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 126450683084805) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638077641) (lf 981902372954128470) (lf 15638077641) (lf 15638077641)) (node (lf 136904835916005) (lf 90169349013516) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624369291) (lf 3375473) (lf 107763951239216) (lf 13624369291)) (node (lf 1062946280693907596) (lf 1026915279751790636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 1022431474018287628) (lf 14698569875) (lf 14698569875)) (node (lf 8523735143) (lf 7010510423617259749390) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838675991) (lf 98964972404782) (lf 8191345269503022563398) (lf 5838675991)) (node (lf 1098979476296319124) (lf 117654187327534) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117012018962432152) (lf 16845586458) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986667575) (lf 972858889278554132) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128791) (lf 131948911968261) (lf 4228128791) (lf 4228128791)) (node (lf 4228309039) (lf 9372026952319524274228) (lf 4228309039) (lf 4228309039)) (node (lf 53332555735073) (lf 2056252) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 8191291199919214952470) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3260753) (lf 96768029491236) (lf 1220741)) (node (lf 3825606697) (lf 1117018060839911524) (lf 3825606697) (lf 3825606697)) (node (lf 13624713357) (lf 9150666042126304673878) (lf 13624713357) (lf 13624713357)) (node (lf 8855486620552901755048) (lf 8117423153333391573004) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 385039) (lf 3424633) (lf 8191345261806441168952) (lf 385039)) (node (lf 62125695688749) (lf 8855401020266358947884) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587207) (lf 1022435872199081998) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488242360368) (lf 855761998687207438) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5972893717) (lf 126452763508782) (lf 127558113624156) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 1117018059967332398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245001371) (lf 1022408385884373028) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905641238745) (lf 5903651740395191353366) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551960982613844508686) (lf 102263641866298) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1597507) (lf 119853210615862) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 15235334214) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293463) (lf 8560009910810986151962) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598033) (lf 3359067) (lf 8191147093527231856678) (lf 598033)) (node (lf 3959791659) (lf 1117024657909678192) (lf 3959791659) (lf 3959791659)) (node (lf 6376005703) (lf 9372026973210245202010) (lf 6376005703) (lf 6376005703)) (node (lf 1941731) (lf 6493929531958414721038) (lf 1941731) (lf 1941731))) (node (node (lf 9731956877) (lf 3441023) (lf 13288128572) (lf 9731956877)) (node (lf 3691421747) (lf 9150611975841031946284) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1022431474555158548) (lf 135804250415303) (lf 135804250415303)) (node (lf 679987) (lf 8191291195521168441358) (lf 679987) (lf 679987))) (node (node (lf 3959644179) (lf 837768490630152199) (lf 3959644179) (lf 3959644179)) (node (lf 16711622825) (lf 1144013269854765108) (lf 16711622825) (lf 16711622825)) (node (lf 6510338139) (lf 1022425978204897318) (lf 6510338139) (lf 6510338139)) (node (lf 25502122044) (lf 8117288050842128351254) (lf 25502122044) (lf 25502122044))) (node (node (lf 12013854883) (lf 117656804655190) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1117019159478976566) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 15235514460) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 7969930273233320935450) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646737) (lf 3457381) (lf 114360350015526) (lf 1646737)) (node (lf 33538393350157) (lf 1116987273641312300) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716473473078722576) (lf 9372063007504822370404) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 925805) (lf 6125039686479826386958) (lf 925805) (lf 925805))) (node (node (lf 12013707411) (lf 837764097751072812) (lf 8191327250706466537534) (lf 12013707411)) (node (lf 33538930286629) (lf 117653515976750) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 1022438071759241238) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 87970862596116) (lf 1728691) (lf 1728691))) (node (node (lf 14832328853) (lf 1144013270459334708) (lf 14832328853) (lf 14832328853)) (node (lf 1126004372998078618) (lf 8855419039062914973748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1040479) (lf 1022424879901212728) (lf 1040479) (lf 1040479)) (node (lf 1148555359906676926) (lf 96767089967126) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 125906229469349) (lf 1026940570868416602) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 9371927876426256826426) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 78074720927756) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 8191183119025716002848) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155655) (lf 3211577) (lf 10737909792) (lf 155655)) (node (lf 8412526040113556504708) (lf 1080983766396960858) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 1144016568389992506) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755017) (lf 7010438364923710062604) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 3457383) (lf 127554489745446) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 8043591158634331406380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 712787) (lf 1022395190134030348) (lf 712787) (lf 712787)) (node (lf 16175177957) (lf 7674566188674247294990) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013756563) (lf 1026915281966759980) (lf 7674737355146901635140) (lf 12013756563)) (node (lf 11363464596172608782356) (lf 131948911968302) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510288969) (lf 16845553686) (lf 6510288969) (lf 6510288969)) (node (lf 136355885383860) (lf 747678906030800916) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14832279693) (lf 119855827861558) (lf 14832279693) (lf 14832279693)) (node (lf 4094124085) (lf 1080962874132398132) (lf 4094124085) (lf 4094124085)) (node (lf 17047478490) (lf 1044959920468590648) (lf 17047478490) (lf 17047478490)) (node (lf 3293443) (lf 990874387568099350) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3195205) (lf 8191345248612301635616) (lf 1597579)) (node (lf 1035920284480454790) (lf 136347495694341) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 614411) (lf 1026938369496318038) (lf 614411) (lf 614411)) (node (lf 136904835915977) (lf 7674638245168773726220) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1206988890263601156) (lf 3506545) (lf 8191345257408394657840) (lf 1206988890263601156)) (node (lf 34637904994343) (lf 7896044227642150830124) (lf 34637904994343) (lf 34637904994343)) (node (lf 6241804357) (lf 16845471756) (lf 6241804357) (lf 6241804357)) (node (lf 909359) (lf 7010555459613533536270) (lf 909359) (lf 909359))) (node (node (lf 963853893275631750) (lf 102263507337262) (lf 8191327260602071187536) (lf 963853893275631750)) (node (lf 31339772796967) (lf 1035947767908483118) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 124805307662368) (lf 51133398212635) (lf 51133398212635)) (node (lf 17114783959) (lf 7305793440084505690132) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812127759) (lf 136348368306230) (lf 1812127759) (lf 1812127759)) (node (lf 17047216314) (lf 1026922976333217846) (lf 17047216314) (lf 17047216314)) (node (lf 12986944728738332016672) (lf 15235268670) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326221) (lf 120956346138646) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3490133) (lf 990882084149493796) (lf 188423)) (node (lf 12416524455) (lf 1080990361923141637) (lf 12416524455) (lf 12416524455)) (node (lf 14832771213) (lf 1080983764853325914) (lf 14832771213) (lf 14832771213)) (node (lf 893027) (lf 8191345237617185357836) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3219847) (lf 936853181466918972) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 8486484153190006341676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151174) (lf 16845488142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057660081) (lf 7969849201842958352398) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780631) (lf 131950455947310) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136297) (lf 1117024657037197358) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 1022425978070679588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933496) (lf 7969687076654419230742) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6509830161) (lf 1080966172666970117) (lf 6509830161) (lf 6509830161)) (node (lf 14161600707) (lf 1144034160575987766) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 1044959922079203408) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244321) (lf 8191147086930162090010) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1106053) (lf 3539291) (lf 855775192826740774) (lf 1106053)) (node (lf 11611234467) (lf 1144046255808168048) (lf 11611234467) (lf 11611234467)) (node (lf 12322920488879407054918) (lf 1144039658134208608) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2056431) (lf 7969669057857863204878) (lf 2056431) (lf 2056431))) (node (node (lf 11879456909) (lf 8925921287) (lf 999920069864292412) (lf 11879456909)) (node (lf 3959840787) (lf 9150666019036560490540) (lf 3959840787) (lf 3959840787)) (node (lf 118211661586583) (lf 1022401787874983958) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 8191345238716696985614) (lf 2007251) (lf 2007251))) (node (node (lf 14698111123) (lf 1026919680013271092) (lf 14698111123) (lf 14698111123)) (node (lf 33539064487963) (lf 8855274923874838855732) (lf 33539064487963) (lf 33539064487963)) (node (lf 794719) (lf 15235072038) (lf 794719) (lf 794719)) (node (lf 1720444884563640414) (lf 738672806287671318) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 55528894341157) (lf 1080981567239487574) (lf 55528894341157) (lf 55528894341157)) (node (lf 118210990497987) (lf 8043744288718243676218) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563297027211302) (lf 16846143582) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 8191345245313766752282) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 8191210140623480274976) (lf 548883)) (node (lf 56628003282983) (lf 1117012563415990362) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399367) (lf 9371972912422530613306) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738633) (lf 6493974566855176880140) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812062219) (lf 3228009) (lf 990888681219260464) (lf 1812062219)) (node (lf 97318390243469) (lf 8855247897879028072492) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1022405085738827788) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 87970459942926) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836929063844724740) (lf 1035922481355735084) (lf 118760409858116) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 981886979388424238) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769417) (lf 1022418280818081818) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147479) (lf 91269397528596) (lf 8121147479) (lf 8121147479))) (node (node (lf 120956615032972) (lf 125351036895237) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564735) (lf 8855464075059188760628) (lf 1564735) (lf 1564735)) (node (lf 53332690051153) (lf 124807857881148) (lf 53332690051153) (lf 53332690051153)) (node (lf 3547567) (lf 8117423158830949711894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 127554087092256) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 139646903238752) (lf 2751782949) (lf 2751782949)) (node (lf 1663115) (lf 1144031961552781398) (lf 1663115) (lf 1663115)) (node (lf 132506789388457) (lf 8117396131735627300876) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11610988683) (lf 3424627) (lf 127555160834096) (lf 11610988683)) (node (lf 34637770711055) (lf 8486340038001930223660) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973254165) (lf 1022405085873045518) (lf 5973254165) (lf 5973254165)) (node (lf 139654084813030) (lf 8191147080333092323342) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1253401) (lf 119855827861550) (lf 122059750096976) (lf 1253401)) (node (lf 31339772698647) (lf 125351037239342) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955625000986) (lf 1022435873407041568) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1693419988264484952) (lf 108861583835156) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6375563279) (lf 139647037456438) (lf 6375563279) (lf 6375563279)) (node (lf 12416589985) (lf 1144016568389681206) (lf 12416589985) (lf 12416589985)) (node (lf 811075) (lf 16845930564) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 6493974574551758274586) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3473751) (lf 104464611000356) (lf 1237127)) (node (lf 15637749925) (lf 1117019160351539302) (lf 15637749925) (lf 15637749925)) (node (lf 1062970472298791108) (lf 8855464095949909688410) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 909387) (lf 5903624714399380570126) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3441021) (lf 1044939574134423612) (lf 5435957263)) (node (lf 132503030833321) (lf 1026915279752134700) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038389123694614) (lf 1022407285298987028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8892402629997261095088) (lf 7305793436785970806798) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393365) (lf 139647037456430) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289750265880) (lf 963869282075590708) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 761947) (lf 1044959919126413348) (lf 761947) (lf 761947)) (node (lf 1121530463204868280) (lf 84672461881366) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1335331) (lf 1116994971095728186) (lf 1335331) (lf 1335331)) (node (lf 6778593349) (lf 136347495694390) (lf 6778593349) (lf 6778593349)) (node (lf 134705543946405) (lf 1022438076188426328) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227941) (lf 999883785980313626) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3440993) (lf 999890383050080294) (lf 1646727)) (node (lf 12550758539) (lf 810742494416715820) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 1117024657037197408) (lf 1712209) (lf 1712209)) (node (lf 1859755) (lf 5903651735997144842254) (lf 1859755) (lf 1859755))) (node (node (lf 14027202705) (lf 94566925844524) (lf 107764890763326) (lf 14027202705)) (node (lf 12550824099) (lf 837768490630152238) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 828744801452490774) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 1035926879268028468) (lf 120409073868947) (lf 120409073868947)) (node (lf 11584834534455803985946) (lf 963869282746941492) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376087639) (lf 1022435874480783408) (lf 6376087639) (lf 6376087639)) (node (lf 14093884494345342271550) (lf 7969741119849947774998) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88255274414894044026257412) (lf 1117010363385823239) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035937878814244998) (lf 8855401027962940342330) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805189808295) (lf 5903597691702104670220) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211569) (lf 127553684439066) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 108862389141536) (lf 1335429)) (node (lf 56628540203047) (lf 1144034161180262490) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 9150666026733141884986) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 6125057699778824273932) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 3457387) (lf 8191210149419573297200) (lf 11476787339)) (node (lf 792728653582860428) (lf 963864884029079596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 1022418279878557708) (lf 14430134467) (lf 14430134467)) (node (lf 8523751535) (lf 7010501416418004992014) (lf 8523751535) (lf 8523751535))) (node (node (lf 810731505810817156) (lf 1144008872278605868) (lf 8117540278809540624454) (lf 810731505810817156)) (node (lf 134702322458773) (lf 1116994970222805038) (lf 134702322458773) (lf 134702322458773)) (node (lf 136354006221000) (lf 1022435873004388378) (lf 136354006221000) (lf 136354006221000)) (node (lf 8523800631) (lf 101165002326036) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228128795) (lf 126450682740741) (lf 4228128795) (lf 4228128795)) (node (lf 4228341807) (lf 9150620987438333214772) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 127558583386172) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 8191246163922941165590) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3457359) (lf 6789194542823244169252) (lf 303109)) (node (lf 3288670245) (lf 1035953267681312868) (lf 3288670245) (lf 3288670245)) (node (lf 14832771275) (lf 9371972927815693402198) (lf 14832771275) (lf 14832771275)) (node (lf 136905372803241) (lf 9395732492) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1417357) (lf 3252619) (lf 108863999754296) (lf 1417357)) (node (lf 91277957943849737030778894) (lf 8043744281021662281772) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1531274456344330260) (lf 1022418280012775438) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 13577312605488510992464) (lf 8191183109130111352846) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893719) (lf 125353251864622) (lf 122060286967896) (lf 5972893719)) (node (lf 30239992635415) (lf 139646433230894) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350227) (lf 10738229280) (lf 122610379350227) (lf 122610379350227)) (node (lf 1693419987324829752) (lf 120956211920916) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 6375858199) (lf 981886982408585274) (lf 6375858199) (lf 6375858199)) (node (lf 12752126112) (lf 1035945568885194806) (lf 12752126112) (lf 12752126112)) (node (lf 1859779) (lf 1022439174492110918) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 7969714100451206758426) (lf 3211543) (lf 3211543)))) (node (node (node (lf 139269) (lf 3227993) (lf 122056797306916) (lf 139269)) (node (lf 8560118009301034123428) (lf 1144040757645852679) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062970471896088716) (lf 9150621008329054142554) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 614443) (lf 81373390077966) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 3359103) (lf 999906875724562492) (lf 3288604689)) (node (lf 16174686353) (lf 1144008871808598060) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 124804502355988) (lf 122610110881991) (lf 122610110881991)) (node (lf 974931) (lf 8191246159524894654478) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 98965106638900) (lf 14564139161) (lf 14564139161)) (node (lf 16711622837) (lf 1035926877187260468) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 124805710315558) (lf 53332690034775) (lf 53332690034775)) (node (lf 7315628093) (lf 7010483406417541988374) (lf 7315628093) (lf 7315628093))) (node (node (lf 11476967587) (lf 981902375437156438) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 1117018059967332406) (lf 15369543875) (lf 15369543875)) (node (lf 9003056068993060733092) (lf 15235481688) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 104463939911706) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646725) (lf 3375461) (lf 8191210143922015158310) (lf 1646725)) (node (lf 33538124898341) (lf 94564442816556) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223377) (lf 9371981942711529554020) (lf 6510223377) (lf 6510223377)) (node (lf 9224444023323630321834) (lf 8117261024846317568014) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 94566925910060) (lf 8191291221909447508030) (lf 1812127763)) (node (lf 33538930286643) (lf 1116991671687872558) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076770979996205891734) (lf 1022425977131155478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056371) (lf 84672327663636) (lf 2056371) (lf 2056371))) (node (node (lf 10805797005) (lf 1116991671687872519) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276699) (lf 981883681256456244) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604055) (lf 124806918275128) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678942) (lf 7010555464011580047382) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125906229436579) (lf 119855693693018) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 8486484160886587736122) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 639588116927201292) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424565) (lf 7674638256163890004000) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 114359947362336) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 126452763508832) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638143177) (lf 8412697199984778100822) (lf 15638143177) (lf 15638143177)) (node (lf 128108608659657) (lf 7010510422517748121612) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 8560181059691454447664) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 1035922479140749356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 981902380672499858) (lf 1022435872064864268) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 909415) (lf 8117315068041846112270) (lf 909415) (lf 909415))) (node (node (lf 5838659603) (lf 98959536537607) (lf 120959567364166) (lf 5838659603)) (node (lf 9002839869819446395028) (lf 1080981565829988398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117012018962432152) (lf 1022407286104293408) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114800375) (lf 990873288056471572) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375612439) (lf 131950321729590) (lf 6375612439) (lf 6375612439)) (node (lf 69823216672815) (lf 9372062981116543303732) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 972881979761164350) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 114359276273686) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3342673) (lf 828752495416639524) (lf 1351813)) (node (lf 7046832169) (lf 1117018059967332359) (lf 7046832169) (lf 7046832169)) (node (lf 14832722061) (lf 9372026971011221946454) (lf 14832722061) (lf 14832722061)) (node (lf 9150634525732254580904) (lf 104463000387596) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79174434898054) (lf 3449251) (lf 120958627840056) (lf 79174434898054)) (node (lf 62125695688745) (lf 9150548925446248644652) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232775721031) (lf 1022438071222370318) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312604388730732592) (lf 990869989521588238) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825475609) (lf 126452897726510) (lf 127558247841886) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 1144039658134208558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 1022413883442593828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 6493947550754970746902) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613844475918) (lf 1026922978548154426) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 4765294659) (lf 1026940568519524406) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206660) (lf 16845946950) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3408159) (lf 87971265249306) (lf 3408159) (lf 3408159)))) (node (node (node (lf 335897) (lf 3391835) (lf 8560081975002093977638) (lf 335897)) (node (lf 3154468899) (lf 1117024657037197319) (lf 3154468899) (lf 3154468899)) (node (lf 5436399631) (lf 9372063002007264231514) (lf 5436399631) (lf 5436399631)) (node (lf 2056429) (lf 6789077437138304417806) (lf 2056429) (lf 2056429))) (node (node (lf 10805715087) (lf 3473791) (lf 13959299132) (lf 10805715087)) (node (lf 3959857203) (lf 9371972904725949218860) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1022435872601735188) (lf 119311441649815) (lf 119311441649815)) (node (lf 1666396739890462770) (lf 114358739402766) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6107127827) (lf 981883683739484212) (lf 6107127827) (lf 6107127827)) (node (lf 16711622809) (lf 7896044232040197341236) (lf 16711622809) (lf 16711622809)) (node (lf 6510338135) (lf 1022431475763118118) (lf 6510338135) (lf 6510338135)) (node (lf 208914457788476) (lf 8191075027137100775446) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12013887651) (lf 1026938369496236039) (lf 12013887651) (lf 12013887651)) (node (lf 6912811079) (lf 1144040757645852726) (lf 6912811079) (lf 6912811079)) (node (lf 61029808136231) (lf 16846127196) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457325) (lf 8191291202118238208026) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384601) (lf 3506533) (lf 118758396592166) (lf 1384601)) (node (lf 33538124849165) (lf 1144008871808188460) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948553) (lf 9150666050922397696102) (lf 16174948553) (lf 16174948553)) (node (lf 7584194605) (lf 6493974567954688507918) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161191059) (lf 981879285692973100) (lf 118760007204926) (lf 14161191059)) (node (lf 33538930286613) (lf 119852807667758) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288983) (lf 1022439171270885398) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056518695862450) (lf 7231862348601457147924) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832328845) (lf 102263507337270) (lf 14832328845) (lf 14832328845)) (node (lf 1126004372998013082) (lf 9150566944242804670516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 140202699612375) (lf 1022425979412856888) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 7010591492808599076886) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 1035947767908483077) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1026922976333529146) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 7010429357724455305228) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 101165807632416) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155659) (lf 3227961) (lf 7674701306558673305632) (lf 155659)) (node (lf 8412526040113757855876) (lf 1117012562409111557) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 8486529196882861523002) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 8117243009348296425484) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1006739467) (lf 3506535) (lf 8560118009296671146032) (lf 1006739467)) (node (lf 97318390292645) (lf 810742497369554988) (lf 97318390292645) (lf 97318390292645)) (node (lf 745555) (lf 1022398488668962828) (lf 745555) (lf 745555)) (node (lf 1974509) (lf 7969714093854136991758) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 1026915282100977708) (lf 8191246189211708604484) (lf 14161240211)) (node (lf 11363464594523139899412) (lf 136347495350318) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8120967257) (lf 1022405086678351898) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 7010510426915794632724) (lf 2023543) (lf 2023543))) (node (node (lf 87971266199692) (lf 8926265398) (lf 87971266199692) (lf 87971266199692)) (node (lf 4094124077) (lf 1116991671688233012) (lf 4094124077) (lf 4094124077)) (node (lf 17047478486) (lf 15235219512) (lf 17047478486) (lf 17047478486)) (node (lf 3416479) (lf 999881586957058070) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3227973) (lf 120957017227296) (lf 1335443)) (node (lf 126455112851590) (lf 136348368306272) (lf 126455112851590) (lf 126455112851590)) (node (lf 6107521091) (lf 1035945568885276758) (lf 6107521091) (lf 6107521091)) (node (lf 136904835915945) (lf 8117360102938608271372) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1206988890464952324) (lf 3539313) (lf 8560280138883256778800) (lf 1206988890464952324)) (node (lf 26941189316623) (lf 8043618180232095678508) (lf 26941189316623) (lf 26941189316623)) (node (lf 5570600981) (lf 1022398488803180558) (lf 5570600981) (lf 5570600981)) (node (lf 16175194343) (lf 7305703364793423233038) (lf 16175194343) (lf 16175194343))) (node (node (lf 963853893275631750) (lf 102263641554990) (lf 118761215164496) (lf 963853893275631750)) (node (lf 31339772796951) (lf 1080983764853276718) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232909840411) (lf 1022424878290599968) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577781975) (lf 8560172037099036901396) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228079639) (lf 136347495350279) (lf 4228079639) (lf 4228079639)) (node (lf 12819308721) (lf 1035930175722176566) (lf 12819308721) (lf 12819308721)) (node (lf 12986944727638820388896) (lf 16845881406) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178773) (lf 8560289131788860375062) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3359063) (lf 999889283538452516) (lf 319495)) (node (lf 15637749927) (lf 1080990363332509798) (lf 15637749927) (lf 15637749927)) (node (lf 14832672909) (lf 1117012562409160794) (lf 14832672909) (lf 14832672909)) (node (lf 893003) (lf 120955675049996) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3375485) (lf 972881979022753852) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 8855419034664868462636) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 1022399588717477908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132506789224625) (lf 8117423154432903200782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416393367) (lf 136348368306222) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 1144046255204073518) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1022431475628900388) (lf 1810525) (lf 1810525)) (node (lf 1121531563521802424) (lf 8117261029244364079126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1297089471455625232) (lf 1080966174076698682) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161633475) (lf 125351037239350) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644037) (lf 15235416144) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277089) (lf 96767358402586) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3318163) (lf 882796790993616934) (lf 1187975)) (node (lf 12550774955) (lf 1144050653720461432) (lf 12550774955) (lf 12550774955)) (node (lf 12322920488879407054862) (lf 1080990361923141728) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1958091) (lf 8117243010447808053262) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 117656804573189) (lf 14764703804) (lf 14026940557)) (node (lf 12550840499) (lf 9372026947921477763116) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 1022405086409916438) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007219) (lf 120955809267726) (lf 2007219) (lf 2007219))) (node (node (lf 12550627467) (lf 1026919677798285319) (lf 12550627467) (lf 12550627467)) (node (lf 33539064422427) (lf 9150422829054728552500) (lf 33539064422427) (lf 33539064422427)) (node (lf 8523620447) (lf 16845684774) (lf 8523620447) (lf 8523620447)) (node (lf 1720444884563640382) (lf 90170020102166) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88253503491431971867082756) (lf 1080981567373705302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 963872581281824826) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 15570108515) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457327) (lf 120956614574106) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 104464342564896) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 1144034160575987717) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270279) (lf 8855473085556978401338) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 7010483400919983849484) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597722763) (lf 3309929) (lf 999895880608219184) (lf 9597722763)) (node (lf 130304007577765) (lf 9150395803058917769260) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151123) (lf 1022407284762116108) (lf 5839151123) (lf 5839151123)) (node (lf 1941677) (lf 6125057700878335901710) (lf 1941677) (lf 1941677))) (node (node (lf 10268876947) (lf 1080958477495304236) (lf 120959433146436) (lf 10268876947)) (node (lf 101716973625493) (lf 102261024309294) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584074776) (lf 1022421579353014298) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147447) (lf 792714902304587796) (lf 8121147447) (lf 8121147447))) (node (node (lf 120957017686156) (lf 125353251864630) (lf 120957017686156) (lf 120957017686156)) (node (lf 34638576148527) (lf 9150611980239078457396) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690051105) (lf 118753900298300) (lf 53332690051105) (lf 53332690051105)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3211591) (lf 747687702123823140) (lf 1089541)) (node (lf 3288670247) (lf 139647037456480) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 8486529212276024311894) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899593) (lf 101164465455116) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11611021453) (lf 3473779) (lf 990893079265771576) (lf 11611021453)) (node (lf 91277957943850287122169894) (lf 8855274919476792344620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6241689621) (lf 1022407284896333838) (lf 6241689621) (lf 6241689621)) (node (lf 1974385) (lf 96766553096206) (lf 1974385) (lf 1974385))) (node (node (lf 1677910037) (lf 6442827781) (lf 127557308317776) (lf 1677910037)) (node (lf 65424767508519) (lf 126450683084846) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765570287955624935450) (lf 1022438072430329888) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1693419988264484920) (lf 8191291198819703324692) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 6375858203) (lf 963872583764852794) (lf 6375858203) (lf 6375858203)) (node (lf 104465954111648) (lf 981902372551442486) (lf 104465954111648) (lf 104465954111648)) (node (lf 811043) (lf 1022431477910601798) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 720660606801412122) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1368199) (lf 3490135) (lf 108862657576996) (lf 1368199)) (node (lf 12416589993) (lf 1117019160485757030) (lf 12416589993) (lf 12416589993)) (node (lf 990906280788394124) (lf 9150612001129799385178) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 909355) (lf 6124985643284297842702) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3473789) (lf 12751192124) (lf 2214731789)) (node (lf 11879686289) (lf 1035922479141093420) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 1022408384810631188) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919390896) (lf 7674728318260832927758) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563877013) (lf 98959670804485) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 981883680853508148) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 794717) (lf 15235055652) (lf 794717) (lf 794717)) (node (lf 2089211) (lf 6493974572352735019030) (lf 2089211) (lf 2089211))) (node (node (lf 2617548835) (lf 1116994971229945914) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 139646433230902) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229124) (lf 1022439175700070488) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260709) (lf 10335256602) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3473761) (lf 11140562982) (lf 1187973)) (node (lf 837764100167843978) (lf 94561624244268) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223433) (lf 1144046255204073568) (lf 6510223433) (lf 6510223433)) (node (lf 2056395) (lf 6493947546356924235790) (lf 2056395) (lf 2056395))) (node (node (lf 1204243) (lf 94567060062252) (lf 8191246185913173721150) (lf 1204243)) (node (lf 12550824083) (lf 981883680853491758) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 1022418280549646358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023603) (lf 6124994653782087483412) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868939) (lf 1035926879402246196) (lf 120409073868939) (lf 120409073868939)) (node (lf 11584825526706189451290) (lf 8855401024664405458996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8523604059) (lf 1044959919931719728) (lf 8523604059) (lf 8523604059)) (node (lf 140204310388927) (lf 8117315072439892623382) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274414894044227608580) (lf 1117010364392734806) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466154191170060422) (lf 9150548933142830039098) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 6051171644292049518604) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 90170691190816) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 7969930276531855818784) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 125351037239303) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 9372026955618059157562) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487591464) (lf 6789140486433576091660) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624270987) (lf 3506539) (lf 104465416306736) (lf 13624270987)) (node (lf 1062946280693907620) (lf 981879282806997036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 124803965485068) (lf 14430134419) (lf 14430134419)) (node (lf 925807) (lf 8560027918612425900046) (lf 925807) (lf 925807))) (node (node (lf 1237015) (lf 1144008872412823596) (lf 8191327255104513048646) (lf 1237015)) (node (lf 828761849185206420) (lf 1144016568389681198) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311374549144) (lf 1022438072027676698) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986798679) (lf 855765297222090772) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375612443) (lf 126452763508790) (lf 6375612443) (lf 6375612443)) (node (lf 69823216705583) (lf 9371981916323250487348) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800657) (lf 811068) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 108861718052886) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3490127) (lf 8117360116132747804708) (lf 565253)) (node (lf 3825541157) (lf 1080989263820882020) (lf 3825541157) (lf 3825541157)) (node (lf 14027415693) (lf 8855473100950141190230) (lf 14027415693) (lf 14027415693)) (node (lf 9150666052579048063176) (lf 7231979437793722482700) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3154255887) (lf 3375481) (lf 114361557975096) (lf 3154255887)) (node (lf 1450033) (lf 963864884700430380) (lf 1450033) (lf 1450033)) (node (lf 1531274456746983444) (lf 1022425976594284558) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 13577312605488510992432) (lf 8560117990604973473806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797333) (lf 125353386082350) (lf 127557845188696) (lf 2214797333)) (node (lf 34638307581975) (lf 1035953265466703918) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 15235022880) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775456473) (lf 122055723565076) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375858191) (lf 102261024309253) (lf 6375858191) (lf 6375858191)) (node (lf 104465954111648) (lf 1080981565829988406) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859747) (lf 1044959921408114758) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 8117288053041151606810) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335877) (lf 3277145) (lf 127554355527716) (lf 335877)) (node (lf 1400875) (lf 1144040758250029158) (lf 1400875) (lf 1400875)) (node (lf 1062970472298741900) (lf 9371981937213971415130) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13355938164704931299370) (lf 5682272792713718054926) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5436088337) (lf 3383707) (lf 13153894460) (lf 5436088337)) (node (lf 1080961228892078224) (lf 8486529189186280128556) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804653084887) (lf 1022421578950361108) (lf 135804653084887) (lf 135804653084887)) (node (lf 974899) (lf 108861181181966) (lf 974899) (lf 974899))) (node (node (lf 7969822190145161576596) (lf 837768490630152197) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614280873) (lf 1080962874132054068) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510338139) (lf 1022421580158320678) (lf 6510338139) (lf 6510338139)) (node (lf 25502253148) (lf 7674566193072293806102) (lf 25502253148) (lf 25502253148))) (node (node (lf 12013838499) (lf 981902375571374166) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 1144039658134208566) (lf 15369576645) (lf 15369576645)) (node (lf 9003074083391570215076) (lf 16846094424) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 107762474844186) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253521) (lf 3391845) (lf 104464745218086) (lf 1253521)) (node (lf 33538393350181) (lf 1026915279751725100) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 9150666049822886068324) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 8191048001141289992206) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 94567060127788) (lf 114361960628286) (lf 10134659219)) (node (lf 31339638579221) (lf 1144013269854748718) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 972859989528608790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795))) (node (node (lf 14832378011) (lf 1116991672695062580) (lf 14832378011) (lf 14832378011)) (node (lf 105015911211163) (lf 8412697181293080428596) (lf 105015911211163) (lf 105015911211163)) (node (lf 778327) (lf 1022421581366280248) (lf 778327) (lf 778327)) (node (lf 1148555360443678910) (lf 8191147084731138834454) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 99517413531813) (lf 119855827910746) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 8855419042361449857082) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 7010402336126691033100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 8191147090228696973344) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597575) (lf 3309885) (lf 8117540257918819696672) (lf 1597575)) (node (lf 127004935774371) (lf 126452897726560) (lf 127004935774371) (lf 127004935774371)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 7231871351402665394188) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3441009) (lf 108863462883376) (lf 1155085)) (node (lf 1062946280693858444) (lf 1080958476085542956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241853523) (lf 1022439170599796748) (lf 6241853523) (lf 6241853523)) (node (lf 7449927727) (lf 8191102044336818536462) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838921751) (lf 98965106622510) (lf 122059079008326) (lf 5838921751)) (node (lf 1098977826827436180) (lf 1117010363385823278) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136354006106264) (lf 1022408385615937568) (lf 136354006106264) (lf 136354006106264)) (node (lf 16712130791) (lf 999880487445430292) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128783) (lf 131948911968263) (lf 4228128783) (lf 4228128783)) (node (lf 8523341879) (lf 963872580610506806) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 1022435875420307518) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 8191327228716233981974) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3375445) (lf 8117396144929766834212) (lf 1613957)) (node (lf 7046897705) (lf 1117018060974129252) (lf 7046897705) (lf 7046897705)) (node (lf 14832771269) (lf 9372062999808240975958) (lf 14832771269) (lf 14832771269)) (node (lf 9150666052579047833768) (lf 108861046964236) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 79174434898054) (lf 3473785) (lf 122058139484216) (lf 79174434898054)) (node (lf 62125695688721) (lf 9371909854331165917228) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232775720983) (lf 1044959917650018318) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192074417) (lf 999877188910546958) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972959257) (lf 131948911902725) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 1080990361923141678) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 1022418281489170468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641107641) (lf 693636810013884438) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960982613441822734) (lf 1026922978682372154) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 13356277955) (lf 1035947767908483126) (lf 13356277955) (lf 13356277955)) (node (lf 13134568226422340206628) (lf 1022435876628267088) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3490079) (lf 90170288537626) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598041) (lf 3440987) (lf 96768163708966) (lf 598041)) (node (lf 3959808043) (lf 1117024658043895920) (lf 3959808043) (lf 3959808043)) (node (lf 6376005647) (lf 1035953265466703968) (lf 6376005647) (lf 6376005647)) (node (lf 1941707) (lf 675618013457858574) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 3506559) (lf 990910671452045372) (lf 11879456911)) (node (lf 3959873587) (lf 8855473077860397006892) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 1044959918052671508) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023669) (lf 8117540248023215046670) (lf 2023669) (lf 2023669))) (node (node (lf 3959644171) (lf 98962489376773) (lf 3959644171) (lf 3959644171)) (node (lf 1116994424494424216) (lf 8043618184630142189620) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825498701911) (lf 1022435873809694758) (lf 69825498701911) (lf 69825498701911)) (node (lf 208914457788476) (lf 8560009908611962896406) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 8338730055520019054755) (lf 1026938371845161046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6912794691) (lf 1117024657037197366) (lf 6912794691) (lf 6912794691)) (node (lf 65427854647335) (lf 1044959923018727518) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522861) (lf 114359544709146) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646745) (lf 3359079) (lf 8191345251910836518950) (lf 1646745)) (node (lf 59927477723173) (lf 810742494550982700) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174948497) (lf 9372026979807314968678) (lf 16174948497) (lf 16174948497)) (node (lf 893029) (lf 6789122473134578204686) (lf 893029) (lf 893029))) (node (node (lf 10403111059) (lf 981879285827190828) (lf 120959030493246) (lf 10403111059)) (node (lf 31339638464533) (lf 6442893358) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901719) (lf 1044959918186889238) (lf 8120901719) (lf 8120901719)) (node (lf 16712114405) (lf 8117306064141126238228) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805747853) (lf 102263641554998) (lf 10805747853) (lf 10805747853)) (node (lf 1126002723126591642) (lf 9371927873127721943092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139652943790294) (lf 1022431476971077688) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162371) (lf 8191183113528157863958) (lf 3162371) (lf 3162371))) (node (node (lf 6641602578041397330052) (lf 1035947769988956250) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 1035930175722487866) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 81373255860236) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 855771894291857440) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p41236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d92938c8950cad49be3548774a4db1c943ba52378ea61bec17682ef246e1512935c7530a7e1bec1c052698f0e23223c7c78f24cf231c3ac526585da0bbc91a8674a4c721c492f922ca49b493442551718d1e45c2930c26722e1497e42d878f118e1d5a92ec8d710b548b6297852d0c9a48b20b7c75304da05bc1bf525b8d521dea92cc0bb1d91495e08f8f8ea4ab1c543b4487191aa23643c78787118e217492a478b8f1621c28f5c06323d60d3a92ac52f24a7191c3ab525181fe04aa1bec75306f9146627e84c68a2b145403f851889ef13dc2bb8b7089ef154c3a9857116fa124c27b866702d6151227bc57b173a1c942a9875307461df2278c4f70dda13c2927c6a30e2a0e743b3524d917a236a925c757101e4926388869b0ecd491e2d585e4a48b091c12085d0844716cc2db822291231e3c4488656a487195c46388d7112145662d886e722b246bc12385d090c71e2c43152418ea60dfa918c753246148fe2b78757118e1e3c42d88d5231148f68c8852aa477232c42e5239886248de217802ca46b10b4214802ca323464442e52338d1e4812918c16306fd48be44188daa45b1b543b2522b8b6a16dc01652298e2615d43b25209a4121d92913c6b7244b2324465889ca447454444d52218d1e473290fc6950ecd48760ed8228a43716c434691cc91270e7c5ac480fa3ee23523f5c5ab0cae224c3c387e31102236415a85e508c61db23c4c5ab101e204c3c387890fc6220444a82b50fd6179290cc0bb05691fae23086568f1b1e343f552178bc648563f28883917a220a909c25905760aba908c6690cb20a5a907c6690cca0de28add15b0cad48361f085e4a4172214451884ca4131c545ac52078eda47cc1575205816a0a72901c2df06d10a8e32486550d720a8c233520184be0b7c1b851ff8292048a8fec485098947ee334865922e147e642d91f791ae231a8fac8a30fcd47ce3f388a311b9049606180c1004201dc09251f181ee04528f7c04f044147b61a6806323d720248f4c8990f2d479e1df83ec8bd3013c2f48222864300f412081d304050c5e18b86e7064147960278243044103ee07e80fb0df9478e02c8057011202828f0c2e706f1477e37786fb09dd477626784d70df9476e01d814d010547062f58411238147660e98200a3a301448e851d7870e45ba8ead1cd0cea1d440b851d38486090414b51d187860faa89fd13f07e2473e205840d089947363a982670ce9470602791c0a397013c1228082a39308ec1a440018012000411b81e6a38f14ec33a51c5885619d28e1c8c50fd94706112802b07dd139e27384e10df946fe2068480a37b01442088082a37740b4359901ca3730e9c7fc51b78b661d3c39186fca36b05cc18f51b387520eb484b47cb918a1f2a8d7c241235d46c61d49076a35f013c0e98224a35b013c1218226905b230c41647bd86e206fc40788cb0f7946ae42d878f118e1d7a8d4c80d102a1e3c3c588c710c614bc323875ea34f0e5405d81baa34b0d6c1ae8082a3471c541cf876ca343106c041519fa33e1d7c463878f101a22a41b486530db9467e32286490dba0da48cec8ad117a20428cdc0770a2d466646b880ca32f0b7c38a8371232b460c3b3519391ae21a28c8c78711b145068a08544a2c71d4c8b151758b521a048ba518f85ce0c7a8c6c4fd0b3d462e2d885cea2e71d448b951898d42108c3b286d50a55461e1aa831aa2d710543a1516182c20dc28a6d15110d12b7e8b08c7d15be31fa639c11f03712b7e2b3914d181e45ac3c788c71492291c2a7875b0eae0e1c1c286770cfe2b7c5c98c73016a0d5438085b103fa0a7418c83210bae099413480fb22f30f540165177839207dc041516b873245aa8a6c56722f24534463878f22d723548be514da29a45ac8bb875306fe099c56f917f8a9e453a8bbc15922ee1d5c32186470ed623640b5878718a62174297516b948e1b9c37782ef05ce0dd41b98b9322ca2b7c8b587570cee02d414d83ab074e1d1c0c3814f022945ae3a985470a96314c2159144a2cb1a0c8b5514da29a099c59f8adf0d461a0c3b588d50f1e231c8b282e7172645ae1c48758a2cb1d4c1bd9177229d45363a9837d229a23643c3885d22ee45948b58c52a2ef152c8bb516fa2fe1e3c463916f101e1e1c8c2c8d90ed6190c3ac518391b24606465880ea2ff203446a836b0dae1da28bec6a10ed545ee16e8368a2f30e7c5ec517782d6314a8bac1e50b8145ce2158542a2e302d414d51618a9e45828b7c36d0c921d628b0cc7f0e12159c8b088c70f1e23548a4516d8ea60de28b0c7290eae1d6c33b867f0d0631cc56f85b122c2303c1c28b93016a1c0c0fe829f0ba2175c16584170c7d45863a9916104ce314c215816b0aa245128b5c75302d60df28b0cc7f0e12159c8b0854b22ca45a642d885d0f1e1e1c46388d922cf1d5c3218764a2cb1d4c8a688d50f1e231c3ab86470d0614bc56f815922c7099c1be516198fe159c1c687090ed223643c3885d0a9223543c788c722bf1d5c3239156a2bb058412f852d0db60dc28adc8cb112545661768224a2af121c2a6852aa2ab0efc20586ff07b1454e0b0836ca2a3235c46a514f8d061d5a8a6cbd922971c548a4c6a10ec9451e3c588dea28b150c37d837ea287150c8a0c499093600b289fc3c307e518e612f825b14f518de31b80810c71) (q (ReplayFast.packedGroup 6 0x1cc00a8065007a00e49898221260e0e8c98b8715071a19fc2f2931f123625b43518215205e387c45188cf0eb1387e12c85a9007200fc3f38885055e178c13c85bb1c3d4c7e38a838d007a0b6c0f2902f263e24ec3518d5111ae23543b6856714394c7e16d8715071a1a6c10a8d5111ae23543b685671261354633f85a910ea1fcc46385c1060e12bc3af45e58cfe1c541c69307007a23b4478890b0d460854817875905b616a446788cd114622f444287fd0bca178c19d83db0bf216ec17f8d50a63b19fc3ac531b807a00e49898065002201bc05e898f12a2248447a838903ca02ec749531983661db298bc06500e60054110803d129625e452089ab122a294c1c4931583ca085481753078b664c1a989c2d104ce0a62988c71d1e1140f62d488750fb616fc14085f9056e1b2a7b2d03d1eca0cb4817530f8fee4c3645187dca617412479082ff21614c2601d803d0e02463a8bdc25f22f54c1e30f871f10b54c161049303856e0aba980c61f25371a9c36551f78eb247dc94d4835914620d297fc56b0ec91e3e3c7880c89a3134437e52fd84be0e3c1b452fb85a20a7a97cc03b007a4bc297bc03b007a463a97ac30310f6228c3fb52f3842a40ca978c355062d4bbe33486cea5db47d4409519da33a1b7290bc69f0e32085490b82b28fc3235c3f052e38b7637a296bc22d1ac53c9e97180629e4b018c97180a69e131aa43bb4d51807600fc7848f250bb63c9a42dc6a70be11bd642d88d710d2167a378c5b10dfe18a42e746658cca00e401e803f0de21bd43a786710cde4b5c363829908aa151c9768d5112294bb633f87511aa248fc47e4d51807200f46a852eb914621ea6a8cd731aa209e465252d78cca00e401f866f08a14b3634d85e0a38722d43ca806290f321e445e88cc8dd3051c0414665a3864bac33286cf259a1d443a786e90dc20b5495c91a525ae1d1a968d2d10a1d1ece46187b29b5b05446d652eb8096014497548ab919622ac36e52eb9b9236f422e8cc4a5d3152c91f52dd9a0a0cb46b351c38de24b3423f91c292df270c1c2896ea3871ba437092dd0e8e1b1c8d28dd71ae61bcc374804d0096013c0288d05198a359c6de84f5054e130449447a9918a1ea23cec79d23860b22973c38515514b96548838515654b8e9648792a5c31f140e352dd88fe1d04363863525b94b7e1968922a5bb4b74025804f009a36246b98d05198a359c19682a712454b763a8874f01064b5e289857f1bca1d3c96b92db8aae15bc2b48c2ca5af1d443a792d718924b662ba8c1aa5af1d443a7856325ab157461152d3917a1ff2456c8bd115a1b7242ac8b510a94b4642a88b50f894b2e9518812a4171c5c262920b0bc14b26462879c9bd7054c6d6c0e901051bc637a92cd0cca1b2c36486f1007a00fc6f58d510b7636b24b4c387070a23c2378c0ed0dc21ba43a2824f25921d3c37886650ea6020c8e5801d00a217c41aa82d1074e25a496589c314ae25bc4cc890d03ca0e141c99042a59737ac6b385db1b791bd696686f10dd2199437092cb0dea18a436586c90b9e1d142e8824f01da00fc041801d12d3093c1aa82d103fd1bd696686650dea25a412786350d954b3637486650dc218cc36492c788321d0a4b4c6f5258e1d4c6cd82d512d14b1e37a92cb0ce219943a986cf1b3625a4073829b06aa4b349638b62a59b0e14966496986aa25a48d289bd070a25924b4c9bf070a25a2967c0eb01051bd696586e90dc21d1431a86330de94b0e0e083b88deb366c96183850de94b0e3328753137e26f496192d101051bd637a86710dc24b34967831aa5a31b3c07583b8a59f0e1c01d92cf120e020c95c81cb07714b3e33882d1077205fc14d52cd92d225941c3808325722a24057829aa5971bd437487530dc24b243148d9b06ba1d1c6c48153029e0c6c67182fd16c60ee41c382d115114b2637486e10e8605543a252c787122aaa962c3cb096127ee4fd89f901054b0e4df89bd25714b0603181e90f961e4a41cc47b10aa22d441c47cd916a1f3295fca411486020a95ec0e101054aee0aa8082a5730b541698082a56f096c1c3836ca56b4a342a186750936126413492b384ca00b2958c2ef05da48d2957c2df02c245842968817902e208c43252ad8e9e1c8c3558776a52f0e4c92a5193a326216a945c71b251513de94b8b6709ee2e74330865d0cb20e8c1bcc3790eed212e45e884aa55721cc41b52a982aa093c953c0ed01054a7e4118816a52f4a7c94b52a58ffe4a8e4518884a53f19dc1c3878f070e203494f52a189fa44d2901c39324054a7e12d8b59253b0b7c1c88368a5372354406876725331b5c1b452978d1e2a3a94ac86b0b414a4e8cc88c6a52312342aa852aa41b05842ad852ea413232c435485d82d6458a3c3c5ab241913de35084f710ba1e1c46c9208a51f1c4434d8764a51b19ac37b8542a517047c19f528787c21782916c871245913de94384f702d64a2a943c4f712ee25cc943837f25174a145be528981560272943d2870aa22df2943c4f7250b108c8ab528381be02fa940c4170105482627b9208a4ff085415a514588da17e4364437f8ea6450c1bf914505da0bbc91c51e9a3d2018a8a1c7530ce609ac1369142a4fb1f14403c8b5100d49ee05d8ee89017219c4055279891a131a93bc5eb0c7949d634386c886f31bbc1bc52738d2a) (ReplayFast.packedGroup 6 0x1ac42fe85db1f02340c59c8f9706860fbc57983bf0e06173a843c215054e30dc08f932b1cd53de6831872b0a3a41f24d3d2ed0569268e113863f13462c1499690849347089c31f931e8d63047c58e4471844e1ac42388077025a3de45838bdb1346269c90490ad0c02180c113905f2142176c84f83ef004a00a405e812b1d5e03348435209a6320afc15e82a724121acc30091ed216d482689790c11dd647b405e83f9004a0fbc8904f7980ee3de49288145025600a401083ef017a48247fc8fc703263aba904d3192376417435991131dba176c1538b4088e31ac41138129010603147bc8b0717b6268c4d38471215a18043019087a112421c7bd447182523de44d389a317b6031415e84710d66180485b8f9d210f04cc8f644718252269c4d180c5225e43047d5813308e247b27bcd08726423de2843d319264243041968faa8d63089c98480770d6248240a981491ff23dec0cc81911d5e4c5c7e346b180ee4c8c98c92f30d6249440a2908702554bce2ff86b3160637246e382a71dba379e05e88c9812a025c33a46b1845e011c09680770cf6379c89790c11f561ac406c92f309f6054c0a7902d1e7203c44648b03054e064477593171fd92326019870b0e5a22fc45c88a31196221446485e10eb20fe417e932580c604343d48792a5e701dc99282bb054e3bac97980bd152a0254047829aa613089c04193092653146c9045309a6464c6498485ff0d662c0c153932b1db94c26094932926122ed2994d329265b0a9c775932b81ba0ee2994c70b225e1ac40948de715f64c9427d93278e5a22fc4518885250d4c969798afaa6474c7c99081290292482435990b70e56449a990d32120be42241968f7aa6434c6435990b7065a3e7298fd08521820cb47d59251025205140958077210f421c816531b9f823fcc0c98ea0a6334214359907aa62f024c05e5087804202f482eceeb03263fb27bcd05d210e0cb47bc5315842a047c7b953098a3a4bce7d5913709820fc48904f69823e08547b45209a15a428c3959088a2d719b4136826b0dfa451e24a8497005941c680290dd0b3a438a81ec66d0cd6027491550338d36178a41bc6a108ce1db48a38836a0630f0c1f6502f8dc61bac3a14f638d4615ec05d91a31e5f47cc15a4f2b8dfe18a43a14f038d0207941404ef78d3e3bbe388876c9d1f16dc33682030531393e84182a71dd1387e76582a720ed385637f916b0b9d1d3639084f30dca1d1a3a5c74b0dbe1d32485c73d0e76055a472c40f082a0f2243dc149028e1d1a3f9c06b003a080a3f3cf2f1ca2117479545e59f6e3d6c0d28e88805f00ec01e92f1005d01962d5869f0e32242a017c6650bca00fc37887f3005e4c44032891b12ca25644bc867f04be1f6a032c665005e4c442f287f3007e1bc403286830fce24d44de8a4104b21f6e1cb87da8fcf19942f287f3005e01940f2931110f624944a583990fcd21ee332931110f60e541d089d090f700f43fcc1e52099019601c803d00ca3852110d209119101962f287f9072a2392017c6650bca1fcc01f86f100ca0054039838d005e0884983887b123625944ac896d0cfe097c16f8e4f06d121ee0328073002a19942f287f3005e0884983838d007e1bc443d86831c3e24d44de8a3304b245ec727c2150e321e2634f87889c3f19942f287f3005e21ec16d838d03ca387c492825b06d2203446b8d509c3f19942f287f3005e21ec0f280150d0601940398221071a00e401f82591c3e45ec40688d7118e40f43af86670a8e115270fc1e5260e00f497989c09c2b4bec476490b842a178a472c039007a4bec47c47f3807200f497d896912b20e2447c402f8bca242c01789508fb71a8c8fb402f8d060e3401f86f1005e1ca44be898f11ca248412f82dd22f616a40f2880d11ae21d43ed87f30b7e17041408303060e08f420182b91be304e48f6490b807200f443d92fb11e121ee1c687f98bca00e401e92fb007e1bc447688f9120a45ec33f878e8fef1b9426987468bcb4c240328073002a0884983803d00724c4c01f86f10bca4c446f887f70ff20e2448d897912da0e7410a903104fa38723fcc03b007a23b448a88f112160e7410a903106023c1a3fbc06500e600541108039007a00fc70f8e4f0e2a1fdc48d896512da1a8c12c839d0b52085483890311c3a16ec13c85e3242a0aba3fbc06500e6005411087f7126a385451947f78d06079416d871500ca01cc00a8221007a1f9c3fb8303065240ca3fbc5a90fee1fe4451882310f6234c45985c10ebe129436e4e4f807a252c4bc8a41262a294a70fc8ed122a242c70ac39d1c0708548324df1807a00e4989898f12a2248447a867f03ca09641c48df1050224840328073002a088401e87e7054a40ca6f8c7df10461ff646991648fcf00f482645e580ca01cc00a807104424c1c01e8039262600fc378806f002600441c683a3017a048c98b931b0e2a17943f38389123625b43518259042a1ff47b18e8f1c2a06cc13d92068ffb0964351827704fa481c70181b31be11f9e008806f00ca02f401d803d11da23c4485821520660bec1808f031c9e3bbc1d481991ded179601f86f100e60054032803d00724c4c110930707464c5c1c685e5126a25944828a3304b20b6c10a91650d461c5446788cd118e228c45e88d70fce1ff446a82b526320cfa2f2c03f0de2))) (q (ReplayFast.packedGroup 6 0xb3c3418a9ea45319dc925854f179511c63908b0517c20e845ec84710fbb1d1437f8bcb17a6153c33f924a88e32f645828be107423bdc39088df0f1611c437f874709f62f2c2a792c30b4111c62fc8b0517c20e845ec869f17a618ec3ee824d08e1487637f863a8117022c5ec8b05134248741f885cf0176037c76b521d87c22eda90bc5010e59484e12f8370a417094431f520981be0302900c54d22bd46e612c8896811726840455197a0fa176c88c5189a17e1cac89a515d877e0fba08ec8ad10be14b208dc11b023a456615c8782a28313fc39647eb8d4a1faa792c0311e4944fe3a892b485471a941515033872a4572442c25b1109379e0258de69d1f16c47474f638b56482a70ac391255d36b63a8914091af0e6c7b148cb8b623852462c5ab242d230e38b928686f31d3c1bc48bd80a244fa45dc56f231122d61c99196916716ac81947f78dda1fda458c5ab259922be34492fa91531a2498948a3849e36b2450c04f22b1226634c9212824b0134092488d871e480243fc3a9237116f62d485bc821b00cc08645e18b5617820f6c03503d907a601a81e883d700d40f541e7806a079a1e7c037079d029601880a4814300c405040a38062028a053c031014d048602281208433011c10c421b808e086a10bc047042d07be01a81ee843b011c10e43e380920f8a2f1c5ab0bc52106465884090ef232c43b479991ae1e62439c8d710fd211e46b8846801f22640074829913220a23ebc8990fad1f3e44c87ce8f4322643d0483b913220ea3c0c8b50f0120c645a888c904f22d441347d5916a1f523dbc8b50f6d1eae45a87aa904722d441841d190460742400c82310011f7e41187de8f83208c3e0484f90e6213a422c87310891efe43987be912f228c938488f91462282421c8bd11751fd645e87f4905722f44214821904220aa42cc82110b120f6410883c90cf219c447481f90ce207a3f8c8670fe11f6643387d88fa3219c3e84825918a209240cc8c510310ae646182b88fa7230c3e946dd91661b723e4c8b10db91e6e45786dc8f3322a436e4657912e195a0e8c7c903a1018e3cd80628f271e6403147918f26018a3c1c79100c5003e3c1800e8f0b1e1400747818f02003a8ffc1e10b8116fe2d485be8b8316a42e0503180a240c2472c5b511c947c602691fea3cf1d3c9884f098e9e3c228f0c04b2505216e2d9885aa3b31a3c93051c18e9e496a8aac74f24dd421e3a7926ca09f013c90e45e9848617a27bcc24123dd3da62d892449d4f00ec8f84e3f80a2479a70dc04d24a1268e350922891ab1d4c8f048c9848247623f9c2472381089602782248453013c11443ef80a20fba1f9c05107e50fb602883ec87d701441f543f180a20fc23bcc74f0ef11dde3a787768ef71d3c3bd47758e9e1dd23bec74f0ef9089e0278226840300f410045418ea2150229fc7510a7d0e063a983808a8b1d442a2453d8ea214f22a1c7510a85077e2db81de879316d41e440c38096030a2fbc5b30bed049e0268126825701340954129809a04a2060c04b018102fe02580be822b00ec08a4123809a048a2e8c5b10ba117562d885d48beb16cc2fa45f38b6617ca2f8c5b30be117be2d985ee83ff00f40ff4207807a081a101c03d0405081601e820487b300fc1ec437b8ea60dea2e9c5b10ba5175e2d885d68f2b00f43f946f18d0a1bc23bfc7512519088e0278222817b00fc8aa408b82522f645db8b0501161dfc2fc80bd17be0fc42e783e100f2427c113879520f11dfe5828bb717b21dfc1f885cf01760f8403c909f1dae18ec06d868d0b8a38fc54f8279209d22561d18ba8910b0e1c406c1612352454a3cbc27b04ee386a045c08b0d5a2c145db8bd907e2173c2bb83e100f2427c88f82270ee641e415290f081172f640458797176e2c145f083a10b561c5c92488dd1146221434f92868fbb492446e88a3112a235446b88750b5619fc2de924b0cae0f2c2a3841f08991e5e3a78b05176e2f641f880bb07c23b5c6dd88c901851dfe5db8bd907e20f84890447184ae096414b8a9e83f71404771408b811607ec3bf905f044e01e4238477f8e522edc4cf899b025208f42e78079018a089c83d90631ee6101c08d91ec8b9f2c145db8bd907e2030405d83e11dad11c65828bb717b20fc406080bb07c23a9a15cc77f001d07ee0458bb7133a2f7c238851b17b217f45e985b1133a07ec395907d235e08a49229051004e1c0c08a8b5705fe3cca0fdc4ff2171022e04585f9017b145c3a5408b97b22c1410885db046608242fc869f0b562edc4ce899f133604a45ef8471265217f4302807904aa0a9c15082a517a607840fd81f916ae2a7c1c486830572173c05e91650266047446788c700c6228c46b87910fba225440688d511860a1432b917b24921dfc0458ba917c2003c1d183bb07de43c22e7ce6b1a0634146f340bd9d7242d405e802507dd11c631f8471044e04a404185cf0f2e31f45ef8b451ed230ea3cbc63f2651173e09482270b9e31f45ef8b45262a30ea2e7c9a30252089c2e78b051ef21e565ec8605176e08f406285db054e0a9484392f30f2a04f408d8f608f2b267c4cd80630f2a1e5c45a88990fde202490452f381ba0fc476b520985920d241db91650712231c46b880d11aa45ec9248ba907462f82843c3f12169173e4d18129044e18fc7bc9087167e) (q (ReplayFast.packedGroup 6 0x160404592ad0bbe12e435587230e9e108c2a9854b160a1a9405d84e70b9e20cc23583db0bde2c1405d86a51782022c2ec85f7048e47bc32080230b72171c0618ed31dae0a841fc83bd07c620bc41283ce89cf2c1405d86a50a96022c2d984e70bde4d7c2fb44e78a96108c2a989a1133a0f6c273846b106648ec934920d0eae2ea433b837324c94d7e58280bb011616cc12391ef0c82008c0ec81d30d16030c2eb867508723b9a9a9c5b309aa47742f785f703b6225612391ee8bbf2f2c5e0842326a6154c045854b112a1bfc5e985df26bb19fc92f535791a21d5a44ac54b255a1c8c3a1861b17a619fc3ab88c724ba483444a535381161aac391874f0b6613542f785f70e76189c8ee934583b647ba996c4ad1e6d2f662a791388117022c5e5420d9042018a045c565041a4d4c996808b0aa62f629a1c873116d4c5e345918a97b32f645db83e10d3a2f7c5e585010e1616ac2a7848526ae14542628f630cee1a0c98b8849109e17e454f83d70ba649a445588c103fa4d143ad82f516ad4cb69a98bdf17b21c2c5e585530a0e153c9968be1251e236c421872d1796141c045808100f62f6458280c1044e02ec7718ea1081e4942996c50717b21c2c2a9808b010201ec9a185df0682217c996935b908617e4396535986aa1d2a9aad023202a13047b0535397b22f2c9aa8bb70e2e154c045858707c21c749a9935789fa153c24284c50eae49a442453558aa6022c5ec872126a6153c3ab88c724ba45442ef928f17c14d4e33b867f17a6232e31788caa6a31a2c1eb918aa69f22ac46c534d89521d7a9a5c8630f914d2693488b8a68f03fc7ecc1470245022e5e5856501160836582820d017601dc0608ee88167094c31d408b8aa6022c5e58fd917c202cc5ec928f11b6210c388834117be4d162838730a67f17f439740b38aa62f6494788d924d202ca8c4c267248102ce5e5854f01653f6699f9189267e2edc0458bd907e20f844d0899d06ba4694582812901763e5c76b80dd266a40540c88fd8a52b173c94a53438afa2f042a985070a92177c398884310bd4cfe5e5808b0afa2f042a9834117b24cfc5ef870b2683152c28385cf11721cc299fc57d1782152c2a980b3118e49742ef40b386aa2d5c3ad875722ca19dc54f89a1133a0d541ae91a516ae4a0c05983850536099c5d4533d88461234440888724764aac427853308d60694266533b891a13fc8ab9339898a212c42f53378fe21e4a99ac09301854cce81690230e563ff2163c7930fe20b1a998cf91098243f2997c8d9265748ec9425189976e2f2c5ef850117b20fc41f085152231457e2a8844c8b9f48ec934915e8117462404580771342173a8c4cbcb0aca022c096807d17b2266c4cf84b9243a2f7c31f932b217e44f48c4823f0c0a054c0a7814920563cdc7d481c501e21ece09087b30f054cae045807d00ee48745ef863f26554cb62b2932b160a030493d532b97b22c1411380c101763a8475c8eeb0bb61cac76b84d51dc54876390807d0a261d2c90e8746a65310ac29e532381264782990c093017d4c7e38e8774a62f2f7c5ec8bd30c6e17f489b5315976e2f2c28b84fd2627153c988c55122654c268fc875aa5f7038406042a188460a848ab52f3906a2182966c5070a92167a8c6c1930b4511c626a851c811711c40454e4f8f16167a3eec54f231911c624080eb01da0ee2150c861106a119a045c08b0aca2f2a106cb0501763ba406080c301ba0084049902b02463fac0c88fa8811708345ef8bd90e1611c40458b050d3e16ac5e587dd17a618dc33f85fd227a15f45e080bb0a96108c77587570182233c06f92a30542225a3eec20d08e2022c72787dca4a3176c76b47dd8e4a2c143ba86590cce02ec77480c101b6114471f851f0fb9393e5e5820d17be2f643858471011616ac2be8bc10a96393c3818b570a3e141c243928d2172217c41588ad05ee12ca727c20d011611c42be8bcb1782152c5ef8bd90e16141c946885f10861a2c39685f924a10f76746819b1cd50836045847117962c142a7820d17a619fc3ab88c724ba177c05d8ee924122f2c2a78bd30cfe1d5c463925d0bbe1c943bc83dd0e0249b45ab45df8afa4a345e043dd8a9e2f4c33f875711a21e2c46792eb0e521c945ec899b133e1d143a385f90c7613ec2de822b048e16842cf83cd01ae070c8f68d8707ba42fa106c54f0e521c945828bd9134226742d886ff0e8a1d1c3188083044e083406f927b0e9e16ac2be84d523ba2f0416c80bb090e4a3476b8ea110be177c456420d818a266c4cf83dd2156420c85f912d1c9e083406e846f2056070c8f643dd89f6153c3a7869f0b56266c4cf857d23ba2f0416c80bb090e4a34211886110be497441a882b115a21a423584b30bbe16841ee813720be418c11d91eca56b092410352af84a218ea946c487250f108c2955283859e0b2c0415271896249be415885ea4db0e341d18ba924c30e143af929322f511c65f0857b08e13bde07f812288e32f642388b0517c20e8477b88d924d248ec5ef8bcb0a3e141c2a7913322be15445e0525b8a0e1cb2928cbcb17be2f648c585d1235e0f5428f850707da465a922c79324531fc416442a18bc60a8485647dd89e213bc24b812288e3022c5828be107422f64390922908e21f745828be107422f644d0899d04a2020c5e5854f2496) (ReplayFast.packedGroup 6 0x22c5988b3f0b561c6496187770dde1c9438e837b0a2a1ac458e8e1b09fa3e82961c4870cd245b416c934b2519057604592ad0a8e4efc0ae8c0118ce31b438592ad18ce16ac24385810e4a4a343bb885f0cd222b416c916c82bb0e6c0ae839b0b021c943bb866925854f0e3879340a77f4ab42a3808b0e3a1ddc3348691277e0e6c6078487251a16ac38c82150176218442f91f5115a0acc16d82b716ca0d541d853bf81160e6c961c37d266a49b217cc08b05f20e8c5fb8b27188a151c9df8c590a0e4b0a9e0d35b098d4b0e387825f140a280c1c680bb0d4a4f040ac92c30eb61d5c1c383850cee19fc5638b7b189a02d49e152c3919e233446891f510861e2c15887310b420adc1a092c2a7871c0c0fe829f0bae17441d58251059e105c0c3811301054d1635280bb0e1e218442f886324ba47d442188d110d20ad43ab821526894f0635280bb0e1e097c16f888d0f7a204c40891f510860ad41968730a77f0e8c5fb8b270ee61dc41c6858104be02ec35293bd253a204c94f91f511a60ad43af8209042a19fc6298c4d0c3617c29deca0514060e1c1c28ac716f602d4347870106aa1d143a385130a224a0c14f83b9049a072c04153b9823e1c6c28cc4850a314ede16d8b6494f3047c93c42f987460e342a3808b27560be40ae82df02c24eec5a2870f090e0d1670a852d0ca64d2a0aec5471392271460a8a790a0e121c387815d0b9e4d0443588b906860d141a392cd0b421cb40e2840723d21eb408684b324de4a329d5cc0127762cc217cc54705f24c249464a798a8e4eac0be93b685f30e8c3b98771071a151c0458a7902b2058424393b917da047c38d84fd24f2212491d884122ae12cc328810b11560b6417c8b65230f1c048c353b9890e0e8c589877108464a3405d86a510c2217c432886324ba0a848fa883510561f04468886908da11ac9de859d0eae4ee43418aaea77b0f6c468838d037a045c2d084fb09ea1d5c37286490cfe1d0c15a8c090c36085460753b98d1e02d425984b102160f2c0c3845107564d4e339829a94f3151c04593bd275622141c293b90a8e4d4c9dd803b0302251453c8af30e020d5408983b90e8a1d1c20e9282a7572c4c243852d10c2217c4318835105623449d581c10eae1a0c55780b5030e042c259859d27654ef62a3808b02fa05ec9db8885070a4d4c9dcc4870a5a385442f825f10961ac49dc8b1ca6a71d3c9dd8a7915e61c041aa83170e8a1d1c12681fd083a4d4c31d53bb84be121c70a53b79626121c296886110c647d441a88d12756070c0e287570c92190c34193b6a7731c6c27e9278a76f2c4c4e4933501764ecc15882b51bf611bc1178f24a76b047c38d9278a767108c05d86a508cd4ec616f836aa75f46a41b553ad829204a29d5c423017614bc0dd87c110c94ea61228226a74f108c29753a58dbe1b9c9078776a74709ac8b653a183fa48ca460c78b11814e7e173831a9f3f3e7c0cc8ee0a73b0514091539b8f521e429ccc1fd272f1a342eb539580ee147a9c9c68b07b14e462159376a71f05ac9c5538d84ce45b29c5c42b0aa2150a9c4c2e70df94e1e4158843115a12cc17b8730a70b1c248b4538391b24e069348756a6ff19fc3ab537d812a030a989c26711a949960f8829697b31a84932487b82a2020a273c71f10f5022e0458bcb0aca139c2a88bd89783459c2d0408b8116139c5e08bcb26f22f842118565090e1524295886311be4c4c8be537b8c361d0a9bcc7230d561dd29bbc68f016a114a9b8c54d22d3173c8b4852b11b24dc29bac3550e89493692684c6a2cf21ac434926922a2459a9b8c64d0ec94dbe2fc8742933717e41ed85ee90f7186c7b444e7811621ec5f084e70aa617644cd8bca933f099c0b5924093371a844cd899f0a9e4dbc5ef87090eca236c46c88df108649a43c58757268b19fc9a2536f8a9e1bfc5e9867f26dd49b605d8eca9ed317bc2fa86591ed249b2273c87b17c2154c2738bdf01162f2c35087090eca237c3c588db108617649b8899b133e16e49a2c5070a9e1cb42d0859f0e62070c0e2846f047e1e4c433861289cf022c38f887b17c2139c3a885530b662f2c2c384930dfa4d149b85373901e1d629b8cbd30cfe1a842a7936f8eae231c8a893130ed54d1638f861b0e8613542f785f50cb23da49a2536d83ae07fa9b0c16b06fd211642288d0a6270e84582526da3de074c2e8487b89ce2f2c04592ad10f649b45ef8bcb0afa2edc2808515262549b638086ff16ae2f4c2a7867f24da2c1243dc4e7011621ec9b0536b877e0faa9b4ce4f11a14d865ef8bcb0afa2edc280870d0aa614542a784852266374c29b85351fc646dc16c88ad0f9221b442785a10322131a43dc4e70afa154c43d53158eb24a4c1b5487b81164d845e98723176e2f2c33f936909fa153c3ab88d10f16168498a855100ee21ec7d280c103323b9a9b4c7230c4a4da29b0c7230c364d849b4d3650e854d9e05d8eb8a6b7213c3e4533b8e1a4cec27f915707b6217c9ad85eea6cb1aac391840f083a17ba9b1c6ab0e4617dc2f782470c814d8635587230c361d142f785f1048a4d7e1f5802b23dd49969978764905f06447c845df8246008406144e781162f2c2c285810e461aac273807b07ce17bc312841d0bbe2f7a412d01d202a117474645df960a030405d85071dc5139e5e08bcb0b0a)))) (q (q (ReplayFast.packedGroup 6 0x52fe00683cea97b0bb41359240a97704341a4880b0f5d52e60a3824506bd52de330867308a552d61878114a9671a1431e54b18e06175a3f8c6ab0ef90b163c987f1058952be2ce91348f4b20843d254ad8c7e01f428e54ab80ee147289bd197226d52a60738480a94f15449c854a588220fc2a51c6590cce114aa50c50709fa2af2960c6b32279180601a86010bf64b02a4fc08100f21202913c67b244d52761fe91c2a937047ca1f8fa0a933197c3398296a92f0d441d75495846e00d4022813323d1170e2e183d8a9274a8c3cd549184e20802a47c1050df952360eb8202a917093401380fb062a172410154898b9619023e8c05f00b601840f387d10f5e1e8ca43c10d000e0282a42c4dd024d520e3e6879f014d52063e887a2a8ff1e7c050547d8b960f62a3dc4e907d551e600380a2a8ef0efc8ae861b07b151d6a1680a281b7023c06d80bea8e71d9c8c18368a8e3099c8c482e705da51be14d829d28db09241015227a44e1d5a9ebc54b0ab24f5aa35c54f0eb54a0601f9280a8d3153c2a68c42a8cf210c39754658c861d9aa31c799116d518606580c91fe9517e06b80cd1cf93bf60198037006a3bf2a2ec4051b89516e6d88d5f0bb63742a2cc5510b05515e3418758a8ab4d243ad54538e22492491788b0a2bb102c8ae54519086236aa27c1cf03cd51361468200a89719fc3418ab8a89300fc01c8450a88f1c549df411d8aa20472a22c7212889235e10a88d6a88b1d4c1738701248219b437e54438dce4902a20c485096550fe0a28128a87b0794749543b81ba03023dac10d0f521ed2a1cc1a51d05509e3c585a08a3313f4a138518a86f453c5635435874650c2a19c48527f150c61bd837d0dde19a43bb542f89fa1682a16c7a10f5950ae3848768a85303fc09354278b42211c43454258daa1934295542385b60cf2a10c2592791507e3b586430ead50763348380a6df13ec9b7541b8e124efa903c6a3240d50660f285bea82f0b6c456541587421da2a09c3990ed61da432786d706e1503e1d0940ea8230e148bd540f8d461daaa06c70b115950261ca825f22c1501e324875ea7eb05841b753ef83ca0c0a9f6c67f0d062b629efc2e722d623529eec4230d4a11aa92cc5b9079d1b7610a928a82bb200436e411d823a0574045925918b61c541cf876911ba23648fa926918b60e7c59385470eae19243418ac727a2476292cc08b0746495e593839b24b21df43928c1f268a495a92ccb270cd20df499a9258a77f1d5c4078768a5430e149d75279807a00ec18b42e1a2d6490208ec11d01161c545ec411d8a8e022c08e82e1182e05842438e150a5a192492f52298e4e1bf22e7c68b068f1c0c8c542e1823a0b841b0808b18de320c9ff8547090e141c9a08343068e4efc94642e1823a0b845cd808b0a8e173c3f1928d10c6234474d875715ce19249fa91d889cf1bfc273520f8ca214aa74dc68327bd0b8608e82e101150d162fc806485c331bc173870106aa0c6c0858a6514c2151c24393db187a047c38d84fd24f212cc159c841109104760ae808b068a483c08e93791d360b8439282b3071a1de2170c54725410ace9bc8547210e1a44170411d8a8e022c38e83df26f21dd41c68691276e047460787190565483e0ae878587461ac63bc877b0dde483a1efc71d0ef10d160ae94070d610b8e047802c85c33a6c159c487068a27244e28c0f16260854211928d0176218442f82a123ea20d495193dd056a0acc235806505c20b8c130825901b20f7c11e92290f093a6e38c870f18f91ac674d93790a8e022c35893ed25414eae94f88d30ead4a8628a8487068a30049508bec9d370e8c9f7877a8d634de439287790746022c2a393ab0d623a6c946411d82c24eec08e4e9b9392271460a8e9b1625501e0ae808b0e3a4fec380835526f21dd43bc87450cb2199c1c683a3083a17e42a3940707720adc2439408a81702ec4625409a81221849435409a3ea4a8ca04871900ca0d145895409967e303c12f93c8a80f072c0c0818309020c5c228824d0b9618eaa02c69b27ba236c8d154038e3e4fc2a00c72127e14fd615b93f5168d4ffe38a870f19054ff616d93dca7f71c749f853f9823e4fde27f84c6a76f0b7c9db53f587364f229f9c71b0e1e30ea9f8c70106aa1d1a9f7c66911a94fb638c871b186d4fae0a18122a7d30b9c920415d82ba16129f3c1fd0ba14f969178064a7c71c6410a8065254b4a9419d53e1856a069419f53df87121d7a9eec5ab0e3222b29edc7530e421c041aa82e722d60c6c0bd9240a7b30b9c1bd53d790e21da28dcc6a523714f56136837ca7a717e42f853d1856e4f229e7c11f1f154f3612d838725394f2e4218730a79302ec35282b09d370e6c74d434582c20b7c1a253c7832206547c553c58c8a1d5a9dfc85f10c620ac46884b30eb61d5c3228683115a0e2c17193bd90361eac08653458256386c080837a9d37218c9a288d10c921d5a17cc799118d057617c815d1d354d2e16f928a9d374ab46298c4501163a6c62c8507164e0e6c10a90fd20ee089c827c08100fa147a74dd2ad18a61c743bb8b270cd21a441cd82150b0202ec74d8bf704be0ad49de87e323024a7274dc37d22da4cd48278e9aa587085483b415d85f24ab42a3808b02ba1ac69dd816105be047659f84870b561c6408e415d85f2151c0ae8b13255a) (q (ReplayFast.packedGroup 6 0x47c2ad9c3f107e601ec01280bea33701ec8cd55b1845a073c0f555af890256b63438454a6d7102c9b555ab81da4682ad4c2252b4f008c05f55a5806e10048f455a3999e176c66c55a1898233fa8e9d1d30449567e6e885931bbd5676049922aab3734542ce8d12ab2f19b4acb551d890e5472accc59d1b01334e6668d3f1aea0c046695597853a51b414d5595999604ec696558981a6029a96bc2fd027204325c7c5b10b662e2e5c58b8f0bfe2e326a6d58925ae3532005c00b03cd564e180944eab2304fc09b8cdcab1f47a43958809069d563604480a0a8db16c42db946cab17053c28f557baaf62e52666d58b19aa0bec666558b85fa0bfc6a05589847208cc69d5587819e035c64d5585a3861e443cf94878f52521aac1c7ad021956061879578aaff37142ce8dd09b87370c6968d310b2234aa6e1d57f1b7e164c6e1557f8b3a16546e7557d99ba167466d557b8bf62e62abcc5b10b6e4b62abbd57518be181c63355758bfa17fc6304d278b76349aab9c0d5248955c637586f70b6616d41f684f4aadf37a46ea872b1b0d55b6ab6859d0b363732ab6cdc10b3236faab5c6550a6155a62d885b7049a080aab3c5b10b6a0f62747c06f00f2039c0768e8e90cf219c3c955659baa371c2ce8d36859b0b3412986caaac70cb467355619a9a337c17f8d84aabf104c1ec555d8b6216cc036806b0c7535ee69f85bb1af5556e99b82c0aab318cc36452c78dd61b8c20d92c6aaa3103c3a154b98fa61e0a96cc24b040536d63b092db25b133f66da8dcf098233f2a42c5b10b664f9e03f807d0c7549de20d86c717cb03b42404a6982d205940164a3d8d2a1c243b34a178e064f9a4eec56b0ab22f9a4b3cbe50abe2fc2190c045064239aa2f6c1db05e11736346918a89cb0524a42432189ca012476b832109ba3b8c2f689671caa277476980bd077e1fcc38185c70b9a3baa4eec9671caa012476b832109ba25d62568ee292cf17b40248ed70642137477184e5008e3a84753831506261c043818e991d721fcc76989671dd6091c93b49678e5616ec51e47f3877e0f622f6c0491dae0c8426e8ee309d23ba427280471d420f9c208840d081646bc7758edd1da63a642c885bb095a39547538703142d0c86190807f02510c861908ee300923b5c0238ea10fe63bac2f6812702863954256936b1da517b6272802901ee39542f685cd0e060f642f545cd89ca011c75094b91d721cac4ba84ad05fe3b4c74c85cd07b117b60248ed7017a17ae2568ed28643012476b80471d421fcc77584e50292103c093851b01ee1c0405e873f0dfe39547698eb906423a6417f85bb12cd13960238ea100923b5c6628cc309ca052426e840f024e00a422b85ed07dd13b622b812289cb011c75080491dae331466189dd09ca13b437e845703b617ac112807d024517ae0248ed709d23ba46618cc509da115c77180471d4217acaa893791dd629a43958fd91d7129a62bd8a6893bb011c75080491dae27742f68cc3198a555622b812a93bb3b8c0238ea100923b5c8ae8ed32aaa46bc3f98e990baa3bac2dd89dd09fe28f2aabc3c507e555563f99555028e1d2aaaac1270fe6009c3a59553848a0892aa8c5eb0bda1d0a753c1431d4d553e0e981feaa9b090c12885f4a7470bb49d1554b8bee22542f755498bae09348c555478d160f542eb55458d1e0a72a8fc71d2a3d550e07580ed0769411e719904704f2423aaa0c0e501da11421e8c68708fa0f44228553f82d615441bf514d8a0e1c248a685a0aa7b0374990553b8d8a1b0433a52378df648daa9cc67304d609b46d65537a796236aa9ac3a3238154ce8d280830c6a1d2a9b8c4870ade4dc2a98c2d10d9554be38a8766a9ab535445b552d8e4e4f7aa95c6a70c3e1b22a94c54b0a0e4a528b4c713091a45a2a92c48d2a4945a62a591688da74ae4368c6d30cb21b42461c5ab1185549e0d88e80a2871bec29a853922860e02a92c54b2a471d5ca90d1f9250d547e1d18776aa3b1bd49435193a3264b32a8dc75726921cb2a8cc47308461a5c33d854b0eae233c46388d1106a49743c58467231a14baa8bc8630cf64d5aa8ac57d0ef94c9e34b85ab0bfe4c9aa89c1470251544643988c6aa1f233c44786b4aa1b01dc09152378a8a10c491b52ff8e264bfaa85c53906fd4b868e192e0aa13181c39655078c0e1cba996d111265a44d2a82c54d247d1fb606882c101424b243f654e1a9c21cb2a81c2eb01f60c7aa80c7670c9e0da2251c7f5108622b418284a30e6153fe39794fd9086227aa7dc6190d4e1b22a7cc6a9210d53de1268206a9eb0b6c3cc54f38c361d22a78c54b23564a1aa77c1610a5953b61f08f62a9d7096c1b44c73873e31caa74c6ef06315366a6c88dca9cf21dc44e5467a8ce236aa72c6070b7e538439754e38c0e16f2a70c8771171537e8a88766a9bb0bac088831aa9b70e4c86754d9911e1adaa6bc6ed0e914e8613393a0a9ab45443b254d3870a1d628a6d14d0ec9488e9118764a3ff0f2c8ff54d18bb644eaa67c16b299b124c9c553e78d1a4f9a9efc75327bd532e2a7875695bf2b7c63354c980ca08544448801067d1cde39b91f0a98b153ca6254c78c6a00bc04154c58a9a2b0239bc10102061cec39b86fca9870bfc0f354c1824e115e08181010df9113e32c866708a1112e22b865f089d10f6225843d0ce9) (ReplayFast.packedGroup 6 0x5b3e31f85d0aa93552431f918aad9b4bfc040841703fe1742b65c70b0d2617fc2f193430e5d5b262258453007e48d2b63c02509395b1624388aaad8754e491b8380ad831c6c2d583e10c061f2419b884f09995afe0fa9178a5ff175caa481fea48f4a8c923523da5fe12342b5923cad7b104432056bb85a21a2436756b984be0b7c10a96b786760abcb3dd1f50ffd4c1635386cd260a216aa74d04d04fa38f2a6cc6df29d149961329264a8cf5364b3d9466ad6b4bac44785bf04ee1adab59c5f90d6d5ac699a80c3012b025492056af83263b0ab56d5130252050c18d56ab8cfe16fa91cc6fb05d648e42a256a9ad4e29a429f8541093610c401656a7893210bc29e56a5885602d43478454ad4700b4028967c878b00ac1e2967cad430b9c8c4569fad3e1bec29e569f8a8214f43728499063207c4534529d8eb24a4c94e54678c0e519c51e569da97a4624100569b84a61902a6cc6950cf228f430394d8ad331c743bb56978bfa0192b4ac6072b8951be347946ead27196436f8776a9ff53fc35b56918712096415d91651e061f7e3ef88d2a6e74dcc3b3568f8cf61c2451e860711ba236c46c92eb108649a42df872f05f61d62952c719042a4a94b45568da9a64a4ca08568b8bf60192a75c2dd070653aab3dc2b706820ec2ae2c3430e1e1cba08dc0450235180e2d595c48c03180c30054c78c66531a170c75305c14e0e33d9382acab19ecb3d40a5845a02923ecc2330fb10c2e0a6830aa52b152494a54f18aae53c2a5dc13929754cf62b8933ca7f31c6c9fc516b8ea645aa8cac715232927760a0965492cf27744b354ad883a52b2a64c719299154662b29518aa1714d4a8554338e3650ca90ec07f243959fe16f967eacfb1aacb3e56898d2a54ba3d2c2510f494b3e02692ceac4f093cb1355bf827256faac9c22d2b250b3634482cca98708dca615477882e51da08ec55302395a1e2b3914aa67f1c2c99f41d18b5e0742b25c24d2c9558f620d963cad0b054cae440ad885a02b2ae5c1432b9552261269488abc3094caf0544f845a513a1e8c42907a13a3e32d8e8ea9c719e4a7155978cb6565aa5ac14d2969230e34e88c2a9f71a14a7d547b881a51eaa26c249289951860669460a8bf0364a2f53ed8cf64fb2b41c57b229522ce38888b291631c44458432180860c823f9c40b0fe55a0620a95668fe31c8c3f853998e064e62332c65d0cc93de60e98f789c7f102c71f48c9807a23228cac393232a480ab3fc25b07260da2b3ec7232a953ad60cc819d1d694e0e9c1952eac770bacb1d5231a46a4ac4918567ba6e654ba8f9d1f327914ace05a85b1085644fc22a867502ca05a41ea92b2acf3056489f53b38ae24ecab3bd29f11a61d6ab3ac71d22a959ce3159350aa8f1c0c0fe92332a8e09a4132802d05d6044418f5671885615442a0566f84ce59b61d18378acd70b448ec5669902e0dbaa39c6430c9251cab33c2b50caa11aab32c41d0a3d4aee12792baacc709240ff566188361b1cb2fc2510c81597645587fb0675596eb0083d8acb3101406c8782acaf10341f856558e560d32b29c7270be95946022813523850d1e0ff8347040107a60e781e8ac9f1bfc2e847a58d860a3c16b406180c2016405387a5079d59360709320ac97172c10156498282470ab23c6890d9959160a980eb2501590e39084f8ab570944ad5409b8136026433a56418342397ab1fc0ed04a21b1c16b563d8d8e482ab1dc2e9005958e60b6802ca59f051496756378e4a3c229c4c753271147368c491cd2c6b059c0b1922aac67037c6f356318a0e153c39886d5096158be91286b8ac5b1b9437687468fef13c439087f709dd58ae2da85b30dee1bac2779629881a0fb2b13c24b052952ae03d94aaac4b1a6415856238a82150c2498586ac430b9c8c3561f8c3e1d2a639c57918e558761ca90c6ac374e4c2295619a45602f41df86fd05da00b2b0bc8cf2c2b4bac2e05613892615f429e4c73a29631cc3df88deac2311cc05d8edca64f1c5c27f9326ac1f19eca6940ad815a09a404e560d84be22d288bcee1224a117488b560b882a113242bd1e910ae143ab04d2c92ba9581e34285d0ac0b219c30a548f820e523ab01c087018e028ab00c68b0ba157fe1458674abfb00dc1ff91e8abf7103c04155f98e721cfc07d55f780924b82af3c0292bcd575e04495d6abeb103c0a984d50a2d57cea4e95f18f3e028aaf7c08901a657b679395d6abd70bfc1a755e98f5e202c1a7548182a6147a14fc41d29010a5614a8661053d579e26e83eaabcb00a4a3e548182a65202af1c02723dd57860aa874106bd577e20b83d8abbb07fc2e682028a3705543a0841d0a35576e20883eaa5a34b440e355d9882a145aaebc0d30145575604480a2aba7094c04155d181ba02faae7c6290d0a1b2aae6c7c3038d572e07b8126ab93106428e549d80925272ae3c0130036020a188c1d705e10066008801901050c2618883090df9521e9649486ab8b22ac440924686271c8438f83ee8617045418583130df9570626c95c0a8fb105ca3e554f8482553aae1c087014157060a49428a90300e40718082814b0294a40944eab7f03cc17f810ca913105ca4455bd8292136409347938f26202c1a447d9808e0ff42ed87930fb2086aaddc07d010256e61ec8029022956de015802707b201fc08a55b581fe))) (q (ReplayFast.packedGroup 6 0x5ec476f583baea62182c1ac1610a9a454c40a929f10c6234cc1a575388465d4ac1cc5810ef160de16883b4b06b1d7c32396d2801f003c3e358338cd20a6ac18c55126515cceb99938ab05f1a148c55465a8ca1d5ac16c4ff21f960aeb6b982987aa0f22c13c16908621512c12c6a10af61d92c11c23f29756086344829ab01f05649c5579db01e231a3edc38704b61a0c3ed51ffa3fe22ba929d23b24d2494cb695789872e5f5a797cf2f0ecd587626288cca6c71a0c92f92849337104c9b59362898b1c3427f84851096210c262899b2281363eb0e867b303e363c46694d32f39363e394851510965e241c282dd1b1d58763948515170a30a4598838509fe5872c0fcb6d2ffa2c6ac0ed4d330262a1a6c7c48509fe1c346c788acb037210c38585ff281a127c3965819970a2cc4c0bc39522f560562a896a4b0270e1ca2b517b870a45eac08d6dd05fa363ac07d25d2e9147e68fc9768b01b03cca5d580b870e2b02c04d19927e9601e33d8757119a231c421925d2e5a5d0462158058312063c0488170ad9f1534a628c4116425a445ba56cd83fe5b34b67580397e22c84bfe8b74b0035b34bc78082afff231c92e97a0affb0e54b4657fb82e2061abfcc0db030d5fde9f68756a4ab236c92a57f5ac26199cbd757f38cce5f9abf8c57d29f15fbe39286fcafdb4a4c95b57eb945e28b401657e98aa64efabf3c4930afa1512bf2c6730a855f8e01e803b063d54563929514afc35cf446657df8e4e0b82887cf35226612b488757dd8ade4a32bedc8ad2476483abecc56b17b15f5e3518766afab408c7d081911fc527664ec89db2a7e4dc460d57d38c0e538c254872ca9bf537c46355019022236ca8057d1ad6249eab3bc57b0ae231228bdd67722f55f3e76181a120095f3687190d7095a3c82be5cad50ae62b02be4cbf1180a1c249b857c7882a147abe2c0b503155f0e0b593d8af8310ac2a89612af7f2f9c9938bfeaf7b1c942be8778af77408cbdccee303323e82bdbc4ff156d5ed62a697b3a4be5d22bd8d37d23895ebe2be9086af5b43a476181b31f115eae05d8ec2af53551c62057a78c321b32bc4cb6d1706121427f870d0aee5e22bd2c5511532262c4c392b3178d5e8eba48b20af435d245f8544980ea00fc01c806f2b5e5122b7dd6fb27915e7e7638f8d0332402a8e6c2e704ce473491981f124615e769938b82866b0cd4456579badae552a8c9c4730aae464cbc65799ae121152bcbc1e1052953d638794f4af1b1524bc657958d5617baa31c70d28c64502bc9c5530fe15e4634c86b8af1f00fc01e85d6af1b155c94652c59056210c39a87310bf21b54962918a8c070f84301578b89364e2ab89c4852e255e261f084c4af0f12149fb57858856114ab8cd719119d5e0e39684a90b7950362d5940caf0313fcbbfd1412efb5d8c258577b821a003c3d657799c7e1fcc30c8a16aeef0adc3665239a4725dd633586fcaea30b7cba857738812215abb8c7210e020b9c8b593e8a4730ba491c576fac761bf2b8bc4852e2d5d462429750aedb15a4942576b8b760f3abb4c54d274d5b4e2a696d2aecf1bfc97f54d78dca535abb2c40723855d8e2fc83cb23155d8656e85fb15c55d7e0ac973eaebb1c7c2f7575b8dce1bbc3a457598d16593ababc1a51dc95d563ea821aaea71a9444b57518e36467aba7c72d0942538aba6c04f00a217daba5c67305315bbe34996eeae931534ba05747aa8e2e62ba2d73d119a1d6aba1ca1718115d062b8928cae7f121cb85573d8e1e0b6c251573b82d65a82b9cc21511315cde34985ff0e16178ab9acaef142e2c8ab99c159037d5cc6079810cae5f00cc01b84b4ae5b17fc385872eae571c0c17056f182c25bc2b94c6970d6d5c5e2d59716ae4f10c4217963b005a07c418c56738e0659cab92d2a311855c8e0888316ae4302d4a5b9170ae3f124c37e571d80560f5497f571b87b2112a8a0c70d22815c6698682828d7b181c39688bf25d6223ca7186bd079611b422654e7a9c6539c35a4531902214c432888acad7b17c4b5e85f6ae2f1c5c4565215855e48542f153d384124f4ab8ac6ab0e4617c2b89c4ff09655c4607c8114ae1f4bb49e4570d90be2194456929f0ca60dc299ec3e1267a230ab0ac3cb2c295c2e2118530ae13197c339829cae0f036c0c556c7ad8e05c2b82c03d00720a52b81c17101f2063a9fbc70d27ed5c060148170adff523c0b851c58d0e4712a0bc70f282d5bf6393885a9e9f3fdc7d681a91e9d5bee91d87e2adf307c414e56f782f20c3c14a56419eb206cc7434ffb9d023d4c0d990029eff3a247ad81b320493ad675a96411f0d3ad60ce81991d7d39fe75a8e7e9ea307dc18b4e7f9ff63d440d98e7e9d6b3ad47bf81a11cb95bd605a818eade73bb477c81b31c995bc62438571084614cab65c2152d955bbe2ff86b6a46f54e491b9240ad7f17e4224c7032d7d10ee21d84490ce95bb62d58719042a5972b75c88f0d71539633c94e4add319e430394e32dcf539c35b56e58cb2199c22656e3882a0f62b70c6990d6d400638f85f09d7b3af480081991f095afe345918b2d7e1742b6fc6ff0c365802b6ec70d09fe1cc2b02c4072c095b6e0c796d9829e0452b6bc05107d200b244dc46d089521ce439889aadab17fc63a56d3890e14c21e3c3c7093949ae93586730a815b468ef91f109f1) (q (ReplayFast.packedGroup 6 0x301455486830f92124c5d1870f0ea216cc35386a10ece4dcc46e88d923ea49a43ab854708561a1c9c591c502d21e0412b8aa9161e09bc9e480bb03aa09dc74a48d784b2235a3c0c0db2c9a114a05cc0b90f91084e34297b08173363ca80872901721454b0a870f0426368c87e84ff185230b4b44892f11b6127c45642138f021a9c109868905a260dcb5d83b12e0a1b2c0e481cb08360b342fc8619010628644ed85a928c51e06b0a821305a20ec4394851521fa13fc58d93a92586309a109c7290a2a538cbdb90fc8173363ca8091ff0172084c50e854705875a949c884132a861202109c2130e4e02e4a718da30e1e124c5688ad52d1219ecc20892f11b623645668843115a49a424f981d306243f4396870309aa17e47b4421381721c3c10990cf070a0b0c3c08a1d8aa243fa497c69527051e066d1878118ce287450f8b8328ce551c62f4781a492236c42188ad3036127c5118a21170a1cb4aa3957485871ca45168a2f18de31ac5c485ff2206551c31b4213a9c62b4456a8acf2d1219ec46d981b249502e66d280b90d4e1c9cba682130d120b44c1b96bb07625c148d086ca8427538c87c40b9a9c61abc2498d9d05a260dc1d8909703964ea406090771c3e0c84765822f166a24bc597857b01720b0c10994050fde122c2448780a3ff363ca80898713162f3c38494e31532433c1c28b512f92363c5e7950129c62a64867838516a2369438484930ea247fca7782d1306e43fc5e483b103061c9c18488ae9b1f5404a8387292f7a145495690fd29c6363c27f86a9156e0b44b5d83b1212e4bec58d93a91c3d541e39497bd2a0d5e960ac94cca1f3124c3a88ad527164714350815904ae22d26cecad5159e49249c588d902b246044468a749b1f538c6c78d9d21f2154439487f10afa266a87cd4e31b1e5f042a887290a2a43e427f8c29184e19ec2ff8757119e4a8c0328b1aa64f15f4c184d9d95a219ec3ab88cf25464c9c56787f10aa615f46ce53278bfe019453a4d8f8e52151cc1e8d8f0fe2154c6ce899b8e461aacba6875108561a3cb52939128924acc4cd4d9d8e5214546ce8ab69b1f151cc1e9327016a5a949c88d8f0826120407580ed031e0ebcb7b818aa64f2b3c568842b264e584c55b54ef8e1253bc9258b51070a51ca8ffc2d10a8e45c4350866923fe1d9aa80c6d705be0b744c3898b16a25e94bde8bcf219e0e1c54c95012f932f2ca339547178d540616f97a52f7a2f3c86783651faa0e1c54c9501306e05dc87f57a585be585639495078a2a60b45d8550185be0b745a886d70a8e53bc5e486a723fe1d9c3518afea3ff1a1c3a888dd11b24bac934981315325e94b5280b50cfe47faa77c98b130e492446e88d925d649a4c098a99016a551c4578bc703c217f4b5547c9aa0e5f2438787c917e2121c2a694db180a368cc2654db890e1c3c9568bff281a217cbc996372eda2f9a3e4cda32f921c3ca8394e30f92536c243854d233e61341c28a2d1712585456a54db8f92541cbe4870f18925404a6d8c45070a1a545ba985d27051f26a8394e31b465f243879859090e15343e488ad10c6233490085532382617ca775859af9227dc4fa8ac130b21a2416898370d520ec436586cf234307240e582cd23415f26a838ba31776121c2a6898b130e368ca718a99219e0e145a89547178e4dfc46688ad281a1c245e492ad179d541ea8398572a0e0b7cc3096372f9161863948515305a2f9aa83d86117460b745a8854d1316261c36b90ff219e0e1c1b28a991faa494caa3817711722f1cc1b83b317960d04a83556baad60dc2c30cbf105be2eeac24c18b02b222d2bd4d2973092236c32588acac2b61344568a2f119a4dfcaa38c64aa035f243878bf11892538c560961516ea0d0c1c295011b165cf2b0ad6152f521d5c46391510ece1a8c59057a993ea27dc33f97a8ac2b1a2416889f513ee151c8b880b52a8e1a8433988af18821d9c22a81e10cfe585446e57c985be5f22a77c487233e0e145c2867b0eae2334463940d24ba53bc5c15793890e30042a6867b0eae233446388ad281a49743288bff2f2614aac2fc48729c6617c33d8757119a231c456940d24ba16a4a778c5f159e287450f9546b0bf121c568985f119a231ca06925d29de319ac2fca2114464dfcaa38c60b0b3615c3878bf1188a19ecc2c8b7506860e14a6997e19b165f82c2cd4e31582311433d89f513ee61743ab88cf119a4bac4219859115a5ea4ba7c6072e9d6176a718ac113ea27dcc2c95472f063104c2dc49f094a5382a71c25b070e604c9498368a9c3181ca7094e2af0719ec4fa89f70f3622b445592eb119a22e4c098ac12a8e31043039782b0b327d44fb85a91b1631041c395471581615e16f97ff97e230042a6867b2ffe1d5aa77c4870fe2154ca775855a3060dc2c29c573309d614610a9736b09f0e4416f848702c25c3429986550ca246748b0584d915622b446c88cd28c9612e8b294f5118d367616f84ff090a1c3c1c893f91b3a4d6ab86c39105be0584b8658498eca5f6e46d97db11b1518e2429462b08f16cc31b8de8af031214bc05763908620ac25b97630e595dfe3cc883f116e5dfac22c39929d5610e456885f0a5549be259926f0a55610630385a90e12237446d92eb10865d3c456583fa33221d2c1ed5150cce584abd8c6190d953b7e3a885511b9a) (ReplayFast.packedGroup 6 0xcd456a46b181721d841d2433585be538a05cc3350d7a2d44a038bbb0a9a121c35880b90e5243b428a8bb109fe1c3491488cd1056210c9c398112e2548a68a78757153219ecb35808aa1db15343928f091796362e33d97b28d7b0cd4a038bbb0a9a02e498982e715320dec8a78159118e4974b9f46b1866a2f3c3849407096b4dc45dd449d8cb2362a19ad0ed01720cd435843798cf61d5a19ac0b9066a4c4c876938d0dde3c2424e93a305de458c0b384b50d7a02e49c686ef1e12458c1bc817707660d04c03811c86f34764167868f016a4e343778f0906f2199c6c5d4a308aa104c240437984ce0de242ec06902291af62a6946916ea2c849148c44896b099c35585812f3600f4919449d8172217419a43458aa61df219ac345066a02e4394849d096a1a2c9d1837d06f619a413686e70dde0bbc95844b582b20d1419a90ed096a121c2a6925311021af46c5867b0eae2334463925d2ed25b4c2a986510fe2505cc288b829b172e14568984b07120e6c6c546bd890e2bc453a91653096231c328925d2da512d6a03833516ea2b04590834322ca0e241cd97e0893b501c1a28335017243b4387849d06fa0dec33086690ce60b6437786bd0efa154c24393cf21f25fda24ec15921da12742a987f1279e5fdc46788cd118e4a8c421925d096a121cb698651282e2bc45c19697170112d65ba84b518894f3e2a696cf18891276a7a849d2fee2334463884324ba5da45ba84b5ad2a310224ec70f0a9a53145ba8c4106860794a724345817243b4a9a9637286a05ac2c04335896a02e4be193d902b24fb4a7782e72fc6058c46a826d0ce6198487693a30e1e52dc24395070a9a494c3f1888111724f3c70d833502f64e7c1a096dd0e5e276cb5f433581720b9c876870f0e5212748db8229068a453c466839b0669127624e801f07aa0f14224844d083655229e7c2e72fc62354136866927461c94bcd93df068a4f3c511839b1131541e53a854d229e231c92e97a2a96f5f8c4fb8ac1188a2c8433d802d08920aec34c83d50bf2489ca7f8547068211540bc831a896b02e4be193d902b24fb4a7793a32a0e05ec0bc80b9274605649f6950702162354339866d0cc243b4a5b845508260f2c1ec83c127121c9425a4d9d849e476a25acd9d0e1e1af42a697f7108a12d2a83d39f2a03463c1a882008d7b311435e8b20a9df02e4be190ed2a6a3686b1b8580866b36847c6833520e54fb605c88d50cd243b438786df0e063c243be85532a0253d4339866129de1af634c8ac118824fb415d86072dd2489c25485470d795406a778b20a9eb3114a77c54d23f25fdaa6dc07705ad4ac6bc7971d256145e61a983512572020c23f86cea1db536c3879179090e153405c94ef17120b6c17c8c6506864e8c59a94f502b2059c0b192532fd622e41cd83d521fe43b4398817b095a3c8aa7ac68b2746458c1be837b04da1b9c177971d2fd50be62d482f926fd53be2a684870a424c4c9ec8ad502b2453c463925d2cee14b2958d2b12e9a00b2a6dd17928cf1c3c9b8416d85de05b41bd53cf943e4b2e10a8932a5631a2cbc796cd2e3a01ac01651798e1e02e49d192b1280e31244fb89f525962dd41a18b21073a4cfc8678da311b60e24421941715821cc4250938d22c643b4177816722f14b2e4fa89f70e1e02e417393d911aa1c0c590816702c64cfc46e88db2546212c1918c1b22d6112439385f900ca310a958c0b9280e312462093cf25964ac41738c4516ea0e7cb47546387125eaa1a2c903159e0d1422453cf8e52145405c94071892310460d8d9d0b5213fc9e78b75068653d445b96dca79f306c9ec8b211c360e749e75407817205ac1bd86fb271d4cfe1ce97d6a56302e437d938f0d0e02e417382d90e1e31045ba85a906864ac433f8c430bfa4cfc45f88b925d649a445585bd094a1d5a958c0b927464ac29fbc16b2fca0df2958c6ef0d4e5d3417786fb0df21d4c9c789f5256219d4aa5826d2dad4b2e9d1870f22da0dec334826d02d6058c62489f518822c841cf86a30ece2374951969718861c9cbcd524789fe5dfa914c3432d95483e3849852a3ff124c91451a187260b7c29e85430aa60564c2a8768947b610451e42cd849648441664d9d890e121460d43238af250ca05cc0b91b3a0c8a87cc8cd118e22b492e920e9b3b0e441ca8afe86630e3c59a432381722e8c6ce832317e2121c19891c129b658dc2a9833317ce4fdc424923b2ed90cc605c8d9d06462fc45d1870f30ae5e4a191c74f17461c3c39497bd0a2a2f9c24284ff06623004bdf85b30fe21c8c2a9811f27f2212442388b72dba45041a183230c0e2d844558bfd19ee1c0caaa4331890a2e8c38791c1255a154c5ff869d07c25b049fc83311ed3491c4264e95873e2e8a6cecc0517460e7c05c4a1da30249a4a0383688f930ae4b2c4781911a4b2c03242c39022223205cc0b930c202e45d187c92f7a124c60282c317fe492446e88db2546210c2158551271643fc3c08c012e6e5cb4192981a8f031a1c3c08ecb01762c3a161c0b90f925ef46028da509262e8c38789b913761d4439386a10ece2364934842b0aa24e2c0b48165143a30041618aa922ca519c5b08bfd0e061bf4174982b2c7528763e480b92f7a15443938da5137226ec3a886a7143a1a1c8e296a5256609943f9954a9b1f0e249b94a1d8172))))) (q (q (q (ReplayFast.packedGroup 6 0x154499f5647a2ce167aa32c8b9116e49a48a89464a67f0b7c1c9870f2f42151c8ce978b2d9e0e1405c80b52e3a4cfca8388db11be4b4c421878b2e562dec16888af0a0e12148b88f790e5a19a42fc96cd2c8e0854236833f0322169ab8ed71d15dd5ece0a58114af632814aa357ab88da167abc9c1611169483e90780b90e1e0e4c33f9792af532364bd1d26929955e4e2a79792a41f483cbc580b92f42151c3878551189a2c8c28382d1267e45c446d88df0cd2210c3c5872d0bf2591c2369712af4302e438785070a9e0e4c05a8563277e459c2d086490c860704c2453918aa2159c8b3859f08da4e42bcbc5590a964efabc9c567277d5e2e05c83930a9e24babc1c0b5031914a616f933f2a0e237429488daae570584a8345238a4622b2294c8ad0a525caab3cc6692cf2541abbfc25f2e56107c8d05779874a60dabb6c3872d9d5d3e3338454ae7b1c3cb8e572b8d46097c44b571d85be15242ac84872f515c4e2b1859eae1b158c8be56e98d425b5e2b1914cad9f1c3c90156cd96d65bf45bc54738d4215bc3b652b38d4215d43b6520385be0e4ca39875924064acab65c65f0cce1b2ab60c07900ee0d7ab5fc287051e19d27a8c1731ea2020ab52c3a507695a561d283b0ad1f47941dc565981f25b62b25c6a70be558562d5949300c9583631087270d4e0f9c2f7557582b2541e351960ca1db0e7c8765421857650824c3c0ab085a114a25ac68b246a00b41ea844c81730a8405c838d096a0e8c57f8ba304be541c5dd854d306a0e141c38b511532262c4c394e5016a551c5e58bc70d324dfc30388cf244e4bac15b97972d55541e21582a1017212d41d18ba31316261c39485512c2614545d884ff0e1a438c1c2838716a22a64a7295472d4a2f2c5e383cb29c153d621585512d3d48a62499830896b0a845e78709096a0a844c589872a7e48a2a73c0bb27b9508e1a19422a6c75fccbd752b3a8e64dca92ac48724a9480e463864f2332480a8ffc10b062d362e12f8cc0988716cc8ff49f5a66a3b9c29b8ee886471a9c39386190bdd084e35382130c321c9c8f2885a85430c8c15080b9074627d42a68c431b1631ba621c32313ea0a8405c83a30a9a1484b358ad52cee4d8a4fad467064527664978c44864702e415083a329ea1c3c1c689d913ea27dc6248b21188a5a24a5b892f11ba236c2a392eb2546212c42198510646310c60d87272fa6310495994e716ea0e2456091d9016a0eac0c554e785ce5caa959cb212cee161499a927a93b30a8405c83a30e1e05ac9c78551299e52f437d849b0932539c0b797eb267e236c95989d8a6cf0d0c9b354f5854202e41d1870f071a59aca7a8c4916422b04351868326e60e245ba82e72cee1614be854f5874653be0b5885d88561544b11401b803621724ecc70f13b1539e499893126c22c82a72c6a914f114c616f81612e1a14c4ab554df815611229f6c2d122e219a453c53ab820204aa958c38515e14a4e34486caa2ef1a1c1688a7927d9330666083689a6b0e1c9e68cc1a5261d7a358c6a704250a86358848722ee0a8416f80b90e1e0e342a692b105f2537c1c693ab07560b3c06094e50cf61d5c46690f9115a34d40d08cc0a9cb2884511954730314eae05a9171052a095c0fe98190cf64eac8b052b18a9a0b7ca718ad1256229d2a6fcc61165a4ac633d93ab28111ac68bb82a105be1ac43878c450cf6600c05c838d29c62b044fb89f52a8e31042d4941730b65e0a8bbc6b1017248a4150838d0e1e45dc95894498ae2613a2b6c56d309d4ac6394851505be02e41c68c1b29c613fc08f8ac129363e8416892b0a2ef1aa416f90870aa6613c4fa89f71642538c05d8ac12d764bec761838516ea29e634482d10d965aec20d80b508fe45e4457917707710a8635897ff0d6248a45878bf10e1e0a845f384ff0ada29e4995884885432fc42a686a929f2154cbd086a50176218c15088d108da453cb5d8aa8a567212c19152558a9a4676c2686450c96537c3ab50ed864615e442592548d631ac48769229233a4aca329c343070a534c94e88cd0ca65cf2a0bc67b0eae0be446788cd25d6210cba7519da33a19ec394842b0aa2584c28a9449282e607aa24c72908561544b0985152d4a0f2c01f937708da505c4ed8b1b2a8e1a64612860729cd4676394842b0aa2584c28a96a5007e1a3c38780b91662288c614848509fe047c8ce96710ee644fa959d2290e5210ac2a89613289147ee8fd92b2a96f1a54b2a50ed81720e34358870f0e5243b428a94b705be538c53a8ab715a2121427f811f0cf65ff4543919d27161b9437d96ad1f41467616f81591c36223467b919ca96f1ca4a24c51517ce505e27f811f1f42501e0958e1b2f1543b6249932724511ac635890ed0d120b4491486a927db1b2c1688551016a45c4b5288af04ca592a914c3a5017143b605c83a50ec243b491453cf8d0e512235ec42b2c260e92358c0b90e521af435852b1aa260ee235ec55125611ac69e786b101720e3435e92298e521aa4bd785150aa2439c89984ff24520e1c55b53cf8d6202e4394854721da4ac6168868908564ddc05a91712d4a104c457866904ca0e94bbc81fd03ee59f431e86caa1db151c05c838d0e5210ac35e96130a2a48a416f94e314ea43b455b52298e5214545f38b0f21db13fc08f80bb1f42049477146bd980a) (q (ReplayFast.packedGroup 6 0x2f62bb1c2db11555d162ac972ba65e1daa0ecc24303b247bab8ec83508d55bf609481230e42115ab0cd0a31e2212b484d560185de0e02a25c697244d50662468569250d21e6b55887926fd505e2d89846a7f3100cbb551c58ea247124eec23f13b945a62ac9168a58b1a1496252b38e264aca621c75118854c463409418a5eb0144b0c43d186a20f42923c6812832079497a4dcb8d0e1b2a69ac5fd18f1307612f970f282127ce243854d21f21d7c3228647115a217c8ab49e78e465e52329c25f2e1e4bf21e8c24d062d0b3616882cc85430a842a783d08a630b5c1dc43d18ca612144f9848707a214c4bb18b6a8a6314c41e8976293ab145428393108a63194c24284870a620f4439489d513ae0a8428a850713ce438c354838714f22ad24f9c6530db20d0c1c2974493e33de4b0049e78ca6121424383d10e1e0b7c60f867b282e1d5c60e88cd1086496c2fc8a171a6a2ad24f2c1d9045121d635496ba907f09241dc4653aeda194c1e887290a2a374a329d76d10ea1c3c16f853107a222ac42488b90e5a17e415089f3115a23343ab867b0cee453c17c883f0d521b2c168944b0ca62a0a41fcc3113ce279455d954716dd194e342883e8a6346841e885312dfa120c2c398308a635c7434383d10e1e1ca416f976d13e202e428a86530a6215446e5453190ea468429886450ca2532c46688c71056210c92e978125225caa298d1a10e1e0b7c92387030a622dfa329d76d13e202e4329855127f1194e8d0870f05be0be43298c50a7f31ca41e885150e1e0b7c6e5cdcb115621244f9c56127f127c68d083d12eda0b7c38789f113e60be443a8c3516e6551ca708abeaedb141c05c571da3420f44b8e96fd2ec70a8428387290a2a4c4241fc7030a0e22ac41f571d8e520f4428a82a123421c3c16f9763115a233417c971caec7141c6e944c980920114264573d87220dc2b9ac2df072206441b8572b8e062dfab8ec7570eb6453c33d83852e395bf6243848518454e569ca937ea3bf181c5bb43d187a25f048ef56d785a245c43349176a3f75c143a8855123f553863418d34a8ab18642e953e189523ca29cac5fd28a94d0e03d9394a3bf0f448ef82a0a433223c5bb51df86c2153c1c88551074a43fa5bbc69708e61ad24fcc6930d691f861c78af687a30b7c1e887252dae486415085070a9e21d4784838d29c64d0c12f82a10a0e1c9478494f90aa64d0c1c6854f0d521c3c34391450eae4dfc32189f913fe085405d91df08da1f82562c0bb1d4127e639286a92e9a27e430c86b104260b4400a8023004e112454249f993f22ddca728ac293ff312c4ff8a0116f2551c56251458a0e233446888430f16496c8a2859ea68724ac4968aef29ca29ca3f0c6c90d9e17e415b925b05621f8445b5219a4324aae2a780b88fd31aac2f8979504120f6c15a846925561fa290cc3d12dae1c9438782df0542141c43a92190cf6505c3ab88cf119a231c8fa92d31086466492d85f90bfe4d0c35585f1041253841c7825f0d324f8444654e1ae6a34d4539534385be2c946258b79071e285ca718ac4a4330a84283887507a25b5c392870f05be2dec593838f04be538c56394e1189a4dfc9a188cf119a314c8fa88430d56496c2fc85f104121a9490c54e194065ec2a2ad34924b54d0e9bf95112d2d477e2b280bb0b3e0ad43f0886894231c3c2ff98512686496a276c0b50529127e3c682b487cf1d3c39286fd09f2477c0a484ec87a30a842a782a10a0e468424f96d7142a284416f887516fe1a1c1c894e315960b4405a954722e222bc1f386690ce607dc0e581c9010611f41e886cd2bbe114243ac70f06860e14a2a873087cf0a8428391a1093e5b5c50a8a110e1e0b7c628937f119a210c92d87310bf217f41a0834318ae2dfc35387272dfa17bc1f3887515962324a718317071a044c95c83ae90eb02d47bc88ae8ca71c3c243972a8a631c3c298449fa3425b5c62d867b142a284424f85a918a25cf446391990ca5127e8d096d718b619ec50a8a110e1e0b7cbb18875093e1294a708c512e7a2334463884323321cc41a18b7f279a5db2b9eca151422534cc09973c90eb19ec50a8a1111561e6445c8875118e5f4ca6998132e7a3142bb6d54715955d8e8d096d718b619ec3ab88c723321c3c16f941718a228545088653a79a194cb9ecacb2a8e2dfab95c5490a61208641087b1021914c61c88530ae3b5c7463c52fd85be4bf2b8eca6514c22e6caa38ae6adaf1c3ca24483f8f3222e441f96cfaefa496ab66c25f06d1537e13291eea41f11cc35c51a1a342154490752c58d4e5e9a907c70f072646842a39465241e5b3c1c2976d01725b3432486770c8619fc3b388b511b60564962972b0e06141cbb1872d021617e48c58447030e0704b6b52c5ae7a2b0a8d0c0b90e1e4b14215854f07260b7c8d052c5a41e5db405c83930e1e5c74345978b0e065e3ca6294652d9a192432188b50ece056446d979311fe141c96297630e5a0d0408585f929ba537c0c65793a41e1c3cbb694c52d9a190c3249792ad9b1d5c46391512d995e2eb6783852eda5caeb9e8a84ae3b483cbb6971d0c92190c33f88b502c22b0ab8ec70f2eda483cb6688d924d253143ab56cd87264cfe3508766a343467424191a10a7a1924bf4520f81720e4c387920f2f42151ca32933f142e17e492d533faf42) (ReplayFast.packedGroup 6 0x154405a94a7302a104c295818f062a044c320d283052914ae0e481cb1ea10f3e32083cf0e1202e4bb585070a9e1c0c295914f16464e4453b452b918e45442958641879e1c2405c976b0a0e153c3be87030dbe1a8c32094650ece496c46e88d911be17e48fa92690f16532c8a786490cee19ec2b3859f08da4c1456c94a7189919061d083ce8a570f3c38487030c820e342958b112f864dc459146418e124cfa295c399079d109e208824d0c810f3e05c87030efa290452183cf084e208429548278cf6532a295d7370a5520862138a410a9e1c042be89d48a57154c283854f0d561b7c5f9857d17d2131443688cd0b3e453c23694a71555109e1e78a430e061b94c1897aa879f29043be93790a0e0bcc2a99529084e231c92e83ce884f1c0c3be8a411486154c283854f265621ac2cf846d2a52121c35582f32996453c900867b10be20ac2598137104e0a848ab96bb15350f3e2a7848726564804bb4852b10d62334213859f105612c425983ff01e604dc41083ce9487301c520c70317fe02e45218a412fc2231c92e97492a7e3142bf0c54f2996453c33d8add2cd631e2b5ecf7903ee5af2172c507119a231c415884323320dc436d86d705ca12cc92d98230e615f5ebf69812afa71b0c33a56fbadf65d229e8c861106a4f72979c54d24a545362a99830989705cc1d74a11806600dc25b477d8efa1c249b892f30e0628444c789932a7e2ef2508c77d229a1a8c38493d1071a1d9c46e92a325e61c0c62598511422313451c8a372a7d312e51a8a332a7e312a508c77d229a4bcc3818a112a22235c62555118dca4e3a508d2f30e061b949c7966b15851df68a6877d0e0631d49798bd7042a290c52086e714222b744cf8c510a9a304c9f68c7894231df4381868314225f4c6284a118efa1c0c63a870b25e62f5c5218a41229a54440b593610aa64fa405c85470cc219a4a658a112fad5f4e8a686830efa1c0c63a92f317ae5f4c9f486610cd202e42a6870b299628442ad97d7a28a31e2be9c68302b202e4b74d4cb0ab647e29e8d2f30efa453438193a327a208a4b748bd72fa308541cd9076add3453497993a304524f44b7492f327a21c2c38197c326e22ef29e8d2f30efa45343818c750e121a8c1d0931315ae1d9c46c9269229e5f0c2a68c4aa5e71c0c979877d229a1c0c38593d1181a02e42a78507245a0e84a32924b0e621a0c1a097d0add30e7496153d18e064f443be8bfea7a3453412f870b072e492446d88430172153c283873106821a8c384876711ba47d4b7481c127a20ee2be8caab18120b441dc81c12dd11df63be80b8af572fccb9bc2a117794e162d0859f027a29e606b87928efb1c0c3be82a1270a2f4438583610a9e455c4c789930d525cdc8a78a7915355cde36f86a9297f1dd42a994278a9e1a1c8a253858efa0a84283854f0e0648b45e8477d8a0e153ca5f9385245a1df44e053858a0e153c38186df270a1df638186df0746235478493130cd25fdc3be88d10aa6509a9c2c5070a9e5cdc2a98ba5252a16845f9886d0afa212c9c254bf8a0e153c38187010dca52fcbd58c0717e615f428a91330a6e4e2abd5c6df2f5648b4bbb89c0af571c0c36f97372eef0e8c46a86690ef95cde8aa8c08a97f156c283854f05e64cac43592cd03865484413c4870a9e51ac8a792010716217c40d882b0f56209c25984b1021a0ffca5f5521890e5482a88c6e70dca05ac92086730a8950ce2fc846d2eed4e16150943317d1453605c8703229a2cdc59e87030e165dac59185070a9e1c0c372938511b2237c934878b229e29dcc1894a70aa65eaa9c2c567251d4536381914d166d4bce5e882a1138145362a78507245a1c0c36f914ca45b1c2c33d85ff2a35455e60482a117a545365808b3905423c241d18b10982719ecb9b95110ead304697993b2981f1a842b78764980f0e8c9d24bff97ae0a846064bf58f9e2072465c6ff11952fae8a892b2974f0b4431486d091971aa438e88ca955b219c30b49c197fe5f448a68bff174e304c2398c0f0d5227045f597af2fc127064e0914d08da2ffc2a7942f10d65aec934914f15592e9e4e08bff17825f5c60849c1a29a2ffc4e0859d109223645fa842b0aa25f4c609961317d62e9c242922d0e36131a5fac9c111b22ffc2a78bf5090e5f8460993851822301c463925d22ae4e9c32681950ed55f865fa8487229a11b45ff854f2a32548c60786830d525aec556514d97fe153c4e0886b0b3e141c6088c07118e49748a6978d17e945365ff914d138221ac3ee8beb11b2153c21585510926584c895938b182659348be89c3833e3b9a4e0cbff0a9e27044e1926926561d5c8a78bf50cf62ab4b6b8c0ea29b2ffc2a785a310da21ac425926926561d5c6038bf50c8619ec6088c0f229a304c35497af17d650cc5d34bc18a9e141c3848bc0afaf301c46391512fa7452c5d357d18aa6156c2b08bf524522faaa17c561285d5bfe1689170a5530b44c1048cb8d0a18a4ae78f2b11961b249548744a6af026cb7f522d823e2e9a438c871245a1dac431864326ad5f260498170af7f15ec8be57b788ba3e72bd8d00503265e9e06d8ec2aba7106cae957a19dd206647d457958abe49ce3899272af2711cc33d859f04421d5a603c54f29964dfc8a7867b180e2ab4607978b85a245c433495ceaefb152c9bf576b8ab2))) (q (ReplayFast.packedGroup 6 0x2b2c8dc8259083e10940e88675057207643c183af01920e3415a549985a2526491056258e0628345e2935d868a19fc0b680b9264b532c8a6c8c724ba5e3252ac67f16451df62a6935d2e811c0e3729831068a19fc0b685fd141a1c0c63594cb11a21e2c46688431056153cbb6914d0c0e31fc3438a5114aa10ac307860d05e6154c2cf846d01ae1df429b844d079658c425884b7027a122c992514d82da0d1450685fd0e0619fc3728c6b2eda153ca6588d10f1645342d04703941a05b41a286070dbe17e438185ef0d4e1b94b12470382da0d143038a0d0dca1c0cb12d38f2c27305c1508be08e071c0c3f9842b0d0e457c23683450cfe05b437280b92eda153ca6588d10f1645342cf5349a6921d62ab5c54f0a0e4f04466882b142223443c58843119e4bac33f925b0b7a5aac39a86d50e1e0f3411b84b3270a0014a5d5511817639aa458c5fd116154162a6937ea973151c9bf5465850a03441405441846e5aaa607d191181d503e1d386d0a2931c248a453cd827a071c93e8348941b05b450680b898331a3c226421da9720872506ca0d11b249a49e64a0d82da1c24c1249eb873227aa380c567281d05b650683450cfe05b4a6588c722a21c0460c816d0ace283260cd40f22962c1a18ac80f0ed505b6380816d141a510460c8ae9118e4974bc68c5d14d6299c18a5441941a4f361a293c18cfe532a60cca0d068a19fc60c94caa40713f4a204c19918e49740b68701141a3064bc68c5c98331b949c7816d0e020d1433f8c19070e096c94e8be2941b1c04506816d18e13c5e2b8933e9dbf0e1c9014a0d8e0228343508edf1e2e2f3294cc3970ed53c5e38a876d073a2cca76fc7010dca154c2b79831188d0db60ac825b07320db2506c8d924d20d14380937f0a8e28ac513854d188e4d8418a8c0330262b4a4f5c76b0ed2193c94c47bd895a3c5a0b6ca0d279a05b435487010dca1b7c78491552f5e0e342a989eb179a30ac599825f01760b7c08f980f0f7927ae2a78701141a05b435497af0a2a27ac5838bb9017613f476f49eb8a9e05b436f91550aa6283435497af279a0d142d48701067253844f789eb062a2af2506d3cd278205b43808c47141a28242a78bc329c2539456453cd82da1b7c99393c102da1aa438086e50dbe2fe46018f0922aa5ebc5d5838d0aa62fbc58a84fd090a047c38d80bb098e21443e09732a7830d1433f816d0dbe45542a98218a723097cba9533fa50a15348d5533da79a2f0a993c3a31e1115b638d856c94871214521530591ba503a8acc68924221b3a3dac0f1025e1ed27b4c56f22f9290e27e84b08c833da4266420f8bf6489a0b6c20f0af619041a28a430cf21c04372816d29964dfc98e8a2b144e151c8b9816b18060e1c18a8ad282db083c52186950e02231c8a887650e2a1c4c5dc820f14861a5446391510eca1c543b58641071a4a3c38086e70dbe0e648ac816f02da45b49d18bdb134a19a4bcd51598e022eaa320c20f14861a541a286790c821c0462394cb118e4544320820f0e021d9438a8bc294870d14380867f041e31b4a6588c722a21a843b2871517bd1f5638997d88a4f1b5c293956a8c830d1433f9505041d182e34a876a8c130aecb124339890a13f48ab42bfaebe5a82107c3450cfe1c0415f820f2f6a3162107c20f0e020afca888c14857f083c1a2867f0c821c0437282bf0672300c2b291f9264e2fba19cc67f2f6a2fe215fcc070c81098e9c78c468433121c2a69522841f083c3808b45041e1c045998697068a19fc2d4870105e615942a7847323f2532c46788cd118e234444792d323321e2c35c8b770b46182c2fd8609038a070c583883507220b7ca7082c10fde201c41187d5069e08641b88897032610841f1846884330b7c1c8865504c6119c10c819906710af612d83872539083e12f83450cfe16a498286e50e0219041a2867f14860e5499e86a50176097c2d48a0b140e2f0c99f8c470a9e11cca6588cf118e23448fa888f112e46643c593c9056a2ddc2128421111a168c15e82bf041e18240ad81c322b14cfe2b28c46a67b4534215933d179a47e42a8961317714cf699380bb301e0b7c12f8395111a1ef494f811f11a6532c6154a4384be0e5405d86410e021b9404582df14863164215855130624e2cb09855302b240cc61d4a43890e15345215305b0765d22929c5510b0147e623994cb04421f728abc2df023e1c6c9e05033823e1ef27a8c71726791906380864118ba31c4a8c8c828c831c043209511183119063808641070e2ba41a28c830cf229ac533831518ba0584b748c7097e747e4a654315816a1b9437186e10dbe60549c58315294d19063808a6b14ce1b9437186e10dbe2d241ca825f306a31745f98ae9302a4e2ca5380b5062b0c54209830906a619025f9c70117c61c04a70854f18e127e62fd89f8964716a42a69753119e4dfa520d72510c10f3e2a6935c868b0f3c380870317aa0f3c381870116761c0438183cf1482313c2a68487068a302c12f8a438ae23852520c703079e1c0459d8701079e1c0c3728c630a9e02ec2b289f527150d161e787030e020d14a888c4e868b0f3c381870116761b9c36f854d14824c4c46a837b15b619a40ac914f24a6231c46c925d249e5da41a28c7a94830e8c63d89d58e2a4dc2410c71524051df6372938a8a5749748cc9032862b) (q (ReplayFast.packedGroup 6 0x8247974e0385da09ac1c04dfdad062f32131c26302d6311a6f0cebb1ffe06647c148a19f120664761478798d208a47014263801e2b4c1318c710d060e8c5158a2702c6059c9d1802d246a15343c3809f114205dc0bd8de1170e0e2478b4de19456289c1d193a3246a00b4007816d05ce235418f831b0cc20d4410083d508921144b1f83b49143027c9d183bb001e2b4c864838904fa09ec5c3904b2126235412482010cc21fe61ea84548f0f058c1d183bb001e2b4c3c387f907122e1c17388a11c7605d40bc80db20160c6c76383530332048c7c648a185ce28ac513816302ce4e8c01683bb001e05f40bd8dfd06360c7c1a8835304020f542248e372cca12b471c47f9a19205f47184787801e2b4c34183a30dbe1b9c0b68f0922da2e1c6368b3304ae0e2474d82bb2e31098e2b9815904c51c0e63193a30776003c5698b87040a1fe2131c3bb04c645f2291c69d0f0d124624284cc87772ccc1cd8bcc84e709cc44b4261873e2f3212ec6a92cd9003e5e68a2b144e003c638826118d20974a9f8c4684bb43445c382db0ae60972130cb33179a003c638871504ce0984920899f02b2311c2b9941504c7236491d976884c309845e6800f21a22e1c16d86ef0df60bb41ba8263179a31c4b4188dd106a236c59980bb0af61c541cf852127ba16141ed870318da24bc6f085231fd509865e6800f18e20e7c8b1816b188e15cc2c2910084bb121ca02400fa1a22e1c5e682db2282318c34682671456289c5148a2507464e348b193a30dde0bbc0b3816b1e1200b46238c6d0776473463488a10b561c643498b330736085483291df02fa05dc0bd829b1c3a3fc478382b7019e0bf409b96b72cba071c130825d0922003a8efd16302d6311c2a69072a39b0e8c9d186ab24360f0cb3e5141a1a216e413380b528de4e8c8a085b90d1e02d4a388a27145654fc62385730ec2476459993230b0a49ea868d3a118c64734b9d8c472d4205649bf88c721a24974b8551cdae76153462350d1918e454446792a321a231b4989838d05ce05b424186d5243e31c48db8bcd16665a2c6345145812200b28a0c3a318e14346868868905ce1aa43538c691666267c2c296b12cee02ec1689265179a08a410a8e9ea1a31a245158a2723993c6e3a8971e9d0f096c1c38368975f0b7c3cc9266863b05b401e803b06392c8e0b682e72fc654b2508c16d29ba0444a8049f1a5b64b52213c1f5119217dc21385f0868b165487942e58e461aac4f885f083a31a6433d8757119e47d415d889927a6489a0b6c16d03a20d1417982e50171183e54b838717410b962ae82e489933c6c25790d089173a1c0d88f58879b1aa42c0877485cb121438684ff0cfe4f042a782f9119e233446892eb1056212c421878b079a284426484c722825b743078327270907460b6834501724f0446688432eda2c8c387872d0bf20a84467883523ea122c172939503a21b7c8a2857d2eee270435589e70be20e6c1ed8209175d45169ae816d068a02e49e088cd10865db4591870f0e5a17e4a8482a10a9e122c172939503a21b9c36f914517ee314c1cd80bb2eee0e8c4f384d52d623b128a2c70f0d0e1aa42b2914496470d140b680b92782233c447867f05ca0744591935d25562e84bf891df01154aae1a2816d01724f04468878b0a9e5db40e886df2556154c2cf8473264e022a955c1d10dbe5dda591d395072a0bcc0b680b9068a4f049ca867f04be23443c588cf111e47d42a7976d03a2477c04586870d5215949e4956b2866167a172c1d10dbe2c8c99382e4975f1a9405d85652ccd0b965918345272a07440b682f30dca1b7c05c92ab27822e7c172816102b24e2c5d752ab8e1e1aa405c94bf27812c8e0b68b2325564fd45db54279d723e040cc8ffca72b07440b686df272a3c24a138afb05420e8c585542783a21b7c8aa86a902da0d14bd780b92782509c463870f24ba5d2457e542781721aa42a9942727814e56955939516394fd61508beca72b07440b6834501724d742458b27272a2cfa9e8c2a116194aae1a2816d0c0e19e405c92ab27810b961ca825f0a9e0b921e6c3cd0c1a16f29cac6ab2f5d49d63549274a55748945bb452d82c24fd436d852ca42f1a3cbcc4a13a5d65aaa299ca130a6547fe1bb9538a37305aca1a4c07823e5442591cc0703a1284e43287c1037d283e3869216941b0b44368473585420e1c55147038d4e552a2d3c0bb2e8215c49e844b7838607143c9448b8e16153c9ca4489862e0f3e0ea826e857f19fc10c41d183a205b41a2976d017219fca65854f119e2334975882b10865aac92d873503c21b541a091ff09650ae6344953083a30d1433f816d0bfa17e4506870303a20ae415f8c570d4e02e42a783cf29950afe15c834502da17f450684890d4e2d0c2a6867f2a0a2c8c463825904be497457182bf138112262a682b903a20d140b685f92a0a0f3e468878b0d0e1b2405c976d08da169a15cc34502da181c506870318b61534ba0816d068a181c5068703079e316a0e8c703068a05b43038a0d03a2316c637914d278107460b696250e1e1a1c0e08703068a19fc30785fd0c1a17e450685a90dc61b8436f935d1426283c62b8c492eda4aac15086a710b6532c5fd8209119e233446991f51056210c5958f790e620d0409e8317021612cc25b86a50db6122424585bb2932) (ReplayFast.packedGroup 6 0x2ec508411b884a204442592d3102620d48fa839504be003c52e8a59187611a435280bb27920ad4104811b18fa1aac2fb83db04224fcc5ef4211801e30ec2b088111096108208dc22f01761a9438b83e10422046a234c72317be31f410a8786884b148c62c842518fa1aacbd78bdf25fa15444cd838715c910961ca825f001e176405d8a250412284461d8425109a4a8c461851509fa3b8cad99196884b003c2b28c3b0e2e0f84210c00f09fa47f208dc56508d211ac2378475084a108408d84cd0996123c28187c89423003c2918c590aca2842512c52318b202ec00785650d3e0ad43f28883077630ec508d7f526c6151c4fa48e1828e50a2452d0d31e3a12b486f480da52e2f7a291c00f0aae20345cc88e115ca148c007854b114a0e1460a826707460df40ac84230a5e218c4688a5b0746099c1be916d020a059c52f93a3005a1bec373800f0a961d5c9bf867718ee47341ea80b524620f24228840d2a912296007854b114a305413383a306fa056421193090a5d2296007854b05ba058445293ae91c320345cc8b45001e152c74d88cf07121a0c12c94f110cf1b64ba9480d801e219c5728683101a3054173852307460dec459c15917e5148e6418523265e45f2406c86715ca2034452c39117bd20361c3825b001e152c406486790ce0564b5081611829219e433800f0a964e9c007854b24bd109e0f8842690cf297c52d867f10cd21f612782d690cf551c63b478787224d2a3b6c0bf26424f5232bc1931d911516a1f83b68a470e7c5ef449ba49248bc45943ef881a0fba218c2dd19810eee38b8522867705b43a8866b08625dba130c7512eea15120dfc16d0ea2124c2be872524725f9a007c657188e1544599826102b22f340078c0304be0eec32b8c4706761efc4468813253e47d4470968318e202ec35282b5042a31a49bc85530afa06fc08f8c2a84c3195c623842b0cae311c19d884f1456289c2a085430aa6120c2498c2b09362b4c5e6811f0e36133413083e10d1e31a4355913e893709c424d8657299a311a24dcad309361db215ec6830579126e32b8c470936120c6158683001e300c1c38bcd0256047c38d8cf1175d1db632b938b188d1d9ea75918325651c0e24388ac8d13097c9e492ed22a5195e0078c030676218cb784617815611522f9c5a90cfe490c98e45298b6616c431e40af815e0a52248d27d038d0986130868315a619fc6318677092231b4638800f180628ac16885f3170e47ec5998c47072e15348bd4261801e300c1308385070e2e1c56985f318e212446368261179a1c540078c03070e2b4c63185a90c2e2ccc2948c468c2f1a240078c031456289cb7f842b0aa259e4599426198e2098463886a118e2003c60191f7001e300c12f8b32892331c45e686950cf6003c60182df07261c543b388dd11b623648c092692c1e2e1c2928ad30922311c2f98c630b524dfc456854709065dfc59945f39456289caa34491801e300c34a871507261d9c46c91810a4a12445694525870e59fa248c00f18061a5438a83930ece2364934960f170e19ec5158a272a8e318c2d4852916650cee0078c0311be0cec6368bcd092231c41c9968889232f340078c0309220e1c5698385170e0cec636867b102a23445158a270be6185c62392332a8e2ccc12b8c630d3222342d4937f0a4a195a30bc5f3001e300c248838715a60cec636867b114a529c2768b3308da0adcbc845f3801e300c2488385170e0e1c569833b18da19ec43e81e103fa318c2df85fb18d21c8c35596bc89232ccc40a800f18064bf45e6433b902a003c6018a2b144e2ccc5e682df111a0e3c7438ad3067631c4354816122ee311a19dc00f18062ccc5e6838f102a22340ac88df0d461c543b685530922311c19d84930785124646f800f18062f341c7871528e50f0e215854486774acc61542af8bee17c41e195da84c70e3c97e821525da0aba007ca2b144e003c56983bb04c652f45998bcd067631c41d1837b05ce1c0c5c38e3107121e1a19dc00f15a62ccc5e6833b11ae31a219dc26316661a8c0078ad304b252f42488c630b521a046fe88dd25d6225c20f833b170e0b9c92086690c2e2844aa585f30dda219a508c16d1ef247bc122831890cf098c173924104da003c5698c630d0252f45158a270bf216f41e583c9142200b2358c24d0401185e1318bcd06762e1c1738a27145605b4bef8c2b023e15e46fe88db10961c543b083db099a12346238587246d0cee6fe88dd23ea4bac46d800f15a6124463185a9179a1c5416d9311115a17e419d86170e4e1214615461796660eec0078ad310b638da19dc49118c6003c569868104c62ccc6fe88dd25d607942e0931108062f3416d88db25a647d42ec8715297a0eec5148a25041247bc70e8899067e0cec11580b70c2e04cc433449184c62f3438a8b33001e2b4c1dd8a2b144e37f446e88db23ea212c3588b8702da0b9cbef8c2b0af2047c71b826305ce49043348661144e28ac0b697df185618642e88f790be60f6c24846b196661a8c6fe88dd1c7238ec15b86b09c771a1430c91f5261a003c5698b3304b20eec157820910b61b7c2e881e10d060e241404e39966637f446e91f5001e2b4c1dd8e37a84231b2718d4bd06f60df437386ef05de1984334826d25fe552c1df802c9c3b2f3438a8b330d46003c56982590776)))) (q (q (ReplayFast.packedGroup 6 0x38741aa8f070b6e16c41ad82030cda1be42d98e31074e45b46cc838514b23032718c66d0cb60a5c7189297071235a292fcd6524be369294bc2bb1c61412e2d885b316862d1c2fd8b3c97ff31dc37586e30e862ffc94b4c8199022f8c10a8b4897ff16dc2d88c770cb6198c36582d305a2080437c866d074e45b437186c90dd61d0c6a78de92096366413e8ca317fe110c92152979a6a37a293ed5a319bd499e9338daea4cb49946944d359c3a16c42d984691a6a31fa93ad2750812101c6df5275a8ba3742933cdc50bb63572932cd1f0bb634ca924d2491bd136a633f961726fd31ee2d985b72aa52ffe5ff8c7a90af130442b4d459b5216ec6a252499aca176c6dd4a57935a295c10a894ca48f16ec6a452439bd236ac2dd8d4e9adb349c6994d6b9ad635b2822c4ad19c1320e63c8c8317353a3e33686f920891f863f08b689aaf2d6c1c28bac98ef31dc3a085b30b6e094c11285b1248e0d541ae95691aae490c20d80b324923a3c9328da49d1f16c459e894b1d1e353a932c5b10b66106c05986c724bf0a946b852498b6616dc12982251ac9355e37c85b10b6631ac6328b35179e2e2410a8d571a760e3c0f28c05271a2b52923cc770bf20d0433685b10cb60d541d39569052e492492f8c65179e2e2456a82db0712491a92fcc7706aa55a41d4835d0e8216cc2db8253044a16c492f95651aca353c20d821501662cf44a58e8ea4bf16c45eb8c770cda196c1aa83a72ad22d6c14b8d4f03ca2a8a924c5b10b6631d45cb8c7d15c5490e63b83552ad21d0433686f90cb655941d6916d052e47346cc4e8f95ee25340f295331d1e29f239acae90e6a2aca63bc5b30b6218dc1298c2b0c7a10741a086630cda1be432d96bb0d9e0adc1d683a72aca45b40078ad518d6301459a8bcf0e160b7c12d869f042a0e3cb5b49d3a62260fca75497b92f631dc4e9523f883a48e291ec253185548e61288528a09716c42d9904b15b948662d885b719e1477e69082771a494736972919787120e1c5b451838cc6196c367517792962534b1a5153a6921cba655cce51956066468351418b6616dc1698224a2371bac3718746a1bf1b1c1dc50d39aa6176c6be4d599a7616ec6ac50d18a6e1612864c5511c6d417639591eca0972ba42fe8ae294d7295c2fe8a6aa08b58d49204d279a4e3472783c5b10b663c1a819c2ff2975401e37c86e306353fc601a823725c1185e335865b0c2d38de2db85b51c6d3cbe17f8d489e2f1a643498b429e0f2e442fd8b969ad733442568d6a9d77353c6b8827919453a1e12382229c7716c42d98e3980f601e431d4e1d8b66387271bca690efd38c62d885b32ec1387670e86070bf6320270ec5b10b665b5463d4dfd8d6635c2678c2490401320e0f28ae698fb07946a74c7785ba096c0f28f03261e0c0a054d4dd015248aa638c5fd282d31b63a3841d255d31a607f959c98c7107431d4c5985fa0bfc8224c47a68630ee20c84809857106c2944c158cc219a43654c0382da5f8c9ef4bdf8832147a5e6c41925792ebe33d923e973302e40074b87a04e44ac2ca9138968b409c899859d22552cce346861b2c9d2b962cd8599224d2b4ebb687308c6b18cc31a808294bf230c4e04323864626ea52ed1291dca117488d4a5b9dba118c88949cfa25a447c22e8ee8936b124c994432390ee01a4028804d00da0c8c4da89b1092613e44dfc7210a3d26c6034806d0a2d148e39284930a450c8e2ab854b10ee014427d8423139e167c23989cb14b6274c350923d247e26c433f89bf06462704388976a94b701a403696750a3d273e2118051009a21ac434923b22a24a1c94888bb090626c44e9872509f121de43b854f137521de2a984fb1376296c43b806900a2013c03689cf118e23448a8878b0b3e11cc4e586292c96145c4e09521251e26d42be89d2939f1d5c8a7867b11f65e2c4e54877937e154c028804f09f629744e9858710ee273c384914911b6210c39685f90bfa594c4e0487780ce01b443b8481137e013c9838a5f138129764df867f00a2012c51589c114ba26c41f08ed70176249a52ec5530afa08644da487780d201b428f89bf14ba013c98389c114be26ec2a992750d0e17e443b8881118626c42be82bf136921de33f887724d216f49bf83cb0a8e152c226842b1369297e33f89bb0aa6274cbd4928e94bb26fc33f85a91376154c028804f0096272c34b847314ba274c52f89c10e3e17d42fc8b771dba444c83d8927113a1184155915a94bf19fc94785fb2432237252ec9bb139611cc4df806b00da28ac4e0863b0bf644ba52dc06900da147a52cc5fb138128ae35587232e9928a682e902c944b187cbae44e5881e579c2724787848a47ba291c04d00a213e2235c5230f0e15ec2a98a6514c211aa508c6ef2da1203603289c08f0f148c2bd8c1685cb1bfc30d82e48a47148c1d18787101a10860b5842093371644803480d8aca1f262bb8c288f0f15dcbde8bec8a4715946004503873250548c19212899712f42608fa8891f03dc9f5447580a257ea237c18b2f660632234c469182a148c62c8a5f14b611bc08e936088df11a460a852318b2297c52d846b82d648da234c469118e454408d8c83101a046c2bd8c8288d3003c52f8a5b278251acc098c77070a5d1c5724425a51659ec15a4421afce199ca8a421185be40ca08dcb450236) (q (ReplayFast.packedGroup 6 0x31c45a182231872111c6504c399b5631c45a182230dd61b8c3a49141087e111c64e8c9b192a1cac2ce800e968719b42d8865b0b6616dc1158b43047e08e41198d3f1aa6474c1004b43845616cc2db8d85046208946b14223844645048bb8dab18e210fc93a8b432282033c0188dab0b621fccafb8db6968736ac638843f1686088c8a080cf006245dc93a8d8d2bee35f25a1c2232282033c01886eb0dc61d248bb8dab0b6230e46348cdd0fe636c4a4e879f168530e611191410dd61b8c3a491771b5631c421f92751b1a30e4634c72b001d30e661c8db0844745048bb8dab18e210fc93a85b12afe32ecabe82231b0230e43f98db0987308fc8a080cf006236ac024949d0f3e00c43c887a90b6216dcab3808101463c940038271021a08047974223a28236ac638843f2afe32ecabe80cf00621bac371874922ee00fc37b85b30b3a35fc395823f1a2a3c5c6d7949d0f3e13f46e09567197201b40408c69044613d49338c389e2f36346d54d15a28236ac638843f019e16ccacd8f17011200c4af94cbba282033c01891771b5631c421f85b10fe605ecacd808901461e7c65d949d1b6216746d74cbba4be08fcacc4b438146580c0448cbb1686345294bcc8f2b02325292fc23f047235fcac08d4698e336ac2d885b52bbe31c2743c3fb25c131c66d58e87228255b4331865b18e1356e02480471ab537366e68db298e340bc00786c918e237a28bbc13f1aef04f46c04bdd9ba256846db4b939aa62f746bb4b8f8b662e3c8bb8bff0c0e2e4a8cbc0d11e4945068a091971a6d476e12991daa32f50ec66151778b6655ec5c7514580964ae28a0cdab2ace104c2d98e3f1b7611746e350c98dd6198c1d587768fdb08bc13d82a70fd9412e3d080a09e2f38fc6d74dc1895637042239603193538c62d885b31c613c1e1fd96489d0f104cab34e318d8e4aba70ec5b10b6a577a6e6cdcd098233ea6fec3870ebd36d6357863a9b1b16cc71f4cfd9bd237f46e34cf5865a260225fc5631b6912f667e8d8d097a12fc67a4d8d9b62130c67c4d75828a50a2679c04d01fe33ca6aac6eb0dee013402884f49a6b31c400742e380960b8a686c4192b1531c62d885b32aed1f5e099832d18e20d343eb88089687012c5a143ef8b6616d41f74d09aeda143a679c5b70b6a00e48a24ceb811203440504ce582ee1152641c2530e8230aa640c04704661e4263fc009014131f637c86e3063651b263ac27d289d31c6118832d042d31b6331865b22823a1c3654bff8bfa17ec234491797fe06440c98ca8815302a448b8c6d07220e6c58b4c6d81520e3433686f922d92f7619b8cee935b1bac37187450e8e053c31a491798da02a41c685b30b6e08a492f8b08815302a46388bdd0dd61b8c48b87450e8e10744d685b117ae19b437c865b0b660ee40a98c7718ea18ea63bc6630cb61b3c07594c697bb31c42d880a917ae245c331866d0df2196c3718bdd0d961b3c6158c75849a0a5c18c8aa318fa2d6a638c0a918db26ac4d689170dd61be42d885b70dc631b43a287471896094431982d105aa020c100814f0632334c5ad4c6d8dc616c448b86f90b6e36645ee82d105a62a8c100838906322d6a5eec5b317ba16c45eb8c7117c5312e37585b10b661b8c6368744981b16cc2db82430449296652c8d2297ff339c0d28cac968700ec2db85b5012603e40164a6b82c2156c2a593ae94a70b7c131c25b198102a61318a530152245c37c86e3168633cc535848f063529ae5358af69687245c6ba85b30b6e0cb45a14a6b8b6616dc5358b4384523552535c9171aea0bcc2d885b7065a33cc535812300fa050c1018ccc94d70bcc48b8d750b6216cc2db85b501ee3334ab482031b2a02042ed83ed1b1902a605482630cda1be457b8385162e45dc92040a984c6253405489170df20c747478b1694af33ac67f85db19e902a637189170df20c64054921906360d8452b83a51895295e48b86f90dc60c6c24789170b661b8c37c8319235e29ac0548161122e1be418e838721922b2a054c6e3122e1be418c81e10cda196c52b80a9053529ae6848ce5065a3432054c6f9063a1b8c0544a578b6216cc15b82d1167a2d1c825867f1e2e295a52cd5631a3d295eb7396aa94a716cc5a182638b6616dc1148d6504c608542d98a5314ae3a3a131c2630b6616dc1148a591ac9098e48b83612d2a1b8c375891714d61d143a3841d17fe097c1b085b30df216c415b92af05a2486418c8c0d0d3e47341314c0d8b6216cc63a8ae313a62e5a535c5b314d616cc2db82291ac92ffe2d985b70452359437586e3122e17e43a285b314d70a846404a599382085458b491798ee37a463d8c770cc619b42d8865b0b66296460689170d9634d463f8be106aa0854abc8d3b052e320a48bcc0d14b20d0433686f90b660adc1d3916d14d6245c63f8be1182e25ee38c869f071e5ae248bc24f17fe05541af86f90cda0e9c8b682b70cb631dc1a086630b621b2416882d5005e106495c92bf122e465c4bd4a6b849e2ffc0aa8c770cc61be42d8865b0b661b8c1aa97e31a6a1b2416a8419257229ac95f4c0d94b22ffc0aa8c770cc61be432d86e3181a093c70e83552fc634d436482d5083225340414e1d849e2ffc0aa835f168e196c5ff8c770cc61b2416a802f083225348d24c0d94b2196c63b86630d962d1a52cc6af2096) (ReplayFast.packedGroup 6 0x11bc5048f0f21161a2c2e984af144317e4913446f860a280c68389010d2a00e4009838912a20e749c185470a9a333c2374901860a1a5447688f5073a4e0c2a7890094130c14a2b88c722a2493c4a89691131d280e01c803d04ce551247ec6a71449128e1c391f6860b0c1447e802f0945260e2b7933e92bb1a1450144a3934a1c249b884a3130523f64ce8305807e23f4182894112ba11a48d0924f138e2364683926912e24594c0a890e92bb0c144a0924f11b249a466f93c1144122a601d803d25e225a2182c71512ba00bc4a391a1124a251c0388039007a00fc03988a911da341c1af891b22ca0e241a188cd060a4f2a501c03d007e51524aec02f11fa257492788d924d2237c3c58039007e280c4b9842b0d0e11449e78b992eda11b42a39712940733e434194cb1731257692788d924d21c5401f9165005e2574c0a891092bb236c421834315a523f601c803d14a6280c01789d512562574504924f234223644d992691152459447e4a0394a61c544a08a0312e20e7416d92549a0f05b497b4a53a5f233e43418d072342294c2a68a089a0f05b438a803b007a5f8c8c782d9124a26cc1ce925499f305b401d8039007a33bc8d0918f11f222bc4e34cef807200f423488af122133a616d8cb899cb1a541cf938299bf28dc66ec6ff190d336e1cc97d693d746648a8856713d500be343802e99b305b49ba4cd18e2a3b7a654c03d007e32a2529c393070e294a251c039007e10ac2a895ac860b1fd41a182db09460c142568d78999f05ac4ae47b3808a1eca666c5632291332e2ff8a32998f0c0417f9152997316a44564cb7891a4d6c9da4cb584f640e2659c67b0eb914b690686550a5932c60d681a51eb932be74581a91cb132b67d894391ea9322e33d8c8a99531bfc9cb4ca787c24462648c5491c29322e2ae91f899131c2c2ff925a990f1a2cbc74c2f8cfe1a0c48242638d06098a5eec03d007e1a2cbc785d30dfe18fa5edd76d2459025e04b80c285830a9c1604b938d66101c1634a59819a57f252bc7192c29265e1a193c2863b0c74885845d220d0c76231845f22090b8e64d805d063a0b8c673818302fe33ec2578cc685c70c741718c9b02fe34da171c31d19360174171817502fa332c2578d2e85c70c7464d86f70df2042417189970dee1be4084831d007219ac0c1854314b203340658a57172630e46068bdb034a345a5edc05d079616cca3486172456014493e84af00b92e4e0d28d0a94b3060c02e82e3194e12bc65e4a57834a344a4cbc9171a0d2596696896519950b8e01c85b70b6a0b8a4b2c4ad00b91d261e58d6a863b326c02e83cb1912034418e87491a4232e40c08d6a8e93259418e896d07de32240638c9b018a01741e585b10b6630e43a48c0d075a339c6568d2d1a66499469484c1185e349c9909581030d1d264b28c39063a25b41f78c89018e326c06286eb0b661b8c3a48c0d132e2f6c52c8cf919fe33bc52b8b9297b71bac3718749190e348a52ccc0d0dd630e4371874912da0fbc52c956f0b6216cc5ea8bdb177232445ee4c878b6634b4699926517271cac5ed4a5998fa30343758c390dc61d244b683ef0b6655bc5ed8bb928b6130425e8c87196d265e6068a59132e340c1968d64932f30341d58b9292db1bac37b8c8b09e9259664480d31b8d0c7664480d31b8e322406880c7018a10646678153063a32cc02584812902259400880be92cb198c32d86350d950c766678c89018e31c41d6896d1872303452b831d195e32fc65b85db19610c7660686f90b6200f401d831d132e32448698ccd12c9265e37c831d007600f46b195611b0a0cb44a8496d9872106437c85b10b6630341d68ca9195e00f401d8a33063a265c4b6956100ba0f2c2dd8d591af60cb46744caf8096054c20c8deb228a527a654c05d0b6216cc6548cbf196232d4196899917a2265c2dd8deb049232ba667cc9b1a6d332602e83cb197719ac32d845099171034ab84c899912326c646805d079619ac32d8cbb19ca322a65dc0c5034a03046424cb980ba0f2c650c66b0cb61152643c04b007601741e586eb0cd61bdc0c095af1c6e10646434c9b9936033c0648c8525f6561a64dc0c901b6330a648c05d079635142ed8d5898e316cc2da96289873106c7184b4387f247a2111c3fd23d101766d596811b5638741118c3900ba37441198c7b1abd01766d58c71088e30e45a182331972088c6d58c71087e45046488d5d0b3a0172648cc7b0445017602e8059045616c42db8c7b199e32446a6957904020bcc1388cba968732e461c805d00b208ac1118dab18e210fc8a085b10b6e55fc66f8c9b2af2080417982711686328465dd4872b9932e661c82232b02326e63d8d4c987337546d58c71087e45040e095651871321e27a858098d358243c84c399b5631c421f914118d231c46d5843f24ea088c61c8f17192a450409f8341193632e46438ca30f22018c964883d2baa32ec66c817b1a2132ee21f8cbb02f6346265dccdb199211ec22e86b3194e4c8c6684cb9888e36aa64dcc711b5610fc93a82231e2e32548a0813f0066470c3e281c72281321e019803500624a5c6434c9598f6356a634c4472b0d30e66d585b31c7e45046d58c71087e371406b813f24ea36dc0248b43194200c43c892c92ace01ec0519603010a02fc65f4b439b56111c63842239b56))) (q (ReplayFast.packedGroup 6 0x28542ab854b11e124162bd858511eb014402589ce91e301440258a5c901f209c407979491db00441359638915313649d6489b828e048c09484eb08ad004e34388fd260e16cc33293012a56004c0ec91d12a75188e311929a90f709ec675478f80224692399c0112ba51ba60e795b10bfa086a35dc3ff006e035c09e8790892b053c20a851f0a2e1cfc39c87412bf20c2ca5a84952cb51ade018863ba386180e3cf96028be701ec03c863e8ba7004437687432c5a094c43d44a78d2e11cc2ff8c8929fa1aea250c27d014911be15482a720e50c667558e9d054a3b1a182c67d04b20aec140411b82da0c6203ac0cb01a237e2039d76d173213f45f74071852a0a6c0ea8202807f004407695ab25761d1201ec6850c52593a01dc011009a1ba201cc54d23565b4a00bc025085a261caaf8454802b05b41d38317063609240eb820080271a1c353847d0c421b22008c01102da004c16c97e2802700ec33f8015002e004c490825f11520c1400989ab002a00fc1c3803911e9004e00982a1002900e6008816d2fc61bbc01c803d2e0a0e9c037c7770cb219a414e4013802e005401f8341002600ec33f830514ce251c4d2825f071e33041c3891119de5c1495283a7255a293200bc0130a9e289200ac015007619fc00b94cb1371005600b897d002627343878925060a274401f834100e600548f7803b0cfe16a446788cd25d64a8c42188ad2d2e2704b8a85f90b7a1284399403fa4f2004201dc017007600444de816d190d00ee008830500e201bc01d8039002a00f401f807300ea11bc08d9399257e5c148f7898f062e22bc15b838f06820d54b4d8a372e2a1a6444d8a32823711bc008803d007e046c25394b1120a0e1c301898e894f00440b684a7190e2412253c11b00224be41c3846f002a01cc8f784a7113a174c2f986038f1e4bf22f9c98f0d0a26722e9c01102da0c14038806f00e601d4357869905761adc47685f9257e28ecb8a8a08894f49a43ac446f802205b464389348237004401e803f0cee52c4617402f8a8e1d7200bcd070021004e97c801188de129c01d803d0236004c956802f0ba617cc008893b0cf6005c4a3870b1e72331c82b45d3807a00fc2ea96930ba50046017801500e611bc00992ad044a180c008402f88de004c956802f002a00fc03980750c7618fc48a96990cb25d9a301d103055a42122f9c46f00264ab408d802f1412005c52685fb1475005e009846f005e2572008c01100de02fc253803b007a3a5c72983011d81004e009807300e211bc00b835f0be60e8c008806f017e129c30193671399180e08d867b002617cc47884a6802701cc038846f002e0d7c25385f305b6004c09183a3071a046c008806f017e251c492867b06860e1498a8eb9034a3e0200bc4a70be60b6c23780710026048c1d1838d0236004403780bf005e01d424080171262249433d8473070a3e7498a81a51db9005e00b806f00ea00bc24084a70be60b6c23783a3071a046c01c803f0896113c2a397af094e19ec48789b92a3226ca00bc07508de17cc1d1838d0236005400b83eb2cfa129c16d860313822784a08848519ba1c6c4088cb91465180e10a87190d32129c16d891b135e121430145f388de0e8c08d84a7124225444be411b805e046c4a0899c823700bc2f9811b146e11bc2fc894b125611a44aec06f007200fc03a96990902113a4a0c02f128211bc2f985f91296291c10a8719023628dc33f84a7071a0e8c4e3825f0f1250424a5c01500e6252a2f9c02f023628dc4a086a500de01d424085f2921f0e146c5411b805e11bc039807519ba2f7495683a3023517ce01f8039005e112c2a38941094e21e40f2890f14061a3c4e38451070a097c20f85f2929747bcb8a4915807a00fc039807519521a3431f85d288df00bc182806f00ea2984516848108e60c1433d894b0d3200e401e803f0896151c1bc88cf111e1ae415b82bb122a1a3c23749598ce611424a8c67b2ff9246e33d88f1871e5a3244dc7192d71129e4b0802f12e2246c037801100ea02fc2409610805f00bc01c803d115e01c4009801500e6226c4b98911071247bc1af89a505b6129c51d81e502463d92253c947007600f401f868512ba174c52685f90e320854b0a9067094e3c1244dc039007a22bc038807311360d7c4a888f112360c144bc8039007a289c4b4895907460e6ca744a2780e600548f78071002642c4837832d02463e2244dc07300e20d7c44d807100ea147cbb690e291530e54660489b9152226a512c0b9144d046e4e3811b05422672504c92b19950c7618e8ecf1da2116c766492b8c0e17f452348f9a07623e47154901a06a09f471148f984fa4242476c03d007e5e3c2ea86772d6522a601d803d05f60bf4780489b807600f482083011e2911beba58450860b0c1423788a911da1f6c15d889b12f923b6454846f124a334449048a988de00fc4548925124223b416f871507264954c0a892a915311bc182867b007a00fc454897d11ea0e5cb46868f12a252c40b697e325f2263c16c8a3d134922a61828695007200f41ce889b2caa0adc14a88f9234222a4488489b860a19ec34a8039007e493c1ce88dd125e223c2a3889b0d7111be1828a030cf61a54683890108de248448d871507120e7c9b9446f860a1abc5018d0712020aec037807305ae1a5401d803d007e) (q (ReplayFast.packedGroup 6 0x2a6c10a839b0176269c55583a320ee374476543bb9536085438c869f117e154c2be8ab9023e0eec1f0864111121b6c40086dc9b8b2a6c45f92ad07462aac12f82df1bd60f6c6f78ac30afa371455c82090176047cb8a841107d6009401480c3025639aa6f7ca9b05be097c1cd88bf0aa64584409883529cd37ae54d8aab05be097c35587232cfa17dc011802704123714561817102c2374405d8e789b8b2a6c1cd88bf0afa2ae43528dc4934f085434f839b04be0b7c4d391609ba3030c060802300f247ba45fca9b26f22b5c53b869f042a22fc56d871d07be1dd41c683a30cce2aac05d825f05be0ad421287e315724604446916102b25f9c56148bf94ee4de456b82150d3e22fca9a94f923822aac55c838d04be0b7c6e248bf8e5229dc9bc8ad7042a2b6431b85ff30a2421495193a90452232445f81db2b8a046c5444dc581761092217c23b25c10cee217833a8443168c110875c9b8305dc7fc49078db61214b628ab9299e2b0a2f0c907191112ee3868883108650342f084bb0e5936be1a1870f0e6136b6b7588dc9b572a141c38b5e9b1b105c1e0c3c107b11f863f08393073a2bb26c5c0f32065361608d82e923dd360607892d69aff00c406891e88c9b04d41fd84c11a110da61c283688c97193432598429aa705ac6a9476b8b621bfc37e47698ab2286c3b4876b10c650926bec23f288135ee346964e972708f45c94d79829e5762528c3b11497092408d4a458e3e186c518c6ff0e89286e46f88d10ab2152ca0f469b8d363bba50ac54d084600e4b9f86492cd127f60a08792936f141cb67499585765b824b5c0ed24ee4d44240495f816a5c249bb493988520f22484c95f070a26da474c1cb039218d22e0c67f0b8120de38e874680af15e408f924d00ad1fbe07282d68e0303ecb6c42c986821d2a142c39d1429015e2bc91a280ab1534243972e8007000c484868311d201541c389c100ae1d5c2a3854d195227f202bc003121201541c389c111d2231c92e9749191227f202ac00312121a0c018803528ae233c986828504b224e2001c93901761c04525896b106e294450d83a10d5e02ec35282710006015402b8ccd11ba47d4b7f825704ce0ac415a89c105924684baa87ee906f1aa441b96ba92d7291433d896b2f6a27f24b5c939017620dca53470192721c0452289390176286c2398031106e390406d8edc906f00c401b92fb1da6110c6fd4701817623a416887010c8e19fc518862911961b444ca8a1b14a211b438a839d0aca20da380ca1b0e02231ca654701a2a20b4405d88e90066286c3808a510d52479c6e5951f2d760e344e0847f01825a3431a8e55022625aa675c0d1045e3c9c6754d6bab260c043e78d638f5a25026afc22f065a26b617e94ba802300444d64bcd80222f326acc0111d1d18d60088634837f00440df433b80220cea23ac01108e9354e00896c29a9b00448ff48cb8022232a369c0110da5351600896d69a7f00449f64d2f80225e6a68ac01129c912d600884b49a27004491b4d11802253d2685c01122f1341e008977099f30044b93444980221122677c0112d51337e00896a299bb0044b4f4cdb80224b3a667c0112461332e0089546998f0044b1d4cc180224aea65cc01125e932a6008936099130044a9f4a69802229a2643c0112b5530be008914298070044a8542e180220b825eec01127b52d0e008914694cf00448b54a61802240f252ec011250529660088dea914700444514a53802244fa526c01125710dfe008837e948f004491a4a3d802248aa51dc0111b5928de00891ca946700448de402d802200b2041c0110105285610a8a14945f00c413d9244945b09ec13b8dee944f38d413c9048944b1d3cbf74a15877648bc9594a11844e4ea4123874a8de716a4bb1464f8dee1bb437986e52aa90c56324864f062a1d5a504c01108324a9a1eec3dd0362067c7b0421187220842501c5552a490ce62b083389277012449d46dd87361b724f0c0491e0d1f5e11887d693a30b9c6014431870a10c2344c3950d11273637d8a1091db02644764495ad0212524e3c04314b126f63418dfc855f199c15749b98d3a3d424d9c16d236925060978940935f03cc96b49ab85ce046a4d2c16d273d26760b69388931f05b4add497d82da537218fc16d063d0c6e0b6831a8e0b05b43824979808a3ea2291c57d0a4525ce0a6814f0e951fa639187e892e319e4b5a47eb8e221faa4b4c68b23f51276333849c92c305b4b56495d8972526a4a5c16d2a05251e008841d04a237aa4a0c0f1021924ee06b8b4286d349a48c082dd29a619241b44935802205ac8a196c292634a3c8a5899892573e947738199204d24967d281a51dcd24860c98e66922b1c9cba6487790ee24542a78a2e922b012c4908ee6858308bc99b82c091f71b7c37284f491e306642d1487790ee158c48a88f100a2012c47d8587139d23ee249892522e60564a5388fa924b0e7c1cc897e92430144895845d223923ee2b1917d11b249a4490917f11f524862b1917d11b249a435091d711ee22d448dc64929952456478842b02d6588a47ac051009a124c48a487791e223d443b8586922b1c8427a4877892601440268b990e4213d447a94a7271e45cc481887702b2336a47ac57b11e92446028804d0926590a487c19f033639a2482c597203523c62c28905145e) (ReplayFast.packedGroup 6 0x17dcb3e81db236d34a632d866b089929de18d8a77062d339e1569058947b1be437b8a3c976b3d7c81481a91f75130e2d98d311a4634a46738d1f24ca130c1968bb49b4701146d1524d9d263d1a69ecd6f1a7a3cf27e2d36513ce4d7cb8a4f3d9e7a06740c88fc4a48b30ec228523782aa0d7a91ac2511c6111be2378318a3d704f48f542918cb619b414e428985120a4433a52318cb619b414d522f8cbe4d4a916c659306547f620783f09bf31a3c22943119bf20c443b54293852657fa7f4cbab16b25ff45834fdd870a2ac27d3c1a103263f72712d5dd291a47f2708ce251c21368e0248da29eaf15f40b84f4b8cb25d3a712c0d51c49384671280d901a238427a1c0252e0135be6b78191032e3e9a6b7cf4b033a3fa26b4c1a91ead34f63598f429927017414a8c931ad235bc6e28d3c88e3103c23851fb89aa17da751cb6d023e2d42656cea3195946ae8d5826e947b042451e4faf834e3eba7a1cf430322065c7cd514781ae101c9704f439fba06747a14f77806e035c8fd4e9181aa451a656ccad1d2239b40d88f3a9d0b3a148a34f3d9e7a065c7bb522b8322066c0ce8fd29d0b0364742522180560faa8ffc09b005937e66fc820523fb16dc37e51fb87fe4b825aac5db16a93ac6027824301053976758819b1cb947e60218e669bdf37bc7e34fc3a30e1bbc9f84f759eea3f0c0d88f3ca3ef3abc7e381a51ef53dd60d581a51ee937be7fc81911ef50f761ee8ecb201e06647c84ad995b237ba8e9c0d3018e3b728e5c23f21d946f67a2819b1fa146d601191ab804e05c28d2cfeb1dd206ac880514981ae45228cace412b863b72718c04b1c61463e02780829c9b06947264ea39d223a8c0cf819b1cad462e0e58480a2f30e44584517783ee0d4418b516ba2d644bc1fe9112a2d7101c1fc91209feb072c61d4ea9818e034c7544e7d8492093c18b4e259cfa033c06b8e249cfb38340698ff49be737cc73e80c71c1945867de8e8d034a3d828a9cedd03323e728a4c0c91db944168828efaa28f5184a2f8ea89be7033c0648df2a28b3abc7fc81991ef5450e0998ef29d1f04cc74751419fbe450480e4a518772054c5284cdf8e9e1aac04d8cde9d0b032c742514183223e72112c225235e0c7a89fc27710f1398e11a8f249b47010c731427984f2368a6f6c0cb01a237b2885c0f10241441e7d581991dd53bc60d081991de1441677981991ca9088e0248222a1db1024ac746bb8f521aea869c4e90255422e4be8122a0e71a345b9c6ff23152dae5b58b72a0cf13044f1505782a65762528c1cb010519be1a88a508cbb19bc32e8450a08f0ffcaf7503d82da0c3437e5039808e010c73d5035a0c608bc844503383a647927f8c2fd07153fb633a853b26ad3d4609e8ff09e5f052423a4f27847e5d9278bc2372bd53c3e14696629e0f121402bc71300ad273617789cc9e0b402476281991f153a8e7a08fb1033239c2748ce91035606540d38e589d2332b40c981911cc132c66578cb10322065c7344caf9d2232c46574e919cda3cec0d98fb8945b28b47518df304fa3a4222fc9cf08be116c76b4eef846e08ec81d48f991f2289e3cb8a268deb155c28086f5283107be10a857707c207ba34ec69d29d9023e025808f148e0f240164eed891a4ce4a0c4edf81ca21f2768ca4724413b3e0a880eb0e652f362d8868d0ce9128e12d84a28fff096c1c39194884b4f9492741ef81761a9494584250ffe1954b8e41ed80962f3202cc9410f5a1e843e781ef03da016463f428b851607540ff4ecd80665612760c0510822476a755c1d30bd2013c2e588c9148e5afa74ec1530a2d091e7bc82471b0932c60c98cb09d2f01f4a6d48ab87c222ac42491fc844b076c1124e959532047c55b4e93822e17940c881991ce93a3e09c813d1dd937d63b08ab51bea2b0255ace8f0ab2157c55a4e8f9596155455f4e538e2a1c443898bb49c6f16747ef4e1d85ba3872718c0df010538a67fe90b90b3a42da711c5cb29ed387616d8ba29c33013c123808294af0b6c52b4dfd840e53dc1ad874a9bf3075c1024df58ad62ada5b5cdf50ab2157c5b54df596ea15ac5b64b7397122dfc2aa8b72996b411c65a827704fa38a265accb51c3137bea57912c9bd708fc09e849189220d3a6e2c27d1b4716ec1dd4bad80f6020416b4add9f8e3f7c3598fec945b28b474982791be92b6e0d781b51e992b662ca8593224d2b5e1cf83a115d50cc65668c0506622f3a566ce95072e0e4c57f4ac387360e541d08bac95732c5c1cf8af8946f089c51b871f0c4a55442f74aab8bf6274a164c5f9059112fe96d84be95370094015826e93e3020403e8516897f12fc4f88c4895132e9410a8b10917f0e8453845e187422bb21ddc3bb117e2b0a1ddc3bb0bc22aaa483c38510410eee1b0890707760e924d3c5670c1521c61cc856702c221c2483ca9b07762b744d3890715560e4c410838515122b341aa854f07620ecc87f892f03022b648c3831705a629de1748200920f22fc5618acd0a9e29dc9ec8a8915360b6c2a783bb15ba1c541cf96871b46467448388d894ef2a6c1dd8add073e159c87f85372201269e56d976d159a2a6c1dd8add23422aac38a839f2d0e159c8768da521fa236c8808ab909ae133c421899d15a60d0c54448bf95360eec4ea8adc90031c0c42f43bb94ee371456b83bb1586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c943bc4f7f9efe4af47d181991dc932ce33d962f19653fde0d68e829f670e441ce8ab89c3f387c15282a91d413dd60da81b71cd53d367ba8f4d034e06ac7354f4d9cf206c47a64f759d963e440d28fd49cb73dd472d4fad905a0f8a6b7c6af293d35a62ab951c95b73fdc56d8f9103523f524e7cd6f139e5e82623c6af188d34f6249917299cf43fc7d281b11dcd2ed669e8ce7176a3eb47d986b31ad1005e05580169ff73ad47fd4f1da7523c7278bc1391e2d21c62a58870a5b715c4a7349958cfa265296ac67b16ed442e097910a83d308b40f44ea5885260a20dfc523037d35ee3188d7a8d6f031c35b4d2f83fa5af23f4c6a50fd10b0602382c0807f106401f4d0b8d0e342a374c2330dd114b62ad852c972703645c947278e4e34ba67cc16d19f132e63a98cb8999f19cc6674e6f8bf6310272dcea51cb6069c73752c19fe63dcc0cc8ea0a57f0e841cc8ab8a57b06740d08e66a573531415d90289d233a4487b529b8aca59da933c6ff0c621d12911c24d03bd363639091070e8a18c46c69222a49f153c2a689f6a0373cdc80d90bea4471fcc27c51078e421b9405e84f8a053153c2a68b20a0370bfc82a4ff79fd644040d38fa89f7744b496090aa9beb2b5415d8b348c2b101c30a4ab59bea2ad456a4fb3a0523fdc359901a9f5b3eb47dd86b31f65426606b80c91db53c767bc822905d2046a789c249040d3bfe78e8f1305f63bfa6bdc1f91af537c60198df09f6f488c35c4f5b8cf219f41dd420794ee081a79ecf3d249e065c0ce8f469e7b3edc7ad81a920493bf629d8fbd1ec206a4815453b9e7a06440cb8fa885171454145853b2b964264883817902fe3bf2883c28b213214ecae59107241249160c0915382f632ba883d09905160f7c38e853b220e0e9c0c580f92535441e1d583dea1330a2c98f874f0a76198c84c817f029e0ee47e295f90229429e0bc89209f8b0d541dc4f4f80520f62713d0a71f8a389a29dd3ad0a753bf69048cae939f06840ce8e6a8a7714ec4e780e50d5e27c405a82d694b705f449049cf939e296ca5586af1875273e145853b14b6273c9bc86af295a036c77e4a5b8a761abc849853b01b63d3c4e7c28b139e0eac1ef8514939f0a2c9bc89cf2d0a14ec06d86af02ea52b493349cf8a760a2c357931f21261964333818320ae113222fc45f14b6273a849c419295114ee29d85149adf3d8481581b31d192ed66b78bb49d53034406990a08ef71dec3bc4a3181a23aa23bdc77b0dde5072188c31120f114ee145931f0cd20f7c38e86af212614ec84c83a3074e061c0c7855113e2466c7a182d71462551284cc6af05164c7c29d841521260ee46f9c1550a2d28c6b71947d146114ee33386590a7611426f6cded1be5424e33386592336415c922508d8756063a7a7c3b90e823bf2658c137027a3c52657ccaf19623cf67a6819d1fd5339e79e8f4e8517339c145817919ce0a2c0bd814f1af2145c81bc41908953f1684690371b8a4262450c8a120090a2e14585149ebf441c8164efda376441c8a286b325753a1699a83dc85170a2c357853ba33630ea298c0c9019e37ea188c32d1f2d0a2e357828b083a1d044f8919b1d3a14c41458ce70e9e1abc20e8517290a3a74742874106221dcc2c083b90a760a22742cce71d0a14dc2c04e858516107474e818e955714e4b6343118e820eca145cce7257a05f495f83a30ee60e348cd89f1257a036c95c8ce72b821abc2c08539294e059416b89f11f8a47f46d182271ebe466c4d8871d0e9e46ec74283b90e7e0d543c78311051610548a98efd21263cc409b8aab1d2608bc98c52cf83323e9295fd2bd01b64ae467395c107b9427605a8ede9557166c970914707f22aac84e52bda572339c2c08537031d07be1cd81eea577454c80e52b999ce05d40bb905708954abe1d48744a55702ec57f52539ffa3d841968ff29d2b572c6564ce78d5e466c61d85150e3a466c4f889b10e9e1abc74a80b505ae339c955873f06aa1e3c3808415255e494c0c452af8752060cb728776a557145474a871d01b64aac9d68920a55727c44d88515053e060c3a286e522e61602953c42b0b013a5674a8580a54b04bc09c8f809d2b154474a529b8a2a053cb6c851702da10743a24e95a2e6112cbc28499082a4e4a655c1832dc92aae5558e1d150e0aec5784aab99560aec5978b0f15e22aac5964cab9d2a2a6453a94c9159d245e48b8caa9bdb03546f652978d1e0a6a945c131027a3e02941cfab1ef61acc7ce4e918d66440a742ce911d0949f619b832d216549e67c88f7306523e0293ac3550235499e56e924d23ee1acc7d581a51dd5497e3a280fb0615493676e8fdf034a3e72492c9251fcd45868dd8add032245046f786b31f5520be4178fbd1ec2069c8074e4b9c56392c3598e40905f20bc7ea819b1e9920be0ca882e8a3b01b4034851c9e633c4479c86b31e6144ae0c98ecaa12744ac85486b322753a4e8548f11095e426a673c6af0b6616c46318cfc924345844908e7903323d32490c193032239aa2f2d24d1d2624842f2446f8c4e020a18cc46f0632339c84951bba3763fe2927cfe503223e8a8dbc19b033e397a82cc55126ad357e0788d5e9d133d6c0d88e8885171a2c2e89317051610ea4acc66112b13d7eb408d28885b112c012842d2c3532ee6948185197534c6216809c83b7) (q (ReplayFast.packedGroup 6 0x21ccb77506d85be4f8a192d72d064a12ea149c68f0526114282dc6ef0e8d0b2616496eca04b4c743ac8683077510962fc8424a0171214a495003a6d641ca7f0c71f0dfe53ca7e9cf790bed3f4632f844c9f9b1c6c16f88ac9f6b09ac17681de85530aa4156905a8cbf197c33386c89f1705b418d8f878dde1d12770c6e50dda1d12748ce91212d33767708cdd20193cee7198fb1036a3cea7aec7872d1d1fb604387ec9eb300cc9cd89ae9e8b08c411d905e985f14c40638e8c813b09b404e4aab985e150a083c10715553cf6918903d05293c7e03f93889d8b02648d548a5914a3ed480481a71eb139ce7398f1f1f1606947624f1f834e06ac7324e459c8a3c7a778cef11d7e069c7344e379c6e3ef2722cad91c893c7e56c90228c5b0934103462b81a208ec3ce43738c5a18ac04141d583aa33c2046c089011a37ea084d4bd06e609b4084802c90f721ec7f54e739ce63f440d88f4490f721ec8554ef183563afa43dce491e6e43a477890be8f3b09ec3ce887a9de326bca16887a9dab01240218ed49dc333747ae4ebf9d923f4c0d28f8e9d6b105c70c448ba6c2122a72fcee103263f82728d08f1d7e0a9c83646579ca2065432b4e519fa6067c73b4cdd99ba48ac7a481a31e811b3633086690d99391681585912039043609d810c9c6706a40d78f5499df3ef474681ab201d33760ca81911f1d22fe0c981911cbd22969e391bc8ffb3bc4728460b8c161ff465484be8ffb161c3fe81890316572c06d8cae8ffb161c45f87fd21ca4094898813f114a05e472280cf038e1f0c9649603014e3b9413d932321492d1613392a8914b063c06d8e1b1efd1ff630581670b0e1ff4ae588a491c32db41428b82914b030c4e748559d923e3c0cc900c8ffb161c42a87fd21c212ac78f4855831e182c2c389a501b623844e747fd8c1632a445f96f5298a0e242a68b748c1722fc7c685870ffa400c3058fcd168a06223fec60b0312161c42a85870c161ff445f967111492d16ae581911f0d2156ae58f3c8ffb182cbe2464d85a23f12305c64d097e161c87487fd117e182c5cc835512fa19342c38855114b53141c387548ffb182c3268159117e3c64452933f16d62ad416e825b06de4a7c3fe48a5917e182c78c858720064384872864d09563c7c07c95cb2f923ad2305c64d1e8646d430580b50d1e332c0c7801701f200b242ac8553009182e32691b5097e161c45f9779016a1a3c0c780f92b9605c4b64809908da45c415b833120160e9430590ca90ab03e4be493748c9b22fc7c6864d117e33742c38b9906aa4bdc0ac8b992d4e05a46778cc7023607840fa83313062535c2fc8b452fae4b9c5f38c0524e63002326c8bf19ba161c7c6864c89931324452464d97323c6487290e120064354255813f1e3e05940bc95cb022a38cc7c3814d019e071cc1887c529ae2154a3b864d21b133762c388bf17324e7c1aa816519f233729cfc58719de09949cf81f32465435686a90e5095243829cfc0b5302a56dc0c752f7917e161c5cc98310dca1bb4b16874306ba4bda7c6c57b0aee30b2744cf8d1d125e7a9cbc2d9063545e656a8a9907262aa2805c331074a402c7c680db264645e29cad1a117754b9e46e88d925d649a4b55981317f92d1656a8b4515512b36376962d27e20d7408a47558a9a2fc2305c75525ce2b343059394a5cf30141c28b889e333c641c492e69e332d841c38a868993132425484ab1e314e566008b852d1a2cc29c9c4af1e654e2603b8480a70b0a347895383847e52727aecfb9034e3d729bad5cb1efd45e61d7818f01f245e29b3c41308a936b6b0984688c171a546d6860aa5e3394c3b252eda5e24bb29b2c54f24c14d860cd819f1cc945e60c794b505292ae68bc8ab8a6bf2b5c3f08b5aa39705048e543cf8a0e13f458f41dd879e09bc0ee811aa6a71c242839646a69f104c20683c8a5eb1a0c97a51298236536437d833b0a8522fe2c3858e8bc30e642f08389117d448e38494d50e5d40666ed8dd50b3234da5a2cad1156e0eec54c860b090a1c4c2d482df269d16362c6901895cb2b945a2458f8b1e4d4a1acd26930250d5e1ac8356a03f1b943768742a033406489485930b2a448a80cd01f204a164480c49058c6a1d0a2c6c58d12094d7623f847d01054d6e0ea8249068d4d5e132802ca25344a42ce9130a6a7409c8998593227114fe2c3853ea69708f48f45125a1fa16648074ae595ca408c2cb901c920b449448290208b1f4d2c9a9458d8b16163c2c69016a24b16642cd9124a6a740ac2cc9134a697162c2c79022a693153462452f78c664bda9a1c82118594cfe4b38c04998734dc6ed8d030b3606646e3964d19854ce674581b11eb934d669a9416a66f1c2490352f187324bc298bc05d079602d46504fe59f465d5c7f253159f2e3eac2ed8f72a3ff46d47a180ff23fd3e367c6819b03323b1a7c6cf8d033e399a988c14f2f8d4c3e20e84190da140de20a90369b6f017420183f71b6d4c263849687068654da983c57d2ce949be243926ea5ff4474a689080a5f310d436752f78d0e18a431a847f016210a26b4c5491ad10d5e1ab8082a4e3121c938978ca5eb19fc1dd52f187422c4a381c7110e062332976cc17072a2d1a972d249146910a62148452a57b0cac78a442988525c6a5c3cb87257a40742c7912ca57b16342cd902a8ef3) (ReplayFast.packedGroup 6 0x4402e86630cda1be42d8865b0b6e05dc0c0818324821ccc61c829b04020c7c1d487770152335403585b70b62080402682e30096178472d8d431a1e326411a879c8e67004432d86e302a21bac3a1955d0e8e198c1d686ce82a30544008873302a62ad407584190dd61b8c01f874518ee1202399d11b02a3004455a80eb02a210643c741518022054455a80eb0e6640ba058c0b11b252ad648b89678022060c66446bb89523752059cb6b156a0e0c4b340b180ba16c46ef8c9f1b8a352a00cd44d1991004605885b10b6e006437c8011023651343368c4b25524862008c0b10dd61b8c00c8745187201741e58cbb016251b437586e300321d1461c801100ba0f2c694805d079619ac32d845100821aea008c0b10dd61b8c00c87451872245c05886eb0dc600643a28c391896196c059805d079619acaa084510022531c0a480ab02fa28f200cc0b101661bac37181550e82093c00c9581192e03b463d803f08ea01741e585b10b66490c9724c97922e00640598741191f56040c281ed852228e200cc3550cb602cc058824f02aa01741e5866b00325504694841903da303601d83a707b90066058824f0166055402e83cb0cd619b437c865b2a8230346478419088a571c00c83a722da1544bfd4c8f816602c4127805d079619ac32d95410e82198c36482d6981b02c4a3680b5052128e602e85b11b3237a46518dc51a9d25b66cc8ce10602353a058c3b901661d04058865b0cc61b2c02e83cb1a52424c65040b1877219b432d80b1088a0a6c0598741181902c602e83cb0df202c44b68cbb063525b60588cc901661d044b680b512c925b602e83cb0df232ec18f40b181620ee235dc17d0d7502c602e83cb197655e4059874119fa460c66485b1015602c40be8c8f06b64bdc4b68a38991f26c49d68a3c990b09dc13d8c8e981b259414c46bb80ba34dc6e38d4f19c234646c382370d7656fa14cc66d0cb60a6402e83cb0b624f8a4b6c05d25c6353a48bc05d079634a2059c0b3223512f66068d5a87df01741e58cba816702cc0a693f3097a0fbc0c547499a3a35b48ef83ba87df12f405983ef01ce1dfc0a686eb0dc61d0c963901904a61ccc760803b1aaa276c9278dcc897b02cc1f78185029a1bac37187430e9212f439980f701c2245a3a4c04d1b611ac61aa8f18897b1ccc0708a6087df01741e5866b0cb61144059805d0796061469440b3816640646908749031e16c437586e30e8630e42db8cf312da34b41f784bd262e1ac225eccf30cda1be432d831f052e3c640b58d590b0212f44ed40b3816634da13cc05d0b62325c6a082791b2902ce2d886eb0dc61d0c2d98749258e02cc3578c39193634840be904500ba00dc336865b0b6e0a6c3588d711b320d7463d8d651a763bdc023896d07de36441639573054e09ecb268c849a4306243a48445030d323664d8d2101a2323266bd62b097d1d2602e83cb1a521d2402e83cb0cd6196c0be84508e93198c33686f90e920e9c92095652d320cc466b4c9589d204a24b2c05d0796196c2db824b068d1d269fa91831b7e1bac37187432aca094ca428e3b27e231ec5199579192a1d244b253f5993634ac06c8d20a7e70d54b884db18096245a6c8cdb100b9347e68e822d1a3d35de692813f1b2134b602e8cd59b2212b466a4965a08a017401b92e112c91d2602e8d3b0e91348e6918d771a5936fe02e83ff080236fa822d5912b29367e02e90451ba9335e02e8d9f095a335a6aec24d0235348e0a0813f1a45351e6ae822d1a8d34ee11a822f1a754fb62ed89e2a7d71024b2853e5801e28642fe8a1ea7c7490c75d83baa7bf198c32d93df0d9514a6036806b0a514f7e91e86cea7bb048c49053db8d521a1c9be8096a7ab43dc2ce90fca7a71afcbe953cf85a64d7293cd27906564e7a97cc133027a3d82898c6a92261471e34392f90ce940d616a86690cc229341b986c9082660ba7a2c751238d33be7a29034832b33bc0cf81951cf14f2e07482d6a43748b414a922f2436080a04bc0970ce93f2e5838afb0a022bfa7d7c0eb237d3cfe7e58f3f1f5e3d4a71bce371fc549f683b927d1f214f1e87390e30b2e437279fc19b032a3cfa7e5cfff1f0606447e553c39152245a9dac6d129661b3a6d8c3f7080236c2973d6e325cd43663548584907343645fd450f880a20e428752a58466088a8a1d2a522854e9e01980371e514e7e19b9062971f505c6698b8ea73714c46178e12a7132b2415d8b2885631a8c1584e1f9c3e425c82f82ad1d5d4dd6390962d09e94bbe33092eea6c30fec200910889b713cc26d86fb05c14d4637d84f489b71b7c37284f289a3136c2684b5f96be2df299fca81151e0a8453f52f78a261444041446f8c4a11ba973c7f309e94b5612681fe8d5b179c3564b0596260a845824b378bfe181c59b450f880a143a160c0cb05814896209918a80e31a3c0384b5f96be0a845a750f98bfe0de491292d490032004946448d891a155487c5273949a0ec28dec6ff0c5e4d42847c713211d46ae38d8ce8a2631a1436750e5ac7e1d2a870cc4d148a314a847c715211d436662e82a11789297e2fc8a5e850719f415d82590505435689c8f37095e44421abc16d06ae1d1a852ca5d1f89051e0a394c0a11f1c245dc4beb97d6231a311c083149a188a801c6ff0e85186e30d900309cd2cce0fe8b3290e7))) (q (ReplayFast.packedGroup 6 0x4482c4aab8022497a530c011298129060088cde947b00447f64a3980223b4251bc0111d551c0600887009137004444d443b802210ea512c0112d7d26760088a2492db004478d496780225bf21f3c01107cd026e008809a92cb00448e24961802258ca4a5c0111339245e008948e86130044184430b80220c2a479c0112bf120f6008953a88af004422b47fd8022252a39bc0110e6d10f6008843c8f3b0044a4547838022379a07dc01101f51dfe00891dc8e9300448ea4675802219d237ec0110df90d5e39083568df346447b4456f8ade303c946415d8b56057436e42118176097c10846f7845e55ca375c21525811b8e1de83e28d775f6c8d146b7874e1d2a336c6610cd21b221c0c4ef070119ae08f82151ed5198e1cf968882a31b6c0a8419f833e3df232dca412831195e5f58e9a8c83386c1ee432586f2233442186930bfe0c946094617aa2e5cfa2e9cb4f042a2de22ddc7fd2de516de2db96410342067473245b79f3e40822dac761257d16ce11e955a8b634824490434799ba0d1c79d922b1e8115a6008963305351526384872e8a53068c79d451d8a3a14a40d781a3036e39b2294c51d0cae3ee40d58e8a8a3b14742948ff71f6114a60cb81a11ce1147632b900c89df1b9c82d4195871a0652261c1591de112f6555926a81fb03f456644a38a9249c223dd3ab12c10fbe1a09142868f065c719409f813e30ba171c2df2e790a662b093b883ab0a1c0ea404380861ada14bc2951c4d0a461228a3684f31c6c65b4261806233aa0f6c033208d054638b864081631b942e940a98ad23bb2031c6830945006611b8d8a80230064031815300222f7c054405d81a21e7200cc019002201741e585b10b6616dc0a8806b009e014429480b124ca34cc51a8d27262e0802058c151002214a4034806b00da006402e83cb0b62196c2d985b704c24f940588599262e0d1c28f80110a520144027805d0b6216cc6a4945b0b7628d2058c151002202c40f684b90a39098600881510a5201340258cff033232fa0f6c0110a5201446db804d05c6013c020801900ba00dc67d8d611b6637640988233077a176c7d6878282a30064008805d0796054469484192b16006402e83cb0c2e0544694841900222e6428f8149198628f20a8c019002240645cc40b19aaa00442948051009e013400c85b31bb235846d98dcd27d902a600c891680c7017435d8ddb00330064008806900da147c00c8d55002214a4028804f009a16cc6ea8d032492419c6dd40198df21b8c37b80190dd6018c0bd826103020614054801103da343461c80110dd6198c3ba8151187256041488cd7016107b61f7806282a355bc14c800e8153018c0c080a900c60064008805d006e0f2c37586f70cda16c432d85b70b6a323414d8cc91a1a11ec0a89581068e08144648d2304560bcc088802d010a31c46db84ef1ab61e44ae581ed23864b243e280a30986071c2c98c9c82a319b432d829b002216c414b8c93016209e464283bb02a22e620f6c05d006e377c6c190ed1b9d054602e959f0b26491a054c18500c702a4031815103da0eb43a441ed82a212f4054c66d0cb6054414d866b0152198c32d86cb11e505460c1806382a2018c25e8749097a017401b8d3719c237a46518c9b026e100c0f6946d24320bcc1389487190231ec6b2474998fa07b225ecc3919910a666f18d370b2637520a8c4450032018c0a882990cc6196c364429982a216c42db944d11e50546008923f1872370c5cc40638032198c32d806302a21b2c47980a9088a48c20a8c0110b6216cc3a4863680c7198c32d86cf002234d46f18dc70b2a34da00cc2990032018c0c08183075a31f41488c391471018e14c801900c605440c2817b187207b4a36897d25f629820a8c063053231f48038019187211143bf40638532006461c8c8f0dd60a6433183a70eee006422290d1030d006614c8019030235641d690c9075631f466986f906364d7c6d2401980ba0f2c14c8d59003232ec0318c7d200e0542031c0110cc61be42d885b3247e18dc91c95650d5e5aec6368411243212f408d8f1900c5006614c883d191e198c32d86c90b6216dc00c88f39bd2004402e83cb0df216c42d99243063e25b45c5483d802248fcab28b9880c7349464d806282a30044331865b02a11dfeacb8a388e6703b420c8cc085331ccc0c083b90e66061423d958105311d2691e90de852f19b432d829700ba0f2c2d887488e67367c3bf8732907704e47ac477f8306054c0088bdf199102a637c85b10b6e02a41024733877219ac6cf866d0e66196c3368297147205f406d93c28e6745c44b2466b9ab2196c00886630cda1be42d885b30c6e1b3c9ef8c2b0636093414b8cd308f6060c75d933e88f700442d985b10c6e4f7c331865b21be1b3a031cdbf1aee018a0a8c6c9171d02a64b2831a80c7018c68f81c70f8e20ec23d8d4680c7017401b806325c220f423d8d2a802319ac02e83cb0cb602a422a801101520544025804d0e6502a600880a902a206042a3866d0df216c40bb818324820c8c3bf831b0f2a565c669895511e6247c16f838f04c70e1c131477f8022060c4b380a919060eb432d815100d619b42d885b70536080451c40a982a2012c026801100ba0f2c0548ca10e6705d43bf924f1a2e33ec0d28cbc8153054437586e30e865574357874700d6) (q (ReplayFast.packedGroup 6 0xfac5768b6116ba029454043eb87d60e2416d87190b5629c455286dd090a5d8c3fd43eb9eca0fac0f28a710cd62a921f5ca8917d2047c7b5432585a60b54354861f200223f4b0f968f081e4bdc910409b874e0e8c1d5809b05a20c944e083eb055e1c8c35485f726f24824bf884e90dd50fae354937924121d3cb4781d90046009c1f58f571242123c0c3843d03110fae9bc86a912ca1602157c7230d521d3cb8a85f7055e18841f584a795362e3a213c11314ed0c9604d82d1074e0e8c1d58427064a109c2ec91ad01360b441d383a30756129c10a869f1fe6418c1a185c504b2328c3f2888300ca1cac83e93ad25823dcc99185e28b8b2a94540811f08f63dca253cb0f16161404238c51512b9109e04d82d107465fc4a7c92090aa6109c5388b0d0d060862213c5d9235a08545624325962a003c5588bef014b085434f825919461f94425829881370e8c04d89c1014a0c921e2cff32106065c0d08fc1191a3a82192c2b7064a48242b28ee901762c542538b12864b30040078b0f0cf621ca052c3a3013627048d683ab074e1dcc0528bad1d2e482c19297af2412109c45484e91dee0f12213c5b11ebe509c9608f430bb60cb41f68f96864b0e8c1d583a7013646b40528bad1d2e2704094920917ca0c92052c3ab07460e9c19f809b235a1dcc05284272412270419288a90252386c095807f0052482c1f583c5878a44da192d2c124a64aec10a8b15161e2c4c585859b0649109e4e0874f2f5e482421384712581109e90489c1115213a421386370d1a2b3498d8471842a2c3c58995191619109e89b83c50d1e2b321e2d31b1452176c10a90b50e562c52052c2cf2c7a4bec052848f1e3e3bdc05a8186853b3c7c09440a5938246fca1392c11ebe176c188409b87560e8c1d393792412026c4f397152d1e3de40ec9233004e434c011802b175a0a741f5409b87560e8c1d3809b0d564de490480a5175a3a5cb1f83c5084e5a3c0ec80270246248400891b4884f1c8c35593790bee325423888a1284e4b0492992bb1e320cb42ce8fa0878b1a2cb2f40a58d1e029214ecf571241029605283c50822597c12882cf1466104439186ab26f20cfc1d383ab0e9e02d414e8a2503e6474452384e909aa1e740ab429d884e1c8c355833f07460eac3a79709053a11442e383bf156a110407d81868913135414544278896114c2e59708878b029439186ab2cfa17dc7bc8265053a1d3c132843d12bd0296b3080a52cfa07cc1329204814b0b3c8df409b8e461aac904874f02da25bcb8a85f70822597c04d83170ffa046c24782e9014a1a341e240a581360c5c247896f2e2a094417992090fde2284a1392c1065a39ac7b38e0904fa021c05243c58bae0efc244409b92de5c5439186ab0bee1044b2f8251241207f421385c50fde1c8c35593790e9e026c0b687230e9e2dac07d848f078a12265208920813705b40c3809b091228f24b7c243168121ce439985092ab3c7c48fce451731243670d818891ef5fc4a0346eb92420b4435593790e9e46d47628f5d2e2a186436187051479178e0c88fc0867f0e8c1d5804d0096013c515833f1382249c375897e867f28ac03583a707460eac1c68cbb067e178c38e8385070e255447b816d27f630e43a284fb1342318c14593990a460f2c4c584a31309178e515833f13522664025804d00da0e1c47b8c391342482c2ff8f5e867f28ac15b85e3121a0cfc1508948921b0a84527433f84be0b7c38c82150d3e328c3f287e325a6460419f9213009e012cb9a81a51cf5178e5158385070e178c49e891f11de1c649fd8c39128a0a2c29194491259178e1c383850e3a1ca416f804b04be243438c897b042a1a7c65187e50fc64b4c4419181067e178c90981330bf208fc1a78745100a05b43d4801b2e620644726490d8e3a28ac035896f121a05b49fd8c390e8a2924631828b0b72148cb7d89fe997701341d5804b114127ceb3a855315f229c416d8719071227ca65bc8e9255d1f7e6d58389070a2a9a140c68328ae1f7c1404ca387660ee41c693029943108c2a6926e88cf119c41a9304993f0a2c9fd4c9d8e4225b235dc48717e1192e32586ba93d70e7c8f9968286d3159c1cc838513d60da446391848a5b152c2964097a6fa025a63ec18b0312036c24785e483e307c463e4c9b8e1250aca28925a993316ac38b900b11852ffe288851324e5257608f8fa112ba386c09290231fc6064c7714a5785d2295a5a0cf791b092cee1d683dc91231a5c4484b37966e2ffc59f860716812cde59d8b371671325e0b6872106aa4fc43a285130c69110613493568867110421986748bbf0d1c2ef851c9927064c7744c8f8d165e02646d3230771312e9d68ab998963bf2294cac315710d1e66e8529068d02a61f080a8990b05ec4904c8385be495252bc1f102351d7e57e93d116510b2616d82c914ad195638794228073058416e83850ebe00e446386553011320644d874698fb1c845a1894a98f715ccb95415d8e36057263bd0e5077131c608f931498db30549204c4ba642273a61cc2d1077130be70d89ce985703fc77b8fd92439304eb268ef7139d303eb2689ce97d70e9c8b6401180223d125c7c01127a52e2e00891c696f300449ed40978022025a268c01109a1051e0088146852700441494b6b802240f2144c01105112b3600891fe956b) (ReplayFast.packedGroup 6 0xeac1d3920902da1d3c10587730d521dbc4e78325067b25f44aa812284170eac1d3802f241225bc0fd80a52f5e11ec22b82d117321454295838729423e84960832d284d00be0fd80a5074e0e8c1d5838d067a00bc1c3859508ae0e1433d92090ebe097c15b8b5f12de0a845058a0701764f243f1878d24d2229c41386991d723a3475097290d7204f410591468b2b07ec05282d105422b22017c1fb014a0cfc1d183ab24121d3c1c690051d865f3c450819321d2123c9d88fcf0ee64a7c07f8acd11a6601433b802e8a574014b5784c6867b0cf45cc44c79f9e386c4504489870a0e1c5364457854211a21f5c67b2f690cf6052816103f60e8c1c6855b067a0abc1f59519160910f6a8c8af287d711a433d8bf2855f0b7c157433d85a202941c6855b0a9622140fd82df067a0abc53d433d814a0a840fd42af8ab6152c0b0852b2426231c40a875710c6191c90641fb814a0cfc1d382b7071a07ec157833d07d60b4421e854b0ab605844428a6f0a56231cc0b875714fe191c97a852f2ce62194526929f02264e5ca04443d95fa2a5c12f83870d065ff4a2b8281169e231c0f0919902360b64b6643eb856e022c1f58afd17861a644a88b4f12de17142fc85ff2e2a2efa1f5c67b079b156c0b08bf2867b0abc5cc432588ae47c2157c1fb014a0cfc1d3838d055e0c9404582b717762bfc3448385070e2d4454c93fb059e0b2c97b828a864b0b4416a82d311960a7497a8b5117762bfc2a69260855f1c740fd80a5074e0eac1c682af064a0f34045432585160cf2157c1fb014a0cfc1d383a307560e349048325011619ec19e82af0a26144452e83eb070e4c9454b43eb9d8640140c98fce864b482416882d505a6232c64b92f725ea31dc19242afa4120e9c05283ab071a1abc19e85112b6a2f9423992ba83f702941d383ab071a07ec9bc82af2cea022c904833d05164d8c61589ce855f2e6490481fb07560abc28a93632b6a273a157c5510b1d07ee05283a707460eac1c6857d24120abc045867b05160cf45cc84311fd207ec1c289511f96438a0fdcb4d07d607ea218d2090afa0eac23d89210a6e153c495433d856e4fec3a585f924ee0cf457f8c1d16a10cf657290710a8e0e14913869915d50c966fe833d08620e1c83842afa412029419f83a707460e3416882d505a60abc465829d25ea4ad419e8325086329fc9b28a6e864b096c19283eb0a9e10c21f5c0bb15d50cf654c92ab178e2d4478c943c855f0b4490480a5055e2a649558325870e3b0a157c2d1241215f405283ab055e29bc7e5838721c64eb445042af814a482416883ab0afa0e9c1d182b7071a097c05d93c90fca1f8c421918124d250441578aa116b20e1c95b847b117e3a02157d81314fe2a544b786870aa2283c1578ea1117a494454e40a5874e0e8c1d5838d002a029214ec8cb0e3a0c92052c0a505a22a4c3418af904b22e8c15b854f0eae074646791f5279102965d18af9056e2ea434c80a5175607442a79227217a17e42ff872b138244cc9bc848913cd074657c86990e9e0adc2a392270bf217fc4e086ab0e460744b8a8a931ef2076421e9544814b2ea433d8ba3014a151c14e932517410b26510874a853b2ea45d18af92412159405d847313ea3b749b1829d124102965d180a517425fd4145833d0e95029633d855b0a9622cc63e409ba4123b0a00ac3a707460eac1c6809b014a00541f58bad056e48245f284c7059216545389611155116562638595161e3c6412c96fb17e25ebc2be93630d5630ac7fd45958cf616541c497a315da1f8ca104595a0e24374802859521d222a445044c796262abca318b6485931c7415b82c887d70054052809b067e0e9c1d183ab071a0b2c167871d07d64bdc3a3874b24ee1bfc2fc84c718022d94604854f1c5241c417d8878898f17e493b82b7098e2c3c05d88c513824de4355857d0eaa2fc4b7d85a704ae0f6c7e99232898f2b942a3944a87d71c7415b83eb05930a2c3a3874b0dfe17e4164433da4ee2b92164c28b05922c2c5f386990b890b2638d811f090a171c5878b6117fa19ec16d85a919d20b24379879b119a27043fd884925d64de419e85bf0b7a154c17d934d098d171e14c8849094f49a441343eb962630045f68b65276e129c38d87450dfe0faa253c11f0e3617e4a6489c1148a0fae6048299090a1bcc4244015814a026c38e833f074e0e8c1d5816d27f61d1420e85f904a2005416790a525ee053c145831718022fb40f081fd05323024509884c802b026c1d3871d02da1d149fd841d014a3a5c91a82510fde0b5cb1f85f90e9e1cdc1d183ab056e0e341f58015148a27042538065161e2c4c34985c58a9e489a253c88124d2502c587842d904e2c4a1f5c71d02da1d149fd841d0e9e03ec8cd8c8507d50fb69bc86ab23f50fae0c597f5085a05c2052c09b0e3a0cfc1d382d105aa0b4c46580a5064b05b49fd8a770e8a053c31a40a585a20cfc04d88cb256a0e8c1d583a7064a27048d682d305aa1d3c052874b0c66171424783eb26ea40c425383ec87d70fac5768b6116ba085408f84fd1ed9171616a809b067e0e9c3a586350e3a1d1c1d5890b01360e9c3a585f907460eac19f832513820b44354874f071a045c13782b7260e171416d94c913e62c322e2d40b15d909be70d812b030e0624013802104de10f2052d2f7275a)))) (q (q (ReplayFast.packedGroup 6 0x3c440978439213e42841fc953d1d5e06c402191b30456463c67744c782063fe40b98f1108c6150221cc43908c7040c6e04439a152040c7fc81731e2212ac85184d502063fe482b8e9287cf0bf4af48d808593179ca5241d7828a3bdc2478f1103ae04e416441d783ae0b268448fc7075210e20ebc48f098e42840eb8419082658620ebc4c7214203ac0a2804d0106075c4f884dd09b2427c855846325f63aba0ebc1d7091e58620ebc14502520b247e390a3028a013426390a101d6020c11584e50f5a0d042478f11006614cc0eb84e9213e01248f483e70a8312ac85443e7a5f6060c1f38eae8a67428c855852b1732162c21f90a88a571c843a380bd0fed0b260a2804d098e4284075808304563f1c27287af1016123c788851f0e520b241a744e5891e3c444d79090898f131c2478f11038221fc8449091083e3f1c4d7943f09ca136485187b110b213a484f83fb097204e4684859721521eb43d081832bae38aa272c145083e3f1c0918021215606b4ae88eae898f107c7e38439828a048c0109097039610e221ec16d04964b6437f835e887306ac05f8eae883f051477b43e7818e38aa111c23f0445028e75480a28207040c0e09145266a37ba1ecc40507f20ffc851909f213613549b54103820642ac0d081971d5e3f1c0e0833d81fe3f646464103820607047ec83b8863b141c8f542c985fa42420ebc40107f6426c84f83bf28f5040e07f8fc703263abc07b81030202008401481d7214635cc05f807b00ee0384850859d025213acb0c83d90ed62e620ebc8a9029242ac0cb8ef71f8d045e8e99589232902b605693a319120f9c056802304ce52f4164868f03ae1d2405a8c89067a4e8c8ec843d0756063c21c8435083e478491981d3063a0e8c8ec83ab016a063c2a38117071a056494d84c709ca121c29980bb166a1be429744e5989259ac4ec8bba898f56d456c431da3b20eac05a82c91fb209c481c8efb1c26404c7f9901d1ffa0ffc1188139063910f664480ad297a0cf48ec93a3016a42340bb82cf0746161455c443183824aec2ce97b887cf0e8c2c2433da97a4764133923303e602d4164817b022a56dc03f844b168a2f9218ed1d31e49075e33380ad297a008c8ec91e12746099c91981f303ae00ac64480b5063a4ddc227817728fa5b8c1d182670b0a2fac3a5891e863b476464482c90d820e8c1d585851e3e048c4e740ada3b202d434782c904ce51bc66780ad2cd60b3c0b3802d07aa114418e86e5237e3a9218ec3d50d1e25ac22840ada3b20b24b3580b504ce51bc51c91630756061c08a8f1f089e0f54016920901590b26177816323110a7623687dc85130694b9f41d18e320742137c04d1241084618e87e7095a445a105ce691f2a11747cd41fb883a0f4404141d18d3e085490a415d9d420cb4735402f82ba15441d5802f02ba4824bfa81d1254e0eac017815d241207443b985532fea0cfc0fd80a5074e1d3c13782110416179475e8159053a16540b282892db50a768cd89f10e3a1d3c0b68745083a145c0a78317144a0a7474b421183a2154cbfa93fb0e9658b493b854315ca056470d8ebd070a2bc41088b6c84df0eac017815d24120e8c0fd80a5074e14acbfa826f0b62193c2a1426f83a2154cbfa815904de4fec3a5859524ee529a137c1d12fea041c70d8159070a154c38e874f04de05b42ca82d1098d09bea1387290e8a245c37e841d24ee145c95d812d04de4b0492982312292166c248426f92de17b20e8d7f5263e199c617854082bb02940fd82df056e0e340e8815d04be5c3ca04415d814a07440b0838d07460e9c19f81fb005e057416f90290ada098c58d8a75059e0b2c97b8a1527f64ac20e8c38d07460e9c19f80a503f600bc0ae8b21071a0e8c1d3833f014a07ec017815d03a209bc14585812cea3112137c38d067e02940fd802f07460e9c0ae802f27f607ec05282b7071a09ba0e8c2b703a24fec137cb75070a194a0e8c2b70a22144c52e980b0ca505762a7826f067a0f9c15b81d102ba1a6414582c882bb0b7c60f8485067205742d490e083a30b7c131825f056e074456382cf0596194c97b838527f62dea0e8c2b703a2209a1f3c2df056e40a4593882704c62334539884b059e0b2c14c8b1925ee1a5c164433d855e40a42ad81610e3a0b7c9d7838528925da438d871910c610f4468896f27f6209c58e83ed167d09be16882d505a659d414e855304de0cf42a593ba867b058416f9029110a4a84536426f85a209bc81494e114e509be16882d505a60a743ef82b70ca5082e9d695b526c500be017820b2fea09bc23d83ab2412273c2188b9884170eac1d3802f04de482410586af067a11ec4e785370b610cf60b684930afa0f9c4e784e5067914aebe7852b0afa43a2137c20b005e02940fd83a70756154435797f504de16f4263d2090b62273c0ac85530b2a529c5f2845788266052137d7f504de16c40ac8c8d098d09bebfa812b0252008403b80bf0a55082e01783ab0b4e16f41d583a3014a07ec017820b0b4e16fc1c68547091e045c16f874f04c628743fd84570caa11a435482d12fe209ba2dfc385070e115e99f82d108ad16f624797f51219169e1d585a72412273a2d3c20b005e07ec05283ab0afa48242d388a1070a2dbc6038af28b4f154c168892102b222842cac385070e12241088a828417) (q (ReplayFast.packedGroup 6 0x236c421849b0bf228322ebd0b708ba42d224dc7110096006c026872f28a6126c22e8f9d065a02ec49145978ec2165c92787610b2e0e348be88d924d248ec034806700d601b49bf97dd13f62e9c2eb45e380a24dfc88e89df07c228d22ebd2692656453c47f45c58aa216122dfc585299e161a2dec051009a1bbc9a845b187325efa2d3c9110a3d165e2a888768b2b1a2cbc2458baeda13f44f7457ba6d21d722a0c697241d14ce2ab92868a63062cb2c818e89ef5f3c87444e58c325c520edc72303b5131e469960e894305b466386fc891b1a3c132867488cf1c6c231c54b091910e6354896487b315ec35080bb08cd0c9674a818885d747f4a528742856b02ec35293c90dee0ad2114c38714fd025e57a809705d62df44bb8229151e08cea539815082602d4a4f8be512d201c2114c2eb16fa003c04b846904522d9c3ed82331739025e57a822916ce0bac5be8097173a25dc3ed8d45151d025e3a884f70d525ebc5ac8b71023e2bd404b80bb11ee39aa175caf50ae208a45b3825f16b208a45b3816105c62054431976884532bd44bb822919122df2114c00f05d62e741d192ad27462d645ca82292fa10bae35188932e8908ce2a897f519162dc208bc13d01aa10ba081cffd1f92065c85f40f58b6a14a2053d3d5201d028e807912b1fa9027e243871505b6192a046c32509be4eb2030c57d051501661739274803f0bac18d401b9d86007c746801b02ea027c75c804d003b0ea47a6401b803e3a3400e81731cf202346fd809f1d72013c750801b05e60c3c2508e988037006c00ecdfb003e3a3404f8eb9009e3a840268e6b003a01ac72a812f00c23a6402c80a303fe1e5413880f5022d028e0268e6b009e3a8472a80611d32007c746809f1d72007403582f312821eb43d080a3040209c405380f581a203d2051ce55009a39ac17989410f5a013c75080611d32027c75c812f003e3a340288ed70642172c775823307fa35fc07a40599bf6016417980a281eb0eb40214059809a39ac0278ea100c23a6402c879481473b4c0268e6b12821e9c416897500a23b5c1fb809f1d72013c750810313623bac25c85db0dc5018613e8d6a80b33b4c0268e6b003e3a3404f8eb9003a01ac03685b900b23a640ff84ad1dc652043a09072803f014476b804d1cd600740358131003e028c74c81ff0f2a09c42dc80f51bf614c408b8ed3077a01840288ed71da60fdc138804d1cd604c41908f24822f014476b804f1d420c842e58eeb04660ff4792410d82f63b9a07ac01f01463a64035801d016a07fa051c04d1cd604c40288ed7009e3a8401a822d01ea3b4c08681171caa028c3d6844312763b7208bc04d1cd605e4299410d809e3a8400f804d1cd637ec13e8d6b0036395207ac04f1d4208b40268e6b0262014476b832107ee03d46fd853104fa3c9207ac0f507b2395207ac04f1d4208b401a804d1cd604c40288ed701461eb449d810d1db9007e07a8e55003e14c408b9148821b1114086411788861114769810d895e3b9a00fc2f3009a39ac07a8e5512821eb441487a10f5200cc09881c100a23b5c0278ea1003e0c849528eeb08723a64231879128fa3b4c1de9259009e3a841178043013e3ae40288ed7003a01ac100944d04e237ec08b810d2cc21d04771446380a23b5c00f83f708c510e6179804d1cd603d472a89410f5a1f3c019813100a23b5c0278ea1064208b463a893b23d237ec76e83f708863b4a07ac2f3013e3ae40278ea1061e3a6407a83d91bf609f4a418c7487b301340e090a681eb0704298817904dd027e027804d1cd6057427284c7013e0f6472a409f809a39ac04f817f02f214cc746409f9bf600c427280511dae007c07a809f0a820ff41fb8eeb1da651f4aef8e990b7210e22a0c4c7009e01340ae8ea1046239ac09983210f2503d626384e5009e01340ae8e6b026605cc73c80f502421eec40591c90a81131e2c584c71ca9162e179801a8a83069c02183ab1d9514ce0c88e7889cb013473580511dae01a403684b90982145c77144c785fa3b0a231d47d1da510e60278ea1045a0134735813302ba10e472a801b05e656c43e58805069110e617f83d98f6a442a086c22b021a08bc75c8043083603b4606410d87f63a3409b809f00620c8411891e90f221eb496484ad1da60f6474c82ff28f204321ecc24d0b9651f401594911e49075e118832d0f65040e2568ee302aa1d04b3240a38602250202cc27d06020162021c1031ff2075c7bd804500863f1c8fb81a70352425c85583a9211204cc21c817f1c5600c497d90a11d52028c1ec879f23863c9c6778eef215a074c44a40a380863f1c0818ff9087205fc7158089014510e60818ff903ae010c8fb843901b638aa21ccf1102063fe40eb80431ef63f1c0d390970752422407a909105fa36043d68463039210e4a5d446382063fe40eb804323ee3dec7e381a7212e0ea484481a921560cb482f92fb1ef24284754903b07b2525221ccf1102063fe40eb804323ee3dec7e381a7212e0ea484490911b021eb43d080dd009608ac6778eef047e478c04190ad04e256a430e862c8087040c7fc81d71ef6010c85581b32a7a3aba021c1031ff205d4715909103ae3dec0b98f110086593475781b1010e031c8d9908928ea3602021c1031ff2072426390a308c605cc7498415039605d471581d71ef6) (ReplayFast.packedGroup 6 0xc529432380062932162c00306fd0b060018a468557000c51d402d800600b2041c00301050a26001878e8443000c4e8406980d243ec2ce90f480d3164c1a240679f423d842ce8f9c80a311cc110404faa1e1d62026c1b11e91012e0ce8e8280831a547db401b9ee641e4260907c8007019c020801b009e0b14001804b00821c4c027801b2ed62612025c0671301000e033801b0082013c38a80032ed6275a001c041073e1c54033801b0ec2160c027806900060a24236804b009a047c73480511402286c9eb854b0f164632028c041009a019c00d87610b06014408f83e11f29013e00d800300d20a2403380410ec2013c02689db143e27dc2b5898b0b06047c9658f7080370104033801b13b615e421582ab02d626ec1cc87610b0e26c41d282c085570104033801b13b615e400180690512287c4d884850556262ca0282db05b2258c1aa9187030258b42a142ab8036012c0268cad071a262c00180690512006c50f806713b601042bc869b11b65c5c16c88d9090a26c42d5871305be5d8c4dd8963133e0d5463b406d83c21702035c67913f1006e03380410ec226c400d855f0b0e116200dc06900060a24033804108da012c02689e30e2215442b1801b0a9e459c96785a280d301a4020876100ce161a034c0671732162c03480032b9201042b3913480cf0144026806b09e201a403685a700820aac03380410646452c4c5432380ce4cbc4fb40678006019c03684810082159c191886b10d248ec8a8928f08c21a9c48a44619402152c45d4323800601042b38051009a01ac27884fb08da493c2cf406b80821d842c2846109f601ac0e085530082000c23694cd02b205ac19184830b4a21ac434918122a2504a241c5b111be1efc8d3893288c301043b0806b00a2013447d85bd08c207042a9800308da126c47a893111be2e643c58482893701043b085848907153c2d1446198861612035c00300ce01b4240806b00821d842c2816b0a6e11842a781590aa601044dd839923ae45bc1c2890312c619345cc446180960134495445980a2013489a84cb223d0b162af855913ad0a26033805100da0a22160c051009a43bc7c784c121f50aae2b9856713ed0a2647e848084df0e3c157406b809609ba02ac54f22290106001804b00360aac02085470aa210fc035845900ce01b424086f10d524c7c2a98289058a1c742368051009a5e346b4885f10c6497427d93610a1220ac468886911f6168c3a1927700860704025801b009e013402a914f05824b02162c6a90b024c7a144c9f7057e2862035c067000601b42408041087e15442a38a2b08da01a45cc851f00d649dc0218289058a000c236858b1ad10b160288a0113ae13f4653428980d201b428f804b00360144026872529f213d42a9848308b20144943886324ba234443485a30b3e04fc9b081c10096006c027804d259a23aca6592c10d060b02035c06700da12043548547145611b46e5806b04e700bcb1b406b80d628044f186f5149d01ae034806d0a3e0144027858b226d0106025801b008202ec49940419456000c03582891362153c89985090b161c74028911d22660fec027908113c6176c2ee92ff0b56239c025801b00ce0104036848124ee1abc79584610086277c2f180cb054e08bc162867f10f209cc46742898096006c236806700da148c392848122aa154c22c804d0a9e3e94025801b051221ac4784289a4760a2222cc0bb125901ae25c806a83af04cc0eb406b89fa153c4d891328007000c0358459093621dc08e89cb1446299443885511409126e028804b08bd1166035804b009a21dc22c89cf21a2248222cc06b10ee012c00d804d02ee493405d84731265087627d915680d7000c03580510096006c22c821d0b2e126c05d83a925be175a035c5ed128a01ac4948523125a5464499406b871a17f403589490e3a2514515893d0096013425c828b0c3a26e4496816b1e9918762fc85fb0e861bfc49b406b928a28ac49e806b00da1ca42ff863f0bce24ca2fec5fd0c3a0e44491461d872a17f6493839b12fd179e239912e8bcb0aec02145978096006c028804d0b2d000e00180510096013400d849b0362165ebdb8f96893743dc22e90f08007014402580030aa6117a19fc02f0d9d000e00182ab0d520cfc34386ce88b3012c00d8051009e0c4683c845d20f50aae025801b0176253210ec04b00a2209400d804d2576066422e8f968007165c1c6917d11ba236c46c88430936179c2f2870925d61a84025801b00a2013c026806b00da17f400185f90c7a1cb43538915055611742028db920f20c44118899311c619fc10e42ab80a2013c02691131f3a41ec2608cf480071a84028804f009a45acb258003146a16a433f8d7d043a3e7483d832d13310876025801b00a2013c020804d019a117422c8f9720f20c448ad8133055608722fed2a30096006c035806d0bb218f42fe804b003602ec49b45fd8bfa22c422e912e8bcf0e348be88d924d2237497586a10096006c028804f0bae179c51f931d0c3a293cb2586a70bf25aec1d396ab122609dc021461d80d601b42ec863d281d179e2f39122893753ec025801b093602ec49e449b8b2e012c00d849b017625222f2c5970bda252224dc38d22fa2364934849b0bca17b602580bb0035179e2fc940e8bcb1d84477914f0a8e21da24dc38d22fa))) (q (ReplayFast.packedGroup 6 0x4e7401480270042040407b800311563c8486b93a707ee229c858813911760eac02181e92b7e412425782410a3e439c837876b0306081471a827104c107a602183f700921eb48f481e901965e9a45dd0cf11760ec2453c41f1f9e022487483a9114d22ee86d824f0cea39f475884592a9a42c4875906f26160ca45aa48b1811243a40f684dd21b6116c86e48ab882a5b8c3b5851e914f06bc86741ed828a07b4093488b849a4c2a0f6cd751f9e022487480212ba206b476140899152022204dc1ed20ae435a044c0890136222c71a4891a5f6437204dc09b030605fc380cf2121c612ac8734089a1c6026c0448e3502fe026c0c190e709563c82044c08921b613a4ae581aba6d65f32044c8911f9e022401881ab2162438c38089e12be11c060d5848f08ba5f320d5c09b075206ac8674245848a578c7ec41ab8e023b0c44881ab1f9d224620f809a8e03026cae880211fb1026e04d8e1b0136572c8028fcf03265fe4761445da16208dc22e409ba00a136427490e321b601241fd848f1e4200cc38090b1114e045c25590910136439a22ec8912091026ebe6843f21ba117404d48a7a1c64014838859921ce228e21f97cc8e031c049a38fce8e035ec42479347030d169e06780c909ef5e9c71a42239d8640148588193114213dc7e780ff2b7a438c8028043006208ec06a90d321b6278430141e9a1621f3c71a803101d6366c02180d10476088c8f490eb07ee0fec86b90e302a6169c75a824d20de412447c81e9289e16e4179930b131e4c446bc87210e01224e1968f7920dd22468588d9b046208ec11f906f212243acaf28a369117034c06390dd110b4bec761487f825e01140f0837f008605d411a8e3511f2465a43bd235114121ce79081e121624c2ca4a8d6290d305dc7e7483f81b6117476145af86a220fc08d45ad806616bc2d6977a90cb052c041485fa592222a22cc24908b1216620c8e9c90af26fc28b484d81ce020a416c251099520a620c8516904b04bc019804507f6215a3fec48f02fe32b23e8cebf0f7b1ef40d681a91cc11ef673881b31e811dbe3b7839f07362cd23b7caff07422f3a2bbc7bd21850bfe390816d06aa1dbc3a3415183de047c2bb83e102a10026022823705fe3b344a087d10f5a002482547fb9c1237ec0cc8e128ee7108c448457385ba0e146a840398a9a00e21e7c0bb079d027e2b9809e8d6f15cc2b38c448c4309b40b3837c8a0f15745f6446388d62fda216c493304e000a193c42d09621ca428a80570a0e187c0b68b0b161e1404386854f0d6e2c4c3108af9226629c42a8914f161a2334231934110960c9cbc3461f95da12c4585842d161e140430f8b110ee61fec9bf47738a9e2c3a30fcb0f0a9e10b45878773161a2bb42588b0b0a02187c3fdc8cd108636bc57c461fa2ca0de4538861f16251dce57684b1161610b45878555132e2be235bc67b085a12c458584ff0e1a0de4a8d88cd0c0e20ac4218c8f1621015e58b86a109622c2c216848509fe015c57c4507896215dc58544b1885a12c45898b0f0a9e141c2dac5652f2512c658785b509622c322dac5b52fe22c5a258d14d0a9610b48a78a710aae141c243932b240221ac42f92cd105611b425880b507962564b7f45b5885a1c242da976b161916d62da88d924d2153c9e0914f162229c430fc2d10c7d16d6666842d962a10b45898015162e2c3c2a78ce515f110b658a8015162e16d400a83a5002a2c5c587856722fa236493491010b0e1c843278f2b27822c4200ac015161d02962a68756802b0294586978d10c6234421680a5161a5e3442f91e72cea1a1c2c08015260223f430f84d50d6d00560528b0d090e270434386a923ce2be400a93fd0d9e2bb423f8758814b1fec58987fd104a1dcc58797c1014a2be45858299109a004c6e592a314bd209658791e716265f046458b0a8ffb59d458987fbaf822c2c6458b0e8c9f1dbc28885130e820a24aa1864e8b5712142d5871711551f9e904851c8fcb0994b7c47e3891e061a07dc0fb122e061a3ddc6af04651ed607d81148f633b74a1d8125266a45023d3c39900c51e762a385928f374bbc3978c148f2b210c6d7479185aa18d23c7c6a32531128628a858c8007000c2504233800608ca0fdc00303f51e360018cb6815b000c056476f80062ffa3acc003192d1106001844083e3000c0f8473380061cca1abc00306ad1d2600190348e6f000c9e7472f80063b3a237c00308dd1cae00192f689b7000c26d46238006188a084c00302110dce0018372897b000c25e46f98006367237bc0031209182e001860a8deb000c9ae46eb800644a2371c00315991b760018a508da7000c474469b8006354a058c00301611a4e00188ec8d13000c49a46798006282233ac003128d00fe001803e8cd7000c8ed4635800618d219dc003067519560018b228ca7000c6a6464f80061b4a326c0031195192e0018d448c7f000c4b4463d800634fa310c0031a2912d600184b48c3b000c68945fd800634422f6c0031a15178e00198008bbb000c68345d7800632222dec00319f1112600184488b4f000cb2245a58006332a2cbc00319810a7e001829e8b27000c654458b800629a22b5c003190d148e0018c028997000c94042e180060b8224dc00317b9120e0018b428903000c53344618006297222cc00314b10dfe00188a2868b) (q (ReplayFast.packedGroup 6 0x49f2005c3ad075604a400593a301aa479493e40d5883e03da005c129075a0eac859803f001604a408b83ad075603540d582fd16c20bf40a28b69255a46b496189c0828b070438a96870ace236446f92690f7e051483b832d017606f20a2c2b70412246c90340d5822e0bf409c800b025203a41d5814503da03547bc91e5209a009c0e68237273a3e446c087ad0f5e1f3c40594c3069e09c48d091cc81ab03549ce8021017e49b20f6d2ad235a41dc06a8215287e2e0cbde82af0ba5051609483ad075606aa005c129022e0eb41d58145007e002c0d5c96f003e0352005c327075612240e482d108c20a84244838705fa06ac82682371e2e20143d487cb00164b5a0d5c3f515e6247457881391ef20a3483b8e3d04620cbc766944908f22bbc22b90f6828b04a41d683ab216504a607483ad075604a40a2803f0356107c9ce8021020202fc1bd90631f923ae41b182ad064d06ae1d583ad025205140d541e995ee0e2453e413b8e3a04ec41b41aba73e3e020a2d1e5235a4e8c9568fb30a5104ee33a874482633d9c13e8e088253045c09482fd007d04a6194832b075a0eac09489a527462b5c8f2839b15ee50c420f8f7282530e441cd8326822f045c09483ad06523c5208bcf0d07563c8c0448117083e3bd41b183ab03b20df4a1f839b096104a61d58f22822f0eac7918ef3075a4af206ac0d51f2103de1bd82ef2739007e247801f27390356196907681a718bc3a540c7824604a424b8101133902f605a829512be485c20984608127107470c403f807e03dc044c03f01123e240498ec3018e06940988e348127036c01f8e3501a6224201fc09b012600fc9e39071017a3b0c0448f89034a21a201fc09b21c600fc79097cd095610fc87340bd8126026c0448f892876401408b90708127026c871809321b600fc79080891f1202f480281911f9e2284991804301aa5db441240bd8136438c01f8f210956439c434809321b6026c871803f1e425f340448f892eda20940d3845d0752433a049c14501123e2401f8f210136438c04997cd0956439c21f90dd080a111c71a812f1a1205dc42996091f9d024e01f809b2f9a438c79084ab21ce111c20583bf0112366c5cc8551030e4dac05e8313114204ec07d85850126138465c8f56828b026c87180891f12130486d84b9007e06aa06ac22f046a41bc7bc90488137026c0448f89200a06447e793351141026e0a980d521ba00fc790809b21ce12bc86b84151d3a147c0f4814501a6033427b41e9882a054c04497ad01ba020c1448d8c828b00fc790809b21ce12bc86b84151d3a12e40a9851f01aa43740448f8901e204bc01995f521b60fe40f4910b0f661ee40a2845c83d3035486e95f521b60fe401f8f210136439c25790d7082a054c28f80891f1207a40f6904910fe21ca0f6c41501123e2401f8f21025e00cc0228459008607b4867839b06562e4c858874121d507b61d480891f12224c85841e981aa437486d83f9007e02247c4818d01c60a2485888731126412204dc0d521ba02247c4803f1e4204bc019804502ee060c7e78e350352069c06990e9219e57d41d583a921b6010c85883f9047621cc8f4809b20921ee425c8893221505160448f89007e3c840978033008a0dfc3a0804321d60364203934a81ab03540a28fce81ab03540ba8e3503d210640758153010608ac0448f89007e3c8409780332a7a3b0cbd680c70362580c26a90cf0f3e436c1d487ab293a250444590ea83d3216406ad64d01a9051604481451f11065e47c94c4828b0694442403f807e05cc7e780891f120694a1d8ec2826305d47e74117ac9a07a206ac089114100fe0448f89200a07a401f90e301123e248028131008a03e40bd90e70b3205e471a8031019e2284b26932321ba010c2028117216252d482488f91cc500fe0448f89200a07b41118b99029e05140448f89200a04c40228d9b007e437406b80d50dca1bb426785171af20fd4207841d21ae436c8758745006e0ef40cb9049047208349fc40d584462e646cd80d5216223cc39c830a81ab00fc86e814f0112035442b807b081e436c41f88a12642062a06ac03f21ba088c5cc814f1b36035428b840f083a436c555816d107e14c206ad005007e437406b82231732053c0a280891f1204c40228d9b09aa14440c890db1f9e0fe40bc8e350a6200c40b6842f155621dc848403f84462e6405c814f028a02247c490050262366c20c851710ae133c19e90b104c2053c179816d16d600fc0218eef01aa1242111c14f028a40146cd824121ce166c86e84190a2e215c28f84cf04460cf6479830a8447053c802824121ce166c86e841910ae147c19e8e35031614c4b26816d007e088a19ec0891f1240140bc81e884c35b6407c81e8848340140448f8903db05ec0f4c1911f9d065e47994b4828b02247c49005033a43a207bc5a72009022607b9005011243a4be78197067a3f3a09dc7211e42438cbe684ab21ce04ec3f98e3f017a4dea09dd0e921b6116c21f90dc81ef123c07b90e31e4204ec0a290dd080a0224874859103da12e46848853259207a47e781752a7a38d4b018ec283d3438c790813b0972437420290e90b22342442992c90e02060caeb8e34828b051407b81811145051607b848f0e0103de0a28d9b03da137426f84d321b6012420f8fcf116210640758cdb0456) (ReplayFast.packedGroup 6 0x14dc86c8b8a885f4e8c90d430198b240fc18090ae885b3e8c83f832d2175103e0b5861c881705ec30543ed96fe2f141a18c5c87cb3cdc7d490bf1abe420a0a6c14d2e210ef6991892a86471a1c20a841d1fa1000e0a782d30cf20ef4009851506461074005865f04e614545cc8b87029e135c267858511ca1d44b11816900065c421dec14f030a0c8c20e841505a619e4343844f0d910ec601791c080d301a4804899b20190eae9de838a86ff0dfc887439d808a47e21bfc4ab27c10d2e6fb8e050332383a19ec0d901a23902195c3870ab605848d4852d10c623444de432982c2156c3ad91a9118e497429642aba25a4bec77442118e3a400a105c02f2261055e2fb95db0be104fe29a82aa82770e1401f41178b520b7424287990ae5042683a9095054e3b2206bc0131f89022604486d30d52004c6e5406585be097c34f821500ca1e04a648889034a127a044c0130d521a1c367847f1b9618cc14483b88027004c01791e68027035c00983a50031004e0448013027e002c16a80d705a2161c0608109022e04ec7c6820b0e9618a43c894a502ae04ac01495df0421082e9d691fd1cfe3fec2dd82fd1d46082a09dcc4b027504a607889ac822f0b54044800b0b0e030409495cb22a50426332808905a6035c009812905a258fc37a843f086a11f408b8ee10e9620f41f881491272042400c40498092011c83c43138dce3e1a15cc16b05710bd61c68018822f58fc4b981168573161c30e413f82520b4c06b813f022605ec00c81170f220e9433693e8827f0b4c06b82d1027d06ae05a81aa84c31d4421641db8d56076a120c3a7167508e620b85c2846b1c941f642238d124fda104c6a90571006600c83b081671d84059410986ee04220aec15d1d7104ee63b8e448253002c16a80d7011204a409d81890b0e386c55c414582c60e9209dc14f027504fe53b86291f1504ee34382d30646045c20a96e52ab104a600580890c15035e16a82890c6604a4336865f06ba0e9c06b93a322da0df437386ef0df6041437b88e5025b059c01640d782520b54144835d06aa0e9c04482d10016035c09d86330cbe199434380db025a1ce439f841514c211340be8cac825b182c096844720e20cc42bb90c681af0d741aa8665022a23cc01080bf01ad04ee005818f05aa0a2431981290cbe0d5404482d100161a1c2288415007e04b678c94591c8904a61ae873681af182c0bd8e9481130b4c044835d0dea1c8416a82d30e5602241ae86f70dce0a24b0691ad0c66407c1d38f2b05a21d646fe84b9001619b48b681df0252035c71b80a720e247341078363073a12c206bc72906621ac48628fff218e410c83290cd027e035c01a8239008e5dca094d34709ea13cc1f2858b0b09022600583b305aa0b4c395874b0c6a04b4b0f86330d861b1c35f875909721994357872900160224722874d0fee14ac75383a50f0604a41bb8653253604ec8089021095a3be209dd0991cbe143c7d38eda825340c45c740e982d61612044c2d505a61cacb1683a5271e161200cc3b300170eb400c816d003e25f40e482090252022400580e902760514111854b0c1e08d40b981691cfa0c5c18d8f1301060ba4b39896b096908d61d58234844705141d68019003e0eac9048ce6828b0eb400c801f075605dc11a413b97460e1c54c401982520064044800b075a0eac0f6820f274650c48dc966302e605d40bb813b0a960512107c22307120e1454941ed95320e245a8413b969e0e2454b412983920064044800b075a0eac168808b03da04ec0e4846100320eac9d19431237204a40b18167271a59bc01686ef0df6199c4729839041b0f9427a413ba55a46b409d838515d60e54859824120ee048c247823101de52ec791413ba55a0adc5d18b4b0c3e270434c820d175604ec37f8ba50a9e083a106d2ad138219ec38585ff2dde489ca7f889f0a960bd425d8ba12f7a2e7a0f6c00b05a2022c1d58019255a46b40e48089075a0bcc0b68209003e090409d8b99041a0e544e081ed175508365838b0303db153c5ed4145828a391c829827d14fd00660f68329015a07b419483ab2746022400583ad2cc609841068a7f29d205fc0ba801884c30ca4044800b04c20c4a194c3ad0412052c4d2431380162b5c5ad426187122a8c1d08a6e841b42cc17d904c83db07b400583ad07560834179808912de03d4120c0e921663e4483b813304620d2440287a91b023c8c0b980c11e9908360f683ab041a05cc11ad2091e9908be2a587de841b002c04481ed075a0eac15b820c844708a45a5420d9aae03dc8598f911e460fbc17e80f11b022d445a58aeb29761ebc2b3825f0462202c99b834a841305b41d683ab27464c4c46a82e70cde046c9e5874919e107b61d6801f03da107c044812900160eb41d591cd04120e6454983891695082675380199faa42cc791801901e60bf4a5d954f046241da0f6c1ed083e0224094800b075a0eac15b82d1091e08242a39782841309c410492ed0cf60de4467888f0a8107b6044812900160eb40f64209a16643fc7ea818103063c8c71e89af05fa60343d687a123c507b65d1801f070a2d420d5c68f05824d9c9bb41459e6a0bf485e41298756035207bc3990742187a00ccf232166413400c8fd48017002c247817301d20eb41d580f71e9a569c8f241178ad619e43a540f7a4f2))))) (q (q (q (ReplayFast.packedGroup 6 0xc5446e93531782326c34191f5080e070c15a83268417025c38491a107324dc45af8b510a9e159c9df93530d0611b4a53933e82df2da41508b5a82cb0c0477f41078316063c083816e80ab2a640b2829d04160dc40b280550a965fd454b4371841629bc05d81650e9e2de4773420b8aa22a5c0b280550e4a155c10c848126564bd454f886b0c9a2a84966846d04163c220b2c54f07062a4c551836914fe05b41cc84c508ca2a5c2d888db11b220ac421918124d24dfc41383bb153e1a1418a885d02b205a40b2837108921b6c36b8629136e2a82262c56315450e0e1c18a9508ca533c54b4465898a2a7c55185590a964cac5ec883311b21c24388876915422a74343876311fa0f6c211846508da54aa262caa30a962eba1c1caa3070645a454b438389a62a8a02ac055053b120454f4055853a2a5c02a8382853b1aa454a854b0aaa0e0c211850101522a74391933a80ab2a542ae829d0aa2015214ec6a9152a1c8c14e81372c3a4f0214ec72308721aa454a861909ca076426286cd10da0a7202aca9507061a1c2808729153a22f41f0851500a9134e4d188df0f16236493488db1056157c2a794cb0fba290c33b846d079610ac8af448194de159405d84812a322a5c269854f13ea5e4c0df94a089a754642698a968903546454b848109a729fc4a891b915251206a8c8a97017615942a78c9f13ea06fa151c54b06f2233c44788350cf6155c23995230546219a170c18102e6150a0efc5110a260a2404182e10902077c70c8ee083bf133c37d8ee1049a00640ef83a50cd2421a240c6fb0dca1444144851301061c842408ee10126488a170d43b09a6133c37d86e50a22144c14480830e42120c00c8d8d05c205d40bb8167074a3d2c84342e185c20e9484386690cce4a22270c1672311137e3be8b9089af15842ad8c20898715947c644bb82922982259c4851f9909862be82608963107400c802f13e21b721c1c0891541096e12d89d2860f0f7499a882e84b70794340825b07060b74409881125d64c343fa91751e0651949f78307080608ec6f8437f86fe443c9c9910c81531c5c05444ad99ee0ce224fc28d0fdd125e34780b5031606340e4800b039602f4b90922f08aa104c04181f703f256e2192c41b01d6020a130c7252d4e0982154d7070649013e33d804e82130aa4084404d89861f440268e76833f39740cc819e88f306a40d68e6688b725f42244435829e11821ecc805069d0c7e1468249086e1fbc41e86c508864d6a155c71f0be9001e003947e84bb04440c3424f825e2e4a0eac3bb0efa2b2a0b7c0f9061504de5e3816f03aa2ef409b8bb304ba5fc45e941d583aa2e940b0824f17ae2f1c2a5832b077609745e98875160211b4608973e849f07545d28871178d075612781d517ad093e09b8bb304ba093c5e94137978e04dc0b7c16f17ad04de1558bc7097209745e9898d132213f4242854f01122f5428a870d1ba608241dd92f5229e546c46688d11056210c9c3878b148612cc39887dd0b420ffc09b823f14f1082638684fd10ea082423685f90fba230439642b9870e00fa155c55d178d09765e3825d160211cc2b280bb055509765e381d517ae097427d828b0afa2ef42398d6884bb07545eb825d07462c045d282b927f60c7a15cc2b917a90c7e33d97fd16a50ae60ea8bd716022f1c23980bb05722ef42be8bb30f62140497d8ee28573464c5e3425d978e07545eb86af255a2f4412e8bd50c6e17fc58080bb0bce4bec775425d978e07545eb93fb160219ec5a997fd2a322e948dc8bbc83ab2f1c0b7c16f174a07545de854b25d22ebc97a966b17a507560b78ba50ec253ba0b7c87107322ef4bdf86a111b21e9c93483bb294e11b458083d90c8e532a06bc16f01ae080412e820102de075497782e72482035c3a98b99086a3912125c0830cd635720b7c1d501ae0b9c10086d102de0c6c0aa966482df053cb32413f85ce05bc0b6875306f64904a5e861d0ce604fc3b886fc83ab092c089831f04960b9c08d80d7040205b40ea924100060ae218fc2d501ae092c10082e70df22fac1d3866d27b2107415cc17b04bb2b945cc424b85ce05b418d831f17d60d4c0eac74903a9074612c81d08403092c100825d057110361a983510105092e173824b003219bc22d424ba5f6080412e858908f60b9c1259241195e03ac00583a9182a269408d841b049a2192125c2e70496103422dc3530de91036100825d08b62694135c1730815097610082e707464c9c12e953527b2006433795430dda19cc1a98083269e1a4c2c042018402093e3929326840311fc17382012482093c125c24b0b5d093e23c82e70402490477b845b0106103407484f0840311e4173816d0ce609b4133826b0906125c076824f0e92020c100934f02360c7c01683a701f24f6224bc2e70cd2198423c8497093e12b407583a90106357460a44ad88f21bd417385ae893f106c365449788f21bd49ec82e7292e092e0b989b304960c6a154c2a91d3e0a94756447986a6044c4d2445b85ce116c8c382e708b60c6c0aa8bde88b7053c22d8bde88bb094c6ae445b88f2116c22e93e888b710641bb845a88f34f6422ec17301ad116e0a7851f0bba145a127c24f1495065631a86d08147065405144598d5e3c7a0d7c7bd036a06dc0d78e56889b39d40d98f46887f59d49bc8e38886b) (q (ReplayFast.packedGroup 6 0xea404d80c70232036495693a90ac5036656180d8823319549ec93a909e9036600580430da2369c87b91031d22023406c8407047a022c7c880450016010c08c82c7145e38f2163c17501b63d32063c04302da1b4406383091b4e43dc8818e91011a0364203823d011624fc4a18f9102320b1a184c16d01ea1d4c9ec82e70efe1344a9e845e818f05b40a9874f255a1de43928777018e133ca1d8659061217442b84577839615841ad904e8ae32cdc8818fab03623baa2b1d43b1c3d03de07b91cc8ac31cac91b455f84a6072c23245599c2259346f642018402035c00592ef27d223540b983a9134914ce9d080ac8a5f32ac227452382da004c9878fc502a6215c3c644b38e960ee431386250392072c041447986aa0062226d1e5297a0e92210c58b27150f4ebce946a872318bc1e98b7286cf061c222818884e71604139858486af063c55a8186866b05f471b42b99dc6167476e42b184624f32141cf19007d0a067f28479089909862d484b2845301fc03b851306ad082e92e84230a66155c29786d906ce1dca0dfc4870ab632420dcd519165104fe08f85610371015e02b83eb2711015e02b8a7b027e2ac431c867b00aa4a740df873519ca153c00741bf9562254404b81bf04c204d42e3800e837f254404b854706f2003c46385c7233204d44468159037d04fe2c9816b00aa151c30e800f0b8e339409a857d15d1015e09f822905762d2458386950ffe015c105813f04520aec5a489d5160d08b61c4809683c7096434c82bb0cfa4594b4888cf26e60a0498691f5111e1c440f182830562265435c960310be185209fc13f057608a6007867d0a822274934867d299504fe583822d064e04fc0078229026a54642108b28845b2c1c1c88335160d04fe01783a300860aec09dc2b9064d04d609a8bef057204d45f785590276025a09ac1350ab22c7c3418bb9073608b4610859302d618742918547027e154c4a58c3f0e0e4efa116c22d187e423c9b8422d826a003c2ad85590d060e8c45993d8826b158c2af8c3f09ee4c9c04b8bb908d20a2c1d189ed13d24d1458f9165119e223c8fa930d071219ec12c839b0d320aec44c9691060a26543049739218e3e0c35c822d016e04d4b02455f9772157c2b1c0ad1579157e007809722ca231c8a896868abb13dc993405188d219ec0284559957a156400784690cf6153ca6588cf0aba157c2b18c330b5213b48ec8b1f03c22fbc6d483cb302a4e446104563a73207f422182948abf157c2d28c328abf02d48b884ed12b207841e58da88abb11a433d94cb119e223c15b85408ab318f455e45558016010a296c175245901be36f843d00dd14ae9a396011fb110be9899627085d147e81389c321fd14766078efc8a1f19040514501814650fc7a644ffa166544c7c844f78e4a1bbc1d1837b02d616043c244f5876a54f470f44f38dfa17349b685d489e3004cae74425942e10941934151842a1a7c0a844e5930e12d2269c4d3007e13942798acb070e0e242788bfb16fe316c3a993d927d219843348b2b0576010c1d38e9712c225f49ee44f389ca134c2a384f32d4202b2279c03f17f60e145bf84f318b613d415b8b2b0d32489c2fc8a1718a217ec3038c5718ba1c7c66c44f59f8a20e2279c03f17f60e1431e8b7e89cb00fc269854702fa139462d84f115962d1495488af05a22fec60a81e1070a17e45bf887903fa3142278c38707122fec06b8b7e89cb00fc6248827119a231c421919902f605642728bc509e22b2c1c38bfb2c42269462e83410e1e2b4a278cbc5165622345fd82e7134a4e341d391d889a7060c0c081cb0016010c2698c5b09e22b2c15d8b2a89e300fc272917123b21a3c8bb922d0ce2537c5958783074a387a272cb7f070a0e245fd80ad1595134e00581c90396060c0e0854709a611b42728c510d0a0dcc36590d925364bec93d8b2a89cb31249bf88d10f164a6c2d144d3808600fc97786d1304217e41b98acb227e3142136ce0306fa0dec334826d05de1c9a262c55b18dd12de2b28571188912b67f58fa9034a3ba20a5c14b02fe060481b85168903002c369831318d90cae2a5832a83df319c59881ef1851039e073841905110b36908829522b20b34949841b1099012e0d9804a867f1aa419f440b9af2102a238c14f0cf1119620e815501050a9e1538ee688932c9c33f8a0287070bbc0164371847a2ab2194c51d01b61f8c1a3430181b6482491642b582f232ba14ecfe7227206b477342298b8e2e62105cce50f3a2ca2104c4fd023e12b20b7c29d0452025c1508b4d0172082c0b782b50602604c99f855d04110c0614e8229012e0a845a680b90a9e1c344a9894f119a234441588430f16290c5078ad3080608fc2a784b7285d0ad604b8229053a0a845a68b5719162d4214ecb4b04522d7404b84ff08e108a604b820b02de1c945cc976d0452153c2da8b65053a154c8aa429d8452025c5cc976d0a9e16d45b2820b02de0a7433f868316c64cfcbf88b5f1ad211b41689130853b08a404b8b992eda153c2da8b65041605bc10c829c8453025cbb68b990542153c11485b516ad08a604b820b02de08a414ed7f116bd08a65cc80970542153cbb681610ab60ca49798bf3045221ac33d80b50b3e2d5c954846d05a24bba105c0970416256c4ab8b4b0e121d843f08b990a9e5a1c2b3892f277e) (ReplayFast.packedGroup 6 0x509c0c893231f9101be1d3803f00163ff406780a3038e1f0c964806f04fa410412482710f8e00c4017848f040e0e944d28f792cc64db48318023004e478475c80a7034242fa053c12b1b12434c27184eb216a1bf495285c92181028e658848f251501beac680a11f92021c016d3231d7100a6124849e80374ab48f3802d003600a41458b1d186e2edc08c97d080531c7495680291422006c01683df30720dc4183943b1c3e140458d85370a9e339a014c00b005a4824287401b80de006c014820b005a4ab450884fd21fa41f41568ee307c256cc88c406f805a01ba00dc02d003601be02e83df23360304051406785723a3200dc211041600b438e92ad0e9e01bc03380431422387ca1d83b70e7a006c0a382a50419006e39e81471422006a033c71d005200b43a792770016029c00c873d028e4d540cd806680df1d2c38e8743255a00a4105802d0eee479c1ae835b142201bc0218e1f024e020c06e80e1014e0a9483e907b0b3a3fca093c07b018101be0b686e70cd24ab40058beb007e2704111807b175a0914093814d017e008c0374245816a1272111c00b08c22f94107838f014d049e01f800b175a05340378027024e09020a6c445029a029a108c029041600b438e87770cd2479c95696572b660fcc1f894a505d600ac03f874b0dce554c70f8bad00162fac0538ae5007e01bc4e0814d86c60cd2014c02d0e3a1ddc32c91e7255a1d3c0a68c6704220fcc1f894a505d60e44014816d18be151c5c1848506f223348d58bc884234ab40a6820b044608448784223805a4ab48f3814d18ce0a2c10580bb042243f476584c1024a3e42108c39b17910536016871d255a1d3c1118547029a5294014414da55a479c1ef85530e3a1ddc3488223029a0844122874f090a0f8434e8c99224212ac16c873d1e5a03f437e42458e3a1d3c27788370e9658b43b58e3927ce0f842428f63095212ac8848f2d131e132a108c14d07be154c27d84850d3905361118547005a1c743bb866707be154c8f392ad0e9e17e41f08029029a13ec1458211216a1d14770919b02da15342d58c3b170a311417b94a30a8605e479642118cce19642a3919b1be630ecb05414d8bf2151c38e8743203e1d2c108911902da15342558f2d029a150c7378c4480530fcc8fe955722ba00a43a5830b06fd088e105802d255a088c87f82450bf20f8488e95b307e647f4773802b0e960ab4aa99080848b44eca5283e12239088e8f38485044617e412282f909f602a42a88c4485f31c5c38e91e704221d0c630816d05f22e1416d8bca848b00b411185f9090a0f7c2a9828b0cf617ec10895230aa23102111c71d07be479c3a788c30cb62204934937f19320de416c8c4518c214d43b5420b805a4ab4105828b04462cbc33d8245118622049348757005a082c145871d04461ddc32c92ad165e0914461888124d20f7c2a983e1110e1a4433d8883113e1ad423683dd294a43c442787170a8e528c06d848519323b5c266833325550f761089121165a52e445e42458bf217ec1088b2c8447322c105420da66243c2105c71d07be479c9568b31167e08341058327023a088a106cb270892152c59c80a90cb61bfc9b7420b8e3a479c9568b3f16620f7c2a984fd090a16ac34e82dd0bf23364579402d841a082c01697bd060e50ec7a6817719ce153c3aa420d88f2082c38e8777255a00649d48307007e50ec163800b1c3e48b4244420b807e08343a7871d07be1364640816d005a5ef4105848f23ce4ab400c824506ba30ac09180210186387c005909d030d082e33d832720520e141bc8af115de082c463420d8e9e1c741ef84d919021bfc0b6802d2f7a154c8f3803f07020e141068af287032fdc15f8c08841b097c1c28b8d14aa2dea016c3df005a136438e87770cd2479c9568c2b0a560e02016c02d1d0a50c2016c71d0eee19a43a7943503964e949d1801922da245c0b3828900921bec106802c86e3544c2a2433d88824a5a04ac095017d0cde1cf839b14f90c2699a8328855725e406180c10042543214fd2611669028e1ee95c101450a467fe9023239640b20a9ce9b0775052e35b84c518b5017602480f70a2a017474e841d1dc24e2c2c0409b864e2c742b68b2680bb145400280890e3a054c3ba85171fea105429740058296145407b8049000a060c4f88e9d053e1054770853f0b0612fc86a40058136002c02185150e5203dc0a5804910b23a741fa841d082a4e9c00290b721823f24717823d0d660172002c043067a08ec14882fd02720d3c40288090f5247a400292d68523010c77a8f3100ba37fa127c54f1f4907ee5528385150503de0bb817501ed04664f8822681ef40dc74e40eb8092054c0fd8f8a818f440477481b11f5101260a98049083203ac144904f0105012606380490a2903d62c184bf1f75012604d830902a6002c02180c70296157c1d483410e521cfc1aa835b0396020c23a83f5082a4e9c07b82ab0232012406d876d067a03d427f91031d223c8c8d890f1025e176c1b84119a87e010c36883411c3e0464127928326320cdc5848aff101e2bea07bcf7923de0a4490893a30b0e473407b8f190ace4402184c0c705160ea4956855f00161b44a1d91fd049f50fc9d4808b1c3e2cfc6388b1c823313fc87b91031e46011412740d9963a16ac59f40c78aee0d540b6800b0abe))) (q (ReplayFast.packedGroup 6 0x21601895ec80bf002c80e8e131d1a4e6c018802d1e4e180a029c04500020924016803f074e002c076963f05ae40b411f81291df6000c8119333081247b201ac3f5080a101c1ff80831f423d7c7c9814f0b9618b2014c035000200b41d3802901b6014c02f8f7902ba021496e805a810b03240cc832100164be47b98f9d046202142cd8a5b1f4902167ce94fb0b721abc0e38f770f8a3e4c41885cb1f56101c3098e3f2629017e06d8001005200d4016803f00a6017c0be8179010a58fc02d84430dc260ba042c00b229253ec8d783bd220a4aec960859b05fa0ac202fc00b1241016eb1f831e80a7004c1d3800b256a3c4c001818502262e6439b8ae4806b002c00083a71ec2008406d90a7000200a4016803f074e002c77d938501e226b411f8231205a3fcc30c91ae804340cc9294001805a00fc01783a70016040c0108d391fde0bec11b808500b6017c0008e13006a3bec04780531ec203c4a5d92530486076411381e70fde1a9c80e843b07fe404a047c00b00420e9c017802d0206021402d805f0002384c811840508024074221901280a700b40058021074e00d40178103010a016c02f80011c2603941fa81492b6a020c08c8251203a101c8164035801600841d3802f005a040c042805b00be0004709803502f2036c7538920806b002c01083a7005e00b4081808500b6017c0008e1301ca0fd408d82e92d1e00d492980a3022609440414035801600841d3802f005a040c042805b00be000470980e500a60fd401f8fef05f600d4ae5814301060944816829107fa137480a40019fde08dc01f82fb04fa00044028349069e1ca406e836123421cd2042c00b00420e9c042811b062e0ba4b47808f091e494a047c00b00420e9c042811b05d25a3c7f980470df60c5cb91802d1fde08dc01f82fb006a040c02a811304fa384c07280a304a215ac519882d01064074047841d1d1a408c06689fc81470084005803f074e040c08d82e7062e3fbc02a82e92d1e3fcca6c802d046e0bec017838d205a33640518349091e4be2051c1cf100620143e987cb0436085c374869f1756018c5f14085805a002c01083a7010a03741b0806e810b021401f800b00423fbc13e8e13005a0bec69c8103005e0e9c06d8e8d019a40741d2812b03ce494c05b8aea810b00bc1d2800b00423fbc01f827d1c2600b411b8103005e0adc06d83211d1a02142c980a3017607a2051c03f1fde0bec13a823704fa384c04290270a9a03bc5a7408582fa06147de883b1df50086081802d007e00bc1c6813d004200d417d8237029a029c0428159264601bc0b5836102620c8413f80a31ea247ac39481452dd20fb20a2c02d007e008417d8103029a029c042806f06c204f411b9323064200d41c6802f02b205ac09880a323d63d4413f85670a9e506a098ca9114fe0e2c542871510324f5cae640a380de008401f827f04fa0214051802d05f6029c0a68237027a040c017838d02d60514394820b03a21c3c09891e507da073410681c70f861f2c3be81ea841b14342a5855b0eae546c46884071c9d082e5ad8b4f279a1c24bcb4145805e0514991802d027a00fc0058097069e004c40288071d2e1ea43e28123038e44143fd8d8102fa093a0e8cfb5005a00fc01082fb014e02140b5802f2646040c1c6800b056e1ca409881e907da07445cb820b0422083426f4211807e00bc0f482b717361a642a69226841b084c30c8e1b1ebd082e2fc86110c1a2e6c5c8885b0dbe581a0e8c60503a104c6042816b28ce04c2042c02f089a0212098c03f004209d401682fb014e0adc077c9eb15dd028e016803f00420bec0538103074e002c24780a3010a4c8c0bc92c10ff609f463a8a7f0f9a180c0ae40a3891e00b401f82fb005e002c8f2844d074a0734991817906c21fec13e838b17ea028a053c3a702360b9c0374085805e0e9c1d289ab010a002c0538187091e2482053c02d007e008417d8085005e0e943a98237027a040c00585d7014e39e4490848f0256062477a8fdf088e04c47eb80ef138e560a053c0850016248401783a5005a00fc01082fb0206175c0428753029a08dc005812b0416029c9e68b8916ea4c6c1979370841722a494d8c92826300bc005812323e23a5c00980bf8b0a247a053c19300cd021601783a506c20534016803f0042002c06f80db017e0214053827d1c16061c0c8848f02610536904814c83cf10dc12181d9107a1fba0a6c00b2736040c8a480c9198a00bc1d2812b124205f422183bd02f23b4c2579104825710dc247811906ee3bdc41e8e968233002c1b340018f964b2417d827d00020282010c103005e0e9401092091d32046400580d7002600b401f848f1e020bf404b812b2b6a5db4828412b82563a62010ce97029a3a6406f9323017e3efc010819102463d9a0a6c1991ece3bdc095c1931f7d049e7ee80968207040c037411983323d9a081c2672465037601f8fef05f60e2c40d87cd0146513c0e6968f1fe5029e17d838b103620743e687a1289e028471040a385f608dc0f3406f805e0e92016c3a700de38bc0058ffd014600b406d8eb903263f24ae083a72172002c051806f1c5e05f485e848f09563c52037c3a700163ff4017806f014600b44548e292172166485e92fb1d72064c8688fc8805b3ff485f8103034200b2037c3a7001601bc051cf811ffa) (q (ReplayFast.packedGroup 6 0x15346228547180201bc35e8c2880df016c1c68bcb05be538c56880b50d1e1534622842b0a8e00049168b310c7e0d14630815904c20b0a02fc3552c5a0b847e1405b8a9a3114215854700b6300402f8ad1070e604c4639151233201bc63789a318520db469e406f80362e6202fcb9900de153462298150856151c9bb841300b630045988087070a2e142d283c100be45ca043c42b00b63004042c821179501be00d8c6e80cf10ac9bb98150826550c144801880bf0564a83808a80b705ac25e405383ca045a023c68f1bf2489422a404595be2704019c3a3003500b628886dc8053098446d4021818637440128156802711ac25b4011808a0b4400982d50002002c5cc8019004200440198ae50b1e103497d82730b2600b2008c0210016004c0228551005211f413980108053154405f40218002002c00c801317321a1c16a80210052165c32f8033082a1544228827302fa1f9a022c2d100260004005874f1e120ec42ae963716f22e6400c86df0a2a226c6d0803b0aa23a242459124807700c401f403588b629da019c47d06462b92018cb9929420e1c039402d807e47342f091250a3d00a6000800b0e660eca010c2d305aa0004232801880230004005830905a60b5400c803b048100364d283a4800f08b409340038b2605ac08e861c800348240008003206600b401f802f074e002c190800d0052001c1d28021011a56d41439442800f002c0018001005e0e9c003848f074a269400894bd1e1e061a008c031001600bc1d2816b253640aa003c00b007e00b40009033064200341d3813d0192064c0d0800700660044118931b00620f12019cfe3226a00c601780e90749001e0018031000e123c7994031801600b40018001206600341d3823f04623c341e290852b96050c274856b0621001e00681a103260324016813d00060004190802f074e001c77a8f3701fe01bc4d28e1b21a612e479683fb0066071c97092d100620d0c05d8918806716648688f3480631f143e388072b4a0d344ee8f290e523ce471182d1291100a63a987511a72359c09e80c9032606841188d1b1bca03fc0b895c10122375c65280110062338cae5817b09d237746de85991d0d00860a491f121160082008c2fd0022142c2828490802300cc18e92e0801b00b4000800300163a340068cc5049200fc01783a70052123c1d282071caa269417e96630022009c8f88ee280534e6c02d91488043009cb31401180660c848e58eeb0b9617aa006c02d00163a3409e832100060004124803f04e20b3c146939b1bf63de47508231001a3b5c7978ee3091e395417e8ecd290e142c1ec400d805a00047bc8ea104620a346fd800b27360b441388e8d027a00fc0038e5505fa521c40283211d9a0d3c1fe83f70e523baca448ed2800f123c001c001049200b401f83a70016000c13882cf051a00a400681992412001c9cd87fb1ebe3de411f8031008a4be4960815d025244140088ed700423b8c204905c8043053c23a401180624e0c3ec879f18fd001e014800d0332002c00182cf1572000414682d104e200b497c803f005e0e9c904939b12421fec7bc92c102ba08c40949105008e00447718ed7046200c402283fb0982075c8e18006801b002c00182cf157200a4000828d05a209c401692f9049200fc01783a70042384c904803127362484746808701421e7c41187ab0f6e360477d8035205a011c811805302420034008901507f627841f182310bb246bc7f940118d5a0a1c147801080a734e425c935508220b248e88a24808f107421a4035808a08fc79393eb203a11c4811402980163d840008003051a3824067803105a209c401692f9007e00bc90483211cd6021c050879f0f464b2440f87c3038e00a40e98f73046200d2014c00b0002000c14782cf157248244908287005e00a4008c0110b0900a6005802d25f23d840008003051a38240678271241239ac04380a125921f0c0e387a3103e1e7c190803105a200fc0178029006b470c1fa8461074a0d847f88ef3029e2f942184029847e08c47d585e91ee5000e904802d0006014c7b98231008e002c7b080291c12033c01892f91cd618ec01783a5001624844e780031ec200a470480cf005a4be40008249074e0ddc03392c90f86071c04292bb006a166c23b82d500bd0216682824901da58fc16b8fab0d8210cc2018f9280cf000c73580292c06382202fc11d1f49014e7bc8000800700047bc802d000608c400592c1005a000c118823f210a359c000824901be0b5c3d286bf12c1000e029800b005a000402f88c900060cb40c892c126463f02001c02d0002017c95a82f3074e3c4c02982490332019c00182d680cf002c06280df01da4f34490808f2575017e02980450052002c01692f90002092401f805f1d2e2eb416b8e31018a03b4033812903321fec49092bb220a00c404281c7011f166c0864085a5f21f143e38f272bfa3d7c2e58ed280cf0cb47bc92c080bf002c016800105aa000c1968f7901824b02001c053008a00a4005802d25f200fc094805f273602149e681990ff6441401880030f263b8c03384092c7e3d7a042c03f0712015202fc2d50181014e014800b005a4be400083a7004248240058001005a014c1188f791fe5014e0058e1300624e6c029901d1d1a021c022800100be40b404283f907fe405480983bf28f9) (ReplayFast.packedGroup 6 0x211490140038322000ca0041e78efe160a0ecc0b506ad075eaba849683a314842a5858522710056357801481231abc04840478d5e011a001c5230005073e10080028023004400141c78d5e21f20dec2cd000501463578050837312040014085810a000a0dac33f0005035e06b8002833f1e6c00141998872000a043c087000506560ca800283230bfc00140898112000a0c2c64f000505ee3578fae82c74ed40014161a1b2000a0afd2ef00050576357918a82b7188c0014157a382000a0a8c4f10005053e1b98002829b56b4001414b8dea000a0a4d155000505163578ff482871abc76f413d8d5e3a5a098c6d3000504b6b658002807b00f4001412b8d5e17ca094cc150005049e6e5800282431abc697411fadfe000a08ed2c50005046e3258002823318f4001410d8bda000a081d66b000503fe4b2800281e359d400140ef9e12000a076cf2b00050396378800281bf4c0400140dd915e000a06cc6af237d033e3148002819b1aa400140c98d4e000a062c687000502fe3428002816f11fc00140a788fa000a051c6cf000502863658002811f1b44001404f8aba0052019c33700a900561d1808f09ee000c05085d70b020884001808f0142028c01983a30b0206e400a8697009e5464592404f88e643e42ff854b009e02b4539838915dd028e0198b9881430e8c019869b0ef6056481480a10c2e2c82050c7f103720de4463925d21f25cfc592409b85da0e0a048c6670cb2473c71f8f4b29525b92047c3a3286a00649d19347266a1e1c1208e1e811b0ea402e8746811705cc205404b836a012a043c41906450216008930080cb0aac76a405b80fa109a022c4f31c4900260998008802b4e8cb3e826d07d20052017c68b03ea139200ac1630259004e23c80011f89000e01780150026000c022806508f630f40af815b05e6298c1b0805b0a9e2f846d68339023e0234104835519da042c2d6805d1d1d019600a8013000601140b097a518b5011601780150006004c02d854f17c2538457380452782169463c40458026005400188c7233222345a3402f802a004c5cd80150026016c2a78003302e2d1a00ac00300b6153c2b3839906d221c418a808b0e2a0b7ca23919d0c86121445a8159002a2deca668b6e802b016c04580030ace153c1cc8315288e190c45a81590e2a0b7c8ce848529c221c400a85a5158e533455d40158cfe30c4a668c4c8007022c02d8013005e153c00a84692eda000c60b92ed288e4c2464d86830cfe2d942fc9743155d00be235814a8007004c9ff802f00060112017c01308d2000c02d8c5b2a524d040e08086802b004c00a802f0296011462d806500260212016c7210dfe00643a39267000200b2042c0ad01090196009805b0296011462d854f06aa588402c810b1ef201945738683011a30f445985dc811b0a64159920280cb123c173918909c205ec0f885830859011602d854f0e2a0e7ca23976b0d0619fc5638533189900be00180158026016c2a78c1725da159c38a976b277e2fdc341867f155e3024119842516662b7a009c05b002611a400d838d00020e8c045802f2f82011400a8bed0a0e02ec24282990e36047c0a8884910a227043e082e5037a30240e086f31f8a2d92022c05b00360e34022871d0a9e2c748bd8b6f06aa336425893fa808b153c14c8339109219149c0402f802611a400d808b07460e3402d854f005e026c022825f037e45ec60f8b7b0672047c23d8d00808b016c2a78bed0a0e2fdc27e8299109248ec420929124061944085827905b2461c9db402f802611a400d808b0746016c2b2802f002a02ec00d83a317ee5d2443091f5002a1a941c683812f6a0b94324927f008900be00d838d00b6153c0178065164e605c5bd406580b600e41578af2805f006c000838d0e3a016c1aa8cd927f63f142fc824709f6070411a9295164e01946294013811e0234be080910026016cbb6874f0a9e2fdca94932b038221ac2cf846d07020f4cbda8ca109461a2c341810b07962abc9cc80b516ca061c22789590ad24a5c17e86e3005e09040cf40918026016c2ad8463011f0a84045408d80b61594009808b00b65db42a7870f054227244e28bed0532047c424884b108e1464934886d116e070c0e2875b229e167cb6e8a0f1b5e3c9c40d838a80275db439483610026022c0468515011e04742c98580811f13dc1d187f12eee43ec1cd80d905b62bca046c4f706c2004c045808f07460884001808d24ad023e1d184f70442016cbb6854f0afa02345bd8daf117202b49349436811b016c4cb97b5015a1a0c5464087868201ba01cc16100720e1416e86490c8e0dbc40b96d2810b2b9c34197b480df0ee4000801880b702340438b31010a01bc600805b17322f2c16f838f011e15f461481ef090a5d44172838518c22e142d4821d2805023e6008b3117960e3c16f826315a202ec2a894a725f63b92046c553010e48a43e44087896e31145e5848700de3004598825f00b63852042cc6f00de30045cc8085170a2cc41cb808724ea0b6437d8bcb0e2a541c92a815927163112043c06f18021f6c56886a304be0e5c02d81e103fa31842d4867f26fe36a446788c70796225c92e9151233260543c79789188a1b54293408580de30041c2808480df175c6228b9900de00cc637406f9796016c38a856e80b7153462285d700b6)))) (q (q (ReplayFast.packedGroup 6 0x5d4a5187748127005c1458551294e59c424c86ed0df61b9400a874300ea05d40bc858d01261ac418d8f188127386c10d40758856114c11c844a8057036c103400d801201bc006934700d5003681581871fd6036c6494009809a00041d480e9001a010c01f802b083e54f40ba8173041201d477490bf1c923ea479b90550196002203ac02b02d6013c94d402b809a00fc0008043001a03a410983a9009e187403a802b01b6024c13b90551f7e06b474c409380ea03a4026803f001a0ea41b080931fd642fc79b901b027203cc1d5409381d2013c30e929a80570004021818d144e21ec01597ca80eb03a40e5861d009e123c060929b09590036074840f001a123c0748213009a00040e58173030201d417381cf012a0a0495c804280eb01340068173297a123c074821300024b540ff808100ea05740d44075809a00340b994bd042607fc04092d5040a06040e5817f0002023c0968129018256bc9208d3107aa026a006c0e9081e01341d4804f01d20004006817703064a6c43d402b8ace156c269400d809a00fc00080430752013c7bc80e9001a00ac20f929b07c900ae0c680db042e0a72006c04d075200040278753005652f4006874b06263b84002851124821c84a22866904ce1dac10280752bea17bc4f282550db901d6026802b075200341899241009e0004094861d253601d2006c02b009a0ea40e581c9001a0b9cb10845d00b21774125969d00ba034a006c00d0056024c0e581c9009a0ea40dc800123b2187402780e1091e03dc02e80d509de025207bc7530e42136c39d87b481c3063402180db25720a7206ac4c3287e12b2006c02b0126072c0e4804d075206e400091d90c3a52f4019804f0302060c006804325aa151c06a86ff0c621a2c2f140938056024c2a882c481ab289c02a892f03a9024e02785848057107c0268375075200040278753005605ac0bb81cb039205cc0ba800d0b0a024c09881950e963b8409684192b5e03dc42b91070df9024e2c2929b23b201d496a8895196a0154a62842c80eb1d2c0a28fba805705cc06a8fb5009a0ea4027800d039a00aca9e841f000205ac0bb81cb039205d414a80e101ee144442b80930e5600b410f807503be4b9a03ac0ff073a0a5c03a8133025a0532099c165144e414c85e83ef2276180454540ffa05253147a585e5024d03862598a1081ab01341d481cd005654f420f87290002074c0bb817501c203540b5804d000240a48ec85e52989035602180d501fe38b475990610fda42ba06ace0701aa3e1207fc23b026603fc78583e720d503fe15387d681c305d40e481cb02ee01341d4841f000204c40ca874b025a3b8420c80f70e4200b497395ae81ab399c3f68f6e809b013406a8019268e4c8c12040d58066013410983b502ea38f4021803f04f605ac0bb94c521fd013607080d50c42574402680e9809e16fa070c37d0ce60dec17786fb0c42026c19480e101d2061c06d8cad21a6111c1e440e986fa123c9be8cac81c3062c0c480db0ff900ce070838d006600441da4033871a0384074916327b20dec177804f071a00cc10883891e7e048c7ec80fe81d34cd4070838d01d23bdc9a383af042604f400840e9809e0e3407080e90095038617a800b071a013c06a82c70aaa00fc310842f2ba200cc13d80e081ff04f41d740f1a39a00fa063c0c71eea3b2c0d98f9081c337ec0d88e08816f572c922409980a25db45cc854f0b6901ae4e793351df90146007801500a20fac5fc40518cf60f342a780510aca11cc5058a070cf60e141c38097159207ac4139793119e23442828509111e1e2c5bb85a30bf2071450b85b3189e0e5412f80bb00d61fa462a40518aca11cc34b867b0eba0144659857b119e231c0e181c5111e46645bb840901324cf456440999416281c13885b325fa2f0a03dc0992e050076008808e802f00fc03d838d009e0044078801702b215f40cc82570cc204a40af85f9083600740e0817302ea072c0e4832502b6046c12683d1027d007600b80f1266a02242be8e1b009e087408d801c80f700440668019076a067c07f401d80625eea00bc01701de1bb49c5401781e215f402780890e9e004406680c50146049c97d807b016e066400e877101c21c140e4811b0aa2052c00b824d03ba05bc3da821702c903860e4814e80f7501c490401d81e215f4a89807b003a248203dd43b01e2036c0448b9900220874066874f018201ec03c96c101c2058c5728723030e097429a830a841b5f547d08fe328760694771419f875a067a078c0f102921bb41e1404b80960832078c21d01e22e641108227044508b62db80311ff5089e0bb851d1c89088e0a486ed2651088670d80cd2f5d087606697af0112145209fcf19041e08743df813f11f207ea10ec815110e0b8c40683268437063c06d8ffa842f153c5cc41af8e42077c27c41a3a5f606d2025c1a3009506862458f048097012c73081a11ea901360d7804c841b083442a41f383e612d20d4cfbb15ba06a49414213815a099c46a800123b1084656b8b5b07362bda106c90f2671082e6028bcf057a2b52104c27704f632d451681b31c0107c66f091b703e1081e24782b484033cc404741f1aa4e3d4a0dbd22d052a2f3410141a38096068c0db8e5883df09346da40638d2a018c02a892f0a9e29d20f5c67b0a82129c44e4191904e) (q (ReplayFast.packedGroup 6 0x7d4012802f0842535c249801c805f2b045dd87ff17e100ae002803900620d544be800302da1d4c01982e700b207d401d802b0a8e00bc22d85cf0582110c97d8167013900ee273803b1fc100e601180388077134400e4039800a2b545e780390002013460282df0662538a01cc0050006010c0028df480630d5401881c900dd00c6317863106aa00b604181cb00dd00ae33d8ce524962f22011c35503fa285c6bd83170c5e044c0418461015d00860018b98802f1eec78c4015a33215ca002c005002a02245cc4015800a02240278005002a1c940108565004600ac0628005002e5db42a780ef036a05bc3af846d302e167c5d0879510d900ae2b28005005603ba011c725004600142a780c5000a03bc0088565019a06d4050846d083600b42d181c1021a01ba016c42310de21ac41a923b27664834193402b800a5db410c8d690cee11b40da40238e4a001406680172eda031400880ef034606d43af80a701760434771904f0db9008600a87250042153c0118005002e03bc5e1838d16525384564917b0232025a011c021065600e404b8005023218e40df805480430014066801717f2155c9428861106a004419393b308da006e06280a2802b001400b854f002a04d400d8bf900e602a44e087230b02052200dc005002e005426b8581026a00142a7801b012e0e1416e814902ae1c1c1c68485233d006e0028515226a046401d4015800a005c2c085650a2a5db489a401384c22042002c03f0046004c23d8c9f000a2e6400a800b287615942569379018e010c78e83a902e615941f240158046004c23d8005002a273c06d9335030d005600d8013004611ec64f828b000a00540108caf045a0904b7b40218042008c0098c9f08f60014016401b8026008c23d8c9f000a006c010802b005b4824060933525f604ac5da402b816e085c7bf40218046004c23d8c9f0516001400a86ab0e461fc4000802b004208b409082948037008c009800506361bec64f98310131004ebe08023000a1c940b6874f01324fec98f835504523364009896726f200b421f80eb035e06040484005800a00c400d8098806300142c087710002008c0b6874f0062136426a84cf03b602647e2835519b214440e5943b01d600b40f7818102e605fc79e8197124900c69fd8098800b008c00a874f00ea15f40308c9f173200143b88031224e0f3c3d8403188f64bec2a880510062017405a810700dd014622c8d6f041a5eec0b481730752025402e8034800b008c2be8c9f08f6018403a801500a201e401880051ade05740bd943b083639cc4f3817502e6089483e85551dc61fb47214005a1e600140584079a94e017622b815c80a301bc011857d193e2e6423d8061002a014401881a1114a14dcb268ae480a3008c2be847b0e9e02d4028937d06021a3c2b44051995a090429b96f7031d008e02e87bb00ba02d4011858100ba026400d931f000248b2011c05d016a01ec239805d0e4a00543a7807900a2006c000922d052a48bc0118d6f08b201c48de802d02ba034a03cc7290131008e720874f052a48bc0218f7920f61fb476e80c301824df40118079036d01ee02e8b990036000406a8295245e48b439280150e9e01ec03b81cb00de034e246843d0f6a034a03dc05d1732006c00080d5052a48b498f922f002a2424394874f018245c4246807b01c201bc016818102ee01c41158d6f049a0a4c3a58add1c960804b7183bf09b228c4aea8da325061e7c0d2812f23863b741f384071d6d03861ad856101964b6203dc015092e011c03d40d5816a017600a8f1900ba0054a8c97c10fbd017600a805d041e171c00a8f18816708bc78c405d83f60e241c38b5c808b0114043401d80ba0072043c05d00dd007600e806e809307c49918f3e803b055441480450a360072022c51502aa20a414580490a361ce439f80450ea6051c026800123764a0c8b0819d06ea05ac0f38fba808b0d541ad873f0e72055404388290092146c6f984150166154405a868f12b2197407d84512a8a0f1c02240b39be610540aa83550e7e1ce404388290a8e0a2c024851b0aa246f47ad80d50cba1ed40c38159007e473405992630fbd03562a8828b02fa03d439f873905160124000857f097e0d1c6f284ba810f0a2c28a835501aa021c6f99037016a03c206ac51506aa0a2c024851b015a175c29880e7028603d2043c6950a2a0d6c0aa80490a36466c6f9808708ea105420c96e5170e5d742a992f1094e2362014c0292d11021e28d8515233637cc39c8419206e021c05a828b19b2071c01f8f190b2603d2069c68f03b1032e39086ff005a1d0c317828881633e6470d943f024a3f6c80b81931db100160cd81a70362405c7ed953d1db1000e0088fc5000604c400293588137240413d82771c2d02566b7832481274e54624408da51e16c44e04075af82024c04a85390a6a026c03a808d055101d62368093012a14d424c86e50dda005c145809b17321d0c03a842b002a05fc0588c1909924fec78c40b188da024c04a853509321b9437680170516026c5cc874300ea038c20b80b0811b2e6429a85390dda1b9400b828b011a03f40c4409b88e6005a04ac01708e6005c23694a7012a4e2c0b9828b002a2e647e18282812b154423694a7002e0a2c5728b99002a01bc358803e812760c423686ed2ce215440498b990942) (ReplayFast.packedGroup 6 0x304a1d80770bbd005e00280bb001e21742a88016802b0014009800f14fa2c2416d80150a520c9c1d2838514d62cac865858700424a7c469960f263a004431f8b3c80435e941b54015800a02b453e4013801e0da40098015064e02b42eb8a72802b00140078369002600548a588d924d2009401087530bae161400480bb005200acb5880db01821b9c377818700ee1ed2015c009195e123c0064029a66a3ba2010c005001e0e7c1b48021154d009600280ad074a00941bc8005016a004408f80dd26fa3de408485c5063100962a7800e802b00140078055002a0e840568ba100430e9442e85510176005e99a854f1d8d004e0078369002600541d086a32e55005602a80ad064d004e2a5809e801f003c3be8024801f0014009800f17e22eec00a8b21189200ccb4488dd23ea013400091d928422b0200ac005002631240078bf116421a8c5dd87150066009433f8103158200546c78b74802b0014010400f800a004c00b80151892003c6688ac0801f0014009801506c2005c017800f18920e4c590890716ea000c497854703ad005e0028015002e1c541b083311905005e0028025166a097c52a4015800a004c5cc8bbb179e153400a8baf0005005600280250cfe004c5dd8bcf16a20e144c14013800a009400b8039002600a400a8bcf17621c4c0294015800a0094009802903ca00e400b802b185a0054292402b804a004c01481e5002e1c6c08b4029800a00ec00b836100260bcc78c8ad510420152009c005173200ec01c801706c20094009800300562b5402a917900522ada015c0051732004c0018025007600e400b83610b720e1c01e8bcf1762409438988c722a200aa01ec005002e0e1c0128039007a09849a1403d919a604a009c005007600e400b802516a22e245b68a870026149201dc551000a00e408d804500762e641aa897d0b7a017c305403b8f76046a01ccb99002e0d8401c80050aa20e940334039800a005c1b083310172009401c803d007626245a8805504b6611201dc01706c200e478c803a807b00140128b8915aa079400a94ea807700141b08821041500e6002801706c20cc45cc8721092605b4001833b193a0b6410594e300aa1c5467285470a8614f40ac85530a06018a00bc017173100c60028586802f175c0028c05174600c417980390662005ca5b4039800a2e8c60280c50236021455489c111ae0c9a018c00516c2000c1aa8ba3180a00942dc855100622aa401c8001001600ec0f086eb00b60c5c0b48ef702f20cc4024827d23c20d2a01dc005004a30145d1800306aa00c455485b9007500e60028025180a2e8c5b0800306aa00c455485b9007200ee01d88c9000a3014001869502da2e8c38a80250ea216a41988ce50cc652dc46e88db25d625c42e085f90bf612a425289c11e0e22b438f85f517ce0b64268874280771c542d4927505b2339433188dd11b64bac45684a50b8100e6002855100061a541aa80250e520784375831702f205cc19885590cc652dc46e827704fa026c4b88deb1c1900c638a867f302a529c2fe83cb08da154c331804111ba0adc975806d09d900960128b98805f00140498bf0804b009401780310cf600e401d804f00a2186c729802b11b249a405287bb007a2dd2015c695243e1d942ba802a80a300e46bd8051059e1cac06540518e42013c01c868d00a2016414d867104ca09a49be84830ed60bc408081051e99016605a803880a300141d2804f815a00e201ece1d0cf600f45d186bb17e2270405293fd119900f648383852c1e2f245dd8d970e0500ee01c80310f7600e4018867b009e00145c480ad180a1dbc14f4039800a00c401d803917122b541c4803d00662cd42eb804f1d36233c98691f5060a5ce40f096df18d500f6002803917122b540188c05007a53ac94f84c6809f00149a4403d800a0cc201cc005007600c401c8f19066252da01cc03b006200ccb4488d924d200e45438af104b20aec4f54039a2ca00e41bc403b800a00c43948bcf00aa07b45a8803b0066078c57f403b800a00c45e786950f4e2e8a01cc5470b265312018c005002202fc0a8803d019e039406f86911ef207840478e3f0ede110c91680310076151c02c8039009e2e2201cc01101be00e402886830e2a004406f838900c2309c58d8259042a1e243f5941108462f9c2c98c1a80c30b6c95988db0fea0c0c1a0805d810e1d2a02cc0050ede004457f8bcf00aa07b45d88b510ece15d45d1859325f60584728403b800a1dbc01d8bcf00aa2ec432b8b508077001401d8b8900a32384578403b800a00ec027cc2d15aa2cd463583e107120854834403b80723a6c46391512a5d00e65678a75050a2ada018c011019e023c37f872101da1d14289835b029500be0028025026e00bc6328b810062241c5fe4031800a00446328b2d018a040c06f83bb11ae317a017c005006231945c094b7120e0e245fe80ad07750096002816d0006009463281370e2a00bc3908031125e151c2a68c4112da164c69e89b505b22ff40ac85530a062cb2018c00518ca00cc1c98bfc805f00146328355000630943ea8485188200bc00e8ce52eb6535c2a3918704d614fa017cc2500de072c0028c6503820724639846f073e00242bc8c5f296e2ff41b2940480572f9c1c98bb0804b0014015800300721a54018802306aa0cc463d975908b6))) (q (q (ReplayFast.packedGroup 5 0x42c0c840359056002c007835514ae25f405a868f058211441e58a42802b002c1aa867b00620c5c8c381e12eb617e443c86b50d320052019c00f097219ec0188757119a212c00e80ad00b600f427e8299009e431a018c67b001e532c4639151134e00b61d0803307320c9a005c00f005a1164018803b00a6011c0e5800b001205740a2809501b2010c1fa9135227a019411e8035007e0ea401b8e4901b605d48d2403781a209ec2848f24806b05742099111006e002c0218459012a44f411e81cb01b201940a2913507ea42fc0a080351c92015c7f58173265900d622c80951ade060c05a817f015644e401f80350165015e0688c68808f01bc0168d6f08b20d7c0188053007640ac0168459001e311c2c78445182614ec12e8fd8806300b43a885d700be5934018804700ae01b40b6889b04820162036c057005a35bc22c835e80af00c403740478aa2003c623858e80631544016814500be05cc0ae841306fd00b60078473001e00b42a8805f008e00c45c34047a94e15440e481cb001654f40ba8043007e3b742ca844b1c821fb413d907b07763ad4897860700ad00c60188dc9001e2b9426c92bb00de036c0c78495089500b601d80532259009e0168547016a02b4013808100fa0b2c05e9171245e07e4134806d022a063c0c68171008e046a036c68f016a48bc7a78454804f02d42a3806d004e01c4039818f01f2062a039c68f016a072c0058083245e0f5c22a4071839201ca013c06d004e02d4016854700e2080c00580bd00e7043c0c7406d816a151c036800b031e0044016811500fe116434780b50852257c4c381f280db1a3c05a802d0a8e48bc19e87f900e1012e05a8f430096000419e402d8a8e02d434787e500c6044c08880bd03560c3c0fb802c80c71a3c05a9177031e07240e5800b01065c849179366800b0d5452b897d0356008c34780b5058211541e0816d022602f4230830d03ee45c4041867103961bf40c5872100c5000e008800306ba065404795e103962b92001c0050005019e00281d080c700140454061800a07a202fc00510b9016e002852880b30014b524053800a4a6a028c0052399013e0028d5680930014b114045800a2aca020c00516b500f600283a4807700142c24039800a2bda017c00516fd00ae0028c22805300145b44025800a29f2010c0051595005e0028c34802b001459e4013800a004c00a8017001e02b42eb8acb0b0a001415180ad00aa0b6c05d802127664b6c23683db004a119c55f8029139a5ac40154025800a00442a580ad00aa0b6cbbe8153278a04745718719100100869958832802f00141d285290176005c2c28ec9266a) (ReplayFast.packedGroup 4 0x199c05d81cb01820014774803b001a37ec0ba8183009100360008011008609ec01f4005800200240e58003000a0324060800d002a005c05d8dfb003201141ca803d1d95006600080110086072c06080090382023401688df1d961efc1d481bb007e18ac75c40178382003c53d8bc100490056002800d03960304007866702ea060c0248067007649ec539400d8002072c06086670022009c916852d0306012401d829c800b00040e48011000a052c0938253001200f400c40058002006a001c001001a0d6c1ae80110006072c0a5819480070004007800d06ba0d6c002814b00050016000800d06b60d740088551029600ec047874100090036000800d00021d2c02e818500de002401e400d826201ba005c009001a123c03540058002003c0a58e448003003ca8c8005006200fc005804d001200042eb802080170014018800b007a11e40284001800a00c4005800100860aec01f8fc500c10016005801d0046005401880050aa2014c00f8017057e00aa00fc00b000a154401d835512fa003c018849b00b600f4017801f23e2048c22c8068805f154456d8177266a012a002c00500c5007600e800f04e21594009401d806202b4007804100521eec017826f0071005601384b9003a19ec0058033001e1d5c467888f119a008c01a846d002a)) (q (ReplayFast.packedGroup 3 0x3c1da806f007e0e34b8688d924d2001c00b917f1561005e00083530022009c0de937f03fa302a003c001000e046cba28bf88027000400480050006035c01f80970712004a00ac00500de0d0400080050012002c3848011076a0e34a1588db10862b4a006c5f90a91002e000800d000600fc0058361070a05ba005c009002a03a40054015807e0024028802904e2004a006c0050022035c02c40098aca003a002c00f0aca00040028271039607240088043001200fc0628127001a028c0a7817502e61cbc3168796801b00040088043000a00fc13b800903920314093805f014600ec192824d20a9002600480050276) (ReplayFast.packedGroup 2 0x40088005076a0014004800b000e000c8d0838d2856236c46c884306b20154000801100de047c1a0800d0251000e0008007000a000c00883b500de00fc1c68341070a0e1c04b835306a2031408c814b00aa023c05185f914f603248368ae0800f000400580150006004c35080050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41236 : (runProg 6 (evenMask 217) (s41236,get4 s41236 0) p41236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  intro h15 h39 h42 h62 h64 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s41236 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7449 u94 94),(R u1 Z4 1)⟩,⟨Z913,Z4632,Z913,Z913⟩,⟨(R u4 Z1833 4),(R Z5568 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,Z6750,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z173 68),Z3786,(R (R Z7629 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1098,Z5074,Z1098,Z1098⟩,⟨(R (R Z2081 u103 103) u112 112),Z5867,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u53 Z2760 53),(R Z6936 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4162 u112 112),(R (R Z7795 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1305,(R (R Z5216 u87 87) u91 91),Z1305,Z1305⟩,⟨Z2248,(R (R Z6229 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u121 Z2976 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4336 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1499,(R Z5397 u112 112),Z1499,Z1499⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6514,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3321,(R (R Z7247 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7480,(R u65 Z28 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4658 u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u53 (R u39 Z1883 39) 53),Z5793,(R u53 (R u39 Z1883 39) 53),(R u53 (R u39 Z1883 39) 53)⟩,⟨Z2698,(R (R Z6817 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R Z249 u14 14),Z3829,(R (R Z7677 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1130,(R Z5099 u91 91),Z1130,Z1130⟩,⟨(R u42 Z2138 42),Z6022,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u53 (R u39 Z2820 39) 53),(R (R Z6970 u64 64) u128 128),(R u53 (R u39 Z2820 39) 53),(R u53 (R u39 Z2820 39) 53)⟩⟩,⟨⟨Z517,(R (R Z4194 u87 87) u91 91),(R (R Z7832 u64 64) u128 128),Z517⟩,⟨(R Z1340 u94 94),(R (R Z5285 u87 87) u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨(R u121 Z3028 121),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4356 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1573 15),(R Z5423 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2477 u64 64),Z6585,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3376,(R (R Z7286 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R (R Z7521 u64 64) u128 128),Z88⟩,⟨(R u68 Z999 68),Z4690,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1962 102),(R Z5817 u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2718,(R (R Z6873 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3863,(R (R Z7732 u64 64) u128 128),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1203 u32 32),(R Z5165 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,(R (R Z6097 u64 64) u128 128),Z2198,Z2198⟩,⟨Z2895,(R Z6999 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z566 4),(R Z4238 u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,(R Z5304 u87 87),Z1394,Z1394⟩,⟨Z2345,(R Z6362 u94 94),Z2345,Z2345⟩,⟨Z3098,Z7179,Z3098,Z3098⟩⟩,⟨⟨Z758,Z4402,Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5484 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2585 u58 58),Z6658,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3467,(R (R Z7331 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3738,Z7584,(R u4 Z157 4)⟩,⟨(R u53 Z1039 53),Z4718,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u39 Z1990 39),(R Z5839 u112 112),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u117 Z2741 117),Z6908,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R Z7760 u94 94),(R u68 Z367 68)⟩,⟨(R u57 Z1250 57),Z5184,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2226,(R (R Z6166 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u121 Z2931 121),Z7028,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4286 u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1447,(R Z5333 u112 112),Z1447,Z1447⟩,⟨(R u15 Z2408 15),Z6434,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3211,(R (R Z7201 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z864,Z4602,Z864,Z864⟩,⟨(R u39 Z1782 39),(R Z5505 u91 91),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2634,(R (R Z6705 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3536,Z7389,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,Z7456,(R u1 Z13 1)⟩,⟨Z917,Z4638,Z917,Z917⟩,⟨(R u4 Z1838 4),Z5573,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2678,(R (R Z6763 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z180 1),Z3792,(R (R Z7642 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1105,Z5082,Z1105,Z1105⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5962,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u117 Z2783 117),Z6942,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z436,Z4169,(R (R Z7802 u64 64) u128 128),Z436⟩,⟨Z1316,(R (R Z5221 u87 87) u91 91),Z1316,Z1316⟩,⟨(R u42 Z2255 42),Z6242,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3000 57),Z7099,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4343 u91 91) u112 112),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u62 Z1518 62),(R Z5402 u112 112),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6532 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3335,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,Z7486,(R u65 Z32 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4663 u112 112),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5798 u112 112),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2703,Z6826,Z2703,Z2703⟩⟩,⟨⟨(R u78 Z262 78),Z3833,(R (R Z7684 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1137,(R Z5108 u112 112),Z1137,Z1137⟩,⟨(R u42 Z2147 42),Z6034,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u117 Z2834 117),Z6976,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4220 u87 87),Z7837,(R (R Z544 u79 79) u91 91)⟩,⟨Z1346,(R Z5289 u87 87),Z1346,Z1346⟩,⟨Z2313,Z6322,Z2313,Z2313⟩,⟨Z3052,(R (R Z7151 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z718 15),(R Z4360 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1638 96),(R Z5427 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6602,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R (R Z7291 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),Z4696,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1969 102),(R Z5822 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2725 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R Z7737 u94 94),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),Z5169,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2213,Z6106,Z2213,Z2213⟩,⟨(R Z2906 u128 128),Z7006,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4244 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1415 u32 32),(R Z5311 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u42 Z2349 42),Z6382,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3102,Z7185,Z3102,Z3102⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4407,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1706,(R (R Z5489 u91 91) u112 112),Z1706,Z1706⟩,⟨Z2601,(R (R Z6672 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3486,(R (R Z7352 u64 64) u128 128),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3758,(R Z7590 u94 94),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),Z4727,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u39 Z2002 39),(R Z5844 u112 112),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u117 Z2745 117),Z6914,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3954,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),Z5191,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z6178,Z2233,Z2233⟩,⟨(R u121 Z2935 121),(R (R Z7035 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4292,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1469 u61 61),Z5339,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u39 Z2412 39),(R Z6454 u94 94),(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7215,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z887,Z4609,Z887,Z887⟩,⟨Z1805,Z5553,Z1805,Z1805⟩,⟨Z2646,(R (R Z6710 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3542,Z7395,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7465,(R u65 Z20 65)⟩,⟨Z930,Z4646,Z930,Z930⟩,⟨(R u68 Z1854 68),Z5578,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,Z6787,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z206 65),Z3801,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u65 Z206 65)⟩,⟨Z1118,Z5087,Z1118,Z1118⟩,⟨(R u57 Z2102 57),Z5978,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2806,Z6947,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z472 78),Z4178,(R (R Z7816 u64 64) u128 128),(R u78 Z472 78)⟩,⟨Z1329,(R Z5229 u87 87),Z1329,Z1329⟩,⟨Z2276,Z6266,Z2276,Z2276⟩,⟨(R u57 Z3010 57),(R (R Z7117 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4347 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1565 15),Z5407,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2459,(R Z6550 u94 94),Z2459,Z2459⟩,⟨Z3351,(R (R Z7264 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,Z7492,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),Z4673,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z5803,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2707,(R Z6839 u94 94),Z2707,Z2707⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3840,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1153,Z5112,Z1153,Z1153⟩,⟨(R (R u42 Z2157 42) u58 58),Z6050,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨Z2869,Z6983,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4226 u87 87) u112 112),Z7843,(R u4 Z551 4)⟩,⟨Z1352,(R (R Z5294 u87 87) u112 112),Z1352,Z1352⟩,⟨(R Z2320 u61 61),Z6338,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7162 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4388,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5474 u91 91) u112 112),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6634,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3420,Z7298,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3724,(R (R Z7560 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),Z4705,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1973 102),Z5827,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2731 53),Z6898,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R Z7743 u94 94),(R u4 Z346 4)⟩,⟨(R u96 Z1223 96),(R Z5174 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2217,Z6122,Z2217,Z2217⟩,⟨(R Z2910 u128 128),Z7013,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4254 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1431 96),(R (R Z5320 u91 91) u112 112),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z6400 u64 64) u128 128),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7191,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z833,Z4418,Z833,Z833⟩,⟨(R u102 Z1739 102),(R Z5494 u91 91),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2608,Z6682,Z2608,Z2608⟩,⟨Z3495,Z7365,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3762,Z7597,(R u68 Z165 68)⟩,⟨Z1076,(R Z5059 u87 87),Z1076,Z1076⟩,⟨(R u39 Z2036 39),(R Z5851 u112 112),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u117 Z2750 117),Z6923,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4126,(R (R Z7781 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),(R (R Z5201 u87 87) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2237,(R Z6193 u94 94),Z2237,Z2237⟩,⟨(R u121 Z2939 121),Z7050,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4298,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1473 u61 61),Z5387,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u39 (R u15 Z2416 15) 39),(R (R Z6490 u64 64) u128 128),(R u39 (R u15 Z2416 15) 39),(R u39 (R u15 Z2416 15) 39)⟩,⟨Z3256,Z7224,Z3256,Z3256⟩⟩,⟨⟨Z895,Z4618,Z895,Z895⟩,⟨(R Z1816 u103 103),(R Z5559 u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2661,Z6718,Z2661,Z2661⟩,⟨Z3550,Z7414,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3599,Z7475,(R u65 Z24 65)⟩,⟨Z940,(R Z4652 u112 112),Z940,Z940⟩,⟨(R u68 Z1862 68),Z5585,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2693,Z6803,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z218 65),Z3823,Z7663,(R u65 Z218 65)⟩,⟨Z1125,(R (R Z5095 u91 91) u112 112),Z1125,Z1125⟩,⟨(R u121 Z2126 121),Z5994,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2810 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4189 u87 87),(R (R Z7826 u64 64) u128 128),(R u15 Z499 15)⟩,⟨(R Z1336 u94 94),(R Z5277 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z6290 u64 64) u128 128),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u57 Z3014 57),(R Z7129 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4352 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1569 15),Z5412,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2467,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2467,Z2467⟩,⟨Z3357,Z7278,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3691,Z7509,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z4680,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z1955 102),Z5808,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2714,Z6851,Z2714,Z2714⟩⟩,⟨⟨(R u39 (R u15 Z296 15) 39),Z3859,(R (R Z7726 u64 64) u128 128),(R u39 (R u15 Z296 15) 39)⟩,⟨Z1185,Z5159,Z1185,Z1185⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨(R Z2883 u64 64),(R (R Z6991 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4233 u87 87),(R (R Z7850 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1362,(R Z5299 u87 87),Z1362,Z1362⟩,⟨Z2334,(R (R Z6348 u64 64) u128 128),Z2334,Z2334⟩,⟨Z3088,(R (R Z7172 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z728 15),(R Z4394 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5478 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2560,(R (R Z6649 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3427,Z7304,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3732,Z7574,(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z4709,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u39 Z1981 39),Z5832,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u117 Z2737 117),Z6902,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R Z7751 u94 94),(R u4 Z353 4)⟩,⟨Z1235,Z5179,Z1235,Z1235⟩,⟨Z2222,Z6142,Z2222,Z2222⟩,⟨(R u57 Z2926 57),Z7022,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z599,Z4258,Z599,Z599⟩,⟨Z1436,(R Z5324 u91 91),Z1436,Z1436⟩,⟨Z2404,Z6418,Z2404,Z2404⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7197,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4594 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),(R Z5499 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,Z6694,Z2613,Z2613⟩,⟨Z3505,(R (R Z7382 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3778,(R (R Z7617 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1088,(R Z5069 u87 87),Z1088,Z1088⟩,⟨Z2050,Z5859,Z2050,Z2050⟩,⟨(R u53 Z2754 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4134,Z7787,(R u65 Z418 65)⟩,⟨Z1294,(R (R Z5208 u87 87) u91 91),Z1294,Z1294⟩,⟨Z2241,Z6214,Z2241,Z2241⟩,⟨(R u121 Z2943 121),Z7079,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4310,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1495 u94 94),Z5392,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2420 15),Z6501,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3260 u128 128),Z7236,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z903,Z4626,Z903,Z903⟩,⟨(R u4 Z1825 4),Z5563,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z6727,Z2666,Z2666⟩,⟨Z3570,(R (R Z7433 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,(R Z7450 u94 94),(R u1 Z6 1)⟩,⟨Z914,Z4634,Z914,Z914⟩,⟨(R u4 Z1834 4),(R Z5569 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2673,Z6751,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z174 68),Z3787,(R (R Z7631 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1100,Z5079,Z1100,Z1100⟩,⟨Z2083,Z5870,Z2083,Z2083⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6937,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4164 u112 112),(R (R Z7796 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1310 u58 58),(R (R Z5217 u87 87) u91 91),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2249,(R (R Z6230 u64 64) u128 128),Z2249,Z2249⟩,⟨(R u121 Z2981 121),Z7096,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4338 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1505,(R Z5398 u112 112),Z1505,Z1505⟩,⟨(R (R Z2450 u79 79) u112 112),Z6522,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3323,(R Z7248 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R (R Z7482 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z966 u87 87),(R Z4660 u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 (R u39 Z1885 39) 53),Z5795,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨Z2699,Z6818,Z2699,Z2699⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3830,(R (R Z7681 u64 64) u128 128),(R (R Z250 u14 14) u38 38)⟩,⟨Z1132,(R Z5101 u91 91),Z1132,Z1132⟩,⟨(R u42 Z2140 42),(R (R Z6026 u64 64) u128 128),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u53 Z2821 53),(R Z6972 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4196 u87 87) u91 91),Z7833,(R (R Z540 u79 79) u91 91)⟩,⟨Z1342,(R Z5286 u87 87),Z1342,Z1342⟩,⟨Z2302,Z6306,Z2302,Z2302⟩,⟨(R u121 Z3036 121),(R (R Z7144 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4357 u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1583 96),(R (R Z5424 u91 91) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2478 u64 64),(R (R Z6597 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3378,Z7287,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3710,(R Z7522 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z4692,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1963 102),(R Z5818 u112 112),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2721 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3866,(R Z7733 u94 94),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R Z1204 u32 32),Z5166,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2207,(R (R Z6098 u64 64) u128 128),Z2207,Z2207⟩,⟨Z2898,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z574 68),(R Z4239 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1398,(R Z5306 u87 87),Z1398,Z1398⟩,⟨Z2346,Z6366,Z2346,Z2346⟩,⟨(R Z3099 u128 128),Z7182,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z765 15),Z4404,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1698 65),(R Z5485 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,Z6662,Z2598,Z2598⟩,⟨Z3470,Z7334,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,(R (R Z7587 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),Z4719,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u39 Z1995 39),(R Z5840 u112 112),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u117 Z2742 117),Z6910,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3914 u91 91),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z371 68)⟩,⟨(R u57 Z1251 57),Z5186,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2228,(R (R Z6168 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 Z2932 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4288 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1450,Z5334,Z1450,Z1450⟩,⟨(R u39 Z2409 39),Z6442,(R u39 Z2409 39),(R u39 Z2409 39)⟩,⟨Z3229,Z7202,Z3229,Z3229⟩⟩,⟨⟨Z875,Z4604,Z875,Z875⟩,⟨Z1789,(R Z5507 u91 91),Z1789,Z1789⟩,⟨Z2635,(R (R Z6706 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3538,(R (R Z7391 u64 64) u128 128),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,Z7457,(R u1 Z15 1)⟩,⟨Z922,Z4639,Z922,Z922⟩,⟨(R u68 Z1848 68),Z5574,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2679,(R (R Z6778 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z182 1),Z3794,(R Z7644 u94 94),(R u1 Z182 1)⟩,⟨Z1108,Z5083,Z1108,Z1108⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5966,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6943,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z440,Z4170,Z7805,Z440⟩,⟨Z1317,(R Z5226 u87 87),Z1317,Z1317⟩,⟨(R u42 Z2256 42),Z6246,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3001 57),Z7103,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4344 u91 91) u112 112),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5403,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2455,(R Z6533 u94 94),Z2455,Z2455⟩,⟨Z3337,Z7260,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R (R Z7487 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z970,(R Z4664 u112 112),Z970,Z970⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5799 u112 112),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2704,(R (R Z6828 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3835,(R (R Z7686 u64 64) u128 128),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1141,Z5109,Z1141,Z1141⟩,⟨(R u42 Z2149 42),Z6038,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u117 Z2843 117),Z6978,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4222 u87 87),(R (R Z7839 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1347,(R Z5291 u87 87),Z1347,Z1347⟩,⟨(R Z2316 u61 61),Z6326,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3072,Z7155,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z719 15),(R Z4366 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1640 96),(R Z5428 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6626 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R (R Z7292 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,Z7535,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z4697,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1970 102),Z5823,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2726 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R Z7738 u94 94),(R u4 Z340 4)⟩,⟨(R u96 Z1219 96),Z5171,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2214,Z6110,Z2214,Z2214⟩,⟨(R Z2907 u128 128),(R (R Z7008 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4250 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1417 u32 32),(R Z5313 u91 91),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u62 Z2351 62),Z6390,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3103 u128 128),Z7186,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4408,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1712,(R (R Z5490 u91 91) u112 112),Z1712,Z1712⟩,⟨Z2602,Z6673,Z2602,Z2602⟩,⟨Z3489,(R Z7353 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3759,(R Z7593 u94 94),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),Z4728,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u39 Z2003 39),(R Z5846 u112 112),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u117 Z2747 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3962,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R (R Z5193 u87 87) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,Z6182,Z2234,Z2234⟩,⟨(R u121 Z2936 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4293,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1470 u61 61),Z5382,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2413,Z6462,Z2413,Z2413⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7217 u94 94),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z888,Z4610,Z888,Z888⟩,⟨(R Z1813 u103 103),Z5554,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2649,(R (R Z6712 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3543,(R (R Z7396 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R (R Z7467 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z932,Z4647,Z932,Z932⟩,⟨(R u68 Z1857 68),Z5580,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2689,(R (R Z6792 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z212 65),Z3803,Z7656,(R u65 Z212 65)⟩,⟨Z1121,(R Z5088 u91 91),Z1121,Z1121⟩,⟨(R u121 Z2121 121),Z5982,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2807 53),(R Z6949 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4180,(R (R Z7822 u64 64) u128 128),(R u78 Z478 78)⟩,⟨Z1330,(R Z5231 u87 87),Z1330,Z1330⟩,⟨Z2278,Z6270,Z2278,Z2278⟩,⟨(R u57 Z3011 57),Z7124,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4348 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1566,Z5408,Z1566,Z1566⟩,⟨Z2461,(R Z6558 u94 94),Z2461,Z2461⟩,⟨Z3352,(R (R Z7271 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,(R (R Z7500 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),Z4674,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1951 102),Z5804,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2709,(R Z6845 u94 94),Z2709,Z2709⟩⟩,⟨⟨(R u102 Z270 102),Z3841,(R (R Z7704 u64 64) u128 128),(R u102 Z270 102)⟩,⟨Z1154,Z5114,Z1154,Z1154⟩,⟨(R (R u42 Z2159 42) u58 58),Z6054,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨Z2878,Z6988,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4228 u87 87) u112 112),(R (R Z7845 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1353,(R (R Z5295 u87 87) u112 112),Z1353,Z1353⟩,⟨(R Z2321 u61 61),Z6342,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3076 u58 58),(R (R Z7166 u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u15 Z723 15),Z4390,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5475 u91 91),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6638,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,Z7301,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3726,(R (R Z7563 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),Z4706,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1974 102),Z5828,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u53 Z2732 53),Z6899,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,(R Z7744 u94 94),(R u4 Z347 4)⟩,⟨(R u96 Z1226 96),(R Z5175 u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2219,Z6126,Z2219,Z2219⟩,⟨(R Z2911 u128 128),(R (R Z7015 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4255 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1432 96),(R Z5321 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2401,Z6406,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7192 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4420,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R Z5495 u91 91),Z1741,Z1741⟩,⟨Z2609,(R (R Z6685 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3498,Z7367,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3763,Z7601,(R u68 Z166 68)⟩,⟨Z1077,(R Z5065 u87 87),Z1077,Z1077⟩,⟨(R u39 Z2038 39),Z5853,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u117 Z2751 117),Z6927,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4128,Z7782,(R u1 Z392 1)⟩,⟨Z1288,(R Z5204 u87 87),Z1288,Z1288⟩,⟨Z2238,(R Z6194 u94 94),Z2238,Z2238⟩,⟨(R u121 Z2940 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4302,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1484,Z5389,Z1484,Z1484⟩,⟨(R u15 Z2417 15),(R (R Z6492 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3257,(R (R Z7226 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z897,Z4620,Z897,Z897⟩,⟨(R Z1817 u103 103),Z5560,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2662,Z6719,Z2662,Z2662⟩,⟨Z3563,(R (R Z7422 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3601,Z7476,(R u65 Z25 65)⟩,⟨Z941,(R Z4653 u112 112),Z941,Z941⟩,⟨(R u68 Z1863 68),(R Z5789 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2694,(R (R Z6805 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z219 65),Z3826,(R (R Z7666 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R Z1126 u94 94),(R Z5096 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),Z6006,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2817 53),Z6962,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4190 u87 87),Z7827,(R u15 Z500 15)⟩,⟨(R Z1337 u94 94),(R (R Z5278 u87 87) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2292 u106 106),(R (R Z6292 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3015 57),(R Z7132 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4353 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1570 15),Z5414,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2469,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2469,Z2469⟩,⟨Z3359,Z7280,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3692,(R (R Z7511 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),Z4682,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1957 102),Z5811,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2715,Z6852,Z2715,Z2715⟩⟩,⟨⟨(R u39 (R u15 Z301 15) 39),Z3860,Z7727,(R u39 (R u15 Z301 15) 39)⟩,⟨Z1186,Z5161,Z1186,Z1186⟩,⟨Z2191,Z6082,Z2191,Z2191⟩,⟨(R Z2884 u64 64),(R Z6992 u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4234 u87 87),(R (R Z7851 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1363,(R Z5300 u87 87),Z1363,Z1363⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨Z3092,Z7173,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z729 15),(R Z4396 u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1659,(R (R Z5481 u91 91) u112 112),Z1659,Z1659⟩,⟨Z2576,(R (R Z6650 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3428,Z7305,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3733,Z7575,(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z4710,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u39 Z1982 39),Z5834,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u117 Z2738 117),Z6905,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),Z5180,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z6146,Z2223,Z2223⟩,⟨(R u57 Z2928 57),Z7024,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4259,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u96 Z1438 96),(R Z5326 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u15 Z2405 15),Z6422,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z7198,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4596 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5500 u91 91),Z1765,Z1765⟩,⟨Z2623,(R (R Z6698 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3527,Z7383,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3780,(R (R Z7622 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1090,(R Z5070 u87 87),Z1090,Z1090⟩,⟨(R Z2056 u38 38),Z5861,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6933,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4136,Z7788,(R u65 Z421 65)⟩,⟨Z1299,(R (R Z5213 u87 87) u91 91),Z1299,Z1299⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,⟨(R u121 Z2944 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4312,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1496 u94 94),Z5393,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u39 (R u15 Z2421 15) 39),Z6502,(R u39 (R u15 Z2421 15) 39),(R u39 (R u15 Z2421 15) 39)⟩,⟨(R Z3261 u128 128),(R (R Z7237 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z905,Z4628,Z905,Z905⟩,⟨(R u4 Z1827 4),Z5565,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,(R (R Z6730 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3574,Z7441,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3582,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u1 Z9 1)⟩,⟨Z915,Z4636,Z915,Z915⟩,⟨(R u4 Z1836 4),(R Z5571 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2674,Z6755,Z2674,Z2674⟩⟩,⟨⟨Z175,Z3789,(R (R Z7632 u64 64) u128 128),Z175⟩,⟨Z1101,Z5080,Z1101,Z1101⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5954,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2780 117),Z6940,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4166,Z7797,(R u65 Z430 65)⟩,⟨(R Z1311 u58 58),(R (R Z5218 u87 87) u91 91),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u42 Z2253 42),(R (R Z6232 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7097 u94 94),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4340 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u62 Z1507 62),(R Z5399 u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6526,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3325,(R Z7253 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7483,(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R Z4661 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 (R u39 Z1887 39) 53),(R Z5796 u112 112),(R u53 (R u39 Z1887 39) 53),(R u53 (R u39 Z1887 39) 53)⟩,⟨Z2700,Z6823,Z2700,Z2700⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3831,Z7682,(R (R Z253 u14 14) u38 38)⟩,⟨Z1134,Z5106,Z1134,Z1134⟩,⟨(R u42 Z2141 42),(R (R Z6028 u64 64) u128 128),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u53 (R u39 Z2822 39) 53),Z6973,(R u53 (R u39 Z2822 39) 53),(R u53 (R u39 Z2822 39) 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4198 u87 87),Z7834,(R Z541 u79 79)⟩,⟨Z1343,(R Z5287 u87 87),Z1343,Z1343⟩,⟨Z2304,(R Z6310 u94 94),Z2304,Z2304⟩,⟨(R u121 Z3037 121),Z7145,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4358 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5425 u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R Z2479 u64 64),(R (R Z6598 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3380,(R (R Z7289 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,(R Z7527 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z4693,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1965 102),(R Z5819 u112 112),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2722 53),Z6878,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3868,(R Z7735 u94 94),Z334⟩,⟨Z1205,Z5167,Z1205,Z1205⟩,⟨Z2210,(R (R Z6100 u64 64) u128 128),Z2210,Z2210⟩,⟨Z2901,Z7004,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z577 68),(R Z4240 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1403,(R Z5307 u87 87),Z1403,Z1403⟩,⟨Z2347,Z6374,Z2347,Z2347⟩,⟨(R Z3100 u128 128),Z7183,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),Z4405,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1700 65),(R Z5487 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,Z6666,Z2599,Z2599⟩,⟨Z3471,Z7340,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3741,(R Z7588 u94 94),(R u68 Z159 68)⟩,⟨(R u117 Z1056 117),Z4720,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u39 Z1998 39),(R Z5842 u112 112),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u117 Z2743 117),Z6912,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3915 u91 91),(R Z7763 u94 94),(R u68 Z372 68)⟩,⟨(R u57 Z1254 57),Z5187,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2230,Z6170,Z2230,Z2230⟩,⟨(R u121 Z2933 121),Z7031,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4290,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1453,Z5336,Z1453,Z1453⟩,⟨(R u39 (R u15 Z2410 15) 39),(R (R Z6446 u64 64) u128 128),(R u39 (R u15 Z2410 15) 39),(R u39 (R u15 Z2410 15) 39)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7205 u94 94),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z882,Z4606,Z882,Z882⟩,⟨Z1793,Z5551,Z1793,Z1793⟩,⟨Z2639,(R (R Z6708 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3539,Z7392,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7458,(R u1 Z16 1)⟩,⟨Z924,Z4640,Z924,Z924⟩,⟨(R u68 Z1851 68),Z5576,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2680,Z6781,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z186 1),Z3795,(R Z7648 u94 94),(R u1 Z186 1)⟩,⟨Z1114,Z5084,Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z5970,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2786 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4172,(R (R Z7811 u64 64) u128 128),(R Z461 u14 14)⟩,⟨Z1322,(R Z5227 u87 87),Z1322,Z1322⟩,⟨Z2259,Z6250,Z2259,Z2259⟩,⟨(R u57 Z3002 57),(R (R Z7106 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4345 u91 91),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1553,Z5404,Z1553,Z1553⟩,⟨Z2456,(R Z6542 u94 94),Z2456,Z2456⟩,⟨Z3339,Z7261,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R (R Z7488 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R Z4670 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5801 u112 112),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2705,Z6835,Z2705,Z2705⟩⟩,⟨⟨(R u102 Z264 102),Z3837,(R (R Z7687 u64 64) u128 128),(R u102 Z264 102)⟩,⟨Z1146,Z5110,Z1146,Z1146⟩,⟨(R u42 Z2151 42),Z6042,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z2857 u87 87) u103 103),Z6979,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨Z546,(R Z4224 u87 87),(R (R Z7841 u64 64) u128 128),Z546⟩,⟨Z1349,(R (R Z5292 u87 87) u112 112),Z1349,Z1349⟩,⟨(R Z2318 u61 61),Z6330,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7157 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4368 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1649 96),(R Z5430 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6628 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,Z7295,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,(R (R Z7538 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z4698,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1971 102),Z5824,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u53 Z2728 53),Z6886,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R Z7739 u94 94),(R u4 Z341 4)⟩,⟨Z1221,(R Z5172 u112 112),Z1221,Z1221⟩,⟨Z2215,Z6114,Z2215,Z2215⟩,⟨Z2908,Z7009,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z586 68),(R Z4252 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1419 u32 32),(R Z5318 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6394,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨(R Z3104 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z811,Z4410,Z811,Z811⟩,⟨(R u42 Z1726 42),(R (R Z5491 u91 91) u112 112),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2606,Z6674,Z2606,Z2606⟩,⟨Z3491,(R Z7359 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3760,(R Z7594 u94 94),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R Z5057 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R Z5847 u112 112),Z2030,Z2030⟩,⟨(R u117 Z2748 117),Z6917,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4122 u87 87),(R (R Z7775 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z5194 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z6189,Z2235,Z2235⟩,⟨(R u121 Z2937 121),Z7038,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z644,Z4294,Z644,Z644⟩,⟨(R Z1471 u61 61),(R Z5383 u112 112),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u15 Z2414 15),Z6474,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3237 u61 61),Z7222,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z889,Z4611,Z889,Z889⟩,⟨(R Z1814 u103 103),Z5555,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2659,Z6716,Z2659,Z2659⟩,⟨Z3546,(R (R Z7397 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7473 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z935,Z4648,Z935,Z935⟩,⟨(R u68 Z1859 68),Z5581,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z6793,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z213 65),Z3806,Z7657,(R u65 Z213 65)⟩,⟨(R Z1123 u94 94),(R Z5093 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),Z5986,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2808 53),Z6950,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4186,Z7823,(R Z490 u106 106)⟩,⟨Z1334,(R Z5232 u87 87),Z1334,Z1334⟩,⟨(R (R Z2289 u106 106) u112 112),Z6274,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u57 Z3012 57),(R (R Z7127 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4349 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1567 15),Z5409,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2463,(R Z6562 u94 94),Z2463,Z2463⟩,⟨Z3353,Z7275,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,Z7501,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z4676,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1952 102),Z5806,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2710,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3854,(R (R Z7717 u64 64) u128 128),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1155,Z5157,Z1155,Z1155⟩,⟨(R (R u42 Z2161 42) u58 58),Z6058,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R Z2880 u64 64),Z6989,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4230 u87 87),(R (R Z7847 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1355,(R (R Z5297 u87 87) u112 112),Z1355,Z1355⟩,⟨Z2322,(R (R Z6345 u64 64) u128 128),Z2322,Z2322⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7169 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4392,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5476 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6642,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,Z7302,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3727,(R (R Z7565 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1018,Z4707,Z1018,Z1018⟩,⟨(R u102 Z1975 102),Z5829,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u53 Z2735 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R Z7745 u94 94),(R u4 Z351 4)⟩,⟨(R u96 Z1228 96),(R Z5177 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2220,(R Z6130 u94 94),Z2220,Z2220⟩,⟨(R u57 Z2921 57),Z7019,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4256 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1433 96),(R Z5322 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2402,(R Z6410 u94 94),Z2402,Z2402⟩,⟨(R u62 Z3178 62),Z7193,(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨(R u65 Z843 65),Z4590,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1744 102),(R Z5496 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2610,(R (R Z6686 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3501,(R (R Z7369 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3775,Z7602,(R u68 Z167 68)⟩,⟨Z1081,(R (R Z5066 u87 87) u112 112),Z1081,Z1081⟩,⟨(R u39 Z2039 39),Z5856,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u117 Z2752 117),Z6928,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4130 u91 91),Z7784,(R u1 Z398 1)⟩,⟨Z1289,(R Z5205 u87 87),Z1289,Z1289⟩,⟨Z2239,Z6206,Z2239,Z2239⟩,⟨(R u121 Z2941 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4303,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1485,(R Z5390 u112 112),Z1485,Z1485⟩,⟨(R u39 Z2418 39),(R Z6494 u94 94),(R u39 Z2418 39),(R u39 Z2418 39)⟩,⟨(R Z3258 u128 128),Z7229,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z899,(R Z4622 u112 112),Z899,Z899⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨Z2663,(R Z6721 u94 94),Z2663,Z2663⟩,⟨Z3566,Z7428,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R (R Z7478 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z942,(R Z4654 u112 112),Z942,Z942⟩,⟨(R u68 Z1864 68),Z5790,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2695,Z6809,Z2695,Z2695⟩⟩,⟨⟨Z225,Z3827,Z7671,Z225⟩,⟨(R Z1127 u94 94),(R Z5097 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2131 u106 106),Z6010,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 (R u39 Z2818 39) 53),Z6967,(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4191 u87 87),(R (R Z7829 u64 64) u128 128),(R u15 Z506 15)⟩,⟨Z1338,(R Z5281 u87 87),Z1338,Z1338⟩,⟨(R Z2293 u112 112),Z6294,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 Z3026 121),(R Z7133 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4354 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1571,Z5416,Z1571,Z1571⟩,⟨Z2472,Z6581,Z2472,Z2472⟩,⟨Z3373,(R (R Z7282 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3696,(R Z7512 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z4683,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1959 102),Z5813,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2716,(R (R Z6855 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3861,(R (R Z7729 u64 64) u128 128),(R (R Z328 u79 79) u87 87)⟩,⟨Z1189,Z5162,Z1189,Z1189⟩,⟨Z2194,Z6086,Z2194,Z2194⟩,⟨(R Z2885 u64 64),(R Z6997 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4236 u87 87),(R (R Z7852 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1364,(R Z5302 u87 87),Z1364,Z1364⟩,⟨Z2342,Z6354,Z2342,Z2342⟩,⟨Z3093,Z7176,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z730 15),Z4398,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u1 Z1663 1),(R Z5482 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u58 58),(R (R Z6652 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3462,(R (R Z7306 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3735,Z7576,(R u4 Z155 4)⟩,⟨(R u53 Z1036 53),Z4711,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u39 Z1984 39),Z5836,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u117 Z2739 117),Z6906,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),Z5182,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6150,Z2224,Z2224⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z7026 u64 64) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u15 Z612 15),Z4282,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u96 Z1439 96),Z5331,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u39 Z2406 39),Z6426,(R u39 Z2406 39),(R u39 Z2406 39)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7199,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4599,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u39 Z1771 39),(R Z5502 u91 91),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2632,(R (R Z6700 u64 64) u128 128),Z2632,Z2632⟩,⟨Z3531,Z7385,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3782,(R (R Z7626 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1093,(R Z5072 u87 87),Z1093,Z1093⟩,⟨(R u102 Z2068 102),Z5863,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2757 53),Z6934,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4158,(R (R Z7790 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1300,(R (R Z5214 u87 87) u91 91),Z1300,Z1300⟩,⟨(R u42 Z2243 42),Z6222,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2945 121),Z7087,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4314 u91 91),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1497 u94 94),Z5394,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2439,Z6506,Z2439,Z2439⟩,⟨Z3263,Z7239,Z3263,Z3263⟩⟩,⟨⟨Z908,Z4629,Z908,Z908⟩,⟨(R u4 Z1828 4),(R Z5566 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,Z6739,Z2668,Z2668⟩,⟨Z3575,(R (R Z7443 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3583,Z7455,(R u1 Z12 1)⟩,⟨Z916,Z4637,Z916,Z916⟩,⟨(R u4 Z1837 4),Z5572,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,Z6760,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z176 1),Z3791,Z7641,(R u1 Z176 1)⟩,⟨Z1103,(R Z5081 u112 112),Z1103,Z1103⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5958,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6941,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4168,Z7800,(R u65 Z431 65)⟩,⟨(R Z1313 u58 58),(R (R Z5219 u87 87) u91 91),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u42 Z2254 42),Z6234,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2999,Z7098,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4342 u91 91) u112 112),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u62 Z1509 62),(R Z5400 u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R Z6530 u64 64) u128 128),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3331,(R Z7254 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R (R Z7485 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4662 u112 112),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u53 Z1888 53),(R Z5797 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2701,Z6825,Z2701,Z2701⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3832,Z7683,(R (R Z254 u14 14) u38 38)⟩,⟨Z1135,Z5107,Z1135,Z1135⟩,⟨(R u42 Z2145 42),Z6030,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u117 Z2833 117),Z6975,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4200 u87 87),(R (R Z7836 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1344,(R Z5288 u87 87),Z1344,Z1344⟩,⟨Z2310,Z6318,Z2310,Z2310⟩,⟨(R u121 Z3039 121),Z7150,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4359 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1637 96),(R Z5426 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2480 u64 64),(R (R Z6600 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3412,Z7290,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R Z7528 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),Z4694,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1968 102),(R Z5820 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2724 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R Z7736 u94 94),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),Z5168,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2212,Z6102,Z2212,Z2212⟩,⟨Z2904,Z7005,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z580 68),(R Z4242 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1404,(R Z5309 u87 87),Z1404,Z1404⟩,⟨Z2348,Z6378,Z2348,Z2348⟩,⟨(R Z3101 u128 128),Z7184,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4406,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1703 65),(R (R Z5488 u91 91) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2600,(R (R Z6670 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3472,(R (R Z7342 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3756,(R Z7589 u94 94),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),Z4726,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u39 Z2001 39),(R Z5843 u112 112),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u117 Z2744 117),Z6913,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3938,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),Z5189,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,Z6174,Z2232,Z2232⟩,⟨(R u121 Z2934 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4291,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1455,Z5337,Z1455,Z1455⟩,⟨(R u15 Z2411 15),(R (R Z6448 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7214 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z885,Z4608,Z885,Z885⟩,⟨Z1799,(R Z5552 u112 112),Z1799,Z1799⟩,⟨Z2645,(R (R Z6709 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3540,(R (R Z7394 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R (R Z7460 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z928,Z4645,Z928,Z928⟩,⟨(R u68 Z1853 68),Z5577,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,Z6784,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z202 65),Z3799,(R Z7649 u94 94),(R u65 Z202 65)⟩,⟨Z1115,Z5085,Z1115,Z1115⟩,⟨(R u57 Z2099 57),Z5974,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6946,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u78 Z467 78),Z4174,(R (R Z7814 u64 64) u128 128),(R u78 Z467 78)⟩,⟨Z1328,(R (R Z5228 u87 87) u112 112),Z1328,Z1328⟩,⟨Z2267,Z6258,Z2267,Z2267⟩,⟨(R u57 Z3003 57),(R Z7108 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4346 u91 91),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1564,Z5405,Z1564,Z1564⟩,⟨Z2458,(R Z6549 u94 94),Z2458,Z2458⟩,⟨Z3341,Z7262,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7491 u94 94),Z35⟩,⟨(R u4 Z976 4),(R Z4672 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),Z5802,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2706,(R (R Z6838 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u78 Z268 78),Z3839,(R Z7693 u94 94),(R u78 Z268 78)⟩,⟨Z1151,Z5111,Z1151,Z1151⟩,⟨(R u42 Z2154 42),Z6046,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2859,(R (R Z6981 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4225 u87 87) u112 112),(R (R Z7842 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1350,(R (R Z5293 u87 87) u112 112),Z1350,Z1350⟩,⟨(R Z2319 u61 61),Z6334,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R Z3074 u58 58) u64 64),Z7160,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4386,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5473 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6630,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,(R Z7297 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R (R Z7551 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z4700,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1972 102),Z5825,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u53 Z2729 53),Z6888,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1222 96),(R Z5173 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2216,Z6118,Z2216,Z2216⟩,⟨(R Z2909 u128 128),Z7010,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4253 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1420 u32 32),(R Z5319 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u62 (R u42 Z2360 42) 62),(R (R Z6398 u64 64) u128 128),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7190,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4412,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u38 38),(R (R Z5493 u91 91) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2607,Z6678,Z2607,Z2607⟩,⟨Z3493,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3761,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z164 68)⟩,⟨(R Z1070 u87 87),(R (R Z5058 u87 87) u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u39 Z2035 39),(R Z5849 u112 112),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u117 Z2749 117),Z6920,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,(R Z4124 u87 87),Z7779,Z387⟩,⟨(R u121 Z1280 121),(R Z5200 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z6190,Z2236,Z2236⟩,⟨(R u121 Z2938 121),Z7040,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z645,Z4296,Z645,Z645⟩,⟨(R Z1472 u61 61),Z5386,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u39 Z2415 39),Z6486,(R u39 Z2415 39),(R u39 Z2415 39)⟩,⟨Z3255,Z7223,Z3255,Z3255⟩⟩,⟨⟨Z890,Z4612,Z890,Z890⟩,⟨Z1815,Z5556,Z1815,Z1815⟩,⟨Z2660,Z6717,Z2660,Z2660⟩,⟨Z3547,(R (R Z7410 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7474,(R u65 Z23 65)⟩,⟨Z938,(R Z4651 u112 112),Z938,Z938⟩,⟨(R u68 Z1860 68),Z5583,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2691,Z6795,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z214 65),Z3808,(R (R Z7659 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R Z1124 u94 94),(R Z5094 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5990 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 (R u39 Z2809 39) 53),Z6957,(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩⟩,⟨⟨Z493,Z4188,Z7824,Z493⟩,⟨(R Z1335 u94 94),(R Z5234 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6278,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 Z3013 57),(R Z7128 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4350 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1568,Z5411,Z1568,Z1568⟩,⟨Z2465,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2465,Z2465⟩,⟨Z3355,(R (R Z7277 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,Z7508,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z4678,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1954 102),Z5807,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2713,Z6848,Z2713,Z2713⟩⟩,⟨⟨(R u15 Z289 15),Z3858,(R (R Z7722 u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1182,(R Z5158 u112 112),Z1182,Z1182⟩,⟨(R (R u42 Z2162 42) u58 58),Z6074,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R Z2881 u64 64),Z6990,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4232 u87 87),(R (R Z7848 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1358,(R Z5298 u87 87),Z1358,Z1358⟩,⟨Z2325,(R (R Z6346 u64 64) u128 128),Z2325,Z2325⟩,⟨Z3086,(R (R Z7171 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z725 15),(R Z4393 u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5477 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6646,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,Z7303,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3729,(R (R Z7566 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨(R u102 Z1976 102),Z5831,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6901,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u4 Z352 4)⟩,⟨(R Z1231 u87 87),Z5178,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2221,Z6134,Z2221,Z2221⟩,⟨(R u57 Z2922 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z595,Z4257,Z595,Z595⟩,⟨Z1435,(R Z5323 u91 91),Z1435,Z1435⟩,⟨(R u39 Z2403 39),Z6414,(R u39 Z2403 39),(R u39 Z2403 39)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z7196,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4592,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),(R Z5498 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2611,(R (R Z6688 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3503,(R (R Z7376 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3776,(R (R Z7604 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1087,(R Z5067 u87 87),Z1087,Z1087⟩,⟨Z2047,Z5857,Z2047,Z2047⟩,⟨Z2753,Z6929,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),(R Z4132 u91 91),(R (R Z7786 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1291,(R Z5207 u87 87),Z1291,Z1291⟩,⟨Z2240,Z6213,Z2240,Z2240⟩,⟨(R u121 Z2942 121),Z7069,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4304,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1487,Z5391,Z1487,Z1487⟩,⟨(R u39 (R u15 Z2419 15) 39),Z6498,(R u39 (R u15 Z2419 15) 39),(R u39 (R u15 Z2419 15) 39)⟩,⟨(R Z3259 u128 128),Z7235,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z901,(R Z4624 u112 112),Z901,Z901⟩,⟨(R u4 Z1822 4),Z5562,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z6722,Z2665,Z2665⟩,⟨Z3568,Z7431,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3603,Z7479,(R u65 Z27 65)⟩,⟨Z947,(R Z4656 u112 112),Z947,Z947⟩,⟨Z1871,Z5792,Z1871,Z1871⟩,⟨Z2697,Z6810,Z2697,Z2697⟩⟩,⟨⟨Z228,Z3828,(R (R Z7672 u64 64) u128 128),Z228⟩,⟨(R Z1128 u94 94),(R Z5098 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u42 Z2137 42),Z6018,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u53 Z2819 53),Z6968,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4192 u87 87),(R (R Z7831 u64 64) u128 128),(R u15 Z512 15)⟩,⟨(R Z1339 u94 94),(R Z5282 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6298,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u121 Z3027 121),(R Z7134 u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4355 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1572 15),(R Z5422 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2475 u64 64),Z6582,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3375,Z7284,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3707,Z7518,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z4684,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1961 102),Z5815,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2717,(R (R Z6868 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3862,(R (R Z7731 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1192,Z5164,Z1192,Z1192⟩,⟨Z2196,Z6094,Z2196,Z2196⟩,⟨Z2892,(R Z6998 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z564 4),(R Z4237 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1367,(R Z5303 u87 87),Z1367,Z1367⟩,⟨Z2344,Z6358,Z2344,Z2344⟩,⟨Z3094,(R Z7178 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z731 15),Z4400,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u65 Z1689 65),(R Z5483 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u58 58),Z6654,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3465,(R (R Z7319 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3737,(R (R Z7577 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z4712,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u39 Z1986 39),(R Z5838 u112 112),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u117 Z2740 117),(R Z6907 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R Z7759 u94 94),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),Z5183,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,Z6162,Z2225,Z2225⟩,⟨(R u121 Z2930 121),Z7027,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4285 u112 112),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1444 u91 91),Z5332,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2407,Z6430,Z2407,Z2407⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),Z7200,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨Z859,Z4600,Z859,Z859⟩,⟨(R u39 Z1777 39),(R Z5503 u91 91),(R u39 Z1777 39),(R u39 Z1777 39)⟩,⟨Z2633,Z6702,Z2633,Z2633⟩,⟨Z3534,(R (R Z7387 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3784,Z7627,(R u68 Z172 68)⟩,⟨Z1094,(R Z5073 u91 91),Z1094,Z1094⟩,⟨(R u102 Z2072 102),Z5865,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6935,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4160,(R (R Z7793 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1302,(R (R (R Z5215 u87 87) u91 91) u112 112),Z1302,Z1302⟩,⟨(R u42 Z2245 42),Z6226,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2974 121),Z7091,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4316 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1498 u94 94),Z5396,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6510,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3317,Z7245,Z3317,Z3317⟩⟩,⟨⟨Z911,Z4630,Z911,Z911⟩,⟨(R u4 Z1831 4),(R Z5567 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,(R (R Z6747 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3577,(R Z7444 u94 94),Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41236 ok41236)
