import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s18192 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14630551642) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 1022418281489170468) (lf 1433647) (lf 1433647)) (lf 8191327264458147414166) (lf 3391803)) (node (node (lf 13624270987) (lf 95665968152622) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 5903633721598635327502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892579) (lf 3416479)) (node (node (lf 1677910037) (lf 981886980865081402) (lf 1677910037) (lf 1677910037)) (node (lf 1450145) (lf 7305604289999667413014) (lf 1450145) (lf 1450145)) (lf 1958119) (lf 981883683739484212)) (node (node (lf 88253503491431971867082756) (lf 124809334849548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898132620) (lf 8191291205416773091360) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1007707) (lf 11543642156))) (node (node (node (lf 7158066364012550996100) (lf 1032304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715618958) (lf 1022420481854636088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 50033349713947) (lf 3375445)) (node (node (lf 1187857) (lf 963869284625989684) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 7305604285601620901902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 128108541313192) (lf 11678048302)) (node (node (lf 14563877013) (lf 112157703045196) (lf 14563877013) (lf 14563877013)) (node (lf 954875284410613892) (lf 6789194535126662774806) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023669) (lf 8926396470)) (node (node (lf 1384489) (lf 1022408384810631188) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 990893084902883376) (lf 62127843418185) (lf 62127843418185)) (lf 3260675) (lf 12080414772))) (node (node (node (lf 1237127) (lf 94566322405420) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 1022431477910601798) (lf 12550840499) (lf 12550840499)) (lf 121510666338508) (lf 3514795)) (node (node (lf 11879456909) (lf 112158508154934) (lf 11879456909) (lf 11879456909)) (node (lf 12685107381) (lf 8191147080333092323342) (lf 12685107381) (lf 12685107381)) (lf 1941731) (lf 1106040)) (node (node (lf 2214813719) (lf 981902374833176662) (lf 2214813719) (lf 2214813719)) (node (lf 13490512069) (lf 7010483408616565243930) (lf 13490512069) (lf 13490512069)) (lf 2007157) (lf 112159112331340)) (node (node (lf 15637881001) (lf 972859989528608790) (lf 15637881001) (lf 15637881001)) (node (lf 14698569923) (lf 1044953873959813188) (lf 14698569923) (lf 14698569923)) (lf 3195157) (lf 1032246))) (node (node (node (lf 1384593) (lf 7896125293534955274286) (lf 1384593) (lf 1384593)) (node (lf 6936804533563976614036) (lf 6789122472035066576908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1826977) (lf 3482023)) (node (node (lf 1220629) (lf 8456634422) (lf 1220629) (lf 1220629)) (node (lf 12819316910) (lf 7010501419716539875348) (lf 12819316910) (lf 12819316910)) (lf 7584194605) (lf 94566926450732)) (node (node (lf 4228046863) (lf 126452293828710) (lf 4228046863) (lf 4228046863)) (node (lf 1663115) (lf 8191327230915257237530) (lf 1663115) (lf 1663115)) (lf 8121147447) (lf 119855693889626)) (node (node (lf 26941055082509) (lf 1022408385615937568) (lf 26941055082509) (lf 26941055082509)) (lf 9003002018649834406036) (lf 3391789) (lf 13691191372)))) (node (node (node (node (lf 155659) (lf 14630748250) (lf 155659) (lf 155659)) (node (lf 34637904994319) (lf 127558583877668) (lf 34637904994319) (lf 34637904994319)) (lf 9076798001593970114710) (lf 3277117)) (node (node (lf 1155085) (lf 95665565597742) (lf 1155085) (lf 1155085)) (node (lf 66524279136297) (lf 6936651389728249266190) (lf 66524279136297) (lf 66524279136297)) (lf 13134604257418382426148) (lf 3359103)) (node (node (lf 2214797333) (lf 102262098395194) (lf 2214797333) (lf 2214797333)) (node (lf 14161600707) (lf 6493974572352735019030) (lf 14161600707) (lf 14161600707)) (lf 1657386792662171696) (lf 98964972994612)) (node (node (lf 774711505958748292) (lf 1022399588314824718) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14966988999) (lf 1044931881579446308) (lf 14966988999) (lf 14966988999)) (lf 1711436586065756268) (lf 11677384750))) (node (node (node (lf 303109) (lf 783720901618548780) (lf 303109) (lf 303109)) (node (lf 62125695688721) (lf 1022435875017654328) (lf 62125695688721) (lf 62125695688721)) (lf 12765696388194831515674) (lf 3408215)) (node (node (lf 5435957263) (lf 98964503035956) (lf 5435957263) (lf 5435957263)) (node (lf 9224227824150620029098) (lf 6493974567954688507918) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 893027) (lf 1105974)) (node (node (lf 6107127827) (lf 112158240014412) (lf 6107127827) (lf 6107127827)) (node (lf 14430036163) (lf 8191183113528157863958) (lf 14430036163) (lf 14430036163)) (lf 2007219) (lf 8456159239)) (node (node (lf 3288670245) (lf 1022431474555158548) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 7010609525898806263864) (lf 1728595) (lf 1728595)) (lf 3178761) (lf 12080611380))) (node (node (node (lf 335889) (lf 837765192095285294) (lf 335889) (lf 335889)) (node (lf 12550824083) (lf 127558584238160) (lf 12550824083) (lf 12550824083)) (lf 8523604059) (lf 3457381)) (node (node (lf 1812111379) (lf 117655797940278) (lf 1812111379) (lf 1812111379)) (node (lf 103916332548268) (lf 990895281644470286) (lf 103916332548268) (lf 103916332548268)) (lf 1958091) (lf 1106044)) (node (node (lf 2214780943) (lf 117656200806486) (lf 2214780943) (lf 2214780943)) (node (lf 14027399365) (lf 8191075029336124031002) (lf 14027399365) (lf 14027399365)) (lf 8121131061) (lf 116557158842452)) (node (node (lf 11745468587) (lf 1022405086678351898) (lf 11745468587) (lf 11745468587)) (lf 48933972369429) (lf 3326231) (lf 119859250413626))) (node (node (node (lf 1646761) (lf 7896161322331974303790) (lf 1646761) (lf 1646761)) (node (lf 9002857884217955877012) (lf 1044923083875680268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810641) (lf 3506547)) (node (node (lf 117110136316053) (lf 7896125300132025040954) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819308705) (lf 7010591491709087449108) (lf 12819308705) (lf 12819308705)) (lf 8389501005) (lf 918829990421299246)) (node (node (lf 10551960982613844508694) (lf 1022395190134030348) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 44535388921925) (lf 8191147090228696973344) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647) (lf 8456634375)) (node (node (lf 90673421238057828838834188) (lf 1022421579755667488) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1761367) (lf 3211569) (lf 119860995244116)))) (node (node (node (node (lf 1204357) (lf 1015908) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 1022421580158320678) (lf 97318524477583) (lf 97318524477583)) (lf 66526426865737) (lf 3227973)) (node (node (lf 112711552835723) (lf 95665968316462) (lf 112711552835723) (lf 112711552835723)) (node (lf 11511308765289616048152) (lf 990874390923231246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 13208400242012121219110) (lf 3473791)) (node (node (lf 5972959257) (lf 1035930177333149754) (lf 5972959257) (lf 5972959257)) (node (lf 55531042054213) (lf 7305631311597431685142) (lf 55531042054213) (lf 55531042054213)) (lf 958515) (lf 98965107228724)) (node (node (lf 56628540137507) (lf 1022413881966198798) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040730767) (lf 7010609514903689986084) (lf 16040730767) (lf 16040730767)) (lf 69826975096895) (lf 11677958190))) (node (node (node (lf 1351813) (lf 837764097147093036) (lf 1351813) (lf 1351813)) (node (lf 97318524526761) (lf 1022435875286089788) (lf 97318524526761) (lf 97318524526761)) (lf 9224371956933029675210) (lf 3227993)) (node (node (lf 3288604689) (lf 918836583665713206) (lf 3288604689) (lf 3288604689)) (node (lf 9224227823600260169882) (lf 7305631307199385174030) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1007727) (lf 13691314252)) (node (node (lf 50031738707979) (lf 963886876812034132) (lf 50031738707979) (lf 50031738707979)) (node (lf 8486466154191170060422) (lf 990896381692985366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023603) (lf 981886982274367546)) (node (node (lf 11879653543) (lf 1022405086409916438) (lf 11879653543) (lf 11879653543)) (node (lf 6107586627) (lf 8191327247407931654200) (lf 6107586627) (lf 6107586627)) (lf 3293449) (lf 14227767350))) (node (node (node (lf 1187975) (lf 981880382318624814) (lf 1187975) (lf 1187975)) (node (lf 33538930286613) (lf 127558584352862) (lf 33538930286613) (lf 33538930286613)) (lf 1827031) (lf 3424615)) (node (node (lf 12013707411) (lf 119854821228598) (lf 12013707411) (lf 12013707411)) (node (lf 4228341807) (lf 8191327224318187470862) (lf 4228341807) (lf 4228341807)) (lf 2056395) (lf 1106046)) (node (node (lf 6375612431) (lf 119854821408858) (lf 6375612431) (lf 6375612431)) (node (lf 15638143177) (lf 7010591495007622332442) (lf 15638143177) (lf 15638143177)) (lf 7852564565) (lf 981902375437156438)) (node (node (lf 11745452195) (lf 1022420479841370138) (lf 11745452195) (lf 11745452195)) (lf 12544308434414017740820) (lf 3244321) (lf 12483231802))) (node (node (node (lf 1812045835) (lf 954858786836348974) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796951) (lf 1044942875085275148) (lf 31339772796951) (lf 31339772796951)) (lf 14564335777) (lf 3408249)) (node (node (lf 954862087250813060) (lf 954865383100809274) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685090977) (lf 990895282047123476) (lf 12685090977) (lf 12685090977)) (lf 15906472108) (lf 95666437914670)) (node (node (lf 2617548835) (lf 1022405085738827788) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301381) (lf 8191201133424225517600) (lf 121510062301381) (lf 121510062301381)) (lf 66528440164409) (lf 98967589650476)) (node (node (lf 103915728511117) (lf 1022431475360464928) (lf 103915728511117) (lf 103915728511117)) (lf 103367511432038939215151126) (lf 3277107) (lf 14228062292)))) (node (node (node (node (lf 1335435) (lf 15436054630) (lf 1335435) (lf 1335435)) (node (lf 7010555477762724118670) (lf 1022420481317765168) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14564384969) (lf 3342663)) (node (node (lf 1171471) (lf 918833287546896436) (lf 1171471) (lf 1171471)) (node (lf 33539064487979) (lf 6125012664882062114830) (lf 33539064487979) (lf 33539064487979)) (lf 9076870068535266394278) (lf 8925921287)) (node (node (lf 12416393367) (lf 102262903865402) (lf 12416393367) (lf 12416393367)) (node (lf 117111747322053) (lf 8191075027137100775446) (lf 117111747322053) (lf 117111747322053)) (lf 811091) (lf 117656670355510)) (node (node (lf 783718705347707014) (lf 124809334865934) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1071978771065159822) (lf 1044936279760240678) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 14093884496544365527102) (lf 112162266251316))) (node (node (node (lf 188423) (lf 963864886713696300) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 1022439173955239998) (lf 3691421747) (lf 3691421747)) (lf 14832853205) (lf 3440987)) (node (node (lf 10805715087) (lf 102261292744758) (lf 10805715087) (lf 10805715087)) (node (lf 68723570860077) (lf 1044923084009897998) (lf 68723570860077) (lf 68723570860077)) (lf 811051) (lf 15436144742)) (node (node (lf 119857170497674) (lf 116556286525524) (lf 119857170497674) (lf 119857170497674)) (node (lf 5973286983) (lf 127558114000918) (lf 5973286983) (lf 5973286983)) (lf 1859795) (lf 102263507877946)) (node (node (lf 12416524453) (lf 1022420479572934678) (lf 12416524453) (lf 12416524453)) (node (lf 14295916691) (lf 8191327250706466537534) (lf 14295916691) (lf 14295916691)) (lf 3244301) (lf 15435874358))) (node (node (node (lf 1253509) (lf 95665833558062) (lf 1253509) (lf 1253509)) (node (lf 93091568025198314593337364) (lf 7010438364923710062604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14967087265) (lf 3375473)) (node (node (lf 14161207443) (lf 126451891093558) (lf 14161207443) (lf 14161207443)) (node (lf 69823216672815) (lf 8191029990041315360788) (lf 69823216672815) (lf 69823216672815)) (lf 1941613) (lf 954857687928700972)) (node (node (lf 6375563287) (lf 119855224160346) (lf 6375563287) (lf 6375563287)) (node (lf 1679563) (lf 7305766421785276301338) (lf 1679563) (lf 1679563)) (lf 2023543) (lf 117656670683222)) (node (node (lf 12550758539) (lf 1022439171539320858) (lf 12550758539) (lf 12550758539)) (lf 121510599237781) (lf 3227941) (lf 119860458373196))) (node (node (node (lf 11476770955) (lf 8486484154289517969454) (lf 11476770955) (lf 11476770955)) (node (lf 34638307680295) (lf 5903624714399380570126) (lf 34638307680295) (lf 34638307680295)) (lf 827491) (lf 3187075)) (node (node (lf 83573018345606) (lf 963872582355566650) (lf 83573018345606) (lf 83573018345606)) (node (lf 1548449) (lf 6493947550754970746902) (lf 1548449) (lf 1548449)) (lf 7584210991) (lf 98964972421172)) (node (node (lf 11208532131) (lf 1022420478901846028) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 7969876233336327274528) (lf 121509793800333) (lf 121509793800333)) (lf 1693419988264353848) (lf 116559775957036)) (node (node (lf 8707655931444491223180) (lf 1130525562998865952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 118211661586583) (lf 3227961) (lf 14362214486))))) (node (node (node (node (node (lf 155655) (lf 126458467762266) (lf 155655) (lf 155655)) (node (lf 34637904994347) (lf 1022420480512458788) (lf 34637904994347) (lf 34637904994347)) (lf 9076798002144061571222) (lf 3440955)) (node (node (lf 11476885643) (lf 1035923579323858990) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730988573316399126) (lf 6124994650483552600078) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1859779) (lf 3441021)) (node (node (lf 2214797335) (lf 981886981401952314) (lf 2214797335) (lf 2214797335)) (node (lf 855787295642878112) (lf 7674539171474529533974) (lf 855787295642878112) (lf 855787295642878112)) (lf 16040911023) (lf 98964972798004)) (node (node (lf 95119098552483) (lf 1022439170599796748) (lf 95119098552483) (lf 95119098552483)) (node (lf 8707854107422429315212) (lf 8191327234213792120864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007675) (lf 11543707692))) (node (node (node (lf 1089541) (lf 1015928) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 1022421581366280248) (lf 1450033) (lf 1450033)) (lf 12765696389844703002698) (lf 3424597)) (node (node (lf 1140973581) (lf 981883683135504436) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124557991190806554) (lf 7674539167076483022862) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 128108541313192) (lf 12080685108)) (node (node (lf 14563942553) (lf 112158508351564) (lf 14563942553) (lf 14563942553)) (node (lf 1630279) (lf 990888685111476246) (lf 1630279) (lf 1630279)) (lf 2056437) (lf 8926462006)) (node (node (lf 2751782949) (lf 1022418280415428628) (lf 2751782949) (lf 2751782949)) (node (lf 62127843418129) (lf 1044936280431329328) (lf 62127843418129) (lf 62127843418129)) (lf 3416479) (lf 126455917625396))) (node (node (node (lf 1368199) (lf 94566322470956) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 127558584156230) (lf 12148170915) (lf 12148170915)) (lf 1826911) (lf 3375461)) (node (node (lf 14026940557) (lf 981901273039798326) (lf 14026940557) (lf 14026940557)) (node (lf 12685107373) (lf 990893082621181966) (lf 12685107373) (lf 12685107373)) (lf 1941707) (lf 1015813)) (node (node (lf 2214813711) (lf 117656200708182) (lf 2214813711) (lf 2214813711)) (node (lf 14027399367) (lf 7305631313796454940698) (lf 14027399367) (lf 14027399367)) (lf 8389599349) (lf 1035940073407561804)) (node (node (lf 3154485291) (lf 1022435872735952918) (lf 3154485291) (lf 3154485291)) (node (lf 14698569875) (lf 1044953874765119568) (lf 14698569875) (lf 14698569875)) (lf 3227925) (lf 112162668904506))) (node (node (node (lf 1646737) (lf 8486421103894734667822) (lf 1646737) (lf 1646737)) (node (lf 9002857885867424759972) (lf 7010483400919983849484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832836817) (lf 3359091)) (node (node (lf 10182836929063844724740) (lf 8322482230) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819341473) (lf 990882087907393556) (lf 12819341473) (lf 12819341473)) (lf 8389501029) (lf 810743599364210734)) (node (node (lf 6375530511) (lf 126452159676518) (lf 6375530511) (lf 6375530511)) (node (lf 14698504387) (lf 999920073890840602) (lf 14698504387) (lf 14698504387)) (lf 8523800679) (lf 119855693922394)) (node (node (lf 33538393350157) (lf 1022413883174158368) (lf 33538393350157) (lf 33538393350157)) (lf 9002984002601856041108) (lf 3457325) (lf 13691224140)))) (node (node (node (node (lf 548875) (lf 14630764634) (lf 548875) (lf 548875)) (node (lf 34637770711055) (lf 1022413883576811558) (lf 34637770711055) (lf 34637770711055)) (lf 1777753) (lf 3309885)) (node (node (lf 9887652990688889487364) (lf 95665834033198) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524279136281) (lf 7010438366023221690382) (lf 66524279136281) (lf 66524279136281)) (lf 107598678076771388835266596) (lf 3383707)) (node (node (lf 3825410069) (lf 102263037919290) (lf 3825410069) (lf 3825410069)) (node (lf 8338874188302428700867) (lf 6789122477532624715798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13577312605488510795824) (lf 98964502642693)) (node (node (lf 810740302977712260) (lf 1022401787338113038) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 16040730823) (lf 7010591500505180471332) (lf 16040730823) (lf 16040730823)) (lf 14020088513050675347516) (lf 11677761582))) (node (node (node (lf 565253) (lf 810742499382820908) (lf 565253) (lf 565253)) (node (lf 62125695672337) (lf 127558584041528) (lf 62125695672337) (lf 62125695672337)) (lf 104576584825607806998102042) (lf 3424599)) (node (node (lf 2214731789) (lf 1035926877858742324) (lf 2214731789) (lf 2214731789)) (node (lf 9224227824150620029082) (lf 6789122473134578204686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 893003) (lf 12483338298)) (node (node (lf 6107127819) (lf 112158508449868) (lf 6107127819) (lf 6107127819)) (node (lf 15503777987) (lf 1044936278686498838) (lf 15503777987) (lf 15503777987)) (lf 2056439) (lf 918836587491065914)) (node (node (lf 3825541157) (lf 1022435872601735188) (lf 3825541157) (lf 3825541157)) (node (lf 5839167571) (lf 990895284463042616) (lf 5839167571) (lf 5839167571)) (lf 3211529) (lf 12080627764))) (node (node (node (lf 598033) (lf 918829986595913774) (lf 598033) (lf 598033)) (node (lf 1482805) (lf 127558584303704) (lf 1482805) (lf 1482805)) (lf 8523604055) (lf 3506533)) (node (node (lf 3422773267) (lf 117656066375734) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 8191201123528620867598) (lf 1564735) (lf 1564735)) (lf 1958059) (lf 1032197)) (node (node (lf 4228128791) (lf 117656066654294) (lf 4228128791) (lf 4228128791)) (node (lf 14564270277) (lf 6494001596149522546714) (lf 14564270277) (lf 14564270277)) (lf 8389566565) (lf 116557159006292)) (node (node (lf 11611234467) (lf 1130491477735243802) (lf 11611234467) (lf 11611234467)) (lf 48933972254741) (lf 3522847) (lf 12483067962))) (node (node (node (lf 7379454317793767374980) (lf 8043735274921919152174) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002857885867424645268) (lf 7674638245168773726220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14832771233) (lf 3539315)) (node (node (lf 810731505810817156) (lf 918836586081779770) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564857) (lf 990893083023835156) (lf 1564857) (lf 1564857)) (lf 8389500973) (lf 954858787440328750)) (node (node (lf 1318945) (lf 1022398488668962828) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 7969822190140798730272) (lf 44535388872717) (lf 44535388872717)) (lf 7986667575) (lf 8926494840)) (node (node (lf 97318390292645) (lf 1130507970812559392) (lf 97318390292645) (lf 97318390292645)) (lf 52232775721031) (lf 3244337) (lf 14227898452)))) (node (node (node (node (lf 1138823) (lf 1032292) (lf 1138823) (lf 1138823)) (node (lf 105015240155279) (lf 1022431475763118118) (lf 105015240155279) (lf 105015240155279)) (lf 66526426865689) (lf 3260741)) (node (node (lf 774698310208405636) (lf 95665968349230) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716906541208) (lf 8191029986742780477454) (lf 101716906541208) (lf 101716906541208)) (lf 13208400238163494748198) (lf 3506559)) (node (node (lf 5973155865) (lf 102262635364410) (lf 5973155865) (lf 5973155865)) (node (lf 55531042086981) (lf 7674566193072293806102) (lf 55531042086981) (lf 55531042086981)) (lf 974947) (lf 102263507337270)) (node (node (lf 56628540203047) (lf 1022418280012775438) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978771065159878) (lf 990895283120865316) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 14093884496544902529118) (lf 11677974574))) (node (node (node (lf 1613957) (lf 918828890305691692) (lf 1613957) (lf 1613957)) (node (lf 11879702701) (lf 127558584074300) (lf 11879702701) (lf 11879702701)) (lf 9224371956933029609626) (lf 3277145)) (node (node (lf 5436088337) (lf 954865381221548086) (lf 5436088337) (lf 5436088337)) (node (lf 1548349) (lf 7674566188674247294990) (lf 1548349) (lf 1548349)) (lf 909387) (lf 14228168788)) (node (node (lf 120409073868947) (lf 8486484175180238897236) (lf 120409073868947) (lf 120409073868947)) (node (lf 1646665) (lf 8191210135125922136086) (lf 1646665) (lf 1646665)) (lf 2056419) (lf 102263507681338)) (node (node (lf 12416524455) (lf 1022407285433204758) (lf 12416524455) (lf 12416524455)) (node (lf 14430150867) (lf 1044957171689439288) (lf 14430150867) (lf 14430150867)) (lf 3326217) (lf 14362001462))) (node (node (node (lf 1253511) (lf 95664222945326) (lf 1253511) (lf 1253511)) (node (lf 31339638464533) (lf 5903597691702104670220) (lf 31339638464533) (lf 31339638464533)) (lf 14967070935) (lf 3457383)) (node (node (lf 14161191059) (lf 119855089664054) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705583) (lf 999920073085534222) (lf 69823216705583) (lf 69823216705583)) (lf 2056363) (lf 783720902088310828)) (node (node (lf 6375858209) (lf 119855089844314) (lf 6375858209) (lf 6375858209)) (node (lf 1663051) (lf 1044936278954934298) (lf 1663051) (lf 1663051)) (lf 7852564533) (lf 117656670470230)) (node (node (lf 12550791339) (lf 1022421579353014298) (lf 12550791339) (lf 12550791339)) (lf 121510330785989) (lf 3277089) (lf 12483264570))) (node (node (node (lf 5033385995) (lf 8043744282121173909550) (lf 5033385995) (lf 5033385995)) (node (lf 34638441930791) (lf 1044953870201716748) (lf 34638441930791) (lf 34638441930791)) (lf 1777825) (lf 3424633)) (node (node (lf 1237015) (lf 954865383637680186) (lf 1237015) (lf 1237015)) (node (lf 1548473) (lf 8191210134026410508308) (lf 1548473) (lf 1548473)) (lf 1957999) (lf 95666438078510)) (node (node (lf 3422855203) (lf 1022408384273760268) (lf 3422855203) (lf 3422855203)) (node (lf 130306155323589) (lf 990896382364074016) (lf 130306155323589) (lf 130306155323589)) (lf 1693419988264583256) (lf 11543167020)) (node (node (lf 103915460010125) (lf 1022435873407041568) (lf 103915460010125) (lf 103915460010125)) (lf 103367511432038389123694614) (lf 3424565) (lf 14228095060)))) (node (node (node (node (lf 1597579) (lf 15436071014) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 1022431476434206768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564384921) (lf 3457357)) (node (node (lf 9961448974183116652550) (lf 954862084565925940) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33539064487963) (lf 6493947546356924235790) (lf 33539064487963) (lf 33539064487963)) (lf 9076870067985174806694) (lf 119855693643783)) (node (node (lf 14563877015) (lf 102263038083130) (lf 14563877015) (lf 14563877015)) (node (lf 7822338331541218279556) (lf 1044923084546768918) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 811059) (lf 119855693643830)) (node (node (lf 8486285992611741450374) (lf 127558583697422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978771065127054) (lf 990895283255083046) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 115457101795695841518534718) (lf 116560312827956))) (node (node (node (lf 319495) (lf 981879285088993324) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 1130525565012131902) (lf 3959857203) (lf 3959857203)) (lf 14832853197) (lf 3490139)) (node (node (lf 11879456911) (lf 102262634922038) (lf 11879456911) (lf 11879456911)) (node (lf 68723570810925) (lf 7010555459613533536270) (lf 68723570810925) (lf 68723570810925)) (lf 614443) (lf 1089648)) (node (node (lf 119859250946194) (lf 116556554960980) (lf 119859250946194) (lf 119859250946194)) (node (lf 5436416069) (lf 1044957169407737878) (lf 5436416069) (lf 5436416069)) (lf 1859763) (lf 102262903357447)) (node (node (lf 15637749925) (lf 1022421579084578838) (lf 15637749925) (lf 15637749925)) (node (lf 14698602707) (lf 999920076306759742) (lf 14698602707) (lf 14698602707)) (lf 3326221) (lf 917558))) (node (node (node (lf 1384581) (lf 95665967775790) (lf 1384581) (lf 1384581)) (node (lf 101716973740197) (lf 7010456379322219577356) (lf 101716973740197) (lf 101716973740197)) (lf 1827033) (lf 3408241)) (node (node (lf 12013756563) (lf 126452159529014) (lf 12013756563) (lf 12013756563)) (node (lf 8523341879) (lf 5903651739295679725588) (lf 8523341879) (lf 8523341879)) (lf 7584194661) (lf 981879285692973100)) (node (node (lf 4228079631) (lf 126452159529060) (lf 4228079631) (lf 4228079631)) (node (lf 14698520779) (lf 7969849208440028119066) (lf 14698520779) (lf 14698520779)) (lf 8523817079) (lf 117656200593415)) (node (node (lf 1417261) (lf 1130525562596212762) (lf 1417261) (lf 1417261)) (lf 121510330671253) (lf 3260709) (lf 13691027532))) (node (node (node (lf 13624254603) (lf 981880384332185646) (lf 13624254603) (lf 13624254603)) (node (lf 34638307680279) (lf 990873291411587086) (lf 34638307680279) (lf 34638307680279)) (lf 843875) (lf 3219847)) (node (node (lf 963853893275631750) (lf 963872582892437562) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416589985) (lf 6789095455934860443670) (lf 12416589985) (lf 12416589985)) (lf 8523735143) (lf 837768495663366196)) (node (node (lf 12013838499) (lf 1022421578413490188) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132676) (lf 8191237162221244547104) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1693419988130136120) (lf 117659287601196)) (node (node (lf 8707709976289488486540) (lf 127558583844896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 122609976533143) (lf 3277113) (lf 14362280022))))) (node (node (node (node (node (lf 286727) (lf 14630649946) (lf 286727) (lf 286727)) (node (lf 34637904994343) (lf 1022421580024102948) (lf 34637904994343) (lf 34637904994343)) (lf 9076770979996205891734) (lf 3506491)) (node (node (lf 13624369291) (lf 1035923579860729902) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 6493929531958414721038) (lf 1515577) (lf 1515577)) (lf 1859747) (lf 3473789)) (node (node (lf 3825410071) (lf 981886981670387770) (lf 3825410071) (lf 3825410071)) (node (lf 4765294659) (lf 990876590483390486) (lf 4765294659) (lf 4765294659)) (lf 1958063) (lf 98964972896308)) (node (node (lf 99517413499043) (lf 127558583681036) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854109071898083468) (lf 999920074293493792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056411) (lf 11543740460))) (node (node (node (lf 106501) (lf 1032312) (lf 106501) (lf 106501)) (node (lf 62125695688749) (lf 882806688678707256) (lf 62125695688749) (lf 62125695688749)) (lf 12765696389844703002650) (lf 3490133)) (node (node (lf 2214731791) (lf 981883683269722164) (lf 2214731791) (lf 2214731791)) (node (lf 105016045559963) (lf 990876589946519566) (lf 105016045559963) (lf 105016045559963)) (lf 15638003880) (lf 12080701492)) (node (node (lf 7969822190145161576596) (lf 1035940071998275660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12027664485213765386246) (lf 8191147084731138834454) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2007267) (lf 8926494774)) (node (node (lf 3288670247) (lf 1022420479438716948) (lf 3288670247) (lf 3288670247)) (node (lf 1513254010118275088) (lf 990895283926171696) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3514795) (lf 12080513076))) (node (node (node (lf 1630343) (lf 94566456688684) (lf 1630343) (lf 1630343)) (node (lf 12148170899) (lf 1022435876628267088) (lf 12148170899) (lf 12148170899)) (lf 69825364451415) (lf 3391845)) (node (node (lf 1204243) (lf 116556286296118) (lf 1204243) (lf 1204243)) (node (lf 103916399665325) (lf 8191183109130111352846) (lf 103916399665325) (lf 103916399665325)) (lf 1941675) (lf 1089660)) (node (node (lf 4228128795) (lf 117655798153302) (lf 4228128795) (lf 4228128795)) (node (lf 14564270279) (lf 7674566195271317061658) (lf 14564270279) (lf 14564270279)) (lf 8121131109) (lf 112159112495180)) (node (node (lf 3959791659) (lf 124809334931478) (lf 3959791659) (lf 3959791659)) (lf 1744981) (lf 3277077) (lf 116560715481146))) (node (node (node (lf 1384601) (lf 918829989548884014) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759956) (lf 7674566187574735667212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810649) (lf 3391859)) (node (node (lf 10182981044251920580612) (lf 8456699958) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564861) (lf 990883187419037716) (lf 1564861) (lf 1564861)) (lf 7315693645) (lf 95666437537838)) (node (node (lf 6375858199) (lf 8322482288) (lf 6375858199) (lf 6375858199)) (node (lf 14698504331) (lf 7674638256163890004000) (lf 14698504331) (lf 14698504331)) (lf 8523800663) (lf 126452293746695)) (node (node (lf 90673421238059478307651620) (lf 1022418281220735008) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9003002017000365523092) (lf 3522861) (lf 13691240524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 917604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169894) (lf 1022418281623388198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 66526426882133) (lf 3350935)) (node (node (lf 9887797105876965343236) (lf 95665968250926) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279119897) (lf 7305586271203111387150) (lf 66524279119897) (lf 66524279119897)) (lf 1892455) (lf 3408255)) (node (node (lf 5972893717) (lf 1035930176393625658) (lf 5972893717) (lf 5972893717)) (node (lf 1613893) (lf 6936696430122569564182) (lf 1613893) (lf 1613893)) (lf 974965) (lf 98964973010996)) (node (node (lf 810742502000967812) (lf 1022405085873045518) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027382927) (lf 990893084097576996) (lf 14027382927) (lf 14027382927)) (lf 1711436586065756220) (lf 11677859886))) (node (node (node (lf 1155205) (lf 94566321930284) (lf 1155205) (lf 1155205)) (node (lf 11215841098488869093392) (lf 1022421581634715708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 121510733439131) (lf 3490135)) (node (node (lf 3288473613) (lf 1035926878664048692) (lf 3288473613) (lf 3288473613)) (node (lf 9224227824150619963546) (lf 6936696425724523053070) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 892971) (lf 12483354682)) (node (node (lf 6107389979) (lf 112158508515404) (lf 6107389979) (lf 6107389979)) (node (lf 127008023044291) (lf 7010609507207108591638) (lf 127008023044291) (lf 127008023044291)) (lf 2023651) (lf 954865384510095418)) (node (node (lf 3825606697) (lf 127558583746580) (lf 3825606697) (lf 3825606697)) (node (lf 6107603027) (lf 1044938479991488568) (lf 6107603027) (lf 6107603027)) (lf 3227913) (lf 12482723894))) (node (node (node (lf 335897) (lf 954858784151748654) (lf 335897) (lf 335897)) (node (lf 31339638579237) (lf 124809469722718) (lf 31339638579237) (lf 31339638579237)) (lf 14967070935) (lf 3359079)) (node (node (lf 10134659219) (lf 117656200593462) (lf 10134659219) (lf 10134659219)) (node (lf 4228341815) (lf 990896381156114446) (lf 4228341815) (lf 4228341815)) (lf 1859787) (lf 1089662)) (node (node (lf 6375612439) (lf 119854284439642) (lf 6375612439) (lf 6375612439)) (node (lf 15638012101) (lf 7010510430214329516058) (lf 15638012101) (lf 15638012101)) (lf 8389566549) (lf 116557159039060)) (node (node (lf 12550774955) (lf 1022408385213284378) (lf 12550774955) (lf 12550774955)) (lf 12544308436063486623812) (lf 3178785) (lf 126456320278586))) (node (node (node (lf 1138699) (lf 8486457132691753697326) (lf 1138699) (lf 1138699)) (node (lf 34638441930803) (lf 1044936278015410188) (lf 34638441930803) (lf 34638441930803)) (lf 1810593) (lf 3252619)) (node (node (lf 954846693886673028) (lf 918836586618650682) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564849) (lf 1044936278552281108) (lf 1564849) (lf 1564849)) (lf 7315497005) (lf 963865986695086126)) (node (node (lf 158331889188880) (lf 1022399588180606988) (lf 158331889188880) (lf 158331889188880)) (node (lf 12249124497688531386380) (lf 8191183119025716002848) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16577781975) (lf 8926511224)) (node (node (lf 97318390243469) (lf 1022424878290599968) (lf 97318390243469) (lf 97318390243469)) (lf 48934106488855) (lf 3260721) (lf 126458065109076)))) (node (node (node (node (lf 1204359) (lf 15435956326) (lf 1204359) (lf 1204359)) (node (lf 105015105904783) (lf 127558583894054) (lf 105015105904783) (lf 105015105904783)) (lf 12691760790363645214744) (lf 3342661)) (node (node (lf 918813498284261508) (lf 98964502659124) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1531963) (lf 1044917586451677198) (lf 1531963) (lf 1531963)) (lf 135805324288199) (lf 3539327)) (node (node (lf 10268893333) (lf 102262903799866) (lf 10268893333) (lf 10268893333)) (node (lf 97926090784102505085681668) (lf 7969714098252183502870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 974931) (lf 112159112134710)) (node (node (lf 88858040197222780681601030) (lf 1022420479036063758) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 999913480043151502) (lf 1044931881713664038) (lf 999913480043151502) (lf 999913480043151502)) (lf 14093884496544902529086) (lf 12080037940))) (node (node (node (lf 1105927) (lf 954857687324721196) (lf 1105927) (lf 1105927)) (node (lf 11879686289) (lf 1022431477373730878) (lf 11879686289) (lf 11879686289)) (lf 9224362949183415074970) (lf 3359067)) (node (node (lf 5436219409) (lf 963872580610506806) (lf 5436219409) (lf 5436219409)) (node (lf 33539064504365) (lf 990879888481452046) (lf 33539064504365) (lf 33539064504365)) (lf 909355) (lf 14362402902)) (node (node (lf 120409073868939) (lf 981901275321548884) (lf 120409073868939) (lf 120409073868939)) (node (lf 4899528773) (lf 8191327228716233981974) (lf 4899528773) (lf 4899528773)) (lf 2056403) (lf 102263507779642)) (node (node (lf 15637749927) (lf 1022408384944848918) (lf 15637749927) (lf 15637749927)) (node (lf 14698586323) (lf 8191210156016643063868) (lf 14698586323) (lf 14698586323)) (lf 3178765) (lf 14630469686))) (node (node (node (lf 1384583) (lf 1035923578652377134) (lf 1384583) (lf 1384583)) (node (lf 33538661720085) (lf 6493893502061884063756) (lf 33538661720085) (lf 33538661720085)) (lf 14967087321) (lf 3457387)) (node (node (lf 10403111059) (lf 7517012022) (lf 10403111059) (lf 10403111059)) (node (lf 8523341883) (lf 1044957168870866958) (lf 8523341883) (lf 8523341883)) (lf 1663147) (lf 94566925910060)) (node (node (lf 1812127759) (lf 119855224062042) (lf 1812127759) (lf 1812127759)) (node (lf 6107537483) (lf 7010609509406131847194) (lf 6107537483) (lf 6107537483)) (lf 7852433461) (lf 117656670634070)) (node (node (lf 11745452171) (lf 1130507970409906202) (lf 11745452171) (lf 11745452171)) (lf 121510599237829) (lf 3178789) (lf 12483280954))) (node (node (node (lf 9597722763) (lf 963865986091106350) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930775) (lf 5534689832924518449166) (lf 34638441930775) (lf 34638441930775)) (lf 1712289) (lf 3449251)) (node (node (lf 5838921751) (lf 954865383906115642) (lf 5838921751) (lf 5838921751)) (node (lf 12685025441) (lf 8191327227616722354196) (lf 12685025441) (lf 12685025441)) (lf 7584211047) (lf 95665833492487)) (node (node (lf 2886000675) (lf 1022413881831981068) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 8191210140623480274976) (lf 114912724033677) (lf 114912724033677)) (lf 1693419988264583224) (lf 102266124582956)) (node (node (lf 6936768500368374268044) (lf 124809335013408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 119311441649815) (lf 3359031) (lf 14228111444)))) (node (node (node (node (lf 1335443) (lf 983152) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 124809335144496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 977398781112287384) (lf 3244369)) (node (node (lf 11745239183) (lf 954862085102796852) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665770) (lf 6789095451536813932558) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15638249672) (lf 11543814188)) (node (node (lf 10805780629) (lf 102263038115898) (lf 10805780629) (lf 10805780629)) (node (lf 918844288368394372) (lf 6494001593950499291158) (lf 918844288368394372) (lf 918844288368394372)) (lf 679987) (lf 8926298166)) (node (node (lf 1035920284480454790) (lf 1022405086275698708) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071978770662473870) (lf 8191201136722760400934) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3162371) (lf 117659824472116))) (node (node (node (lf 581639) (lf 94565517000748) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 127558584090686) (lf 3959873587) (lf 3959873587)) (lf 121510733455565) (lf 3539291)) (node (node (lf 14026940559) (lf 102263037575222) (lf 14026940559) (lf 14026940559)) (node (lf 1423171021246464044) (lf 7674638246268285353998) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 109412288176133264657432618) (lf 1106032)) (node (node (lf 119859250946186) (lf 116556555026516) (lf 119859250946186) (lf 119859250946186)) (node (lf 5973286981) (lf 6493974574551758274586) (lf 5973286981) (lf 5973286981)) (lf 1728691) (lf 963882479369502796)) (node (node (lf 12416589993) (lf 1022425977131155478) (lf 12416589993) (lf 12416589993)) (node (lf 14430134467) (lf 1044957172092092478) (lf 14430134467) (lf 14430134467)) (lf 3162383) (lf 983094))) (node (node (node (lf 1646725) (lf 837765196524503086) (lf 1646725) (lf 1646725)) (node (lf 101716973625493) (lf 6125039685380314759180) (lf 101716973625493) (lf 101716973625493)) (lf 1827025) (lf 3441009)) (node (node (lf 14161240211) (lf 126452293746742) (lf 14161240211) (lf 14161240211)) (node (lf 8523341871) (lf 8191048004439824875540) (lf 8523341871) (lf 8523341871)) (lf 8389533805) (lf 94566926286892)) (node (node (lf 6375563279) (lf 126451891175526) (lf 6375563279) (lf 6375563279)) (node (lf 1663171) (lf 990896381961420826) (lf 1663171) (lf 1663171)) (lf 8121147495) (lf 119855693725786)) (node (node (lf 26941055131661) (lf 127558583795738) (lf 26941055131661) (lf 26941055131661)) (lf 9003002018649834406084) (lf 3309861) (lf 126457528238156))) (node (node (node (lf 10403045515) (lf 981880384600621102) (lf 10403045515) (lf 10403045515)) (node (lf 30239992635415) (lf 8191020979543525720078) (lf 30239992635415) (lf 30239992635415)) (lf 811075) (lf 3375485)) (node (node (lf 117657945956486) (lf 963872583160873018) (lf 117657945956486) (lf 117657945956486)) (node (lf 1515697) (lf 6936669408524805292054) (lf 1515697) (lf 1515697)) (lf 7449927727) (lf 954862085975212084)) (node (node (lf 1351717) (lf 1022425976460066828) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 1044942876427452448) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1024123) (lf 119858310889516)) (node (node (lf 8707709974640019669132) (lf 1022408385884373028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 135804116066455) (lf 3309881) (lf 14362312790))))) (node (node (node (node (node (lf 548871) (lf 14630715482) (lf 548871) (lf 548871)) (node (lf 26941189316623) (lf 1022431475628900388) (lf 26941189316623) (lf 26941189316623)) (lf 9076798002144061472918) (lf 3522875)) (node (node (lf 7453250302387237781643) (lf 1035923580263383086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136309) (lf 6789077437138304417806) (lf 66524279136309) (lf 66524279136309)) (lf 13134604257418382426180) (lf 3539325)) (node (node (lf 5972893719) (lf 981886981804605498) (lf 5972893719) (lf 5972893719)) (node (lf 13356277955) (lf 8191048005539336503318) (lf 13356277955) (lf 13356277955)) (lf 1657386792662171728) (lf 98964972961844)) (node (node (lf 99517413531813) (lf 1022398488803180558) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027415695) (lf 1044957170078826528) (lf 14027415695) (lf 14027415695)) (lf 2056379) (lf 11543756844))) (node (node (node (lf 172037) (lf 1032316) (lf 172037) (lf 172037)) (node (lf 62125695688745) (lf 1022431476971077688) (lf 62125695688745) (lf 62125695688745)) (lf 12765696389844702937114) (lf 3359063)) (node (node (lf 3288473615) (lf 98964368818228) (lf 3288473615) (lf 3288473615)) (node (lf 105015911276699) (lf 8191048001141289992206) (lf 105015911276699) (lf 105015911276699)) (lf 909421) (lf 1089590)) (node (node (lf 1269787) (lf 1035940072803582028) (lf 1269787) (lf 1269787)) (node (lf 14430052551) (lf 7969822184643240591382) (lf 14430052551) (lf 14430052551)) (lf 2007251) (lf 8456159237)) (node (node (lf 3825541159) (lf 1022421578950361108) (lf 3825541159) (lf 3825541159)) (node (lf 1712333) (lf 8191201142220318539824) (lf 1712333) (lf 1712333)) (lf 3383707) (lf 12080578612))) (node (node (node (lf 204817) (lf 810743598894448686) (lf 204817) (lf 204817)) (node (lf 12550824099) (lf 124809335406672) (lf 12550824099) (lf 12550824099)) (lf 6376087639) (lf 3424613)) (node (node (lf 1543675923) (lf 116556554731574) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 1044936278149627918) (lf 12685058221) (lf 12685058221)) (lf 1958115) (lf 1015815)) (node (node (lf 6375612443) (lf 117656066588758) (lf 6375612443) (lf 6375612443)) (node (lf 15638012103) (lf 990879889286758426) (lf 15638012103) (lf 15638012103)) (lf 8121131093) (lf 112159112527948)) (node (node (lf 3959808043) (lf 127558583762966) (lf 3959808043) (lf 3959808043)) (lf 48933972369477) (lf 3293461) (lf 117660227125306))) (node (node (node (lf 1646745) (lf 918829989817319470) (lf 1646745) (lf 1646745)) (node (lf 9002839869819446395028) (lf 8191075021639542636556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832836769) (lf 3424627)) (node (node (lf 83418980840614172431630340) (lf 8456732726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819308721) (lf 990888684977258516) (lf 12819308721) (lf 12819308721)) (lf 7315693613) (lf 837765197128482862)) (node (node (lf 6375858191) (lf 8456732792) (lf 6375858191) (lf 6375858191)) (node (lf 1679437) (lf 990888685782564896) (lf 1679437) (lf 1679437)) (lf 8523800631) (lf 8926494832)) (node (node (lf 90673421184014633310388236) (lf 1022420480244023328) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 9003002018649834291348) (lf 3457327) (lf 117661971955796)))) (node (node (node (node (lf 1138821) (lf 983140) (lf 1138821) (lf 1138821)) (node (lf 91277957943849737030778894) (lf 1022420480646676518) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 66526426882121) (lf 3547567)) (node (node (lf 95117487743115) (lf 95665834098734) (lf 95117487743115) (lf 95117487743115)) (node (lf 11511025036863824265240) (lf 7674521152677973508110) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 13208400242012121219142) (lf 3441023)) (node (node (lf 3825475609) (lf 1035930177198932026) (lf 3825475609) (lf 3825475609)) (node (lf 55531042021443) (lf 7010483406417541988374) (lf 55531042021443) (lf 55531042021443)) (lf 958547) (lf 98964502642695)) (node (node (lf 1368103) (lf 1022407284896333838) (lf 1368103) (lf 1368103)) (node (lf 14966988943) (lf 1044936279626022948) (lf 14966988943) (lf 14966988943)) (lf 1711436586065690684) (lf 11677925422))) (node (node (node (lf 1220741) (lf 94566456148012) (lf 1220741) (lf 1220741)) (node (lf 11216124826914795094032) (lf 1022431477239513148) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 121510733373595) (lf 3211609)) (node (node (lf 5435957261) (lf 98964503232564) (lf 5435957261) (lf 5435957261)) (node (lf 9224218816401005428890) (lf 7010483402019495477262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 909411) (lf 13691297868)) (node (node (lf 50031738707987) (lf 8043744303011894837332) (lf 50031738707987) (lf 50031738707987)) (node (lf 15503909063) (lf 8191201127926667378710) (lf 15503909063) (lf 15503909063)) (lf 2023635) (lf 963872583764852794)) (node (node (lf 11342766245) (lf 1022401787874983958) (lf 11342766245) (lf 11342766245)) (node (lf 6107619411) (lf 8191210153817619808312) (lf 6107619411) (lf 6107619411)) (lf 3260681) (lf 13690830902))) (node (node (node (lf 79791760605869320014184452) (lf 963865983540707374) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538930286629) (lf 15571116252) (lf 33538930286629) (lf 33538930286629)) (lf 1827035) (lf 3408231)) (node (node (lf 10403094675) (lf 119854284357686) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 8191210130727875624974) (lf 69823216705591) (lf 69823216705591)) (lf 1859755) (lf 1032199)) (node (node (lf 4228128783) (lf 1035947769384976474) (lf 4228128783) (lf 4228128783)) (node (lf 15638077641) (lf 7010555466210603302938) (lf 15638077641) (lf 15638077641)) (lf 8389566517) (lf 116557293256788)) (node (node (lf 11611234443) (lf 1022418280818081818) (lf 11611234443) (lf 11611234443)) (lf 12544308436063486623764) (lf 3211553) (lf 12483166266))) (node (node (node (lf 1006739467) (lf 954858786567913518) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 8191210129628363997196) (lf 31339772796967) (lf 31339772796967)) (lf 1777873) (lf 3375481)) (node (node (lf 954862087049461892) (lf 918836586887086138) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564833) (lf 7010609506107596963860) (lf 1564833) (lf 1564833)) (lf 15906480301) (lf 981880385204600878)) (node (node (lf 1319057) (lf 1022401787203895308) (lf 1319057) (lf 1319057)) (node (lf 12249124496039062568972) (lf 1044936279357587488) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16577773782) (lf 9060728952)) (node (node (lf 130304007577765) (lf 1022425977802244128) (lf 130304007577765) (lf 130304007577765)) (lf 52232641372183) (lf 3309873) (lf 14227996756)))) (node (node (node (node (lf 1204363) (lf 15436021862) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 1022418282294476848) (lf 105015105872015) (lf 105015105872015)) (lf 14564384981) (lf 3260743)) (node (node (lf 918828891447050372) (lf 837768495193604148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638710399003) (lf 5903651735997144842254) (lf 34638710399003) (lf 34638710399003)) (lf 9076870068535266394310) (lf 1105925)) (node (node (lf 10805780631) (lf 102263038017594) (lf 10805780631) (lf 10805780631)) (node (lf 117111747289283) (lf 990879889018322966) (lf 117111747289283) (lf 117111747289283)) (lf 974899) (lf 116557158711350)) (node (node (lf 127005338427555) (lf 1022431474152505358) (lf 127005338427555) (lf 127005338427555)) (node (lf 1071971074081079438) (lf 990893084231794726) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 14093884496544902398014) (lf 102266661453876))) (node (node (node (lf 122887) (lf 963864886579478572) (lf 122887) (lf 122887)) (node (lf 1466419) (lf 120959030550590) (lf 1466419) (lf 1466419)) (lf 9224371956382669815962) (lf 3391835)) (node (node (lf 9731956877) (lf 981886979388424246) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860085) (lf 8191075022739054264334) (lf 68723570860085) (lf 68723570860085)) (lf 811083) (lf 14630838362)) (node (node (lf 102264984453258) (lf 1035944470850093140) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436416071) (lf 999920073622405142) (lf 5436416071) (lf 5436416071)) (lf 2056371) (lf 102262903357445)) (node (node (lf 11879653541) (lf 792716004433461270) (lf 11879653541) (lf 11879653541)) (node (lf 14295916739) (lf 8191327249606954909756) (lf 14295916739) (lf 14295916739)) (lf 3195149) (lf 819254))) (node (node (node (lf 1187973) (lf 95665565122606) (lf 1187973) (lf 1187973)) (node (lf 93091568025198314593337380) (lf 6493929530858903093260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1827037) (lf 3285391)) (node (node (lf 12013723795) (lf 8456536118) (lf 12013723795) (lf 12013723795)) (node (lf 4228309039) (lf 5903633724897170210836) (lf 4228309039) (lf 4228309039)) (lf 9224444023323630321834) (lf 837764097616855084)) (node (node (lf 4228079639) (lf 119855089909850) (lf 4228079639) (lf 4228079639)) (node (lf 6107521091) (lf 8191201130125690634266) (lf 6107521091) (lf 6107521091)) (lf 16443416757) (lf 117656670666838)) (node (node (lf 12550758563) (lf 1022431474957811738) (lf 12550758563) (lf 12550758563)) (lf 134705007239381) (lf 3195173) (lf 117661435084876))) (node (node (node (lf 10403029131) (lf 963865986225324078) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 5682263785514463297550) (lf 31339772698647) (lf 31339772698647)) (lf 999920078052524192) (lf 3473785)) (node (node (lf 84023517546404981246148614) (lf 8043744288718243676218) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548465) (lf 5903651740395191353366) (lf 1548465) (lf 1548465)) (lf 8523751535) (lf 95666572345390)) (node (node (lf 3422871587) (lf 1022418279878557708) (lf 3422871587) (lf 3422871587)) (node (lf 121510062301325) (lf 7674728328156437577760) (lf 121510062301325) (lf 121510062301325)) (lf 13872496543863466033208) (lf 112161729380396)) (node (node (lf 8707709976289488486564) (lf 1022439171941974048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 135804250415255) (lf 3424567) (lf 119861129461846)))) (node (node (node (node (lf 1597587) (lf 1015920) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 127558583975984) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 52232909905947) (lf 3342673)) (node (node (lf 783705509597364358) (lf 954862085371232308) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 94905178124558541550665754) (lf 7010456380421731205134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15638249640) (lf 11678031918)) (node (node (lf 12416393365) (lf 963882478765523020) (lf 12416393365) (lf 12416393365)) (node (lf 954873085387358340) (lf 8191102048734865047574) (lf 954873085387358340) (lf 954873085387358340)) (lf 111830139851395718072385586) (lf 126452763508790)) (node (node (lf 1035923583015338118) (lf 1022407285298987028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 990896382766727206) (lf 1712209) (lf 1712209)) (lf 3227907) (lf 119858847760436))) (node (node (node (lf 1171591) (lf 1035922480617537580) (lf 1171591) (lf 1171591)) (node (lf 92484965266054652776169490) (lf 127558584139844) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14832804045) (lf 3318163)) (node (node (lf 10805715085) (lf 112158239719478) (lf 10805715085) (lf 10805715085)) (node (lf 1423205656064065580) (lf 990888684574605326) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 1958125) (lf 1089656)) (node (node (lf 981886983751221386) (lf 981902374027870294) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973352521) (lf 6789122479731647971354) (lf 5973352521) (lf 5973352521)) (lf 9224480056518695862450) (lf 981896877879017548)) (node (node (lf 15637815465) (lf 1022431474689376278) (lf 15637815465) (lf 15637815465)) (node (lf 14430134419) (lf 1044949475913236548) (lf 14430134419) (lf 14430134419)) (lf 3178773) (lf 1015862))) (node (node (node (lf 1253521) (lf 837765196658720814) (lf 1253521) (lf 1253521)) (node (lf 103915996881045) (lf 6493974566855176880140) (lf 103915996881045) (lf 103915996881045)) (lf 14966988961) (lf 3457393)) (node (node (lf 7748434236364146507923) (lf 8053981238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325103) (lf 8191075026037589147668) (lf 12819325103) (lf 12819325103)) (lf 7584194637) (lf 94566926385196)) (node (node (lf 6375858203) (lf 126452159610982) (lf 6375858203) (lf 6375858203)) (node (lf 1794251) (lf 8191210137324945391642) (lf 1794251) (lf 1794251)) (lf 8121147479) (lf 119855693824090)) (node (node (lf 33538393350181) (lf 1022407286104293408) (lf 33538393350181) (lf 33538393350181)) (lf 8117540287063797563540) (lf 3162407) (lf 13691125836))) (node (node (node (lf 11476787339) (lf 95665028628526) (lf 11476787339) (lf 11476787339)) (node (lf 34638307581975) (lf 5682272792713718054926) (lf 34638307581975) (lf 34638307581975)) (lf 811043) (lf 3391869)) (node (node (lf 117657878806662) (lf 963872583295090746) (lf 117657878806662) (lf 117657878806662)) (node (lf 1515681) (lf 7010456384819777716246) (lf 1515681) (lf 1515681)) (lf 8523735087) (lf 963869285229969460)) (node (node (lf 55528894341157) (lf 1022431474018287628) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707800064226900869260) (lf 7969930276531855818784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1040507) (lf 11543543852)) (node (node (lf 8707709976289488437388) (lf 1022413883442593828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 9076798002144061571270) (lf 3359035) (lf 14362329174))))))
set_option maxRecDepth 524288 in
private def p18192 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c2313c68b0c99185e34586268beb1a2c2fa400d8cae0032309c6570c25176e32b85da8bdb195c2f646118cae185a2cfc66d0b3d183e33686108b8719b42e145e58c1e17922e5c60f0b9518b6320862c8c4b190431244bd8cc212f231fc6610cbd188e33a86728be719d42f9461f8cea188a30ac6750c8d183630686148c33183430f460b8c1a18622f8c63f0c1517be31f85ee8bbb18fc2ee40818cf202022efc6790bbd147e335851e8b6719a428f45b18cc6147a11fc5f1047d013e2d9804e8b5716c402745a98b56013a2d0c5a9009d00362d0800c8b3f167c006463789ea124623d84908543112416a812d053e14742bf82a10976145c25a859b0d1a1a0431b842a853b160c14e42a38b060a8a14fc583053d163e2be858e8b3715fc2cd44278b02109a215c5810855108e2c08422884b160421244298b0210a2244c4790911122e23c848a983f010460f4c13835e304a049c0c10125303e0208c449813161c6074c01835e30225e9c02f180106660218198833b010c0ce419f8086067a198c0450661062601881888867161421942b18b0e0ac221bc585086d10c62c28430886b161421a4097805a025a04ac02d01290c2e241830a81df00bc07740ed805e03b2075c02f01d5126e240849a81f7010407d40ff808203fa07ec04101f9027e01f809e81f3010407c40f1805e03c224cc4810931125e2408496831700c40c5418d8062063218ec03306390c6e019831a864300cc190431f80660c7a154c58705510aae2c382aa855b161c15642af8b0e0aba4acc57d17a516762be8958887b161421e419b8086066a040c59d001901fe04f807f0102135a184c33109060c2429f4c77877a0efc0104c7589f61242639c03f00860872638c4e702fe07924acc5810afe2562637c045080131b65a38b1702aa2ad2635c013002a04e2634cbc90c8515a623d84fd0ad2064c24845958afa165260ac54b09c6162e2be858a8bc719842f1458d8afa16322cac58b182a1652633c4450b252fbe5f7851e98cb05fc5014c638346285262dcc5b009d1926330864898c313ec24745ad8cda16b402745d7809e175c0c04c5f8a96138c23c826704ca05f415984890b1619ee32386750d05199634086650a3d18be31785c18cf6170262ec04f0116316e30385aa8b6f17440b640d381a616da2fbc6750bed199e2a986318cea199c28f45bd8cf216f2303c67b0b6d175e2eb85aa8b5f013c2d786328bb318c4336861c827b19b42ec413b827a005c09d458997961534255858887cf0a84303842a87bf0f7c29383e68c0f181c307863c98b3160c1678c488c5719d43154c218c1e181a329c6610ca51a262c182cf184117fe2c1823d059a0a722cac6890bfe15fc2ca85170539315e2b2844b0b2531565f5867c98a7158c27d859298a3141426b4c4f86b20dea5e3c41707b910f61ad83b5087a10d25e2c587178a0abc5e38247049230ea623c5af009d2f162c384d503ae07645e245f98cda17e22fec63f0bf930de1d783f09833105c60c45a789ee169a32ac4f70b2512f632a84bc913b161c29e8247049230dc21b467f8a9a22722d1c5a30cfd30a62c0835509d230a2618c58703a60b7c15645a78b02311c2d38c3098330ecc20146358a5214f41f045a78c6a164c2d3850d183131363458634986316042138425096630c25f2c587026a0d945f28c4a8b3315fc2cc4c4b8b0e076409a82ae9893159c2cb4c478afa1a2434685a70b4619f431b8427084a12ac2878588988b035407f4407850a088c18143b9876e0ee40104401880e14bc200436189fe15fc2b382d90b290d761b0835d0041310e2bf8589184631062bf856309f6165261fc1bf094130162408501065e15b424d463b86b230120cdc481090a066a2d2c5a50c7530f6340863698770d9461b4c39810a04cc61bc36300412f9e2c98be70c6d30d600f8138986719443474c318a2a164a617c483090a008230dc6610c3530b6284867f0d02196a615cbc90cb130162778c0498531a342d186370d12169c33e85890a1e108a613c4f7184b15fc2ca4c23982a1a22328c6750ca108360e182250419308611e829c983f046c07c4c1d89ba306e2be85888b2715fc2c94c198cfa162260bc635182b1a2c33e45e78cc2179a609c0430332140c5f94c11805a034407545af8cae16ba135c031035e05e40c5426184c214a41354093805a07c404940d38cf6173a068c0d301a214fa607c24105513036298853d07fd302e017811f00d530260bc8188980f27bc19b89f0980b161c0e684d6980714041ac84d69803033c0754bff835a0a3a5fec1c909de0d6c26b4bfb83e62fd25fccbf5012a2fde27781f697eb00b404945d78cf6175a5f9c1af008605e40ce4bf18afe159c16d859a97df199c33a860297db0ed421c8bd78b0a113c5eb4beb8d1617fa5f4c57f047a159c1518bd10b292f9e2d1868c97cb14f421b449f893e10da5f1c587039a0b0c1564be1848209a25efc58506b610d25e6c58517992f7609682a282d303d40b44bdb830e01aa5ecc5850776114c5ebc35f08612f562c283bb08a60d7c21b4bd38a9e13ac15d858a97a31a34300c6810c012f3e2bf86350c6e169c2d1867d0d1a16242538592979b0d7c1dd8436979716041d6842297931a2c3444bc7886a14f41574bc5886a127e1e083c30041127624e8069093d) (ReplayFast.packedGroup 6 0x368608a8da09b7312146d449bd807a00e44de4db7890212140ce4db5890a36ce0dd818a8c4b1394189862493db27b41e589f287ab120c1ea831e8d471a8c352806a8d3f1a7c350806a86e30dc41a4831c9b6309dc4d84da5805e36926d7ca09135a094c5154dad9b4e1e6a2f7c5ef045936ae135821a9b5306e40c54da793ca277c129899c9b4b033c03b8c2e87b30f640784da389ee156c61245af8b5e1052319c5ab0bfa2ffa308c6110c65368606680ea9b3f0c1c18f43fd86be0e621fcc3f907fa14fa6cec1b30339323e12381d70551125e24d8c8f092d366e27781fc9b3304d46694d9782422f4a6cac0b919011e263c4878c9b270d6c21d8432913b14f444e4d9189aa075c0ec849e9b1f159c6124cf7890215b467b4d8d87c60de41f04cf7876633da6c5cc990b25305e60b84289907306c64186829b130cbc67e8c670812126c60f81b5003a06626c3c11901f93616313867c9b071a1431f85069b03017c07c47898f121e4a44ec43706ca22726b5c3bb07fd35560c2811e98cf0cbc2b683fe8f23159463345b78b5a16da3c4c7890f2213dc6b584dd183619f45e48d551849300e2408c029aff308434a8c249afb35842444d7b889a2f2a2f4c0ad045a022c30385e89af335842b94d7799061a3a6bacc25096a0a721e4c5f30c4618c412c83c90aed35ce2b684969ae308e42d84d6f838a0a726b6c2230a1135ae3c785450f15354627b855b1aa23092656c53d0c1a32b41574d69874e313a0b4c2db02d1359e26e858e9ab7356c348411f84822f84131811f01d93596320865a9a5734ac3474d63891215d46b0c6410ce133fe3248cfe9abf2f246124d5d83fe07ec0c281cf0041356e31f85088f13159c3c44d598a9e0adc2c54d579856164a6aac2db0f11354e26e854f1835354661585069a9f094c0c040d981b2035c29f4d4d80ea02dc5fa8095013e33be1ac850519dd352e00e8cb89a9304dc668809e870b0e14261837c8c1b091c0eb82ae8bbf18741d241958bbe0654100809e86e70dcc18e439b8b5217040724395872a0e6a2ddc3150c1a16ea6a3c4bf09920e02677c4ef19dd351606a8c1e985b13746164d43860e0c726a0c0db0a7d34fe06380e49a7b05ec0c541af835e066269dc1bb094900260718009011534e606780ec9a6f03240724d3580ee02522eec5dd0b8d146e037809a8a27144c28d8d33984a34c65e8829c9a5f06dc0c54c2d985a306a696c1b9031134ae31185749a5311145e74d27894e3092692c67b090d348e05380a516c9348605980a91551347e63b84029867158c6208c330c8d3476298853d080519ce1a086729a37188c3474d1982e206020f6c1ed031103c609080f09a2f07341564d1584920aba689c11701f9344628084d69a1f01dc09c4d0d82aa2aba685c2b1049203fa684c5430b19336e1d58cda9a0f15346244d0583a60ac2681c35506dd340611c828099ef155c29f46938c7a1694610869319ed33fe0be848899fb14042b6832f092d0d461a884a499f705fc2a9848899f30b6c3224cf785aa16642cb84b50a2e0a8a67ac2c3196933ce15b87a499e3072410f4cef8392135a676c17f04ad20f627184eb107933ae1d6842499d3306c673cc230b2d33962b6853e99c70e9c653c3590a02329a670c4b70845337e03a80209137153c2a6889a99a30b7c6684cdd8a86306a66dc0f507e310341f843cd881a0f3266cc11501f1335e619856899ab09041554cd383b20ab2668c1d31945333e07f8c0f01ae0aaa666c5430a9a24e2665c5b10cf933262a18c44998f03d461b4cc589aa07ea661c0f50ad630da660c23d053d046e08d80fc997f0ecc1f04cbd8482099265dc2f7043532e608b80f8996f12ac60d4cb5839a0aa2659c2410a7d2f3e2ad8543179d32c6271854b183532be0e68ca2995b07641dc4cab87fe118c1c94ca9830a07da2c4c3ad0b112f2e1ad8bca994f0cbc1c94ca385823022650c2df18e92f3e5e78423095612cc65045898a9a16245e784230d1a328a652cbc90846328e25985929943164c64fc68d193b168c60d4c9b881615ca64ccc230b15325e27884d6992b063c191849a992705041f8462d8b16315414f45b38c5a16ca648c3b307b9323e0da8198864f019c5e6832708321a2c2004c8d987a108a645c54d1889322618a860d009d321e2a28486990b15cc313866e9907188c2b94c8180fa027a63fc5a30ce131f606a8c7b823203e263cc5450ae917be2f785aa98eb074c1544c6181a203aa117c5ab0bde08ba33cc4e50cf1317e3468c3d0cd53126275858a8b1330f42d185888c970e9c1ac83928c4b121c1e686250c9531162748c1a9823150c2748be917f3305c60d4be9875e2f761aa8422979710ec218468b81aa03e2340c40107fe0efc07c46798626121a33ac1c705450e5626483948ce70c1c198466d881a15ca335c355179519a62be8c5e87cf160c1f3407f807e01fa2c4c57d0b11198e08e8c10893f161424f4661805a2fe232fc58317b9195e1678be88c9b11ec63a464788f63182106c4f9041919162bf8c48892711ec249448788f2121a071c02701c5123e23d848e830300a40c0431580560c52045c02501150236012808c81ef00e407b40e7804e039a04dc0370135065601d819481cb009c0724325807a0c922cbc57f0b2d178634085e08c831a0432245b18d16)) (q (ReplayFast.packedGroup 6 0x31a41894693825a112434984249cab0eb428f4ce18c6230f4670451f8afe147a2c4c4450b11394e27f8c249ca319f45e48da29c9f13dc26e8c989abf357c33e46038c06393a28fc5130a3e18c46108e4f8d1e35d2289c4b90a250ef6224858883ab100c20085350a720efc1de804503a935c61e4868283ab075426b4b73959a2cc40a48b7284fb09f43184c778ac235c258dc3ab16350fc61d583f087f3011463b83f901bd30ee266853e8487090c61d4e4d825a202a6b6c1971ad9392e28283989c930cb46064e4782160f3a722c573078e321a721c3bb1c832f642328c669c7f13d42844e3b8ac238ea71ec7df1af61fe271dc239079138e627a855d092138de324831286db0e8c055850b09660db21e8c02700560f4271ac55d0ae938be1af844f086507560ea81d10041388e2a884df1c5619e26b2c5510c9219e22afc5470abd32a62a38e22879b0eac1e6447b8a8e11ea189c313190d19b628283928abf157c3364b8780ce01942524b719aca141a5b6c4991952126a23dc47b0aba385a58dc40d079d18f62c186390c7a18c461084b905450f262a383c895732e1c55c816316352d9e1ac8e2e961b00c401681f4803f006c00f813687e3157c1f8492389be136c4914abf96ce2afc0a48b22955b2ab4586816316e12ca655a8b1702c62e121bbcb2906ee2cba594c14d02922b2a562cac516da2c2c0b18aaa958b2b145948151150d2b5e56b8adf02c629e2719c1cd04820b141574e3182a22a12717c3a7073136460e982ac913b364444e82ae9ac7136c6b1407980f202522fac2810bea19ba716c5610f8138ae6b285089c5312fc264837a9c4f13e42844c35803630d2712c8250ffe388e2af840d0aed0cb6022832d0041388631386589c3f141410d4e1d875a10a270dcc0d1c33307c2044e178b020eb43324e159b2222741584c8d8f220ebc2228c8d0d19025e03b809699ff151426d8e071b46088c3488cff03ed32a61a384a48397072c6544e138c9218fc24481df0a1135b62818d6d0435361e6c380fd1c2304541324e0f896a30926eec55b0ace231262ac4e30a96122261dc53d048a30ec21b436586ca00821b1c3c106c610c2107ce071b46089c11486911bba179c01d8037041d17fe2c58c550bfd383615c87789bbb368c3488649190e1a3c3118e070ab638242b981131bba17ec5ff4e0b9ac21832704cd2b1b45381e27b84db1ab6368a6ffcc990cfa12d46ff43e7889204b42cc8597096a12cc28a83e69c0b154c2684d7b877635ea6b0c019003a04e267dc4e70aa613446b08cfa8d0f346c6d145e58576070c112895918e217943434c9999323092701c4dd0a9e156c6d186910d1e1a3432486230b4612242ba824f0b1535be11d82b51add134614385610ae9000e0848002827f134409f4c9f89ba327a317c4dd0c5d17f60d585fc9b9713046e54309808a0c226bfc5671afd380602f8d389beb156c6fa4169889605a266cc0cd19b1144e257851299b715ac66d4de3847a38026c7c4f71b1d37860858de09bab068c6ea40e5821203926a7c1ab1a9d31e62ae8c78864f113c193437386920dca12dc1b904b534660d18d18990f136c643451b8146146a0f6c1b703d9348e0548d229a4302d4690483d89ba20f2326c5630c99191e2b186469ba302dc6e84d9f80ea378a609c11d1a710f561a08d9e86970d2c1ea417982f2304a600c031180135fe1678d7f0d1138060e282cf053904fe06e8085027d2b160a4814d1589327e64f8d8e8c5f32646c7410d821a18ba6ffcbeb053934ce25384ad1a6537f619f80b50b4137ee1a684a08c23141464043eb87d637ec30884149bf70fac1924a8989860e62307c02b0c1e16b40038314818303045fa437782a22a22069c0d302d9030e06183771a6937e625f84cb03ed174e2f685d29967021404184d68b970dd418e41af82f206ba24fc49f02660082110c5871965086611084cb043105a60b485cb0d2a2fc21becd9f06f90c7e241831e97eb01dc5fa4df789ba35626fac5431b15073e0e780869a7f071c32b4101820234fa6a0c3950ce60c1c1ac85010731037606e8d409be701bc051808c9be300ac19d8c469bdf00f42db4dc786ce0e920ffc0c31b8d07d60fa84c503fd173e02f8292801305b400485ce9bdb0d1c1984deb817e025218dc0bf17e90c1e1838341063537a6057836b0119379e03a80b7012934de03b86608c0f004400a806a81a3034407640098c0e002212dc25b031501ee0848d3680f301e403d84d68007009c0b685cf0ba217042d6800301c937961a6831e8737009c1cd4de3816e2fd26e8c5051ba13786064825301c5377e01d85ab8b5617f62fe828e8c5f039431784149bbb00ac19e8c469bb70fb44e346418c82193a6ecc07d185d268e4cf8a01144209544d14997814a265a6ebc99d021a27ca631cc631411375612a8d189357044408489aa9ba702dc6e8c075013d177e2d685de9b97133c29d84850a4a07ec0fb8da51b95373e0558071011534be2428d2e9b9b02d405389969b9709940c54dc9822a0334076499f9b922694127899e9b9309441298a029343283c12889a09b8f0ddc04a45d782e2175a6e2c0ab016625fa004c5c10011370e1ed8379064117c62f885aa84bb09746dc4dc194920cfc5254dbf943e069450a4d5189b635426dec0cf01dd36ee5e980531b49) (ReplayFast.packedGroup 6 0x319c45682c7107d169645182c7107513ee1598de318421a5462c8443038a35fc27d84f707562fb425a85a5088a251c1d9841718ce257a2d2c2b303b612d4322442b98421a5430285a5075e11142cd84b308550eae1d582b30cca12d449d84f71afe07141638834896b158425a466587560acc2b08513113e12d62a184b48a27152428946038766105c633451385661584167823d0c06188c26843ab8566151c28982cf0ac208f41d58665058e3954322c83b12a6071432245138ac212d21d5c54705660b3c2b0823d0a3e144c1d584b50d02251c45084f7058e35fc0e288368d0315841598547096a113433282c70d0221040e28d7f09f6390c4af4681859e368c34686011cb23302332c5610566151c25a82cf047a144c40f8e7d114d12d611e82cf1a66162c25a8c988c8b13dc6bf46299bce08722e7c0610b9d07be13e883683d707ac0f784d68547383c15144078a12141c6fe8572823f047c2038809059e24344024407823e101c13e87fd04fa0b3c2a38e750ff1101e1678547080e18a440f8da30d1e188c26887a88c530b3c2b085471bfe39d46bd889909d2310c45544079af60b3c11e85470c52191473e8da30d221a3c31f86230cca0b845ec846d1246101a332c6290c8a113433282eb17b211942348bd50a0a0ff401f807d026e0074008824501aa033c68f852104c91996332846d17b119961678da30d1e188c348863f047a39f427b854717aa049c32b84ad080f101c4ad4645903e18a616785471cea0b3c47445f589fe34fa13ec2db0c8909c62288ce2823f047c2a3827d04e2241c48b891d11fe137460d86830c56331a138c5610a8e17d427b8629075a0ef447e840d088a1e44347862b0c4630dc654827119c118a648282db121917d648089150b1223e213ec54704fa0b6c48b891d09ba306c3418651122215b426e854718361a0c311856108a20cbc26885730aea225c205828518ce1a0460684010a4e384213ec11f0faa15842a3827d1cea1f4a13ec901077a245208fc66511d6047c13e82db104e38f42be82cb199e394c6cc8c8f08761b3436887ff004218a41b1427d823e23ac16d8827089a0eec1658e531b32323c2a384dd0d9a1b4460d836505ae1a0c23287890ca231d4724881a823f23ac4878e41104e38f408f85610a8e1ffc3d580f5050e08e42fa8e24823f10ec26e857d0ac2151c1e2824119a2306c341861f0c5620e466d8d93179604cc60785270752047c0d7827d05d609940708a371285336e2218cdb128520e626e854718361a0c31186850bce19242be85611c8a332c244855f0aea05f443b826f09f20834616883904462fde0e68bf69c8323ac48788271af638f62a384dd18361a1432487e50626204a487c90f121a19143fe495b88a6256a487c90d1af6368c34886490fc60c4c408490d8a8e39d2475c8eb05b62082475c82111d619143fc48eb903e151c47448ab889a390c45548e987d238f42748c4308a62052332c66505b61f52332c6650fa9101e27a84068ccb151c33288eb1b461a342d18e7511de1a3c31586910ca63904474890d05c22f64234835f089a14147218393121e27061918646921b137c6d1868f0c461a4431f84f717b211b42038453121d23ae2b08547122a23ac2748ce91886110c4868e431d0919963ea8d7b0a8e19943228e7511f919966bd8e848c5303d420683ab0ac2151c221845b19b6270431486170cca19bc73948e991fa31144744e858c8a23e22c6c3ad08922f3a14dc68d0b4632dc14d858c9a030a1c6804e678c46151c23c8e66993334cc64c4689875a12a225ac67d096a2fac3444ce5890233926b9c5031ae53a0e3468d5f8b4632c2663c561081a111c6634d2781ae03fa5cfc2b90bfd12a669384a9095e357c60d46459c82112c3158644963713742be85471836332c34286830c92188c722462f89ee18ba12bc5f304ad28de2a38b1a84fb28dc598827d173d3a062248424999711e46658cb09cff0ca41854e53849204cc1554383806600b41c14e3b85b2394a349c3ad0d2533961dd8ce48a270a1c167823d0ab6160c30185131c75197e167823d086210d422181270cbe165a73ece691b4539ee00e81368ca3158432886231c7209cc2ba4e418896336a229c3bb08a6390273cc0d901fd35b66c2856883a307446b64e77810237f264ecc9d0ce139d627b8c9e9c8b151c7224d799af2321a5f7c5470cf1197e5e882a28c7b15b41978c671a8a102225bc449096d12ee0c98e38896f0b3411e8583075a04b431e842b097612dc5f7865e9a4f15f433286310d1a1a0c6934e7384da32a231ec2cd047a04b431e4e718ab61952737c4f70f2133862c085930d1e33843464deb80ee37aa736c2dd184935be16a8d6e9927112c6494e6b996604da126c489049a15d25f3c4ff08922f9a31cc6310c72108a734c4790ab615fc2a386910d1e19243118e679c8a18c2732c4cb03f50f3e341861f079d349e6938c1a851b151c209828d0aed0d961b18365086135d65e48beb1ae9387664d8c66996f30f42d18cb71c3937fe16a82b7047634cc6ff8d588c6706b43194e638c46157a203ce35080e1422730c2b91a0d397e3418cb09cbb136c25e483d907a306a600c5251802098a322c68f0c8917fe0e285fe9cb7187c3418c449cb3049c5ea4497865e15b4280849697cf2f9c3354e579b46))) (q (q (ReplayFast.packedGroup 6 0x83e08f855b1ce2136c27b8e7d1c1235443488299035a2ffc05a8e13041e17ec2f6822c8bcf08342f38665823e155c3d845e7841a199414d85e70aae23c47418e708ccb155c10685e70c6f23d408f88c68c13380469b45e78bce155c3f945e7841a156c14d85570a82138c67482dd05b6334442645d78ab639c468d84d08b232e9456482071735162621b84590869158e3c783610f79096e29385211c320ffa106c8250aae083449c84f704b637742ab829b127a3a0c612425b904a155c10688c505b20b3c43f886e841b096c10688250b1221ec2b182d911a1158e106825b0ac6234410689510bae20922c4c20d04b625442b188250a82162473a88d08b13162466889028b130b3c468425b8b12110c2938bcb104a179c14d856309c61504229825b1886205a12dc29b0ac632c434286490bce114c1af866507d2162441282cb0b2218dc282869304b60b5430446938a4a148c0e98caf192d18de14d8cb10cfa2f2427b85410c6e22141b088d88c6f32c434286530c9218dc616825b040a2192332c29b0ac6138c412854108a62574621866505ba2222332c8df059e334448945e78b1220942f3844b1289179e2b188250a82179c464863b85b639d22f3c825089616222b1c589041a20944b289570886149c5e5892d0536158c6b286908ac7110c5e5892d0ac6112c4a5456386be13dc26d845304b6388c4b186430c2a158c62086270cba18dc3238507040a0c8c1cf866d111d162610685e712ae20942c484f705363a0c10688250b26159c46845e7904a179c2c4460991f635ec47645e789ee0a6c2f3868d0b4632c441145e78b26159c2b285e708a623222f3cc5311b116262c486850c920a6c2f3825b1251179e106860912a1162641e896487e715942c4420d904a155c2a08693041a0fcc49c887f118a1a0443743f38536083427185410aae209434983f31176237c66884f710ae32c4342867d0ca62f243c88645119222fc13888d90ac6310c332863687e7209416d820d104a150473a881c841b155c41286930a4a148449e896511c624641d684f70ace334444782d9114224b42248bf10d221a3c2f386530c5615a44b1850104e218ec4a5884301ea083464a83f2914333444478be712791a4e34987f0913313dc2cc487f99a223ca429c44717d1210616381f4907b32c414d46459aca1a1214dc29b101d175e2a08e7485370a6c2ab87ea85370a6c33e8bc90bae204c41e86450bae20f440982db10a520f614d867d1792204c3edc55b0f1713fc73646898a82149c70e46459b4621fa253c35f086d0a6e14d88110a8220f214dc5d71026156c40885410c8a129c3e5878b100213fc169829b0d11129e4088541195e38cc16581271836129c26e8c250d1a32dc4a646459022322c3ed86098a4e18222ebccd10bae204c40884dd108219f45e486451b4521064088541183520fe1a38d3a907314046c44837835e061c5b6483599ae0d8234ac4dd18851a0616e8e748ccb0814616429b8536309232fc2c10555195e63f8c8a8c9b10ec5ef464585aa0b6c45c462993820ffa304c44f1795180e2ae8c850c9917d62ae84dd1905175e48482a311a9169626e8e391b0a306a2c1c55b1a5639c228fc7c905461ed2289c4f718ad0d161a283308a0701f409b422f845e06b42ba44bd89d214542868bf917b912e61da84390861068e0d185d683e307c406044b7823a2f4a25ac24905610cae195856e87d70ce41f5425792b20aec0bf82570d0512a60e98c508917315423fc67b196111f631481fa887b0d5425e42a185aa0a82210c53b1801107e228860284b7154433c417b82f6096a203c0291bbd0ee62758b9e86db02c41b64353823e208215fc081080d0a8e08f8827023e20842b0823d1636204a14fcd6d196104062e18100838f13dc28341318b0a12042818bfc825f0b3c73a411f859e071c1a9812f023e0f140e386c70d8620441678da30d1e188c34886490ac208f42c184790a8a381c7048d51190e134431880b505160a2419e83af0b5d03a62ab83dd07c20c64074412f859e071c1a9811f17da202208fc2cf038e0a8c08f8353025e151c3f9412f853e092c0ed87f3059e368c34684f70ac208f41d68e170a3e1b1c36182bf097211f423f86090cae04c4097800c853f1ea42a48561096e1fca08fc2cf038e0a7c14a811f0fe60d4e2a18e748547071c14f8561052a0a8c2a384b7023d0a8e16787f30a86383431741c7903e191425a85a50a860a7c1678561047a160c35e86bb0f0233cc2ab81c70f1a0724119880d08f2138c5f6880505461f7c21f84ef03ee07ec0be818501220ee42248c590d221a3c324863109160ebc1868bc70ff1071e0e38805101a11e4271841e838f17d40938e3b0d22071c1da8439087a197c3ef83530842203220fc23d0b0638ec2fa8691083e1a3a210c47909ca144a20fc6310842144a151c4e919d23114254841f0cfa2f245f582a28c8b1fbc32282cf0ac208f42a38689103d191614f8295023e1fba302c35f089e10da2d2c2b90969144e2c184ff038e12f227dcc8709a20c3420583dc89a315142b9442b8a8a384a1f3cc5f0b3503a6074806a8757152426842a185422f441f3429f87562fb415984b50a2613ec2d2812d0a260acc25a83ab17da13ec2d28561047a0b3c14f8c2108561a546d18c591882110c4a383b3082e) (ReplayFast.packedGroup 6 0x1cc14d84e30a821a14324848706223154014820d0d06188c2af863f03d201ac2b985750826083c1878181185a141c05a83a5047e18743ad85ac847f0e9430e82710eca16b20c0c30f001a1a0c3118181047d0c3e10686830c4600342af806b129217b44b04181841a0a8c2af806b09f20c3c2f6818119a221da187c7cd19a2221a11fc00d041a05ce341862300e6157c03588cd04e22372006c0730536138c2a086850c92121c1878c550052083434186230abe19f462686530afa01ac125855d18f215cc1e38ccb02e60c4c25984f309ea1da44a48d7b06b211441d38955072610a4191812b025a04a4249800d04de08fa189c5410afa0a6c10686830c461a1432484e30aba121c2b983c71996104c2058c790622157c31f865300d6149c2908491091e09bc19183130a0e252422883fe862708342ae86850ca6124434186230a820a6c3248c79041e3154035824b080e02d461688e080e70a6c0f4807284b7138c23f848684630d6c21d837a83df0b04157418191fe0a8c466409d85461f02039c7e500d7149c039844303de2f2c0c0809d00d60b5416d8cd1116101ae04e806b0536138c039844303de149c5e585410462310c3ee4231813a01cc22181ef0a4e2f2c22584530fad07a63228c8a83030834035829b09c601cc22181ef0a4e2f2c225855b0a8232c433e8bc90f160274430845310c6310c16d884a813b0834035829b19621a143248bef03d101ae0f781e9041a0a6c1e8859f06be01ac04e8e5705ba0b5442e409d80e6167c0f7835f00d6112c48a85e70626222a035c0730886149c0f784310c0a14842828cab0a0a01cc22181ef0c0a114c2cf83d1089607a4106829b0646011403583fd073e02742f387cd05aa354204ecbef0c82191a035c073088607bc2938bcb030213c430283270b3e10dc29285230a42353403e809d026e004406a8403083601ac1188187108106062938073088607bc30284530a0a08342cf84370a8214942918521196604dc06a84030812102c191825b03010c4e29381ef00e6110c21b812705aa18141e881e9041a0a6c5f783130c8614745f586748c0b167c039820d089623f408f88ca8b3f01cc0f781e905360f44106844b0c0a167c72b85e68c0b0b7416d8cd110b10f46039844303de149c5e5844b123e114c49383d105b623022f3c94708a6257a20cc55b0831167e41d8c40830306043e643d180e6110c106855b0a82149c290859e83df01cc22481ef00e6110c293852107a2234c43e844b06c2250434888390ca615a44a743d1841a156c14d860907a218143c743d18536138c0f7807308861504293852108960b6c2f388731072310c43c41ef841a33440f78cd1040201cc221829b0a82138c304878f08960b6c47b83d118861f32304c20d023e1ed220cc68709a1096e2ad825a86270a6c10681e900e6110c2a085270a422fbc31286430816189c31442bf862619ec645425b990a191a0f4c20d00e6156c2ab81e904b60afc30488c306c21a4434786530c4615a42f684188bcf18c414d425b83d2179c0398557089221aa0f4c20d03d2179c039855b0536155c225825b0c0a21a2318ce8306c11816741878a84b708340f4829b09c6179c03984430ab6155c2a085270c0a18f4658867d17921e2c426886d05b6310a0f4c5e700e6110c10685570e9a1d3c43888c7023e0b6447a82c10c1224d444e8133089624c422981e904b5182622480728bcf08342ab85e719a218da2f3c5e719a2155c2a08609116639d447845e799a2179c304c6650419179e2ab82db1165167e6198c4106461a3c1ff862319351066224893287a31414293852118ce0cbc67e8419093606d425242bf8892112c49741e9926e0c8c61941e583d202b40f2420f835631520f7c905023e234a0c0c11f11b504f66268ca481970d5464640738bce07bc1d68693041e08342ad829b0a8204f439d8737122a39c426d84f70bae39a42c186910d1e1a3420986490c7e188c61e8c87091233ac211830f035605cc03980cb057d04f6349820d0ab619e42f381ef075a1a4c106855b0afe0a6c23c824b0a821a44347868d0c92194c31f861f0c56188c3188c3d07a233ac335842300e6032c25584b306ae334430485d70b06141c2848489082202d41d281ad02e6187409e859f0302089437a4609841a222c3dd8cc70ad2251c2f6895e83df1a4c107820d0bce0a6c2a08609105a33440f7482d8a820a6c10685e7041e1a4c304855b0cf339c42cb82dd19a2222a304c915120a39c42eb8691081a192447e86791af623ba0f7c693041a179c14d883305821a44349820d0bce0a6c2ab8541107613fc31f8649105a136c2c18509044a1224142822303de05f413081f51c660734304483b8d2219245f748338d1e188c3488649111621f4189855f10ce35ec43a482d8f76254c495827d1af6251a0f7c83b106620b46bd81ee8d270a6c3498e8318a51a4e106829b09c6156c2a08ce90536397c14d8e830d251e3e45b8cd110a11a4e31185e7041a156c107859309fe1a4c73182db0bda22d4668884e8d271f3466882db10a91a2619483928bdb1144344420f841e08342ad829b05aa17b46738c148bdb083414cc11f0f7d083e14d820d0bce083c20985d705320832107c29b041a0b5408f820f1c0e1eea107c20d0bce1504125829b05aa083c14cc11f0f75)) (q (ReplayFast.packedGroup 6 0x1cec02880550a4a14ec1338481090a12440cf827504e633644da449180aa0144165873b098e133c29d8481090a1494100849118e6086c10f819d17e604540d0826304ce0b1c2f58d9f143e01ac4ee898500e207842f4449180a20b2c39d823305ee1242249ca2b1b5e09d437a41939062242c39d8485031a064c44b4491898e133c29d85250842098c0db821a843b28ac1398a1480d728045048273022a27f202ac8e100aa1d9417b848111ba01ac42d84fd11ae239c27182230e7614ec29285090cba196c30a85a318aa30540be82630cf501ae02a873b0a761494119882f036e0bdc3b282630cf6235c39d853b0a4a098c03540558cf2120446e87270e52235c39d848511ce152c10e88e50aba28ac50f8491031e067c5f9820100aa0acc17c8c1513f61a14341810f0162194c311822f09260ce42b9421d91ce120446e8491043a157447244918cf2287c02882cb098e133c10d8a15040a216a10ec48111ba13d446b818f17e6124402a864f056619aa028c481093a014202ac8d70e76133c29d84c10a4a0152035cc651129014602888d711ce28f4172806b043901560fb8263105e189c44a405180aa0bdc02845ff890212140d8819c86671d6c4f24291841e1c32028c0510522014416f8333104e1f5440987870a960ee2199c05506660b1c3d545f9936205544c645eb805e1214241807d019e00822e1c4c7099e0b9410f4291898e133c148821a8667015412580510e76131c2678481090a0b9417c821b13d206745f980650c6e2f4c6d089d3028226ea028c0510f250a7e440817f10510a4651e8115890212140da819c80ab014402a8a2d0e76288429d811505220a1c650889085231cec148853b1942211a148c53b14421204292826304ca2fcc14f41158e7614ec292864d1372045466c8264822b045432689b9112e0bb450c82910162279c08b8d1301f203544e88bd50c390a4639d8a21022a19344dc82ed143206b445788a909c6152c44b82910bd617fc11642918e7628841768a19035a33644d2810b0e1e1c2c2fc85c30b5a0a44519833305460f1c0738065018a03e2326c73b144212042428277141e06740da8a32822b1cec240848504960454507819d033e085c5f98065132a268c32689b902aa2f4c4e8464d819a03e208ac73b1442092c24282771372193407c8065022a062c4cf464d84961cec51080cd133e36d4519405580aa014429d8793194218c623e87aa8c3b04b4452447d904e0adc3ea421d8e7628f4176863080ab014439d853b0a4a098c02a81878a76061c3ea8ca10f25061e0c3882705721e1a0c3c4810a4a1cec29d826317e605f41328539099e061c10e8dcb055e1e4c23e8cd90c3a1f54096864d101518764e689af04ee273a10ec481044608cc4408893111a138c30e874e80ab12045f984c7099e121402a803f0dee0624119821c8eb736c44f0474f9c56315214fccd90ed1064e0bf8a0080a31d3c24084850402067c3ad819314220bb4172805112160a7c48e4051941e282c267853b055e1f74028897303c61e1a028ca0f0e76283429d84850a4a1e3c0288265031a20ac0ef89fc80a336940288bf48fbb14ec26782af0e76283426081fb0f1e14ec26782af0e7614943d58cbd0da236923c7c24b1b7626823b4c9b904ee283a3b2c4cf0a760bb417b82a88e9f1d6c14a8481090a08040cf81930e9d1d6e240881a8e9f0b84508474d8f9a064c42f473b899e0bac26382fd0d26086c33c8a15143e28f4102879288fb131c26784c1046611f239bc4511b42306237acda1138d0dc624183708d2712042428d9c8d0f27b44ce467b91ce225415b88bc8cf3120424e46758f0e1f5415c8826837f06fc1e341b7890a06da335c5a31829070624081c11bf519966c6831c8cbf25c44f181e113bd19164d7898b02922722321c9df13ca093c4f346318982133c0fb8631143d19060d581ad13fd18f618683e28c6f28145118253134d18c6292853b04c628ac5048a33049e077c415408f806214ec2928265019a023a1fac48109060fd4198408f985e13042418d5d011e2f6a313c2bb18c9189621f831c8c3b13e427a88868c130b1c0c44605836a066a2fac4f50a9630b20dbc1b7031117b606a8dd88bcf09441298b928b3f12fc544459b85761a8a2cac3af1a5115f627485431b0631122abc5430be9148e40f87cf1042155c291440980820114204455788861eec16d855706be12e42be889b11d115f622184b90b0a090467282db1af633342be89251886138c490457d85b613a46228c430cfa2f241b08cd11105155e3dd854105b623a2291c82108961fe2288c5311c3513ce1d383848943191c3e6449b89de35a21e0cc2f0b0a003429f83c1076a3554010438389aa13141c144998b9e0c0a243c2db05ba215a23fc2410cbd10a606d81388837027c6408cd286870d0c19844138aca112c2cd44078b0a30ec21b43d188f239721e3c48109410c9e2ca83270a2234c2193cc250a1a1652167c2cf1b1d0c4e26e858a836700340d781990366098a188c1bb0311075e12381d705610c3e0778dbd1a290a6e2778c02847f01dc010420f801a00c40178266841b126c41f8498830319bc26841738622121a035c17d091500362ab806b001a1fd2014c0b50bbd00360358827053632c410680290ac200340b940738826391c2bd4029801a) (q (ReplayFast.packedGroup 6 0xf40578027098e13344f88a4708b20e4a025c03d015e1204241821d1bda292201ec03d12fa009c4b8804b12d2029c027404b804e25c41c6806a807b25b401e896b018e0304062804b02c625a2025c3ef00060c140138971008e012c6ca832502ca182c4bd85c9042e03dc4b9827705d225da062c15912dd03060138971130611644c0406b92fe02d4027c30112e900f601e897f016a25d4013830112e100f60138971009e00f419184c7099a110c1ce404f804e25c44b6823f12de056401ec45f1305009e055803d004e37140268984807b009c05980a1007a039c049803f00ea066c5178a1300d603044eb804f028a28d2060c48503da281c6d289a91baa076c060408f80ea013a035c0b3007a121401381ed140e039c0cd8a1302e200fc0168075185e03140498047009202842ea85db0b8a01ac4df819500ce09dc51a82e7144d01ae517802d019a038c4d440678092028413f8194807b0294013803d009a266a01ec03d01860e3c0d889c5029a293201ec075004e01341c7803d028e2772027c213013d00f601380a1007a2762026c34f037d00f60a2809f042628e2013c0b1016601ac0f88a1b00ea07fc50e40038cf20454001834b149d000e08a83190202000a004c4851b7e07b46314003809e009c02680490342000c0338485135a00f46dc81890496076c0478009130902ee05d819e811f000c013803d090a07b43498dbe809f009c001825d007b1a4c63140279496019c088811506320dc42408483149202cc01383410ce60f5418e83e9078a0d9c14f402780ce045418c8371149202cc0888dc10906290c01e8027130a00940278619011e371c190408f80ce044408a831906e2009c4c28a4901663704521803d004a16a42e08003078a0f6c2d789ad07d2023c0728119018a03ea013ca43007a019c08a831906e2292405981111b82120c6e18379135a0c8401383c50685000e08a831906e23704033848303820c7c0018a4b149226140598dc306f226b4190831d004e0f141a08a43007a0d0e2d785a9011e17040d8807b13b90326064839a863f068424084851456069c0ce8a148007019c05581c1022a0c641b88dc1063e0f141ed800313590c7e03380ab004a04541ea8def14850c6633c8a4e819b0104066429f867e0e942ec8414852305044df422d82da174c11641f1816202ac4ba41e38222040c4e141c18222048e0878a2881cf02cc4cb409993ba05044e3408f9496376c5214067822a039c04c812308e60be4033803f0a5a131c26685390a76130424084830a4a11d4230830105fe0e4c1a0867307aa0c7420183e107021cdc6cf808f04c5068e3d9811f0f8d048e23680e6813319e404c899a81cf04544fd834d037e07041a18115013226340f189fb069a0f1c4f289e3035a27c405a899d0216009c2418de5078a0d3418e803f006613342608485036a06ec4f089df1b4e00ec09189f306960e0403a8021018a039c2e285c7188e17f4603827707ea26c2091c03b13c602d44ce802708160cfc14881230345078e24189fb1bca0f6c4fa40b793d2277c0cd89e102e2031403a80b7133a14e429d89b101be09fc0f8819513ce16fc0714123890a076c188865e8203120c1a686251bc903a60d281e3040e17a204dc6ad0d82047c3544099822a026c07489ef0246120c1a0831d07aa12043398099098e13341cc83fb136204041bc89f482030d9c1e284cd098225c41c08df307b616e4080899c824727bc1a083d50a7214941b8838913ee058c4d883f519b20f82074c475022a026426384cd072e131c266848107321144339409b822a03a404d8323013211d414f409b8902120c4f8834909220c744b8836700de028c04685b50b7a026c10089fb0c0a27841038c3f13c503a61918099098e13341cf839680cf00cc29c848300ce0194029805f02460c7c18e80e90a72149418c83e1023a181c075449189060d242e5425b8a96096a0d8c04101aa06c21a1c37113e90a7e26384cd072d0a4629c84830a4a0d343328de484eb131c1cc4273807e337a066c0cd185d08fe01f85ea843b12042418342842303340178041185e131c2668075073106c62428483005a08fa0cdc1b10422066a045c071015a022a0cfc2131901038e12a80e28327005c07c418783e6367a049c0750125045633c8a3e80d70294058899080ab17e40a08143131101460c3805500a20b2c26784c100d6067c6da82cd05ae064c42f8233022a07da0cfc05100aa01ac0c382cb0e760b3416b885f112e067c249419380a2061c0358055059a225c0c98287123501ae02a80510596133c29d82a905860b5c035821d102501ae2428187031a015402882cb0e760454035829f108d0876028805505ae133c29d82cb0562061c39d84c7092209d413982910e22211c10e89c70bfe17b410f427380aa0144139827505ae133c29d82cb056212140c382a905860634143876d0ede2244422817f136627f42f685ff0b85124639d8a2a822b131c26781151975067e26384cf09022fcc697821a830f124439d84fd0c3a2204449862709221204242819f00a201542ae827304ea26d4020861d030e283a313c53b0a4a097c334461d80aa0b5c028455d89021244242819f0e76283426780510596328c2ae805489fb133c02882cb194612042428491033e1cec02a84fd141a1576166874c89fb) (ReplayFast.packedGroup 6 0x1bbc3a88361002103c633e8bc90d7613dc00780cb0dda0d8438c40c786c21b52062c2b9064d030e0178031001a0b045f040a18caa308c60e407589ee1422035c54b188900463c88bed0e35003e366800f0d8a1afc2a1801100d601d438b811f0e5a334408a86fc80eb01ac362801109d61b3435f85430ab6080401180750d32030c38982b91cc21a1434186490bc6188c0b980c50e4213dc2688575185a044c05040c582e6188c0e2855b0afe08ec0bf8c71051a399c0f2822e818701d403580110d8a33440d086f880eb0044362805900ae016c02e80750b36334435f86cd023e1aaa03ac6cd0afe1b1435f855b00d6047c60a86850d06192406180c51cce01d4668873480eb1b1435f86cd0ab601ac23c857f182a1a0c06180c50d0a1924733801100ea1c12062c6bf050a01ac36286cd0afe156c008847900ea150c11b826d041e18bc38240c38d7e01ac36286cd182a1a0c311855b0a8615d203ac95905760a1c11c8d7080d7004436686c50d7e150c2ad800f0afe0164019805b00d61a0c311807505261d2438e8703050e0aec2bb85f3050e08e41e482590796289203ac6bf001e334403a40a1845618ca03ac0c70e9101ae362801109d6337435f404780b2015c02d805d0b35004635f800f0d9a004436c80f10e5a047c38b4011802203c434e40118d7e1b3402382b301420042023c6c50d7e150c0168031008e1b5c0e482330e6a07e418984ef0d0a1cac71b8732808f1b3436286bf0a86156c2bf811f0daa028439082c706261be4342868304761c743248e668023067c36b400f8d8a01d4007804700ea003402c805700b6017435186cd001e01ac03a800d02e213b42a080110cfa2fac6b7401192b2162c15c86fa801f074c03a852905be0ac45f68011001e04e203ac6bf00ea0314384854900ea1afc06281810ec607543ab86cd088a030c2c18766818b06fc3664075830201ac35f81710a8601d406289591a121c0415c8cd10e6103160c086cd0d7e156c01780330d06188c2b9857508160a141f1853d041e031203ac6cd0a8607542ad802f0066311434186230ae6102c1f183a900ea2f3a0eac02f00660ecc20b83e2830300bc01983b508720f92035c6bf030201ac5f686da80d71b340168031039203c411980a103f20b1c261855b0022003c09b81d50eba1d8c3af87310e02151427b806a83ab0ed421c84348303016c02e84a50d9a07c40c086dd01e202840ea873283e31b3436f80f101421cd40eac2b3054106060b883550d9a1afc27b8c8d03021d5c74180751ce1060601780330d9a05c435f8181081615141d983e3001a075473885831852030a0eac02f00661b340b886bf0302102c1d983e30a420164008844301f230620c0c4f709ca15142ad802d0bae13446bc84450cee19c431f85a30a0e31141b58757082e29ca0b8c02f005a00cc0c081710e8906060c08195832a1d020c0c02f005a00cc0b8854508f21b342ad81c10816105c0c0873d0d9a15fc5e4861717da1cfc05b83af186e165c2d8827b0e2907062a2802f00660f7c21c873f0e8e16542718c1b0e7a1a141d9865307c6107c22885210c521d0a0dfc725023e334439c41a182fe122a0cfc11f0da90656017802d006605c621f83df023311bc1c2411584720a1c12b410188f2199a07bc3af0b66330a078c2c30141039e0ae81551631039655b81591501038e29e83e481a32d046868b0e818f1c741518732818b1c6c38082870ec1030e3928709050e1daa060c753088a1d7205bc73d088a1cfa054c6570abd02861198b0c812700bc019841707bd01d622484470eb101ae16a823b056e3262033c3411a85013e6a785dd1bc10136078800d01a1012614c8822808f1f543e887d30f9600343cb87cf1c060b6c3d6403d804e011c4d8803d00060c3426684c108ea26fc054898900d6379a023c04708ea011c01e804900ce01340278003061a14e4267853b0982012c6f380df05d20bc411882a90275019e001830d099a13041bd8de7148e02a44cc404d8092011c001830d0a721494026846707c50136023803d0142133429c804d1a6a1624220404d809a0c04023404d8092011c01e802d014214e429d804d007e01d40258d9f01be019c04f408f86120e4a033c003061a14b426384cd09821204241823108ce116409d81d507260cc403482c31b95012601e80470092019c050801709821334001830d012a01ae236837a80cf047429d84850a4a012c075804d03da0bd41314049808e00f4024804b009f0bec026cdcd132202a450d404984ba011c01e80a1099e005c17882fb0cc1011e01e80270142000c186852d099a14e4267853b0982121402389c9009227c405480b5131a278c01f80750336012c6f38d9f03da024c4f080df06f6076c4f382af009a0f644f9804f037a302c4fd808f068e27a44f78405052e09fc1f688b4809f190c19987948093009c023803d009e009c4e4803d00960152023c027007a011c03389f0808f00f401380470092028424280a9016a26344f1804b047e07b40cf80b680cf030c4fa404f802e07fc4fa404d804e277c0cd89e102e214ec292824b04c634642ea806705ce27a2025c02d090a120c139403d807a009c025804d08e2118c4fa404d815e009c23989f0809714b429c804b08a2100a025c03d009602b4013847513c601344fd404b8096))))) (q (q (q (ReplayFast.packedGroup 6 0x33121cbc4bf1cc90e262bc850d0af50e1e26d85451afa13421c1c217072d0dfe26e8d8306f7153c1894379831634f41bf40a5814a0de21a5c34b17460d2c1bd40a5816202921bcc0a5016a02b4532434380fa0e62068c34301a1038e29480e286e300e41b8436582a229fa059c02b01660de2199c0b106c903460688333152e058457b40a7814e0d921c0c141029605345af422d816208b2053c0b5014d0d2e0d481ad06962e3a1bdc34b06f50dfe242853e869709ac1a5437b83562e221bcc33b0b6d02de05b85bd0a350dc601d803715050db65958149158d09ee19d827a853f0a7c52f434386660d0c0a7814b14fd0b36166885a814b029405580b314d5029652f80af16c9028e0528aa90146297a1b4c149029a2b021b2cd231a422af21aecaa91612058c5b440a58156029452a4359982a152c69240a7814e2aca1a7c14916050c5605380ad14a503260a88149167501ee0a8814915b1001e084807b01921714003861306290d3626084cd06fd0d2e1a5834d034a2e621a6cba30697069c0d68b948693094412a8b8a809301243e941f9849207e2016c02d0f490a2e44c8e71090d0a061458281020e15da1a1caff1682052454f43338666056c0a2815715010cce068814302822a2a073c0e501ce05040a38a9281cb0ccc07380e486672a5c57b81631691000619d8000859f0b3c3de433188961f1a196c68318390c9e16687c0864b0ebc2238424818b07140624321819e343a10fc07d0106087a016c02d0f75039e0a180e6863f2a6c59e814915f103ce0798c6d0282052455243058ace1dca17dc3590a020e5a17ac5510aaa22a2168c2d105ba22f2173c85f05b62122169cb0702922a9a10ac215070e135a129cb911752094c57742a38a8618ea150c1ad0b6d0a7e52b814914a90a4e2a286150c4612242ba817d050a067a147c2870ac215da146c5690f1106f60de81b903e905c615b817084ff12cc257863884f737a41b585ba84ef0f54069427386aa305c622426d844a389a134c5810879033627480250056340a045c0ad034a316c045400f801e0332133c00f0bd9099600783c084c7003c70a4257801e2272121c00f06c908e600783f88463003c196422f801e090a115c00f093d08860078d5c843b003c656421b801e2f1210bc00f06b9084e0078c388043003c010420f8b0e161409d413f875604fc33742038a7214bc29a85271cf107fe273842a8243137c1b640478156011a026c121009907e629e851083e3161c25441e58a8e0f320eac5430b49042e0a9810a80b3090402c41c1801a32f20dfc00d0441067e0068262832b00341344181801a09920bfc565192505e60068d86827f152463b408d8a8a358a017c55b1c11002e266813e80030dac30785b9011a0004005802e82e70aec3d541718b46180411d8d59095a0a72097c143152104667388c69190d0456088810f0aed042e01f804101e3053c0a58a9281a70e9c32583951ba2351a063c0d51b023202061c00d04cd03060858253051d02de01280a30b41024e2c3824119ed01762a1854f0cfd016e1198cf1043205e46fc402384720a1c0114059801a0b141314057801e14c429e84091cfe0082023c0d31b9d00ce0e9821a80630bac67a402f80560dac19d8c88805b0a1c40e40238aa633b2007c00f0d9900460068be0801f1b14016801100661aec00780230dce04bc3724023804600b6017802d001e030c34e80470dc60aec0184047805e00b4061869d00ae00bc01680c3008e1a7202bc0110d76015c683867d17920d8437c85e50e39015e37e85e50e9100c6008800f00621bac36c86fd0a9e024a018c6bb001e016402b805b00ba1534189867d179200c434f80938d760c4c33e8bc90d0a178c1b081c3044a1be4638871c8063003c06386d2805b00b401881cd0586366a017c02f05ba1aec04980b70e2a1c8c7288c8a816f00440198e750d75024e00880330d7613dc64f87168067150c2a6874a805f003c35d86e900221bac37982bf0de1008e00886bb00461cb4389854d0d01008e16980110d661aec27b854d193e1a9a008c02f005a00cc04983df023200bc019809307be102c00880230302075405b86bb0e8a175c3a04093802210fc35740238022008c21f83d70e8a07043a0402397da00342a080110d7600bc016803100660f7c049840b00460c4c15980b701821d14383838312b2366c37040c18bae065205bc02d006613cc05b40238d761a0c33e86231792008c2ad84d1018239c2011c6bb09ee1d543c8876080231aec00880230a823072011c0110d7613dc0c08023019630742a187608047075462285430ea9004635d867d1792008c2a0850d0a9e07540c08c27022a0b4c008872f01861bfa011c0230cfa2f2407881d5030204541b0871900231aec1b084f70021045635d84f7001e1bb406586ee81e319f45e486850c7e192435d84dd09ee15fc007800d0dc61c0c3838c871b461424283836904060f42011c0f117da1a0c31186850c7e0f1435d84dd09ee003c01186ef0ec21a6c08a855b07d2142428385730aea089c11483a1022616ba078c0f10cfa2f243418623001e0d843788e050de503c635d84f7019603c429385210d0a194c38c8417083e11441ff83230c8e1c7a078c67d17921aec27b800f03aa03c208ac67d17921aec27b800f022903c60c080f1022b) (ReplayFast.packedGroup 6 0x240c086790696001a004c02703620cec00186930cf20024003ca4b13f626b400389dc8017001429d8485001600ae11181ed032a0bf44d180fa801714e42968005006e115c201807709da131c266853b0a66120424285250cf2002c0c0802b031601a4047402b800614ec0c08525069600f4015852d099e14cc240866100c60c244fd89bd0165002e002803708ae01dc29d804b032a06a41758cf50276131c29685250876379c005404b899e36e42e78660806f14e429d80df0096115c13a4005800a336400284570cf2026411f8274800b00141a68457099a14e42598441086e00dc01cc23904e900de17b85390a5a100c26384cd099e14ec2998481090a1494172827507260c240318069033a3202002c0051b4a0bdc22b8211031a0bcc22b812506ce14e4296840301da041c013833b000600ac263853b0a66120424185250c9637b418480691b6e00e42ef89dd052227c2002c2f705e6015433c8005030e367c0ed810709da374c10081df045a287a002c1b1090a00140f083d100ca064a002c027099e14ec06181070592076c0f18037000a264c4c3898f009e262a0f1c4ed0676000c01585ad0ba205b40ef405580aa078c21d845704ea367c161813a83c7115c092cde704e90156179812508ae14e429684030a76037c0258054834f28ac0d38a1481f712043d087a30f5217d43d2405581f601520c6c48503e6097c0c641e18a5a14e429984850a4a18241bc40078796001a0efc53b018612cc2738dac8223077c504408b800600ac51889d1022225e45018a19141e0cf40f0803b011506a62428d2c804f009c4f880b513c504464f381111461041e083864103522802076c1e301d9048e212812313e50cee001833b067a2912276c9ab1bad139e001830d0d0d11be17c8180884b044c08889e4820f190450b40ed93e6041c4d84039807600e44da4053802a014c0764105821e04121fdc18b03e904160828113162905561fd842515560554585442582860504543436d86da2dba081c46f020610945b544e5890216141af8d1086eb0dd418342c985ca0b2203cc4cd00f10f366de8bcc870b0e1471483cd16cd135e29085270805134626b84d11785137e26f8b7f067a2dda26fc33f06762de226bc33f09ad11be088846e89af0cec5e044d1867a2efa1a4cd35046a025a127c34915c2093c57444c9867e16ba261c4170c690a3e2a4828e8983130448043d589b60f5224cc543183908d611a84988983047c46744bf9bda0e521bfc39f06fd12461118e3e849b188c2a484db049a04021adc4bb1c4206aa05bc037016d0b2615882c880f3161426184c906b601e2233c46709222dd2074c4931682059457b406f80de03a2259c5250a7218f4001434d80060c341a6441b9b22106a256c4ad0952055c54941c9839236aa257c1ad0bd112b60ad84a888cf124423344a9959e2d7c0aa8b32894b2ee459a815716c1127e1c986110729126e5d38acb040e2e72248c49107022c1c0a98afe892705640af8b0e892305140a08b32891301ec53e4149959e2ccc0a48b7487830b7c1198ca1060605ec0fa422f845e06020a7c14f07822dca238c2fd033d11be08381131615040e0878103164d119e5a4815716310f7629783dc856b1f4c3d482b50f09117e16d82d50f59068e0d187fa883b1e2416e841c887b159421ac5670f6510ae41381730f0d0b9e6408364859b0b341734425820a2c5220ec2d70f81105616e878885a30b5c168440985720aec3cb42098fa608244114337866e16aa202cab702c22c6204ec09d10490d4e40e87cf06a61eea104c299104d0816202820504122a62202ca9f040e2d3204ec7f5013a1f521fdcafb153a052459f414f829e052c0a48acc829f2cc40a78a9087f315242a3889e87eb00fc022839487c72b4c0a18b6287bf006473d4099813227ea1bbc4dd0b4d0d9659483df166e052456942d3842e19b2073c0e715622c440aa8b4281cf039c55081491601039e0a181411519039607380e505a605341b2435987c627e44e5815f13d502be06a8d0e800302bc000426d86ee2ab2073c12701cd099e27183588357138413640c18356030211cc03f04cd007600e823880e7151c03943ef89ea15f21f6cb3116ba05645dd43e387c6051c0a989d487c728ec0a289da87c30b7416a82e687bf05340a88a9087b7051c0a88aa4879f163c2a683ce87b31e0c3ba811f0ee50f5e2b3879484eb133413a43d596e2122204dc09b0da10f460f98bfb00c2062203acc27185601d21e6cde70936367a1e4caf115d6093c57143af9aae142a1ccc4db09c21dfa1b5c36b0732051c0a68b0486d72d1c58b815917090da605e8c808193032455c4215842a01fa1aec36b16f90cd626e8922862b0cd41ae40a3862a028a19ac3691c622c92059c0030b6e02cc19a8a40869f091c010405580aa191218ac0b106290cce27781fa814f0ccc053412f825e0ebc0a1834e875f2a8c0a08a8e863f0c7c1d7814302822a121d7caa902aa2c22097cb13156605545a240f3875e03cc0978c6c87332d8c0a08b36833b067470f400b87fa002c1cc43439ac231ac09c821706850f0658b81611569032606483c115290f1e1b18c348783053456a43b580c6017c20e40258056009453843af81e62c121d2c8230fa20adc3d341fd8982133c0fe43a18982133c0fd439b8986)) (q (ReplayFast.packedGroup 6 0x4543d5403b904a151c4138e5b03c9007e26e84e90fbd004600483d308720f141868457003e004401d88090f7e208c40f844909ee0cd43f183551ce21a44347868d0c36194c31f8623187a0dbc2138bdd00e2143c28c8c6704d2206425d8e351c7e0774257403b878a004401d8449020d00ee02e803b020d01763ef87af05461f8201dc02700b9004641387e5104a208436583e90022319c40d401f825a00ec00f84f7103d00ee0968055007504b604c812c807710f40b6803b0d1a19520b6c805103a207c2ca87f8828b1124401410d8ab6159c3de403b8b4630f40868cc90075041e0838804825b1ffc41387e5101630444124121810e10bc090412585a20b32091c955088e2522090c68b00be127a08ac2c10381044616d8d8e807700ec3ec410d8fc2201c5f487fa81db10243ba82b70ee10206260895480771f942ca87d68023150c60e86830c461a1431f84dd0aae07541f78e3f1c6a00ec0d283a301d90026004881f0012004421c88050fbe017640e8821089216545e78c290ff20ea4629845118ce2052004c01108720f1402e88091046209c2248e710d2213dc19a87e306aa1a3461e84230a3209a421383b10a3a143c0958129024e1a3c31185f70c7e186c646855b0d861b1c3df82db0012115c0868121028205b414185cd02ea020202ec43900ba202c083c8070a8603de31d87b480bb10e422b80f70a86307433e8bc900ba1f94066c4491ce1017607b8543183a19f45e48c4d10a603ec02e87c10892009a02ec3c501ee0ecc02e812d025604a40938543183a19f462688530d0a186c06683550d06188c2fb863f0ca6158431d87d5020e04340af81591a02319c3d5881b19a20a32086c4df08462e0c5bd8b810762043413d8adf14ce33646f380e4820f04b43ea86cf0ac204ac0948355028e048408a81450282108c0b68d010a3a0ec42e687ab050602040498191103501761aa8543183a19f462680e9084e09cc28a83b118ce017440d40fb813239c43ff40f7904a11243f08027104901762a18c1d0d06188c34286530aae017471a811307d503b608984c881d311241bb40df8002161c0df8c608153122456b409980aa1ffc223880a80ab112422587f6803f20243f180cb0ff900462208011003e1f7c41087ef103e20742ad8c8b0cfa2f24227878b01321e346688352803f007c41288270fca1fd415f881280571ec408f87c4803f007c0088dc909ee110422b802b07760f3420184010ab215b41918055184a1a4434686530b4602cc323881880ab117c668841c8057110407680b3005619f40438bc908be015202ec4f5091d00ae6e480cf1a7236f402f80c900fa3522008c02b00ba00441a9405d80560174008809c80bb00ac02e8011009202cc04bc67d1792117c6d1408b8cfa2f24289405d904602cc33e8bc900220b3c3e8402b888200ac41087df103e3334622867d17920d4c3dd82950a4633e2015c02b104a209c3d580b30d06188c017c3ab0f8100ae00f845700ba1104074802b0092117c045402b81d200ac19a8441010e04cc09a80970f521efc14382db005d025e27b80b30d0a19f431f8bc91ce2368c165841d0152037c04b863b02a61ebc3dc83ef06ba29a2074c02b01d202cc33e8bc90a2618ec3d9405d90460174077c63b0f7903b641180e98fe61ff413e87be81bf07441188d7281530b7c66882c3069200da008c2c1048200440c081b905d600c46478188811f0d7c725405589ee309c2098434803f110400f845701be023c22b844100aa10f427b80a9009202cc33e8bc908be309206fcdc90776100c200856d068e128c5e680651a7102a60438b871a7102660778dbd0786129a043c25705ca098a01cc467007203a41c08afe803f007c04384408117017460e863b0d2a19f45e48da308a62362043c4530939007e2208055011e10f427b8087089e007c04c808b009202cc33e8bc90151022e12b842d085e022a04cc4f7087a0acc1608099184e164c16a833081331a3c34686230b46359c04c401f801a0bac17281c1030208bc298801e818b168c059cc1d0a9a150c3f84087811e015427b843d010e02a6613859305b6112c3d940878d1e1a3431185a3010e026641187f30abe1ff2047c81d0fbe207c3f780a90ff1022e0008be5026606fc64780210ade1254185408382a603a202ac825104e1ffc3f280a90fe9007e000858501ba007c09b808300fa167c02a4087983a354c2a6879a80c70c9c3ea405589ca12fa028c3a70709013e09384ac80970fd4169403d9a4e05e201cc147092500de16183c08057150c1fc4027985212f432a400f8ad603da005c24104c900262b08280800f3384258827e800b13ac06240018632131c000803f099a011422b839c80070bbc154400188d211942368005000e002422b800b000600e46d0853b000206dc23840019b920f146d0853b090a003c091819f08420c44000400f899e14ec157825d0d26022c33c8a1f00a204441ec400383fa0974091803903fa097424083a1093a37241e2800f099a133c043819b0003069c0018a4900022612005c4570012001c1a684cd0a7212cc2208437047219e44fd8a5102a2266a004c4570cf227ec528814d138d001e00384570422001c6d286790131001e002852d0a7214ec24285250966002c0d88457080e11041b3802b03620cec001853b004e) (ReplayFast.packedGroup 6 0x1eaa028c05117da1e6c3d387a90f5610ec3cc8c8b0cfa2f243d281871b4501463d287a90f562f643ce85130d1a168c1af858517da113c3cd8c8b0f320e9c02880d30682350401d837c8003083c00040418082026a015c4d30055015e231807e801f160400740438086015a00ec0170039064e3d68795056e1efa0c4c0d50311064665a8be31b32004a0c6c2dd05ae23920c4c2ab049232e20bac24f04a5055e0ba8b2f16ae055c5da417582ea2d540b28afc830f0b6c3ca40bd872202f20bfc52b0a6a100a08ec0b9023a11fc07580170492341404f40298052209a0bcc17902fe05340a88a5900762a2a0bfc149007629ba0bccb75161e298c0b1803b155d05c6254816982d205740ac8a8a82d32a7c0b18afe8283188c30a800d09f614f41494073902601cc405413f83461ffa005cc4b001503060d58788800b0b54002407f88d6001a039c82102d21f540a087f50f5601fc41283ad08f2160409f885b0b0211e41d6813f11ce13e42c08479075a04fc26d82f5196230b4245825b0d0a1a0c1118229044e05f4324863f0c3e17cc311824d0a0e01cc3948df10bf603041598bf70855030628b80c1079615c412c40c1879e03041c4407f82d21f542c3814100fe1eac3fa8171108a06844b34171875a11e42c0813f105e06844734169852a0272096c2c302590586228817718cd05063fa87e503d2209a08cc30d023103be19184a0813704d405340918122026a06cc141176d02f605e80d8818b031420588251042209c2ab817710350316062846517b103160b080ef0ab6051c2a38417081615cc4048805018a19c20b0c0ef0ab6051c2a3840b02c2207c0bb881902f215cc301867108f609e43df4161828e1634077c14710461534077881c82ab147c4034147882e1fd420b87f1028e102c3f784190fd5051e20b82db0f6100ae26584c5017a00aa02dc2df19a208cc02d803b028d04de22b846908da1194092412f84ee0142095c23d0539004e009817e820f004c083412580260492003c013000d021e00980868217004c1c1400b8026002a082c01304c5039e009825681a3004c12140a7802608aa04dc0130441014e009821c808b004c10d40438026085a020c013042500860098020807f05845834035829a2aba00ac4f7075d004e36486a901a2004c35082df0135004e00980d10216010c01f804104020b8400a86b501ea2a4c58f82ef05da081c18a40158da2159c00986bd09ee042c06882cb0b321a3c311812b0d82102c20b8543051e15dc02986a5050a0452009c0d100261aa416f87890da21af427b810b059616643488653008a00fc22786b7004e1ac41d382fb0ad21ae2009c6d10d7a13dc08580d10596166434686ad02e2005400981370d2e00d401f804102d2039c17682eb08b6117418f80a702aa1b0409781ad020a047c19b416985de0346068810b8da2110c224844b0d6e1ad409583f508c62f62068c03f008203440b48149021610120b4c03f0082034402786d10d7a13dc0b586a902d21ad4239812a81a3118401f804101a2113c63540e7808a00fc02080e682ff036c1a7813682f3156c6bb8da282ef33f460281b506a1041e22c81068163043c05882a082eb057c0ac8b2c82db06b4284412381ca3364091413d827a0fdc08d4117822e336407c82450301052e29083dc828f07d41cb81c881ab035465c414387b21e1a0a0cbb104a22bd209ec049183d04b66188ca104660b7c10f84288257010463741298a86156c7274125800e11da076c0ed0569048e0918adf14f2057456d4123824629f40a18adc824705440a38a76824339343ea410788aa001a07dc3fd072a14041a240f782461124225893e81070f84092403988ce020c01c40dd8ace13fc06e404b877e065c02540dd85b20f9a040c38b0101001e23480068003000473540d980020852059c00103e1020600081ea809b0004026401d8002007203fc00119dd01c600081be80bb000406e40498002036201dc0011a9900ae000807e801300043314007801210ec0038809087610fc3f4854d100a03dc40540118fea00ac3f84007801210fc22b8011104e1fcc411881f0a8e156c1d686c30d8e1124738813d000e1a44347868d0c42196433786530c5630f47408423025604a4255835700761ff465388191c7238fc0bb8073038e15cc0d28e76807710340bf8b828023115c004843b087e00ec008810d077900461d6854d06ce1b2c36788251042137460e86850d0619f4329863f0c3e18ac3118c4d17920124653881b00e613d471c85571c7e0044283404981f6026420683f1064a05045c1403b8fea1fc43f7855b0a86165460e87e70d0619f45e48ca7184e1fb432887b080531e1c4ac87aa803f020440e4011834a104401440098012004422083070076027400f844d1ad615640248353016619f45e4845f184d007e0048011088200ec04e830708ae012400f805d0cfa2f2421e835f00e100ee0048011060e110401d844d0802110422683070242110201dc03b087a0044004830d08ae041c3fe88230fe610340f2844b170618845e486170b2e052c1f841078012004401d8457060e110400f8087085e017433e8bc9087a01c61c985050f161e2202ecc1b0166333201dc00900220c1c220830d0fea209c3f2882500761ffc22684010f82372464580870d0604cc31183ab18f6))) (q (q (ReplayFast.packedGroup 6 0x298208cc813100220441de87ea81630dc414f81ad016217bc529820714b9045663d80f105d60522084c2c70586034a082c13717ad0226044817881ff36cc0fa40f181e2101207ec03502a6059c54040f79576057c54d40f385f22d22069c01f01da009c028823b01a6018c104854f09ba0dec316867d1c9a04346ba40ed809e0002064c789044a1e12051c2470191017e07e80ff00be028a02dc2c10059014e2c3805a806b059401a400b858a002a009c3b70025003e223800e803f20843dd801f0892207c67c868d0b4632c4406401f81da007c40f80ed052a03cc3dd895500a633e43468d5f129903b65f680ec81e7013c40240ed8fde03b441087bb04fa2072076c0ed0ff103be21d812e81db013c402881d01da112441040ed875a207c5e7882080b70b0c02d40e78f621ecc3df87b507e61f0206ec7e70fae1ffc3fb80dd0f65037e08a82e081b709b403dcac504a201ea022c045020e039a069c0270c62064c08f83a4819709040cf40bb82ea098402840b5817600b2052c0b91972028e00b809e808f1644023825115862e5c1038ba0812f02941c780a2812307041748cd4805300a43bd408d84fa1dca000c001027d00be0178b47156a05745c2402f87b60f8a002c825104e009c2a1808d0f0e19d40e28c490cfa2fac3e08063025500060008005011a00044108001104e009c0288df70d06188c017402189de072c048802080030824013845f089615942cb868d0b460d4c000811f016900063de80010251022e06d882280530f143c0802909ee032c5f6877c800b022c01383530286082427b80048117009c3c38827104a150c1dc87c0804f1f3c3e887d30faa156c045813f08a2013c3e48449077a009c73887c50f8604dc348841f01a6194c077408b8f9e1f543e8808b0fa500061048543183a025c33a800100a2023604688128003037c10482b70f9a11f400087c301da1f1415f87ca81db03b420f81a281db13dc0658bed0f91000612580ed04120adc06f87cd08fa13bc00080f30f92107c1d3843f027e313c3e58445023103ce09884151c061f2a000c7c50a0213bc138813f07e61f2421d800081bf123406f80db08f9037e2a484dd01be327471a40df84960a1c0c940db9032037c3c482990fa6036c1af8cd105be1414059805109b200cc33b83ab0f7d00ce329863f1c7238fc0c782230065036e2ad84f7101211242c986910ca618fc71c818f01b61e2406fc8350f7d036e16f8505025a00cc1cc8490816b32c4407406b80d61e9c4118d53016a19f2035c7bd01b61e2465782cb104a363c34685a30d22194c0e685871046203c2b4806b102e0a6c3f040db8f0601d603a82250f1102d65e48563104901d605a84e1104a043403a40b5890e0634448409d826e38ba049cc7d096a31ea017c02f104902364128e2d1042023409b82c7104a209c271854b013a0504196408d904a0b1c12581db104e138c2a586cf0d960a5466882410f821e24018856109f2067c149817d0cba1a0c1c3808d07aa1424189811302da0cfc05a85f10579012e0258092806b058c01a40d199b203ca005c241001502b60568c5c8193092401040c7981e080c253405d80ba0f22045c54301163072025c161180a0cbc228804a814301dc152802c80030d7c2278000805300a43bb4001886610c41e1800080ff075c03f82b080e3028403840bf8602000a054c13701a1029e07382e30209013e09b8bd8807f013c0b8803f154d00a60148778814308145a5820b1535026e1288da115e5024e228832f02ee125c2008d4b024901fe0ec802080c7117c031407982d205940b3815f14fd01c61028b4e80bb179c5c682551755011e5738ae5040e29ea009c317087e0f92001c1cd00ba00b405f81cd1a6e01c40c1802d1bd601dc05f81cd008e30d40098002808f01e40238bca80e300b405f81cd1a6e0bbc6578d3d1969017617782ac806f01841fd402d83ea00b403f81c1039a00dc29882a9055e0e5c1cd8185019e334402e82ef00e1017603e836900ba0084195839280e304dc66c836480bb01f41b48689004100b60e6803703f600b409b8531055e12dc1878d97078e052c1b98124805b073401b853105523284157852f073607d409b82ef086200b4705856d0316303c03082e680a7148c07b403780ba00dc0e6839b03ea0c3c0298bd300ca0fec25c8e0a80a70c3c30682af00a6062c294806501bd017601b839b072e07d42c38caf1c660614038804719a2336441b849d001a017409c807d05de0322023cbe5014e10b41b1403783ea0e5c03f81c104d6083401682ef1a2e32d409b83c701b611d40c88342805b12740fa807f038209ac0ed8303006e0b2c0288789008e00b403787bd104a20d440b406f850e1efc3e08e030f6d011e5b78b9914da2e8c5d98bad15da0424023806f029a2d4c56380c7165501fe0e681f502f60bac154407b95ae01ec53a814d0151015664783de80531e1c01484490efe1e142a58781060a0282014cbed1016201c402877d087e00a4404805500fd00a640483c5028e20040d08051001a00a464887c9061a0ae4133407f8a8613dc2ad84e10b26362c34881ff100100a666880930f121ed441a8802804701443c381730052209434185f31026008c3e040518f5201442a187a680a31e94028879f0f56307433e8bc900fe112432a407f87ae) (ReplayFast.packedGroup 6 0x4e011800a802313dc028800d00160dec342839901a600446fa8013000e0b7c28280330289004e003809906fe012a008c00b00a200341bd867d179204443de400d8026005c21580110019005e00180d28027034c028800d009e000c15d877d08561e0c6a9867d17920332008c0510576034c00187830ef600a40468778801b034c001800b90461e14028881119f61efa004c0ed0275001e04e8bed089e04dc1b18bd70a7a002c0038c1305fe0be402a81810082034a003c00b089e2fb409b8363013a00240278007024a03ec1da8c80800f0da460780068017113c5f68137013a2f5c29780090b0a0bbc005804d1b9204941b4836480170bbc17581370012013c04e8bed089e037c0698135018e0d941b4809f076a0492004c44f009e031c5f680ef013a0d7c09b8bd707860024281800309e202ca004c44f011e11d41b240078032002a002c01f000a0bbc0048005000e00340af8159002211b4598401181a60be40154009800a0c04003800d02ba029c0088be3002e03dc009800903a61e24112878708921df200bc011000a05bc17c841a801b00141778017000e001409b8bbb02b6003456940178022005c0108156802f001400880130172005c20580070566106c06982b3004e000414b84011a3a0bfc0cf883f1779005e0028473002e0bbc2524017800a005c174800508e6336400b82e301b200b40284017800a11cc0038bb902b62b44006c01b00c5001e0088005001a004c003811d026e018c1f64007802e00340128011000a11cc00382ff0132347426b84010652007403f846f01a5005e008800d002600140b7816b16be03cc20d8062801b0014008800d01a60be40c4400d800a001c66c8031001a00bc008830108e6344c65c801701ae012400e856d00560bc408480c306362fcc10c807101062d6c5a78b4d16a22d6454f8a5b0226069419c80b6805f0044002801b01a60084015c2ff022d008617c8004803702940e9800880230bbc00240078a6a14ac2c38005000211cc00383ff064600440b0801b00c6275200dc5870b0a057c0908c330289004600280070b0e009c2c28a3b13b60b5409040078b0e000406982ff08e60b8c08b817e800b00142c3853706b2034c17282eb0302000466c80c502fd00160088007000a00ba008c00501ca031408d4005800a336401b4005806a006c06280d3009e00340038cbf000a0824008810d077a055200dc039006a006c1c681f880370e34010801b005500e601a80c5024900d601a8037826e0daa01ac0350236049201ac03501a60e3400d803700720b7c02f403980ae0daa01bcd0b007100d609b803508ee00041208037007202f426281ee806f0004668805e806b04dc006813d06d500c61608090805b0ba4171811680570b941574025810e0d7c21b83bb000100860fc82b10037132c26a81d300560e4a00cc0fd006a2a2c0a88b0e802701e401f400b81e20522001c00308860424009800b05da00b400c8587007604dc1b28c0f009e02ba00cc5870016000c221810905da00b401d8013039a048c07282af0c1a03846938529049207e409e8137024a130c1ba805b0085002e00580138212000c22180be8017004c0298137083a2f8c67a800308860f1c05180850212014c0058235190200d41818587166236846078d45017607e404081248027014c5f181090006110c00581cd0b0e173c17e809305fe320401680fd0111002606a84b51971000e084805300b20bb400c80090006009400d844f1c15000e004805905da04240058003005a07d42278e0b031636a402982ed0212002c083806517a60172001c009003201641768053083a04240058051039a000c03080650cc21a2c0dc81bb003e0bbc1b6806f00d5000e00480590006004c1778109001607340108bed061d00860278c0f0212002c028844f01b5004e15380308007016400482a70062014c0848e0b0332002419080af00b20bb43c4800b00a2004c001807b0935004e084800b00b20bb402980090642041c02e40098032016417680530212002c0e68045055e183429482370492028c00d8021002600dc04a85cf001100de084800b039a13bc69e81f68027167420e810900a20184032809501d613bc0098073003e043414581190d1e33fc0808807075a1fc2010c109039a0abc124860d00a6002c01683fb03ea041c03281bd035e03ac010401b8016161c01d8037013d006602c82ed00a61e24084800b039a161c00d8019002e011c02282af00b600ec016833307f603fc083806900ca0c7407580f901c6114406e80e701ea2ce202dc10900a6011c176805b05d6002608481cd055e014c0058587026e14c4294805d0012034202ec051004206bc02e405b8736073a023c01700320bb43c4810900160144050807d00ee041c1fd81f500ca06f40d780eb008d01665f18cf500b2041c02d807d08c2053c2288c0e80b70924227813880b333d4124853d0212323c5f18059015204e202cc053083a04245da8cf504922f8c005805100fa02fc08a814901362eba012c2a50b0e00ec05a402180a2011c3c4400b804238cc099800b0a5e0412010c1cd058a30241768cd1048238cc0ed8e0b186a06cc01882ef0382016466c80cf064204e4010801f00b60e5c036807d020e116c22e8097157e1e24113810b02060dc441f806709a200942db80ad0162)) (q (ReplayFast.packedGroup 3 0x1ffc07a86cf0d960b0401e84dd05de0bac1768b0901962c844db817d035e0a2458e826f0012003c003880a8013043c0e18225081e06ac2db865b015617840f340058016013c00480270006334416087891c16001441287c10f0e0d6c24b881a800b1e24027800d021a1e2c348863f08a2001409380c101d21df2004c29500121144002400d8412209c001800d01920e6441180070ab62024008839f08920052008c8270006001c404808b001a03241cc84f700961ff46ad8e6e801b3344005c0d300060034028800b06f619f45e480110f12004c1b08773002600443c48051001a002c1bd867d17921f6c03a40118022) (q (ReplayFast.packedGroup 2 0x1e2421e878b0d1a168c006800309321ef2001c0050002000c003800b19a21e2407a800900d6089413e80290ef1002600280010016334409b841d058200f45918001058200f41768b30800f002c002800119a21074160803d0ffe1f0407a813716620014000800b19a21e240018787044a003441285430f82) (ReplayFast.packedGroup 1 0x3e0014000800b19a21e24003843d0f161a342d1800d000612643fd4003800e002c002800119a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18192 : (runProg 6 (evenMask 217) (s18192,get4 s18192 0) p18192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h52 h64 h78 h79 h91 h96 h103 h112 h114 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s18192 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4877 u14 14) u78 78) u114 114),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1129,Z6358,Z1129,Z1129⟩,Z2237,Z3591⟩,⟨⟨(R u65 Z214 65),(R (R Z5302 u114 114) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1364,Z6902,Z1364,Z1364⟩,(R u121 (R u117 Z2544 117) 121),Z3875⟩,⟨⟨(R u4 Z548 4),(R Z5562 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7181,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u117 (R u103 Z2844 103) 117),Z4282⟩,⟨⟨Z885,(R Z6014 u46 46),Z885,Z885⟩,⟨Z1974,Z7476,Z1974,Z1974⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4764 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4900 u14 14) u78 78) u120 120) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1180,Z6494,Z1180,Z1180⟩,Z2313,Z3707⟩,⟨⟨Z334,(R Z5388 u126 126),Z334,Z334⟩,⟨Z1471,Z6925,Z1471,Z1471⟩,(R (R Z2716 u114 114) u124 124),(R (R Z3984 u14 14) u78 78)⟩,⟨⟨(R u68 Z587 68),(R (R Z5694 u114 114) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1763 u114 114),Z7227,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u121 Z2930 121),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨Z970,Z6118,Z970,Z970⟩,⟨Z2042,(R Z7639 u46 46),Z2042,Z2042⟩,Z3323,(R (R (R Z4793 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5188 u120 120) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1268 121),Z6630,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2399 u78 78) u126 126),Z3763⟩,⟨⟨(R u68 Z372 68),(R (R Z5452 u91 91) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1527 96),Z6979,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u117 Z2738 117),(R (R (R Z4040 u14 14) u78 78) u124 124)⟩,⟨⟨(R u15 Z706 15),(R Z5794 u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1848 68),Z7298,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2946,(R Z4490 u114 114)⟩,⟨⟨(R u68 Z1016 68),Z6213,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2126 121),(R Z7810 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3413,(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5249,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1335,Z6782,Z1335,Z1335⟩,(R u128 (R u112 Z2490 112) 128),Z3830⟩,⟨⟨Z440,(R (R (R Z5505 u91 91) u120 120) u127 127),Z440,Z440⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z7086,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,(R u53 Z2757 53),(R Z4178 u124 124)⟩,⟨⟨(R u15 Z722 15),(R (R Z5865 u120 120) u127 127),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7389,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z3003 57),(R Z4638 u124 124)⟩,⟨⟨Z1088,Z6298,Z1088,Z1088⟩,Z2185,Z3528,(R (R (R Z4846 u14 14) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4881 u14 14) u78 78) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1137,(R Z6394 u52 52),Z1137,Z1137⟩,Z2241,Z3602⟩,⟨⟨Z228,(R (R Z5307 u120 120) u124 124),Z228,Z228⟩,⟨Z1403,Z6907,Z1403,Z1403⟩,(R Z2582 u52 52),Z3880⟩,⟨⟨(R u4 Z557 4),(R (R Z5573 u114 114) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1700 65),Z7190,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2881 u52 52) u64 64),(R Z4306 u126 126)⟩,⟨⟨(R Z913 u114 114),Z6034,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 Z2008 103),(R Z7510 u52 52),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R (R Z3179 u46 46) u64 64),(R (R (R Z4769 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5072 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1192,Z6514,Z1192,Z1192⟩,(R Z2320 u46 46),Z3718⟩,⟨⟨(R u4 Z341 4),(R (R Z5407 u114 114) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1495,Z6934,Z1495,Z1495⟩,(R u53 Z2722 53),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩,⟨⟨(R u15 Z612 15),(R (R Z5702 u120 120) u124 124),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u103 Z1802 103),Z7245,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u121 Z2934 121),(R (R Z4367 u91 91) u127 127)⟩,⟨⟨(R u4 Z982 4),Z6146,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2083,Z7688,Z2083,Z2083⟩,Z3351,(R (R (R Z4797 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5208 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1280 121),(R Z6666 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u15 Z2417 15),Z3780⟩,⟨⟨(R u1 Z392 1),(R (R Z5478 u91 91) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z6997 u46 46),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u117 Z2744 117),(R (R (R Z4044 u14 14) u78 78) u126 126)⟩,⟨⟨(R u15 Z710 15),(R (R Z5813 u120 120) u127 127),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1857 68),Z7304,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2950 57),(R Z4566 u114 114)⟩,⟨⟨(R u117 Z1053 117),Z6234,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2140,Z3430,(R (R Z4818 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5268,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1339,(R Z6791 u52 52),Z1339,Z1339⟩,(R u128 (R u112 Z2494 112) 128),Z3840⟩,⟨⟨Z482,Z5523,Z482,Z482⟩,⟨(R u96 Z1638 96),Z7119,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u53 Z2761 53),Z4206⟩,⟨⟨(R u15 Z728 15),Z5954,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1925,Z7431,Z1925,Z1925⟩,(R u57 Z3014 57),(R (R Z4719 u120 120) u127 127)⟩,⟨⟨Z1101,Z6314,Z1101,Z1101⟩,Z2189,Z3546,(R (R Z4860 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4892 u14 14) u78 78) u114 114) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,Z6414,Z1161,Z1161⟩,Z2256,Z3635⟩,⟨⟨Z264,(R (R Z5311 u124 124) u127 127),Z264,Z264⟩,⟨(R Z1420 u32 32),(R Z6913 u46 46),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R Z2635 u52 52),Z3884⟩,⟨⟨(R u4 Z564 4),(R Z5580 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1726,Z7195,Z1726,Z1726⟩,(R u57 Z2918 57),(R Z4312 u127 127)⟩,⟨⟨Z932,Z6054,Z932,Z932⟩,⟨(R u103 Z2013 103),Z7522,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3230,(R (R (R Z4782 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5114 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1209,Z6550,Z1209,Z1209⟩,Z2342,Z3727⟩,⟨⟨(R u4 Z351 4),(R Z5419 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1499,Z6939,Z1499,Z1499⟩,(R u53 Z2727 53),(R (R Z4004 u14 14) u78 78)⟩,⟨⟨Z619,(R Z5759 u126 126),Z619,Z619⟩,⟨Z1815,(R Z7261 u46 46),Z1815,Z1815⟩,(R u121 Z2938 121),Z4390⟩,⟨⟨(R u68 Z1002 68),Z6174,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2100 57),Z7724,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3357,(R (R (R Z4803 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5214 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1300,(R Z6702 u52 52),Z1300,Z1300⟩,(R u112 (R u103 Z2432 103) 112),Z3787⟩,⟨⟨(R u65 Z421 65),(R (R Z5485 u91 91) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u15 Z1567 15),Z7028,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u117 Z2749 117),(R (R (R Z4048 u14 14) u78 78) u127 127)⟩,⟨⟨(R u15 Z714 15),(R (R Z5832 u120 120) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1864 68),Z7344,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2954 57),Z4590⟩,⟨⟨(R u117 Z1062 117),Z6254,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2161 u46 46),Z3471,(R (R (R Z4823 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5275 u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1344,(R Z6861 u52 52),Z1344,Z1344⟩,(R u112 Z2498 112),Z3859⟩,⟨⟨(R Z492 u78 78),(R Z5547 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1644 96),(R Z7133 u46 46),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z4230 u114 114)⟩,⟨⟨(R u1 Z814 1),Z5970,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1961,Z7450,Z1961,Z1961⟩,Z3062,(R (R Z4752 u14 14) u78 78)⟩,⟨⟨Z1116,Z6326,Z1116,Z1116⟩,Z2212,Z3559,(R (R (R Z4865 u14 14) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4896 u14 14) u78 78) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1176,Z6454,Z1176,Z1176⟩,(R u112 Z2273 112),Z3651⟩,⟨⟨Z281,(R Z5359 u120 120),Z281,Z281⟩,⟨Z1452,Z6919,Z1452,Z1452⟩,Z2661,(R Z3915 u91 91)⟩,⟨⟨(R u68 Z580 68),(R (R Z5584 u124 124) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1749,Z7199,Z1749,Z1749⟩,(R u57 Z2926 57),(R Z4334 u91 91)⟩,⟨⟨(R Z964 u91 91),(R Z6086 u46 46),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2027 103),(R Z7586 u52 52),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z3235 u64 64),(R (R Z4787 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5164 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1239 57),Z6590,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u112 Z2375 112),Z3737⟩,⟨⟨(R u68 Z365 68),(R (R Z5425 u91 91) u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1509,(R Z6944 u52 52),Z1509,Z1509⟩,(R u53 Z2732 53),(R (R Z4032 u14 14) u78 78)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5783 u120 120) u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u4 Z1827 4),(R (R Z7288 u46 46) u52 52),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2942 121),(R Z4414 u126 126)⟩,⟨⟨(R u68 Z1010 68),Z6194,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2119 121),Z7788,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375,(R (R (R Z4808 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5220 u91 91) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1311,Z6755,Z1311,Z1311⟩,(R u112 Z2484 112),Z3826⟩,⟨⟨(R u65 Z428 65),(R (R Z5500 u91 91) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1571,Z7050,Z1571,Z1571⟩,Z2753,Z4150⟩,⟨⟨(R u15 Z718 15),(R (R Z5837 u126 126) u127 127),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7363,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,Z2999,(R Z4618 u127 127)⟩,⟨⟨(R u117 Z1069 117),Z6282,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2175,Z3491,(R (R Z4841 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5287,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1352,Z6886,Z1352,Z1352⟩,(R u57 (R u53 Z2512 53) 57),Z3866⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5555 u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z7176,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u53 Z2810 53),(R Z4254 u91 91)⟩,⟨⟨(R u65 Z840 65),Z5990,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,Z7463,Z1968,Z1968⟩,(R (R Z3077 u52 52) u64 64),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨Z1125,Z6340,Z1125,Z1125⟩,Z2230,Z3583,(R (R (R Z4872 u14 14) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4878 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1131,Z6362,Z1131,Z1131⟩,Z2238,Z3593⟩,⟨⟨(R u65 Z218 65),(R Z5303 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1367,Z6904,Z1367,Z1367⟩,(R u121 (R u117 Z2550 117) 121),Z3876⟩,⟨⟨(R u4 Z551 4),(R Z5563 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1653 96),Z7182,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u117 Z2845 117),(R Z4290 u114 114)⟩,⟨⟨Z891,Z6018,Z891,Z891⟩,⟨Z1975,Z7480,Z1975,Z1975⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4765 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4901 u14 14) u78 78) u124 124) u126 126),Z35,Z35⟩,⟨Z1182,Z6498,Z1182,Z1182⟩,(R Z2316 u46 46),Z3710⟩,⟨⟨(R u4 Z335 4),(R Z5395 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1473,Z6926,Z1473,Z1473⟩,(R (R Z2717 u120 120) u124 124),(R (R Z3986 u14 14) u78 78)⟩,⟨⟨(R u68 Z590 68),(R (R Z5696 u114 114) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1765,(R Z7234 u46 46),Z1765,Z1765⟩,(R u121 Z2931 121),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u4 Z973 4),Z6126,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2046,(R Z7641 u52 52),Z2046,Z2046⟩,Z3331,(R (R Z4794 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5190 u124 124) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1270 121),(R Z6646 u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2401,Z3775⟩,⟨⟨(R u68 Z373 68),(R Z5465 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1528 96),(R Z6988 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u117 Z2740 117),(R (R (R Z4041 u14 14) u78 78) u126 126)⟩,⟨⟨(R u15 Z707 15),(R (R Z5806 u114 114) u127 127),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1851 68),Z7300,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2947 57),Z4494⟩,⟨⟨(R u53 Z1027 53),Z6214,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2128 121),(R Z7835 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3415,(R (R Z4814 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5253,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1336,Z6784,Z1336,Z1336⟩,(R u112 Z2491 112),Z3833⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5506 u91 91) u124 124) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1635 96),(R Z7091 u46 46),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u53 Z2758 53),Z4190⟩,⟨⟨(R u15 Z723 15),(R (R Z5866 u124 124) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u117 Z1914 117),(R Z7392 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3010 57),(R Z4642 u126 126)⟩,⟨⟨Z1090,Z6302,Z1090,Z1090⟩,Z2186,Z3531,(R (R (R Z4847 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4882 u14 14) u78 78) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1146,Z6402,Z1146,Z1146⟩,Z2242,Z3603⟩,⟨⟨(R Z249 u14 14),(R (R Z5308 u120 120) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1404,Z6908,Z1404,Z1404⟩,Z2585,Z3881⟩,⟨⟨(R u4 Z560 4),(R (R Z5576 u114 114) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1706,Z7191,Z1706,Z1706⟩,(R Z2883 u64 64),(R Z4309 u127 127)⟩,⟨⟨(R Z914 u114 114),Z6038,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u103 Z2009 103),Z7513,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z3180 u64 64),(R (R (R Z4778 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5087 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1198,(R Z6526 u52 52),Z1198,Z1198⟩,Z2321,Z3719⟩,⟨⟨(R u4 Z345 4),(R Z5408 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1496,Z6935,Z1496,Z1496⟩,(R u53 Z2724 53),(R (R Z3994 u14 14) u78 78)⟩,⟨⟨(R u15 Z614 15),(R (R Z5703 u120 120) u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u103 Z1803 103),(R Z7246 u52 52),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u121 Z2935 121),Z4374⟩,⟨⟨(R u4 Z984 4),Z6150,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2086 57),(R Z7693 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3352,(R (R (R Z4798 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5210 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1288,(R Z6682 u52 52),Z1288,Z1288⟩,(R u15 Z2420 15),Z3782⟩,⟨⟨(R u1 Z404 1),(R (R Z5479 u91 91) u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1553,Z6998,Z1553,Z1553⟩,(R u117 Z2745 117),(R (R (R Z4045 u14 14) u78 78) u127 127)⟩,⟨⟨(R u15 Z711 15),(R (R Z5814 u124 124) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1859 68),Z7320,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2951 57),(R Z4578 u124 124)⟩,⟨⟨(R u117 Z1056 117),Z6236,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2151,Z3467,(R (R (R Z4820 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5269,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1340,Z6823,Z1340,Z1340⟩,(R u112 Z2495 112),Z3841⟩,⟨⟨(R Z487 u78 78),(R Z5528 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z7124 u46 46),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u53 Z2762 53),Z4214⟩,⟨⟨Z758,Z5958,Z758,Z758⟩,⟨Z1937,Z7439,Z1937,Z1937⟩,(R u57 Z3015 57),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨Z1103,Z6316,Z1103,Z1103⟩,Z2194,Z3547,(R (R (R Z4862 u14 14) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4893 u14 14) u78 78) u114 114) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,Z6426,Z1163,Z1163⟩,Z2258,Z3637⟩,⟨⟨(R Z275 u78 78),(R (R Z5312 u126 126) u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6914,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R Z2637 u52 52),Z3885⟩,⟨⟨(R u4 Z566 4),(R (R Z5581 u120 120) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1729,Z7196,Z1729,Z1729⟩,(R u57 Z2920 57),(R Z4314 u91 91)⟩,⟨⟨Z935,Z6058,Z935,Z935⟩,⟨(R u103 Z2024 103),(R Z7527 u46 46),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z3232 u64 64),(R (R (R Z4783 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5136 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1210 96),(R Z6562 u52 52),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2345,Z3729⟩,⟨⟨(R u4 Z352 4),(R Z5421 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1500,Z6940,Z1500,Z1500⟩,(R u53 Z2728 53),(R (R Z4010 u14 14) u78 78)⟩,⟨⟨Z644,Z5763,Z644,Z644⟩,⟨Z1818,Z7262,Z1818,Z1818⟩,(R u121 Z2939 121),(R Z4398 u114 114)⟩,⟨⟨(R u68 Z1004 68),Z6178,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2112 121),(R Z7730 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3359,(R (R (R Z4804 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5216 u91 91) u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1302,Z6716,Z1302,Z1302⟩,(R u103 Z2438 103),Z3789⟩,⟨⟨(R u65 Z422 65),(R (R Z5486 u91 91) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1568,(R Z7031 u46 46),Z1568,Z1568⟩,(R u117 Z2750 117),Z4122⟩,⟨⟨(R u15 Z715 15),(R (R Z5833 u120 120) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1871,(R Z7351 u52 52),Z1871,Z1871⟩,(R u57 Z2955 57),(R Z4598 u114 114)⟩,⟨⟨(R u117 Z1064 117),Z6258,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2167,Z3472,(R (R (R Z4824 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z193 1),Z5277,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1346,(R Z6876 u52 52),Z1346,Z1346⟩,(R u128 (R u112 Z2499 112) 128),Z3860⟩,⟨⟨Z493,(R Z5548 u124 124),Z493,Z493⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7142,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,Z2806,(R Z4242 u124 124)⟩,⟨⟨(R u1 Z819 1),Z5978,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1962,(R Z7457 u46 46),Z1962,Z1962⟩,(R (R Z3073 u52 52) u64 64),(R (R (R Z4753 u14 14) u78 78) u91 91)⟩,⟨⟨Z1119,Z6330,Z1119,Z1119⟩,Z2215,Z3566,(R (R (R Z4866 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4897 u14 14) u78 78) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,Z6470,Z1177,Z1177⟩,(R u112 Z2275 112),Z3675⟩,⟨⟨(R Z304 u39 39),(R Z5378 u120 120),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1453,Z6920,Z1453,Z1453⟩,Z2665,Z3943⟩,⟨⟨(R u68 Z581 68),(R (R Z5585 u124 124) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1760,(R Z7200 u52 52),Z1760,Z1760⟩,(R u57 Z2927 57),(R Z4338 u91 91)⟩,⟨⟨Z966,(R Z6094 u52 52),Z966,Z966⟩,⟨(R u103 Z2028 103),(R Z7593 u46 46),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3237,(R (R Z4789 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5170 u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1242 57),Z6592,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u112 Z2376 112),Z3739⟩,⟨⟨(R u68 Z366 68),(R (R Z5428 u91 91) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1518,Z6973,Z1518,Z1518⟩,(R u53 Z2735 53),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5784 u120 120) u126 126),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u4 Z1831 4),(R Z7290 u52 52),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2943 121),(R Z4415 u126 126)⟩,⟨⟨(R u68 Z1012 68),Z6198,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2121 121),(R Z7791 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3380,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5221 u91 91) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1316,Z6770,Z1316,Z1316⟩,(R u128 (R u112 Z2486 112) 128),Z3827⟩,⟨⟨(R u65 Z430 65),(R (R Z5501 u91 91) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u15 Z1572 15),Z7053,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2754 53),Z4158⟩,⟨⟨(R u15 Z719 15),(R (R Z5855 u114 114) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u117 Z1905 117),Z7365,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3000 57),(R Z4619 u127 127)⟩,⟨⟨Z1076,Z6284,Z1076,Z1076⟩,Z2180,Z3493,(R (R (R Z4843 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5289 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1353,(R Z6897 u46 46),Z1353,Z1353⟩,(R u57 (R u53 Z2518 53) 57),Z3868⟩,⟨⟨(R Z543 u91 91),(R Z5556 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1649 96),Z7177,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u53 Z2817 53),Z4258⟩,⟨⟨(R u65 Z845 65),Z5994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1971,Z7465,Z1971,Z1971⟩,(R (R Z3078 u52 52) u64 64),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z1126,(R Z6342 u52 52),Z1126,Z1126⟩,Z2233,Z3585,(R (R (R Z4873 u14 14) u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4879 u14 14) u78 78) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1134,Z6366,Z1134,Z1134⟩,Z2239,Z3595⟩,⟨⟨(R u65 Z219 65),(R Z5304 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1394,Z6905,Z1394,Z1394⟩,(R u121 (R u117 Z2551 117) 121),Z3877⟩,⟨⟨(R u4 Z554 4),(R Z5564 u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u1 Z1663 1),(R Z7184 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 (R u103 Z2848 103) 117),(R Z4298 u120 120)⟩,⟨⟨Z895,(R Z6022 u52 52),Z895,Z895⟩,⟨Z1976,(R Z7483 u46 46),Z1976,Z1976⟩,(R u121 (R u117 Z3148 117) 121),(R (R (R Z4766 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z4902 u14 14) u78 78) u124 124) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1186,Z6501,Z1186,Z1186⟩,(R Z2318 u46 46),Z3713⟩,⟨⟨(R u4 Z339 4),(R Z5396 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1476,(R Z6928 u46 46),Z1476,Z1476⟩,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z3988 u14 14) u78 78)⟩,⟨⟨Z595,(R Z5698 u120 120),Z595,Z595⟩,⟨(R Z1787 u39 39),Z7235,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u121 Z2932 121),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u4 Z976 4),Z6130,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z7648 u46 46),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,Z3337,(R (R (R Z4795 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5191 u124 124) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1271 121),Z6654,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2413,Z3776⟩,⟨⟨Z387,(R (R Z5470 u91 91) u124 124),Z387,Z387⟩,⟨Z1531,Z6989,Z1531,Z1531⟩,(R u117 Z2741 117),(R (R (R Z4042 u14 14) u78 78) u126 126)⟩,⟨⟨(R u15 Z708 15),(R (R Z5811 u120 120) u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u68 Z1853 68),Z7301,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2948 57),(R Z4502 u124 124)⟩,⟨⟨(R u53 Z1032 53),(R Z6218 u46 46),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2136,Z3417,(R (R Z4816 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5255 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1337,Z6787,Z1337,Z1337⟩,(R u128 (R u112 Z2492 112) 128),Z3835⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5507 u91 91) u124 124) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z7103 u46 46),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,(R u53 Z2759 53),(R Z4194 u91 91)⟩,⟨⟨(R u15 Z724 15),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u117 Z1917 117),Z7428,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z3011 57),(R Z4707 u127 127)⟩,⟨⟨Z1098,Z6306,Z1098,Z1098⟩,Z2187,Z3534,(R (R (R Z4848 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,Z6406,Z1151,Z1151⟩,Z2245,Z3613⟩,⟨⟨(R Z250 u14 14),(R (R Z5309 u120 120) u127 127),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1410,Z6910,Z1410,Z1410⟩,Z2613,Z3882⟩,⟨⟨(R u4 Z561 4),(R Z5577 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1712,Z7192,Z1712,Z1712⟩,(R u57 Z2914 57),(R Z4310 u127 127)⟩,⟨⟨(R Z915 u114 114),Z6042,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 Z2010 103),(R Z7518 u46 46),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R Z3181 u46 46) u64 64),(R (R (R Z4780 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5100 u91 91) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1203 u32 32),Z6534,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2328,Z3722⟩,⟨⟨(R u4 Z346 4),(R Z5410 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1497,Z6936,Z1497,Z1497⟩,(R u53 Z2725 53),(R (R Z3996 u14 14) u78 78)⟩,⟨⟨(R u15 Z615 15),(R (R Z5705 u124 124) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1805,Z7248,Z1805,Z1805⟩,(R u121 Z2936 121),Z4382⟩,⟨⟨(R u4 Z987 4),(R Z6162 u52 52),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2089 57),(R Z7695 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3353,(R (R (R Z4799 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5212 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1290,(R Z6690 u46 46),Z1290,Z1290⟩,(R u112 Z2428 112),Z3784⟩,⟨⟨(R u65 Z415 65),(R (R Z5480 u91 91) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u15 Z1565 15),(R Z7005 u46 46),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2747 117),(R (R (R Z4046 u14 14) u78 78) u127 127)⟩,⟨⟨(R u15 Z712 15),(R (R Z5824 u114 114) u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1860 68),Z7323,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2952 57),(R Z4582 u126 126)⟩,⟨⟨(R u117 Z1058 117),Z6242,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2157 u46 46),Z3469,(R (R Z4821 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,Z5272,Z175,Z175⟩,⟨Z1342,(R Z6837 u52 52),Z1342,Z1342⟩,(R u128 (R u112 Z2496 112) 128),Z3854⟩,⟨⟨(R Z488 u78 78),(R Z5529 u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7126 u52 52),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u53 Z2763 53),Z4218⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5962,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1948 u46 46),Z7441,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z3039 121),(R (R Z4726 u124 124) u127 127)⟩,⟨⟨Z1114,Z6318,Z1114,Z1114⟩,Z2198,Z3548,(R (R Z4863 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,(R Z6442 u52 52),Z1169,Z1169⟩,(R Z2264 u48 48),Z3641⟩,⟨⟨(R Z276 u78 78),(R (R Z5326 u91 91) u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1447,(R Z6915 u52 52),Z1447,Z1447⟩,Z2647,Z3886⟩,⟨⟨(R u68 Z574 68),(R (R Z5582 u120 120) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1734,Z7197,Z1734,Z1734⟩,(R u57 Z2921 57),(R Z4322 u91 91)⟩,⟨⟨Z938,Z6062,Z938,Z938⟩,⟨(R u103 Z2025 103),(R Z7576 u52 52),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z3233 u64 64),(R (R (R Z4784 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨Z88,(R Z5155 u126 126),Z88,Z88⟩,⟨(R u96 Z1222 96),Z6578,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2346,Z3733⟩,⟨⟨(R u4 Z353 4),(R Z5422 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1505,(R Z6942 u46 46),Z1505,Z1505⟩,(R u53 Z2729 53),(R (R Z4016 u14 14) u78 78)⟩,⟨⟨Z645,(R Z5766 u126 126),Z645,Z645⟩,⟨(R u4 Z1822 4),Z7284,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2940 121),(R Z4406 u120 120)⟩,⟨⟨(R u68 Z1006 68),Z6182,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2115 121),Z7738,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372,(R (R (R Z4805 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5217 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1305,Z6719,Z1305,Z1305⟩,(R u112 Z2481 112),Z3806⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5495 u91 91) u114 114) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u15 Z1569 15),(R Z7034 u52 52),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u117 Z2751 117),(R Z4130 u91 91)⟩,⟨⟨(R u15 Z716 15),(R (R Z5834 u120 120) u127 127),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u53 Z1879 53),Z7353,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2956 57),(R Z4610 u124 124)⟩,⟨⟨(R u117 Z1065 117),Z6260,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2173,Z3488,(R (R (R Z4825 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5283 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1347,Z6884,Z1347,Z1347⟩,(R u128 (R u112 Z2500 112) 128),Z3861⟩,⟨⟨(R u15 Z512 15),(R Z5549 u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1646 96),Z7164,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u53 Z2807 53),(R Z4247 u126 126)⟩,⟨⟨(R u1 Z823 1),Z5982,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,Z7458,Z1963,Z1963⟩,(R (R Z3074 u52 52) u64 64),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z1123,(R Z6334 u46 46),Z1123,Z1123⟩,Z2224,Z3572,(R (R (R Z4867 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,(R Z6478 u46 46),Z1178,Z1178⟩,(R Z2292 u124 124),Z3691⟩,⟨⟨(R u103 Z317 103),(R Z5379 u124 124),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1469,Z6921,Z1469,Z1469⟩,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R u68 Z583 68),(R (R Z5586 u126 126) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1761 u114 114),Z7215,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u57 Z2928 57),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R Z967 u91 91),Z6110,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2029 103),Z7594,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3317,(R (R Z4790 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5179 u114 114) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1248 57),(R Z6594 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2379,Z3741⟩,⟨⟨(R u68 Z367 68),(R (R Z5430 u91 91) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6976,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u53 Z2736 53),(R (R (R Z4036 u14 14) u78 78) u120 120)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5786 u124 124) u126 126),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u4 Z1833 4),Z7295,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2944 121),Z4478⟩,⟨⟨(R u68 Z1013 68),Z6206,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2123 121),(R Z7794 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5233 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1328,Z6780,Z1328,Z1328⟩,(R u128 (R u112 Z2488 112) 128),Z3828⟩,⟨⟨(R u65 Z431 65),(R (R Z5502 u91 91) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u15 Z1573 15),Z7065,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2755 53),(R Z4166 u114 114)⟩,⟨⟨(R u15 Z720 15),(R (R Z5863 u120 120) u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7366 u46 46),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z3001 57),(R Z4626 u114 114)⟩,⟨⟨Z1079,(R Z6286 u52 52),Z1079,Z1079⟩,Z2183,Z3495,(R (R Z4844 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5290 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1355,Z6898,Z1355,Z1355⟩,(R u57 (R u53 Z2524 53) 57),Z3873⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5557 u126 126),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7178,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u53 Z2819 53),Z4274⟩,⟨⟨Z864,Z6002,Z864,Z864⟩,⟨Z1972,(R Z7466 u52 52),Z1972,Z1972⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4760 u14 14) u78 78)⟩,⟨⟨Z1127,Z6350,Z1127,Z1127⟩,Z2235,Z3586,(R (R (R Z4874 u14 14) u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4880 u14 14) u78 78) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1135,Z6378,Z1135,Z1135⟩,Z2240,Z3596⟩,⟨⟨Z225,(R Z5306 u127 127),Z225,Z225⟩,⟨Z1398,Z6906,Z1398,Z1398⟩,(R Z2581 u52 52),Z3879⟩,⟨⟨(R u4 Z555 4),(R Z5565 u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1689 65),Z7185,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2880 u52 52) u64 64),(R Z4302 u124 124)⟩,⟨⟨Z901,Z6030,Z901,Z901⟩,⟨(R u103 Z2007 103),(R Z7486 u52 52),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u121 (R u117 Z3149 117) 121),(R (R (R Z4767 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R (R Z4903 u14 14) u78 78) u126 126) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1189,Z6510,Z1189,Z1189⟩,(R Z2319 u46 46),Z3716⟩,⟨⟨(R u4 Z340 4),(R (R Z5406 u114 114) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1485,Z6929,Z1485,Z1485⟩,(R u53 Z2721 53),(R (R (R Z3990 u14 14) u78 78) u91 91)⟩,⟨⟨Z599,(R Z5700 u126 126),Z599,Z599⟩,⟨(R u103 Z1796 103),Z7243,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u121 Z2933 121),(R (R Z4365 u91 91) u127 127)⟩,⟨⟨(R u4 Z978 4),Z6134,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z7649,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,Z3341,(R (R (R Z4796 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5207 u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1279 121),(R Z6658 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u15 Z2414 15),Z3778⟩,⟨⟨(R u1 Z389 1),(R (R Z5471 u91 91) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1537 96),(R Z6990 u52 52),(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u117 Z2742 117),(R (R (R Z4043 u14 14) u78 78) u126 126)⟩,⟨⟨(R u15 Z709 15),(R (R Z5812 u120 120) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1854 68),(R Z7303 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2949 57),(R Z4506 u126 126)⟩,⟨⟨(R u53 Z1038 53),(R Z6226 u52 52),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2138,Z3418,(R (R Z4817 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5256 u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1338,Z6790,Z1338,Z1338⟩,(R u112 Z2493 112),Z3837⟩,⟨⟨Z464,(R (R (R Z5508 u91 91) u126 126) u127 127),Z464,Z464⟩,⟨(R u96 Z1637 96),(R Z7114 u46 46),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u53 Z2760 53),Z4198⟩,⟨⟨(R u15 Z725 15),(R (R (R Z5872 u124 124) u126 126) u127 127),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1924,(R Z7430 u46 46),Z1924,Z1924⟩,(R u57 Z3012 57),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨Z1099,Z6310,Z1099,Z1099⟩,Z2188,Z3540,(R (R Z4859 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,Z6410,Z1155,Z1155⟩,Z2250,Z3620⟩,⟨⟨Z257,(R (R Z5310 u124 124) u126 126),Z257,Z257⟩,⟨(R Z1415 u32 32),Z6911,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R Z2634 u52 52),Z3883⟩,⟨⟨(R u4 Z563 4),(R Z5579 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1720,Z7193,Z1720,Z1720⟩,(R u57 Z2917 57),(R Z4311 u127 127)⟩,⟨⟨Z917,Z6046,Z917,Z917⟩,⟨(R u103 Z2012 103),(R Z7520 u52 52),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R (R Z3182 u46 46) u64 64),(R (R (R Z4781 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5101 u91 91) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1207 u32 32),Z6546,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2330,Z3726⟩,⟨⟨(R u4 Z347 4),(R (R Z5417 u126 126) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1498,Z6937,Z1498,Z1498⟩,(R u53 Z2726 53),(R (R Z4002 u14 14) u78 78)⟩,⟨⟨Z618,Z5753,Z618,Z618⟩,⟨(R u103 Z1808 103),Z7254,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u121 Z2937 121),Z4386⟩,⟨⟨(R u68 Z999 68),Z6170,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2095 57),Z7702,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3355,(R (R (R Z4801 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5213 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1299,(R (R Z6694 u46 46) u52 52),Z1299,Z1299⟩,(R u112 (R u103 Z2429 103) 112),Z3786⟩,⟨⟨(R u65 Z418 65),(R (R Z5484 u91 91) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,Z7006,Z1566,Z1566⟩,(R u117 Z2748 117),(R (R (R Z4047 u14 14) u78 78) u127 127)⟩,⟨⟨(R u15 Z713 15),(R Z5830 u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1863 68),Z7334,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2953 57),(R Z4584 u126 126)⟩,⟨⟨(R u117 Z1059 117),Z6250,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2159 u46 46),Z3470,(R (R (R Z4822 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5274 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1343,Z6853,Z1343,Z1343⟩,(R u128 (R u112 Z2497 112) 128),Z3858⟩,⟨⟨(R Z491 u78 78),(R Z5530 u126 126),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7128,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u117 Z2789 117),Z4222⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z5966,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R Z1949 u46 46),(R Z7442 u52 52),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z4728 u124 124) u127 127)⟩,⟨⟨Z1115,Z6322,Z1115,Z1115⟩,Z2207,Z3550,(R (R (R Z4864 u14 14) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z6450,Z1172,Z1172⟩,(R u112 Z2269 112),Z3647⟩,⟨⟨(R Z279 u78 78),(R Z5339 u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1450,Z6917,Z1450,Z1450⟩,Z2660,(R (R Z3894 u14 14) u78 78)⟩,⟨⟨(R u68 Z577 68),(R (R Z5583 u120 120) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1743,(R Z7198 u46 46),Z1743,Z1743⟩,(R u57 Z2922 57),(R Z4330 u91 91)⟩,⟨⟨Z956,Z6078,Z956,Z956⟩,⟨(R u103 Z2026 103),(R Z7584 u46 46),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z3234 u64 64),(R (R Z4785 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5163 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1235,(R Z6585 u46 46),Z1235,Z1235⟩,Z2347,Z3735⟩,⟨⟨(R u68 Z361 68),(R Z5423 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1507,Z6943,Z1507,Z1507⟩,(R u53 Z2731 53),(R (R Z4020 u14 14) u78 78)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5781 u126 126),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1825 4),(R Z7287 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2941 121),(R Z4413 u126 126)⟩,⟨⟨(R u68 Z1008 68),Z6185,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2117 121),Z7760,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5219 u91 91) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1310,Z6752,Z1310,Z1310⟩,(R u128 (R u112 Z2483 112) 128),Z3823⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5498 u91 91) u114 114) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u15 Z1570 15),Z7038,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u117 Z2752 117),Z4134⟩,⟨⟨(R u15 Z717 15),(R (R Z5835 u124 124) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u53 Z1888 53),Z7359,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u121 Z2982 121),(R Z4614 u126 126)⟩,⟨⟨(R u117 Z1067 117),Z6270,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2174,Z3489,(R (R Z4840 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5284 u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1349,Z6885,Z1349,Z1349⟩,(R u112 Z2502 112),Z3862⟩,⟨⟨Z517,Z5551,Z517,Z517⟩,⟨(R u128 (R u96 Z1647 96) 128),Z7173,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u53 Z2808 53),(R Z4252 u127 127)⟩,⟨⟨(R u1 Z825 1),Z5986,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1965,Z7462,Z1965,Z1965⟩,(R Z3075 u64 64),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z1124,Z6338,Z1124,Z1124⟩,Z2225,Z3575,(R (R Z4868 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1179,(R Z6486 u52 52),Z1179,Z1179⟩,Z2308,Z3696⟩,⟨⟨(R Z328 u79 79),(R Z5380 u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1470,Z6923,Z1470,Z1470⟩,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R Z3982 u14 14) u78 78)⟩,⟨⟨(R u68 Z586 68),(R Z5678 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1762 u114 114),Z7224,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u57 Z2929 57),(R Z4350 u91 91)⟩,⟨⟨(R Z969 u91 91),Z6114,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2030,(R Z7601 u46 46),Z2030,Z2030⟩,Z3321,(R (R Z4791 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5185 u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1256,(R Z6622 u52 52),Z1256,Z1256⟩,(R u112 Z2385 112),Z3756⟩,⟨⟨(R u68 Z371 68),(R (R Z5451 u91 91) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z6978 u46 46),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u117 Z2737 117),(R (R (R Z4038 u14 14) u78 78) u124 124)⟩,⟨⟨(R Z651 u79 79),(R Z5792 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1836 4),Z7296,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2945 121),Z4482⟩,⟨⟨(R u68 Z1015 68),Z6210,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2125 121),(R Z7806 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3412,(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5234 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1331,Z6781,Z1331,Z1331⟩,(R u112 Z2489 112),Z3829⟩,⟨⟨Z436,(R (R (R Z5503 u91 91) u120 120) u124 124),Z436,Z436⟩,⟨(R u96 Z1581 96),Z7079,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2756 53),(R Z4174 u120 120)⟩,⟨⟨(R u15 Z721 15),(R (R Z5864 u120 120) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7367,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z3002 57),(R Z4634 u120 120)⟩,⟨⟨Z1087,Z6294,Z1087,Z1087⟩,Z2184,Z3498,(R (R (R Z4845 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5299 u114 114) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1358,Z6901,Z1358,Z1358⟩,(R u57 (R u53 Z2525 53) 57),Z3874⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5558 u127 127),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7179,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u53 Z2821 53),Z4278⟩,⟨⟨Z882,Z6006,Z882,Z882⟩,⟨Z1973,Z7474,Z1973,Z1973⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4762 u14 14) u78 78) u114 114)⟩,⟨⟨Z1128,Z6354,Z1128,Z1128⟩,Z2236,Z3589,(R (R (R Z4875 u14 14) u78 78) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18192 ok18192)
