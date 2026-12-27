import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s13043 : Store4 := (node (node (node (node (node (lf 548875) (lf 13758931139) (lf 3506491) (lf 102262098051124)) (node (lf 11879456909) (lf 101553901283135817486237712) (lf 3408255) (lf 112156629106752)) (node (lf 783718705347707014) (lf 129757943210148) (lf 7516618780) (lf 8456552544)) (node (lf 66524816023605) (lf 8121131109) (lf 783720901618548780) (lf 120958090969136))) (node (node (lf 581639) (lf 7047094345) (lf 3424599) (lf 6443155508)) (node (lf 1252047977019793414) (lf 48934106488855) (lf 9060728860) (lf 8053850176)) (node (lf 3959791659) (lf 892971) (lf 8053587996) (lf 936836692819181580)) (node (lf 35738222026805) (lf 139104060407996) (lf 918828890439909420) (lf 120960238452816))) (node (node (lf 1384601) (lf 1679437) (lf 3391845) (lf 102260353269818)) (node (lf 15944730714125) (lf 6510321693) (lf 8456503303) (lf 1026932871938179148)) (node (lf 103915728511117) (lf 7584194605) (lf 1135020364117164060) (lf 127552879132686)) (node (lf 33538661785629) (lf 3195149) (lf 837765194645454894) (lf 33538661785629))) (node (node (lf 918828891447050372) (lf 52232238784527) (lf 3252619) (lf 1135009369000951866)) (node (lf 14966546583) (lf 6376054863) (lf 918829986595848220) (lf 113258154295374)) (node (lf 26941189365801) (lf 7584210991) (lf 125352379449372) (lf 12617777212)) (node (lf 12819325103) (lf 3195173) (lf 95665028513838) (lf 12819325103)))) (node (node (node (lf 7158066364012550996100) (lf 56630687899719) (lf 3408193) (lf 5771886644)) (node (lf 14027202705) (lf 114912656949392) (lf 3539327) (lf 1135019264605519936)) (node (lf 3825606697) (lf 13208364209916567371814) (lf 102258876825628) (lf 8456700000)) (node (lf 1531963) (lf 1693419988130267224) (lf 94564442865708) (lf 104466221613116))) (node (node (lf 1630343) (lf 14027399365) (lf 3359067) (lf 8456421428)) (node (lf 3825410071) (lf 66526963769431) (lf 113258758062158) (lf 8456552512)) (node (lf 11745468587) (lf 811051) (lf 112155958018076) (lf 107761535320076)) (node (lf 33539064504365) (lf 1720444884026638398) (lf 94566456410156) (lf 33539064504365))) (node (node (lf 1006739467) (lf 51132458639373) (lf 3457383) (lf 1135009369000771642)) (node (lf 51131384569877) (lf 68725987057741) (lf 9060728944) (lf 112158642536524)) (node (lf 1433647) (lf 8389500973) (lf 6845808668) (lf 122055723565076)) (node (lf 139100906021037) (lf 3260687) (lf 918829986595995694) (lf 139100906021037))) (node (node (lf 9961593089371192508422) (lf 122609439695047) (lf 3449251) (lf 102262098362426)) (node (lf 2617548835) (lf 1827022) (lf 95665028186140) (lf 138546787385430)) (node (lf 62126769446957) (lf 8523735087) (lf 8053899292) (lf 122056797306916)) (node (lf 35738356228145) (lf 3457325) (lf 95665565466670) (lf 35738356228145)))) (node (node (node (lf 565253) (lf 109964519030918) (lf 3342661) (lf 138546787123252)) (node (lf 10134659219) (lf 14832836805) (lf 9060220956) (lf 1135020364117164096)) (node (lf 11879653541) (lf 66527500755045) (lf 1135009369000722460) (lf 8456634470)) (node (lf 11584825526706189451290) (lf 1711436585663037532) (lf 918828887084367916) (lf 118759872987196))) (node (node (lf 1253511) (lf 1663051) (lf 3490139) (lf 138546787385396)) (node (lf 10805780631) (lf 1558297154291384394) (lf 6443155461) (lf 138546787582016)) (node (lf 12550758563) (lf 1941675) (lf 112158239719452) (lf 127552744914956)) (node (lf 68723570860077) (lf 3293443) (lf 94566456492076) (lf 68723570860077))) (node (node (lf 10403029131) (lf 114912724033677) (lf 3285391) (lf 918836585410691130)) (node (lf 10805797015) (lf 16913244364) (lf 94562295316508) (lf 112158642667596)) (node (lf 34637770711055) (lf 15906676909) (lf 8456421404) (lf 103364159832086)) (node (lf 16912982188) (lf 3162391) (lf 95665565204526) (lf 16912982188))) (node (node (lf 1140973581) (lf 8781650092566125297806) (lf 3375485) (lf 102262098411578)) (node (lf 1351717) (lf 12986944728738600517712) (lf 102258474123292) (lf 8456634454)) (node (lf 97318457409680) (lf 13577312605488510795824) (lf 138546787516444) (lf 127554489745446)) (node (lf 1441187619047702576) (lf 3391797) (lf 95665565597742) (lf 1441187619047702576)))) (node (node (node (lf 1613957) (lf 5973286983) (lf 3375437) (lf 112157702848564)) (node (lf 10182836929063844724740) (lf 14497120404) (lf 9060483100) (lf 138546787303488)) (node (lf 15637881001) (lf 15638233256) (lf 6442975260) (lf 11811971120)) (node (lf 855787295844155546) (lf 14020088509751603462204) (lf 1135001672419377196) (lf 122058542137406))) (node (node (lf 1646725) (lf 13758980291) (lf 3408225) (lf 8456634420)) (node (lf 1269787) (lf 1558297153620230170) (lf 8926462048) (lf 112157031841868)) (node (lf 90673421238059478307651620) (lf 130857723052202) (lf 113256140750876) (lf 8117414147233648443406)) (node (lf 68723839311925) (lf 3383707) (lf 94566456623148) (lf 68723839311925))) (node (node (lf 81000833945388945089052676) (lf 8707854109071898132620) (lf 3482023) (lf 927843784262795322)) (node (lf 10805764239) (lf 8523620447) (lf 94566456066076) (lf 113257214640206)) (node (lf 8781505959783715651726) (lf 1957999) (lf 8053850140) (lf 103364428267546)) (node (lf 69823350956079) (lf 3326231) (lf 918829989548884014) (lf 69823350956079))) (node (node (lf 9731956877) (lf 53331750412365) (lf 3473789) (lf 1135009369001164858)) (node (lf 774711505958748292) (lf 843875) (lf 5771788316) (lf 125352782102624)) (node (lf 31339638464533) (lf 958515) (lf 138546921832476) (lf 107763951239216)) (node (lf 13356277955) (lf 3359035) (lf 102258876825652) (lf 13356277955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125907840311491) (lf 3522875) (lf 102263037575220)) (node (lf 14026940557) (lf 114912791199944) (lf 3441023) (lf 1026932871938015296)) (node (lf 2751782949) (lf 127558718357668) (lf 8053489692) (lf 138546787516512)) (node (lf 11511056563710483300376) (lf 8121131061) (lf 837764092583641132) (lf 122057602613296))) (node (node (lf 1171591) (lf 13490512069) (lf 3178841) (lf 6845808692)) (node (lf 1252047976952643590) (lf 52232641372183) (lf 95666572017710) (lf 138546787385408)) (node (lf 3959808043) (lf 909387) (lf 138546787123228) (lf 10738565132)) (node (lf 35738222026797) (lf 210015244632158) (lf 927836087010312236) (lf 122059750096976))) (node (node (lf 1646745) (lf 51132727140421) (lf 3359079) (lf 102261024358458)) (node (lf 51129237069845) (lf 8389369933) (lf 7517028357) (lf 112157703012428)) (node (lf 130304812916909) (lf 8389501029) (lf 113258154016796) (lf 10738630676)) (node (lf 68723570810925) (lf 3326221) (lf 837765195719196718) (lf 68723570810925))) (node (node (lf 918828891648401540) (lf 52232104501263) (lf 3375481) (lf 102263037804602)) (node (lf 14966546575) (lf 8523604055) (lf 95663283355676) (lf 6845890646)) (node (lf 35737416622125) (lf 8523735143) (lf 1135032458745249820) (lf 14765260892)) (node (lf 1564847) (lf 3309863) (lf 1135002771931185198) (lf 1564847)))) (node (node (node (lf 106501) (lf 56630687948871) (lf 3522881) (lf 6442975284)) (node (lf 1543675923) (lf 712787) (lf 95666571690012) (lf 112158642372672)) (node (lf 7046897705) (lf 13208364209366475784230) (lf 918836583665713180) (lf 138546921832544)) (node (lf 11584834534455804051498) (lf 1693419988130267192) (lf 94566456131628) (lf 107764756545596))) (node (node (lf 598057) (lf 14564270277) (lf 3391835) (lf 6845890612)) (node (lf 5972893719) (lf 53332287348761) (lf 113258623926350) (lf 8053981248)) (node (lf 12550774955) (lf 614443) (lf 112156629106716) (lf 114358605185036)) (node (lf 33539064504349) (lf 1720444884026638398) (lf 94565516967980) (lf 33539064504349))) (node (node (lf 1812045835) (lf 100344827939109294114947140) (lf 3359083) (lf 102263037624378)) (node (lf 10478164998020038606868) (lf 53332555702301) (lf 783720896249823260) (lf 112157703061580)) (node (lf 34637904994343) (lf 7315497005) (lf 7516897308) (lf 127553281785876)) (node (lf 12685099180) (lf 3326223) (lf 95663283503150) (lf 12685099180))) (node (node (lf 9961593105863866925062) (lf 122609439662223) (lf 3506553) (lf 102262635233338)) (node (lf 11208532131) (lf 53332690051161) (lf 95665565057052) (lf 8456503382)) (node (lf 91882494582086001678942224) (lf 16040714415) (lf 138546787434524) (lf 127554355527716)) (node (lf 35738222010417) (lf 3522861) (lf 1135002771931267118) (lf 35738222010417)))) (node (node (node (lf 1155205) (lf 1646665) (lf 3211591) (lf 8456241204)) (node (lf 10403094675) (lf 14832836757) (lf 112159246352412) (lf 113258154016832)) (node (lf 15637749925) (lf 66528037642343) (lf 102263037575196) (lf 138546787582064)) (node (lf 103916399583387) (lf 1711436585663037500) (lf 94563771875372) (lf 8191345264005464424508))) (node (node (lf 1384583) (lf 630859) (lf 3539291) (lf 8456503348)) (node (lf 10805780629) (lf 1558297154291384346) (lf 6443155463) (lf 8456699968)) (node (lf 12550758539) (lf 1958091) (lf 1135019264605519900) (lf 10738581518)) (node (lf 68723570860061) (lf 3416479) (lf 94565517017132) (lf 68723570860061))) (node (node (lf 1155085) (lf 121510062301325) (lf 3375473) (lf 918836586618650682)) (node (lf 10805797007) (lf 1826911) (lf 94564442800156) (lf 112158642733132)) (node (lf 91277957943850287122169894) (lf 16980484301) (lf 125351037239324) (lf 122055857782806)) (node (lf 1564735) (lf 3211543) (lf 1135002771931004974) (lf 1564735))) (node (node (lf 5435957263) (lf 8781650092566125265038) (lf 3391869) (lf 1135009369001082938)) (node (lf 55528894341157) (lf 1585320401457348696) (lf 4295393308) (lf 8456699990)) (node (lf 97318457376912) (lf 13577312605488242360368) (lf 8456634396) (lf 101166881374256)) (node (lf 1441187618913452080) (lf 3211577) (lf 1135002771931398190) (lf 1441187618913452080)))) (node (node (node (lf 122887) (lf 5436416069) (lf 3457357) (lf 112158239719476)) (node (lf 83572884127876) (lf 48934106587207) (lf 6845333511) (lf 8456421440)) (node (lf 1400875) (lf 15638003880) (lf 125351036977180) (lf 78074720927756)) (node (lf 103366643761306) (lf 16980476124) (lf 94566456229932) (lf 127556100358206))) (node (node (lf 1253521) (lf 13758980235) (lf 3473761) (lf 138546787582004)) (node (lf 3959660571) (lf 1810525) (lf 9060679776) (lf 112157702930508)) (node (lf 90673421238059478307651596) (lf 7584194661) (lf 113256543404060) (lf 103363622961166)) (node (lf 35738221912093) (lf 3227913) (lf 95663283404846) (lf 35738221912093))) (node (node (lf 81000834017446539126980612) (lf 1695823) (lf 3539313) (lf 102261024538682)) (node (lf 14966595735) (lf 53332690001999) (lf 95661001654300) (lf 113257751511118)) (node (lf 8781505959783715618958) (lf 7584211047) (lf 138546787385372) (lf 855780696961564720)) (node (lf 69823216705583) (lf 3375389) (lf 918829989951537198) (lf 69823216705583))) (node (node (lf 10805715087) (lf 62127843434573) (lf 3506557) (lf 102263038017594)) (node (lf 1368103) (lf 57731139018789) (lf 6442876956) (lf 7517028448)) (node (lf 93091568025198314593337380) (lf 679987) (lf 783720898934194220) (lf 108863462883376)) (node (lf 13624729795) (lf 3391803) (lf 918836583665713204) (lf 13624729795))))) (node (node (node (node (lf 1597573) (lf 15369609413) (lf 3350935) (lf 112155286831156)) (node (lf 11879587985) (lf 941365585509941392) (lf 3473791) (lf 112157702848576)) (node (lf 3288670247) (lf 129757741613220) (lf 138546787024924) (lf 8456634464)) (node (lf 11511308765289616048152) (lf 8389566565) (lf 94562295382060) (lf 122058139484216))) (node (node (lf 1237127) (lf 14027399367) (lf 3277145) (lf 7516897332)) (node (lf 1237139) (lf 12617996333166656897046) (lf 112159246434380) (lf 8456503360)) (node (lf 3959775267) (lf 909355) (lf 8456241180) (lf 96766418878476)) (node (lf 35738222026781) (lf 210015244632126) (lf 94564443144236) (lf 122060555403356))) (node (node (lf 1646761) (lf 44535388872717) (lf 3408231) (lf 102261427011642)) (node (lf 51129237069837) (lf 6241755165) (lf 8926396518) (lf 112158239883340)) (node (lf 103915460010125) (lf 7315693613) (lf 6443155484) (lf 96766955749396)) (node (lf 68723570810909) (lf 3211535) (lf 9297996778346138517550) (lf 68723570810909))) (node (node (lf 1171471) (lf 100949364644900102929465414) (lf 3408249) (lf 1026922976333529146)) (node (lf 10805772432) (lf 8523604047) (lf 95663954444316) (lf 7516979286)) (node (lf 62125695688749) (lf 7449927759) (lf 125352782102556) (lf 14899478622)) (node (lf 35738356260921) (lf 3375405) (lf 95665968037934) (lf 35738356260921)))) (node (node (node (lf 172037) (lf 98530627489893313900199942) (lf 3547567) (lf 7516717108)) (node (lf 1812111379) (lf 680003) (lf 9060122652) (lf 113255469662272)) (node (lf 11342766245) (lf 1908841) (lf 102261024309276) (lf 8053981286)) (node (lf 11584834534455804051482) (lf 1693419988130136120) (lf 837764092986343468) (lf 108864268189756))) (node (node (lf 79791760605869320014184452) (lf 15638012101) (lf 3440987) (lf 7516979252)) (node (lf 5972893717) (lf 12691792317210438467608) (lf 113258624172110) (lf 138546787516480)) (node (lf 11745452195) (lf 13355938164704931299370) (lf 112157031759900) (lf 120955675049996)) (node (lf 68723570860085) (lf 3195139) (lf 94566053838892) (lf 68723570860085))) (node (node (lf 1812062219) (lf 100344827939109294114947084) (lf 3457387) (lf 918836584336949306)) (node (lf 10478164998020038606860) (lf 68725987057693) (lf 94561490010140) (lf 112158642585676)) (node (lf 26941189316623) (lf 16980484325) (lf 8053768220) (lf 96767089967126)) (node (lf 16912982202) (lf 3195157) (lf 95663954591790) (lf 16912982202))) (node (node (lf 13892968591) (lf 8191291231262545068174) (lf 3187075) (lf 1135009369001033786)) (node (lf 11476967587) (lf 53332690051153) (lf 1135002771930857500) (lf 8456552534)) (node (lf 797232803100295312) (lf 13577312605488510992464) (lf 8456552476) (lf 96768163708966)) (node (lf 11806208975238779568176) (lf 3457327) (lf 95665968119854) (lf 11806208975238779568176)))) (node (node (node (lf 1220741) (lf 4899528773) (lf 3260743) (lf 112155958018100)) (node (lf 1220629) (lf 14564237461) (lf 113258757996572) (lf 6443155520)) (node (lf 12416589993) (lf 66528037642341) (lf 112155286831132) (lf 8456700016)) (node (lf 104466222637226) (lf 1711436585662906428) (lf 94564442964012) (lf 120958896275516))) (node (node (lf 1646727) (lf 647243) (lf 3318163) (lf 7517028404)) (node (lf 12416458905) (lf 1558297154291318810) (lf 8456421381) (lf 138546921832512)) (node (lf 1417261) (lf 1958059) (lf 112158642372636) (lf 91268994875406)) (node (lf 35738221977645) (lf 3514795) (lf 94566053969964) (lf 35738221977645))) (node (node (lf 42334217805837) (lf 8707854109071898132676) (lf 3441009) (lf 918836587021303866)) (node (lf 12819112091) (lf 6510338135) (lf 94565516541980) (lf 113256140816462)) (node (lf 131403519221927) (lf 16980484269) (lf 6845890588) (lf 96767358402586)) (node (lf 35738356244527) (lf 3227927) (lf 95665967857710) (lf 35738356244527))) (node (node (lf 5435957261) (lf 8781650092016033906830) (lf 3416479) (lf 102263037935674)) (node (lf 88255274414891845003001860) (lf 1585320401457348688) (lf 112155286732828) (lf 138546921832534)) (node (lf 97318323159184) (lf 13577312604388730732592) (lf 138546787581980) (lf 103365904662576)) (node (lf 1597507) (lf 3277113) (lf 95665968250926) (lf 1597507)))) (node (node (node (lf 188423) (lf 5973286981) (lf 3457359) (lf 112158642372660)) (node (lf 1252013892092182534) (lf 52232775721031) (lf 9060614172) (lf 6845890624)) (node (lf 3154485291) (lf 909421) (lf 6845628444) (lf 738678309214519308)) (node (lf 104466155389082) (lf 16980476092) (lf 918828887755554860) (lf 114362363281476))) (node (node (lf 1384593) (lf 13893198019) (lf 3490145) (lf 138546921832500)) (node (lf 12550627475) (lf 6510321741) (lf 8456503301) (lf 112158239801420)) (node (lf 90673421238059478307602444) (lf 8389533805) (lf 113257214492700) (lf 104463134605326)) (node (lf 68723839311917) (lf 3260681) (lf 95665967759406) (lf 68723839311917))) (node (node (lf 774698310208405636) (lf 52232238784583) (lf 3391859) (lf 102261427191866)) (node (lf 14966595727) (lf 69825498701911) (lf 837765192095219740) (lf 1135020364117311566)) (node (lf 8781505959233624260750) (lf 8523751535) (lf 8456503324) (lf 11812470832)) (node (lf 12819325103) (lf 3490077) (lf 95663954772014) (lf 12819325103))) (node (node (lf 14026940559) (lf 62128917192783) (lf 3359103) (lf 1135009369135480890)) (node (lf 10846892702916925472774) (lf 107598678076773038304280612) (lf 125351036878876) (lf 8053899360)) (node (lf 104465954029718) (lf 1666395640378834994) (lf 783720899605282860) (lf 114361021104176)) (node (lf 1613893) (lf 3440955) (lf 102260353220660) (lf 1613893))))) (node (node (node (node (lf 1597603) (lf 1630279) (lf 3375425) (lf 113254932676660)) (node (lf 14027071633) (lf 114912791199888) (lf 3506559) (lf 112158239719488)) (node (lf 3825541159) (lf 13208364209916567371846) (lf 8456142876) (lf 138546787582048)) (node (lf 12416516248) (lf 8389566517) (lf 94563771777068) (lf 127555697705016))) (node (node (lf 1368199) (lf 14564270279) (lf 3342681) (lf 138546787303476)) (node (lf 1677910037) (lf 1777753) (lf 112158642372613) (lf 7517028416)) (node (lf 3959775243) (lf 811083) (lf 927853678659469340) (lf 103363488743436)) (node (lf 68723839311931) (lf 210015244501054) (lf 94565516886060) (lf 127558247841886))) (node (node (lf 7379454317793767374980) (lf 51132727140365) (lf 3424615) (lf 102262098100282)) (node (lf 51129237020685) (lf 8389369885) (lf 7517028359) (lf 1135019264605683788)) (node (lf 8707655931444491223180) (lf 8389501005) (lf 125351037157404) (lf 103364025614356)) (node (lf 68723570745373) (lf 3244303) (lf 837765196658720814) (lf 68723570745373))) (node (node (lf 9961448974183116652550) (lf 122609573945543) (lf 3424633) (lf 102261427273786)) (node (lf 1335331) (lf 69825364418639) (lf 1026916379263352860) (lf 8053850198)) (node (lf 62126769446959) (lf 8523735119) (lf 7517028380) (lf 96768029491236)) (node (lf 35738356260913) (lf 3391789) (lf 95665028595758) (lf 35738356260913)))) (node (node (node (lf 303109) (lf 927851487757353094) (lf 3195205) (lf 8053588020)) (node (lf 1812127763) (lf 679955) (lf 102263641554972) (lf 113257751363648)) (node (lf 11879653543) (lf 62129454243941) (lf 102261426962460) (lf 138546787516518)) (node (lf 11584834534455803985946) (lf 2072701) (lf 9297996777246626889772) (lf 114361826410556))) (node (node (lf 1187975) (lf 14564335817) (lf 3473755) (lf 8053850164)) (node (lf 5973155865) (lf 14564262040) (lf 113258758389838) (lf 8456634432)) (node (lf 12550791339) (lf 1958125) (lf 112157702848540) (lf 122055186694156)) (node (lf 33539064438813) (lf 3252619) (lf 1135001672419639340) (lf 33539064438813))) (node (node (lf 9597722763) (lf 100344827939107644646129676) (lf 3539307) (lf 918836585008037946)) (node (lf 10478164998020038557708) (lf 16980353229) (lf 837764092583575580) (lf 112158240014412)) (node (lf 34637904994319) (lf 15906676941) (lf 138546787303452) (lf 8117414151631694954518)) (node (lf 138551150198956) (lf 3227925) (lf 95665028333614) (lf 138551150198956))) (node (node (lf 1187857) (lf 8781587041621250719886) (lf 3219847) (lf 102263037886522)) (node (lf 93469629776035) (lf 53332690018385) (lf 95665967710236) (lf 138546787516502)) (node (lf 97318457409704) (lf 13577312605488510992432) (lf 8053981212) (lf 104464745218086)) (node (lf 1441187619047702584) (lf 3244337) (lf 95665028644910) (lf 1441187619047702584)))) (node (node (node (lf 1351813) (lf 5436416071) (lf 3342663) (lf 112156629106740)) (node (lf 10182728842672787832836) (lf 120960776175764) (lf 9060401180) (lf 7516897344)) (node (lf 15637815465) (lf 15638233288) (lf 5771886620) (lf 138546921832568)) (node (lf 104466222637210) (lf 1711436585126035516) (lf 94565516705836) (lf 122058407919676))) (node (node (lf 1253509) (lf 13893214411) (lf 3375457) (lf 8053981236)) (node (lf 14563942553) (lf 1558296054108602394) (lf 9060728918) (lf 927853679196356684)) (node (lf 90671650296583557193433100) (lf 1663147) (lf 113255469662236) (lf 96766553096206)) (node (lf 35738221977629) (lf 3547567) (lf 1135001672419770412) (lf 35738221977629))) (node (node (lf 80999653353768227677749252) (lf 8707800064226900869260) (lf 3457393) (lf 927843783591706682)) (node (lf 14966595739) (lf 6510338127) (lf 1135001672419213340) (lf 113258154082382)) (node (lf 7010555477762724118670) (lf 15906480301) (lf 7516979228) (lf 8117414153830718210074)) (node (lf 69823350956091) (lf 3277079) (lf 918829987267182638) (lf 69823350956091))) (node (node (lf 5436219409) (lf 1712209) (lf 3441021) (lf 102262635364410)) (node (lf 125905692598437) (lf 827491) (lf 113254932578332) (lf 125352379449440)) (node (lf 3959857203) (lf 958547) (lf 8456699932) (lf 104465416306736)) (node (lf 4765294659) (lf 3309881) (lf 1135002772065714222) (lf 4765294659)))) (node (node (node (lf 319495) (lf 5973352521) (lf 3244369) (lf 113255469662260)) (node (lf 10256777027746147745798) (lf 52232775720983) (lf 138547525812252) (lf 7516979264)) (node (lf 3020251171) (lf 893003) (lf 7516717084) (lf 828750301762093068)) (node (lf 1548349) (lf 16980345020) (lf 918828888426643500) (lf 120959433146436))) (node (node (lf 1646737) (lf 13893197963) (lf 3514795) (lf 918836583665762362)) (node (lf 12550627467) (lf 8389402717) (lf 8926511200) (lf 112158642454604)) (node (lf 103915728511141) (lf 7584194637) (lf 113257751363612) (lf 122055320911886)) (node (lf 68723839311901) (lf 3293449) (lf 837765193974366254) (lf 68723839311901))) (node (node (lf 918813498284261508) (lf 44535523106831) (lf 3424627) (lf 102262098280506)) (node (lf 14966841505) (lf 69825498701903) (lf 95661806960668) (lf 113258154164302)) (node (lf 1450033) (lf 7584211023) (lf 125351171489820) (lf 990895282852692028)) (node (lf 1564859) (lf 3522845) (lf 95664357425198) (lf 1564859))) (node (node (lf 10805715085) (lf 62128917192781) (lf 3383707) (lf 112155958018112)) (node (lf 11745419427) (lf 129757943210180) (lf 6845530140) (lf 138546787434592)) (node (lf 1515577) (lf 8389599349) (lf 9297942734051098345516) (lf 118759067680816)) (node (lf 11953832472922519257092) (lf 3473723) (lf 102261024309300) (lf 11953832472922519257092))))))
set_option maxRecDepth 524288 in
private def p13043 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe4223fc349037a0e4a23ac7b705620c7c19183910b660e8a237c2a905e511a63d687bc88cf16cc1c941f983f203e21ccc1c507310d361a6839a882b10542314461825e057218dc34d05fd046608c831a88b3103c2164457856a13141cc42fd85fa0f1212ac34f04a9114615e82330fe508161a7820505fd113e1bf8441868e0b0c22084c50721110e1a982cf0735110614582c304660ac221fc235056110d61548388822f045c18d426d866609b21ddc2330775109e19e87aa88470b943e741b1837a06c2183c01d0ffd07fe17c842281eb0be418340a3801e03d2008c01103fd016e005805a80af002c02b40598016016204fc01d013d028600e80a2813b00740504099803a0272006c00d0131019e00d806680d3006c034406b803601aa07ec01f01f9025e0068096841b0084106430985f20c221f3c47507cd106623a8440882b11fc22143c988a20f22206c45108290f5623083d4879f11841e743eb881a0faa1efc40d07bd0f7621f83dc882f116420c441188b2115a207c46908cd1016202841087c7101421343bf880a105a1d8c43507c50bf623782fc875b11bc207432d889e0cb2016c3bf0059000e1d8800285fb0eb400142f785ee0bf21f7c36b0d4d0b9e1b382e683f700a40fd4093802a024a108c05107dd04060138100841f00a410840f98052083a030c01300c1017e009805e8137005404d40638026018a00bc01701f116de154877e8aff16dc2bf85d302ca16622bfc16702d215fa2dbc6ad0be6058c2db4345868a03cc09c414d8e7a05343b747eb816e03923d7c38506860e4a1f4c45907d107be3d781ee8f83048c3e044c385160b8c159447d8726130c23e441d88b21072236c2e307450fe63f583f888bb0a0c203442386c60c1a1e8c42308da0f421bec47508ba0df23ecc2bf0fb117e60d8858d035a16120d8c1b1038617e21e6c46f07991ffe045809e8dab1b5416a82d705b21b5a36ac6d50dbe0b8437546d585c60b9436a445f88d2117c1be43f188ea0fc21e0c46f0781109604380e4877b00b41de84248ffb02d4072407d80fa011a3fdc7af03d910c6171828b056610c421f8401090e063c19283aa854b02a405782a48807100c20684328ff30b640eb83a8884311a421043bb81760b141dd47f7881a100a224c459089111f623e83a48feb0a0c23847f385160b54158408981120a2402281748acf0be42b347f186c60e8a3f3c20b060d10f621e87e68fdf04540c34473877a00b21fbc43507ed11361dc83a288570d741d14419889a0cb21d9c3b308e50ee6163847d09020ee41d98471085610643f6c31f072d1fae1dc8471072509c6036827084ab081412a47e9887a0e8a214c47f08511f9e15a8323074510260f8847308ea102221ec47d09020ee41d9847108561f9a1dac3b508791f9e15a82b3063e0ddc1c840bf826602fc3f2c1df03391f8e21483b90fc310dc17a417183be065a0b7c171007a05ba11fc23f047a00223efc36307490c2e17c830a8fbb16cc1cb444b8772112c19647db876a10c23ecc2e50fae0e4423883b908fa1f3a3ebc2e5046a0d9c1bb83a30fab0a0415847d388ea10aa11dc12b098d08e611d823900110a06140842a8f87111c24142e785ce0e8a20dc45908351eee3d684528f6b0d5c20f47ab846612041d9842b08fa0ee423882c307220ddc158471186ba0e92387c16906e11b2e1a683008d4f01b409781e102b118d61a8841e8b67130c23e444788d2111a2b3c20b0615131e0ef8194821302ec0844419858e0ac41bb8394849b0ac4126842908fe1062262c429098711fc23843ed88b20fb21dec451077909a604280e483f709a40fd820e883f04ac19c43ef828a0172049c09301350176009805c87c311bc1f043bb83220dec15b43af869a0e72143c36b04e90a0e23f83f885030ecc240419b850600fc14340cb8ace1c4416087b50772101c23880cb017202ec338819b0d4e067409785ef03b205ac2d9812b0339066e0e981e10d4e17bc0b585b30256066c0e487bb0e1d05ae0b187aa81971c442b387b5077210dc20383db098a19c406586a68213076c31a40cb85820b6426184c7034a075c17a82f3019603340f881ef043e02b403a8109005a0eec1d783ef083e0a040b5863586d2048c1d487c9031d0a0603a82c105b21f4c02a82b5046a0a02262c7110ace1ed41dc8471098a18d438744c58e22159c3da83b907b60b0435384c5033e072406685b300aa1f0c3ea86ca898b159c1ce8355098a06ec2d947d586a60e6a3dac2c105b211f421483a70746074c19187b5056a02ec33847d388560ecc3e8c48103ae1f323e7c36707451f3616c83a68f7b0e8c19182b0881712240f883b7876e102a3dcc7ad086d13162b384c506a60d5436585b30ec20154393807f00c518d63de87b90c691f2e10283048f8b0e1c1a481c307251eee0cf8635872a0e1c31a43fb8f8a0ee423887bb07f60ecc24083a68f7706341bc87ba8f9312043e3c47507f51f1623e83a68f870aec0668055059e1b2a3e0c17703151efe09781948f7b0b342b347bb831e0c841c947b98ace06fc35347b7885210ac1dc83b308e212041c8831d07451ed61d1832306d20ad42f780b90f6704bc0ce47b185520e361c1818107191ebe20387ad88fe11f23d5c1bb03e11ea60dd805501990c6601d804102e90c5e18b80450631) (ReplayFast.packedGroup 6 0xaa417843ab8fee122420087db05160b8c1d5832386460ae244bc3130831225605d8865858a2192449c32108f91fce1b587f287230cf41c846d986ba0d9c36c432788ee11c422f8429064d224618980f4911f130c140c28108d916261ae846c835f06ac0d785889037076c1b48123103522361a0833f0b3d0c2e1b1830a910f11ec3d543fb83ae0fea442c1d911090146030805102661f922d7c8870b5e06fc269488b80da055a2f3c5ab02c6179a444c1bf034a19b243dc07f0ff918c643d8631036e156a443c1bd0376156a387c3410e1d22161b483a4910706fc1ca484787fa120c423405b809201c402d487b837e06e427d433990f606720c9c193067115f60b481670af922060e485f290ff0c6413443eb82da0fac21940f3830203ca3f9c3550fe510ee208843a83db06040f6487d8fca05c443dc12b03a106660e8819890ef04bc0f0819886770d6c19d4871823a05b2433c0b90f650c261ad83130611116e189838a87630c4c431420385f2117a001c3b10005044e00382030225063e195818e85ef116c1b840f381e60bda0f8c16903e105b602a834b0275045608a816c86770c4c1b742f786760bda432c233056d018e0408062907707743df44179076105c2dc483b82d2058c2fa441782ce1602052c0a500110c161ad8313061210541c5422d86a204fc1808305045a045a1ddc3130fe9044e1828113002d09c61b58270865b08cc19684170fee10bc1dd47d588da0a2c17187d480a30144030412d82ce20ea077c12d01fe03ba431c36110c5205640a871090770d7419d8711062a20ea422c1b502c604741a2483588e20c9443b440b86d2059c20583a888af08cc16184568897059408e844b02751fd6422836e82b320d43fa8158849b08cc1264863867a21c2415c07310c5207e038882a902f01cc433480f80e62192275c071103d137615f88168387070c407441986ca13aa183c0a7060d088e20c84dc83f3088c0fc487986d601b40ae41ed8342059c0ea81ed0f8121de141818a866b02ec15a4321863a0c8440d4045808a00fc0b9405d8102017213ac335066e09d243ac0870fd521ce12d85f890e3059c1b7415b8bf2023c2c6415782b60cd40ab485d89120ea202ec05100b9213e1bf84669093022c42e4823843607dc12e88488f97029c41140fd869e1f2a020c041109d03a607480fc90df089c0234867809a219a431c24710550f0e12283c310c521b61eb809890d716344304285816e004a128c2510509218e03a824500b12176053886310b921a6038824504c2207a03cc04900e201a202fc22701f1013e027807900bd2126151820c821b0434424486784be01a2432c049048a016a009c01300fe011a3e0c1a103aa1f0209ec37f072504de09b83210279218e405809684d7088c13581f890c30134033485f814e21760458098905f010c417485b8166039242cc3d7013d00f601e803b030d215e0218045030d215604f83d10559157e18983150abd214e03884728ad30b5414582b28ac315842b7830f0ad12146114808304a20a220c6c4810f8e06323efc7df09021f1c05d880684a7020c129484f807a0392426c2350569212e17182d90cb50ef61de82ac909303ac00b41958262065217fc0b30135044e182811305fd13a614582b88833106427447e785161f9a233c46707451f9e15f847489d70be43f3441989de106427244e784ee0c341b644db862a0e2220cc41909d5132e1a9884888330d7416c83a309020ecc20c84ed09120edc242841109be139c0cf81c90996136c0b4818103e5139e1ae83af09ce0c54420839d06aa132a424c2cf0741211e1d28325031521161c5840f08a9210e0b4813890830d040b4836e8897112c1f2437d830205dc1be8465071520fe3ed847b072d117626282b283db11740f6483d861a081241dc83709091746163833d0ba1106619e8419059a17461cb8391037e0dfc2e84815902a120a20cc33d09d60dfc15f839085ef0c5417b838b0832119241cc35d05b2109c1d1445b87d6116a41bc41106dd20d61c381ad07251eee3dd83a290670ed417946fb81961bea415c0c5103d101611b836b10550f2e1df83ca801b022c006427386a20c02136c26d04e50f0e00884050785094e1298288900b01044024831816e20a4417c03f01c920b6177877c90570d5c3f94829816e0aba413c08502e601040724825867a0e1c0dc83929047022c04b4821812e202c183408d811a030404b481f809201a402c83c587820f1240ec03b050916362c683c690370e9440cc7c90315205e16182c70a5506a630885990352192240ac40f0715174e17185d28c8b06cc0df86449027023c04c45f9809a01a22c6c3d50131160e2078482899f133c0d081a903561342267c583099e06dc2c64583838206d428441b18bf206c40d381b90b0520460de84f2901f07140dc84d0901b0ea43dcc7b905e9033e02a80ce90170f341e9471f82f21c7a404c37f0729201e0bb81a10319201601d81728f6707743d9480386d2179a1edc42907b520061aa81c907391ffe1aa839c82b306b43e04129825205623f9c12906710c9e19382b08bdf0da42f74431817610c21ccc38707311ef61a481c702711ede3db843c8f5707141c3839488d70ed4235476f80760a2239ec17703211a9e1b583388be704ac0ca45d386fe11d21a1c343070a)) (q (ReplayFast.packedGroup 6 0x14de31982d50c510b9617182e50a6d0de613f82790a7909ee2ab852b04f614e219ac7c70fa602ec19a82b306560de22f7c27f0f7107be0ec81ef1109156615d888e8513057c144429b888e103c10180f505360e220cbc0bd032d0bde2dc85590b41047608e82f68bd3010c3b74347868e20fc228418f831e078c19b823901fe21e22e9c1d7074a1f2440345ad86c60d742f7433585820cd21cbc397063a11322c2c233058a0ac2074c2d9090e0e9a00fc2d905aa1bb2001c01f000603a2204c33d02ce10241cb4563867a1f7432844c584661f5225fc36308d912e60df82c7072d12be005800f02d204da20cc4190f860b9a1bcc37b032101f61638397098a228a00ac01500f908fe00a83788473005411f40a9802a08e2004c0150011011e00a8046813302a404c440b83b2102a225c36108950f4610f83d0843b0af410e4215870e12e2081c2150b5903a608180e888970d0422540f3870603ca256c341108512ae053808b0546000442c43d185de0f4203ac075038e06fc0e2858483870154390412d8ac615e42918571025a13b203ac1c310221332000c3c9081a01a4000820c805b002c03a802c88c301b41b581e108c10e06154838085e301dc1de421d84fe114416a8429086e0bc2008c21d0021027e055809e89531e04031872c87a302b414f82ad07a20c1a22bc67110490e463a0879b02a21dc21b7c33704ad0ade14582b686670e6c1aa81ca818303043aa42c982ee206a091c1db024504be164827f0f41048e091812e853310ac2d9839085131fec1d4428786ba0dba01cc35d108100de0af83ee80330d7419e8466802b00dc01c82af002a006414c427585be1f3a136c7e308a1083e19e839682bb0d1c22b4067834e226a02bc04900e2015c033400582ba011c13a806d000a0b4c107818f04da08dc144427582ba011c13a815d008e12b416b84be84eb0b6417284aa82bb0b4c011802904ea0ccc257828703c60572199c27505c212da0aec02700460cdc199815c84eb09d417282e3095109d6014802700460b4c1b5827503c605722dac0bd0f65006e005801b10a516b60fb820c89b7023c26d456f806203921e2c2c1058e1b7202bc3c500ad137626e856f05820b14363456f89ba156c15e85328acf02cc21244bb897607140d5867c897715e40d68512882f105c25d86ae8ab309fc2d844bb8baa05942cd40c7818e1d0a03ec22f00f90c2e3f887c30615031e0638722871707640b3877686730ce40cb41e783a220ea0f2c28b0ba5063e138818f114104f61bf833d06ba04f41c581e503ce1fd21c5c13d06fe0cf41ae8711102a12140f58836827b0cf41bf838b0279102e0db840a8973071408a447d85c60b64372443d848e09842754379805221ba0b5c03d0ade0b04355871505b210f424084890fa60ecc1db83790e2611f405c80bb0cee20042da816b03b212e20b5c16b09731ecc2f8447d807a15bc16082b50466110c367443d807a0b643f8870c825f0da409743f982c61dda1f6c0b9111d0de60df837907290eae1c3844086f30e1c31b42f7867e0d840b282f702d9063e112820e807b1bf431786a10e1200f433581d70fbe15620a9c1d705c60a2c0d280bb05720eac0c7413381761cf2098c3f9032104be23e83a506f2206208ac33d0725044e3ed8487014b075c1d3403d807a10f43d9403d83be227c2d686a10bd2058c09780a5007a04543fe875a814b18bc2ac85e90e120da42b3889f0b5a1a840b1811d087a04bc25d84b90fca04cc0988885090a0fa41f6884502da054c37b86c501f6044c052817c8acf227c2d686a1037615621edc23307b510f6384843d05c61b9a21ec559087a0b1c16285670e0d10f609783a709021f4c05c843d056a1c1c119856788861b121edc2c5056a0f6c3d4412f9126227c0e888ad0bd21c242ac87b3017204bc373828b05c6159c3ed84870fe21bf22b3c2b910ca08c411a86c50db60d4c35343238f5a10a414582e3064611b21b2c3650acd224e44988ad8d420764384447585160b8c23a489f913e2004383489f8ab218bc0e2838702561f9405c82c7072a11c4214870909861b9a44ec7ad0e21224e41d85e8906b0dec1bb81a70643075c1908893106a0e4a441c89d0a2606fc33e47a7834e075c23e438b86ba11e423b84710822103c3d6836f071607a4388413b80ee01d409d4469885211a218bc3170f4d0c3e18784188ceb0c3c44f4673898a220a010c021003e0c2a0c1c47307ea060a1b3c23506cd19c623c841110c5199e113820e82eb02140ba424d858a0932287c50f0ccd19760c0838307150d9e1b387d486970d743ea424d86960154126450f8ce2143c32e84510fb6121c33a865185ba10aa287c50f08861942322c1d90815143e33986670cea1974287864505ba11341ae8670915711c4211c7ad084522a60cf84ca914f01b413740678092019a02ec14100b90e860e483a0810302040ba48a5825e1a9a451c28b05c210fa426c2c105ae21323f3c0f1061a1b2a089c34f022504b60ec812c88bf0b643f343a186aa0e82216c1ab034a184a194c42d0866117c3fb8329032122860368286913f0d6c1b64315862a159218dc1fd061a0c6a0c5c123031522760d281a70af1226e0d281a10a09226613f833f06e121561ae836c89b702ac42a43818702136a423c40f108d100605d852285e3) (q (ReplayFast.packedGroup 6 0x2bc06381e700ed031e057859503a205bc29b8774815f03d431880af0dca1ba43108733041e0cf41c3847908ee1124208840f020e00f2057c07702561f9405c81df0be603d43188183007a06bc15d8141015e101436a83c50856121422488970d8d02be05780c707150506381847d05f5031e402882702820de406340af815e17aa0d7c631035e1014305872a835f0c0c447418380ee04ac3f280b901ea18c426e803d05c6117207ac07702561f9405c86950d3e1c24305407781ea01dc337870d0cd20d741d18485090211243e983230996067c0c181cb0cde196c20286590a1e0c3c20c883d0cc9060e33786430c8a170207ec0f101f9056610384c282a702ec2018325111d03d601e8077088603d43758721085a1b2414588650c6604f60bb8383065103d603b8443007a04f403b844306aa1ffc1cd819f05760c741ae83a901ea075c218413d835e167c090813d0c5a185c315835d111a0be4196413d82ee0e0c09e86e50e3e100a09ec35d111a02ec0c883ff07fa1fdc2248411081e12242368106820b0a2c44a40f58dca18841ae80bb0ba502be16385dc80ef01dc05781e30e161c1419e866f03a617b40ac8632815f01dc0e980af0cd219b41ae85ff074902be03b81d3015e1c0c374871109021f4c0a986a2815f02bc0ff86e4815f06cc03b81d3067a048c0f185d1113a11c203bc03d027a1bac25e84c10cde1c2c382837f067a06cc1c9847908ee1124208840f0e020c4c1ad889706120cec22d829b01ea0db41c486df01f604140af80af02ee082403b888b0306218c2f6413d827a1b94381866903ff1bec1b18552827b00f40ff866d0a1e0c4c09e864284330cf41bf835d022a119c23c84770892103c34041ff807a086437486ff049e0c4c20c86dd05c610ac242844908220c240ff80fb040e04242f5836b00da21e4445833702be09bc13b8372843300f41bf833d03660e4c23c847708921044207869d020f12c425986e30626116c184833b03fe21541c48107015e0864178469d83660dfc19e839308ee103c23c844906ba119c3d3869d0d030c4c0ff829d071117fe24083b3042a17fa2a9c0bb0e4501f6385807d0dbd03ce1a680f30aa5193e33b884e88bb117432786e90c161c0a327c37f0f6d1176375870b10120a2c22e44c585760b3c262852a8bcf057c1f786c48a6f14dc2f343a98d2a1a04162c2c509890c8e32d87150c9d0c7637286690e3e1b6c218430386ba200a0c6c1d7031a0ea217dc44d06460c7423884b8849f222435181b30c8507f618685b10dfa1b2437b8137049e03c417d81fd06061be239ac7db08f6083a399c2c70dd11cc60cf86448e5b1b543cb472b8daa155c38287030db21132394c2d109ba1e92391c2c7111d1c8605d866e8e3f0b1436143ab8d2e0eac35646898d12114434c43ab8d0a0eac306471b8d3219040d686088097012c026871a85bf0b7c34d82db0d251c5614585848bbb17740f285ea8e0f1c543854017821a005c43c44bb8976180c0d9863c8c0b16b41d442b985c60ae22cfc5ab0b4a167c269835d04661c1c3ea42b985160c8c23683e509021f4c15c832b04661b0430b81b506890d2e11982c506950a061ae82810571092e302860d0fb6121c32841f18582092a0d1c1a303e1182e1ae888e8c0b114430245998c621a8c28c81c50c1512ae03a85230b32070430841a9895606a22d7c04310390b7e16f82dd0d1916562d786a30b2a071c28c471d8fae117a2f3c5e70d3d1c56163855c8e270c8c23847098e121462386c84b0cdd1c2616386a28e0f0b142cf46fd858a1b2237bc6c900aa16c2370c6d104f21b82373c1e302f90e360eb8177108e0e3236dc6690d3e075c38241e98f3207a43c242b18fee2172089c2bf106a075c16c87cd0226120415883b30fd90e563eb88ab0729170e19a87d0829f053c0eb81db0b9d053e32381d90b85053624087cc829705340a5814f0e690e461ea8306818303043a24001860e00041eb400d814e003202bc7410e620e4402b46cf8e921b3c3c244eb8e6613ac39146cf82f21da2363c2c70dfd1b162d881650bd90b96172855105c2150a355c33d109d1a9e29282e30a2d1a860b381690af519de317855d05aa1542317c2d90c5d0dc62c8859308a216520d8c7bb06e106a60d881a88ce301cc03b873686670ccc0e645cd8ea2056c3ac425986ae096414882568957173425540c7818e1d8a0e7c199039d19ae15f834684ab08dc12a436f86620dba2e6c1a5037e06ec2c7457d80ea135c0da850489a3059c0b284d080fb0cf403e456183560714324437981260ce40e6427b84f60de413e85268abf157c2b0425986ae096221dc43b06e114e61c3811487871c7c38e421b84360f0a1bac027008d0dce1ba831d06e514de2be859502ca173226dc5390a6d0f2e12f88170796040a255c4cf09e213340d184f28493085c12e84aa848f02ac0ad42438492091c39682430e51091e12282470f3d09263ce872b04921e8218dc73704be1dea060c0c10e49092e15e851481db0cfc208841b04960c6c1b640a981521ed200ac0230029005e076801684a3087c26d4083810608a4128432182ee06841c38320872f06fc2348471072d18de089815289870dac45344038176064420184c28c5f0b8c2a2424d84fe09322f8c2d50cc514f6012802702f914e616c82e30c41) (ReplayFast.packedGroup 6 0x9f417a8423086d041601e81b706ba05dc16c80bb0319031e2f48424815f031c22182c1020a18e4301861d09b610b40574105818e110c16081530886031c01e811b020a05aa08dc2d5007a06dc160811b015f09fc05740c7807a0b7422180c702f60aec098815d051611a40b584630f6105ee199839e82cb1ec4235846e82bb1944241840f0f62194c165807682a717c433d865503a609fc3f0413d88760bd2063c2c10262180403b85fa815f0bd407a843880ef0b742f78650807b00dc01e80af0d1a1a5c03b82d704fa0ba43d18443033502be0578037027a0b9c24087d3018d04f616d80c7046a10bc20e86af06be09f4132820b0d5102be01e80370d260b7c160828b015e1a3a03bc0770c1201dc3088077007a00dc16686130e3a181a084c1db0562062a07ac2c10669031e16088a280ef00dc160803d01ea031c34c817b00ed031e06383670d2103d60c180770d6902be234843708dd00f601e8443006e08740f882b5006e07c410e803d015e092c07a84cf02a6057207ac037035605942cb868503ce0704228832507d500f601b80af01ea0a3c01e40f5847a1a6a057c215088604f40578215006e04240c8856101ea1ab43248401050104f6057821506ae08dc01b88a5027a042634b82d9021104f62d682dd0746121c1da82dd058211bc09e41918322184209ec1910d6102be01b80af0d361acc309864b05820a2c05d842d027a15a210ac037053609bc10a835503e20e740cf82b3056b1a5c33f82d90bde10aa159c1f102ba092c0a9c17702a5085601b8215053509be4008215842a09ba14dc037043b1acc34d868b043a1aba0e9c42908a2195201ec6970b260d0430481c105b20b041ae869907720e1c3f487cd007a02e40e983390c81080e0e887748213182411b835702121fcc45286990c821c6c19e8202821318242e5829b0d322004084864085370d740bd844c84ab08142738254851f12ac0e880f50d5a0a0405c828d017621dc324428d82de15fc3ba42818582182a07ac2cd0ac603d20d5c03703e20d74328848509020fa420887d306e20d040e08165050e226418687d5065604e41a280f10d961a0a0b2c15f07de0592084c1ab021109be34c867f10721a5a127c4270855085616e824b0756194424087d307660854344423d8b361abc1a082d50582184c0e081d10d6a083c1c381af08e200f4214864b0ad202e443b41cb8396132a104c1d10f2d081e16084bb0b8e17dc2de85f5041e0a2c16a8177070e0c9a101c387007902be09580af0405060e0c186b4840700dc160812b0d6a184c34d86af042a11c421487e503ab02e42b441c785160a020b2c1d506d2079c0b281c683cf079c34b41ff8d4217820fec7f3032a08e20f3c2c50d0907562ea85cf0b960d2c2e441c78b36164c1628590838b07641fc418f83be0ce405e83ef06d620ec0c781d1047a050c20f41af83a205bc20b877481eb1a5c07a860c83230b1c07e847503ca0e1c3074183838a06fc309417b838a06fc304416d817221f2079c4170bea1b4443885b880ef0b1c07986930c2601dc34d40f381e6181c07a868c82bb191c1a5863e800712d40f680030dd9046e3698105834a0a2c05d813d020a1b44253811b00061b32098c2e30c6d049e1a081690676143a092c41508b5046e30e81ed0d1503f616382e305160e5a079c2c70729000e18982f9070606040bb865d01e60c14232828d051e1f1c1f8819102f6049c092800281e70e0c1be407d858e19cc05d82c7007a0c7c15a407785160b840ae843e807b0e4c238842901760b1c15a82b306560dec098403983aa102201bc037007201dc2a284fb0aba155c1ae880109a6146426280f3007901de01b84fb0aba155c1ae85450cee0e8c1458483006e14340bb803d0706080c2aa403980ee21f401c4077806e156c27d855d0a8a02e403b84d30e261f1203bc037007219dc03b83570ab613ec1c3855d0aae046c19e859908cd01de01b855b09f60e1c2a2852b0cee110201cc0370ab613ec2ae850d0642146201bc037088600e201bc03700fa00e437580770c6621f4383870b0b620d241cc84710852228c36f80b9056e0cac382870b0b620d24383839908f20fa40e385e7068a1ef407e86f880fb00dc3198039006e01f4375415d8fb6221a03ec6a50e160714382833d104a01f423c8405082217b43808167067600f201cc0370dd601dc14580391002057436482330dee1a942d881bb0f661a9438285b102d217b40b78719089505763528705017216c40b481bb0d9208cc19f8865085e106c1f4841102da0c940fe8840807300dc03b86fd0e0a1b2437582d1007216c437b86a502d212a201cc70b05161c1419f812b0d4a12e42388429007221920a0c38702b902be0e484c6807302e43f24037806e188403b80af0dca20042d283410d2a05a41ae803d0dc606041c183ba806f01dc01c847d015e18b440085ab0382110c01b411b8db20c0c083c237114900de145871f0d8611a411983e50faa0c9436c8303006e05b201cc35d015e00e426d83a3051612043e985850886185a01cc14100ee02bc083844306ba167c1d4816903820d743f2811b08da12141f4841102da0d1425680390fce1b020a0c0af0886041c2cf835d015e0ea40b480b902820d3415c414181720d742ac4107815e200403b40f5858e031e1c38474815f)))) (q (q (ReplayFast.packedGroup 6 0x62402a4075895606ec0da80750a09019e06780670a4503a60d981a70921033e0d381ad09e500360068306802f005c08681111115033600185288197137c271822309de075c27280e90fb601ac27684510886138202dc50b0a6213d402d8534818f08d403e40bf8156022c41040bb834e048a057c12506b62242052c57d0955022615e811a80fb0b8c0e3407786d20422039c1a707f501ae0d3811280b706841c64053800619da006c80b001900f63c3874b02f21daa00fc01f0ef900e60a587770eda054439b401f8ef61cdc3bc83cb0ea90026177821f0779000e01e80030012007c31e81bf00a6073403b805b003e00240298603007a000c0e680370c7a0b340df86390ec200e42de84050b1605a443f820280b700f400180370012007c31e81bf059a18741a3862880a7000c01e80370012007c314863d037e0b3431c806b041d007e004803d000600dc0db82c100a61bd43d5838708f211ec20883b5003e01f417a866300b61afc378827d0dae01cc0e881af04121d8406b887680e710142f286ed07621bca02dc6f502da050200fc03d000600dc00480530dea0b043d58471050606dc36a801f0cc604cc3e081210bca16a4202805a803f002401e8003006e1b5416980530dea12dc378818f0bca115c00f83130de5016e37886f505a2022435f4053806e0b540018053006e0b0402d87ab00d711c421481d510f9016e0048003007a00dc16081650e2d014e01b82d5007a000c0e6803700120b040db80530f5611ec1da82f305ea0aac02d825b00d60b443c9875f01ba035c06d87390eae1d3c039815a80d700f40018037001207340db805305821eac238828300d607340db82070ec21f04413867b02ce1dd2035c03d000600dc00481cd036e014c16087ab08f60ed402d82f505e608dc13b827100da096c15581cd0ec21cec06b80db00e6173202dc1b700ed014e33e80bb0ec21e5c06b87588013014c004803d0006136c31381bf07721fc43114053807a03f400180370012136c160828b08d210dc237863a801300f40018037036e016c0e880af006e0b64001803d00b607440db803700d6029416687ab08f60ed41ee82f504ee077c05f8171098e06540cb80b906620cdc066805304ae08040288008814b00f4001803700b6074403581b710760a32035c06b059a1eac23887ad0fe20294287406b836e1e5c3b08077051a037c06e80db01ae096c0a487890e761d443ac81d7009a023c2c786610cf201ac160828b02d20f1c23483d5080e02640f9405b806e0b6402d40898ec6031c097405b800600dc02d808902560b0416887290ec6035c3f2405b806e0b6401e8003006e06dc1ab82410112032c160805b020e033c3d584710f5a18143f881d90bbd033e2f186450ddd032e01b83570482022416080cb020e16b409583ed0fc9032e01e81b70112016e09582e900ee1d943f28135017a034c06882ff0e7e1d4c3a4885f07a60f0402d872f028a21ec3674089807a000c0e681b7006e0224057c2d105821e52044c03d036e00f400181cd006e1d8403b8405104e1dd404480f50582059c2df82d90b8502263b082dd0f2e037c3c481d903ae053c16085630b8901de174872c8007000c01b4063805e15ba030c18103dd0156098865280a300cc01881870a79000e03b80030c720b04314811b08861872001c077000600f402886f105aa0b0422186d108a210bc219842907d20f7c1db8437036e0bd43708055100203ca02ac6d1099206dc2da81e107de1184057815f00c6043c08685b903e605d402a80cf02fe0f0a028c03d036e01dc001806100a2179422186bf04fe047440085a880a312dc2da81e101960fbc23080ff015e043c35f85a900a202240ba827f0385032e16086d50dae09f417a84390fa6219c426406180ee000c06584430582018208dc2d504fe09b2030c28b05aa077c05f888100c2105c0b7811b06c204f412687810f061d7406b80c10da60a4c2db413d8b420bdc19f813c8237176c1268580819701dc001844305820b543d980b90ad210a421b846f05ea09fc36940af839207f203bc003007a01dc26d80cb0c4a0d74160811b0c3e02bc2dd8645037620042c340af87de057c07f8615067e02ba065c077029a110c30c80cb0589053603b84db06ba194424383b505820b1423784430c3504160e484ca81ff0d4c0834077807a000c03b80ff08fa077c44085a7020a17840b781c4820b000c0ef88810b4e00f43d980b907b6110c35d40ff85b2000c08280bd017201dc01e840b088603fc2eb83db03be22042bd40ff83c20b041ae8881023603fc2ce85a3067e09fc1f7815f027903fe160811b06ba05a41a083db027a129435b827708c203ec07f86b9061608e40ac410580ee00f4001844305820b641ae840b0f66175c19f827f03be22040ff813c815f09fc09e407780ee02ba065c363019502be16082dd051611a421b846f02d501de01e82dd0ca2102c241840f0f62110c0578003058201dc3d985d8815f02e41404003807a02bc08286290de2198c0db80bb00061bca082c0af007a03d41ae8153058204142fe84db0c2a17bc3fc410585820414326884b0bde1fc428740f58c4a197c23e81b703ae03d40a64153815e00f41ae81530bfa136c0d280f509021fe20a9c03d015e06dc082884b058219142df811b0cae08dc3f981ca8237) (ReplayFast.packedGroup 6 0xf84239802d027604dc08f80a2801f008424d4009806e00ac02680110012003c2884009806e0d040b482dd001209fc221800f0a15004609a8011006e0d040b482dd001209fc13e813500aa01b423083ef021e0c64040826909d5015601b834102d20b74004827d002e14fa026c04d080d010e1a78106802f014402a8017033e0ebc2af4017826a00442af805506260c341a0816906ba1b2c0788017006a0e9424283e9082204e40908126802f015418686cb062604d40ee87b30172005c02180c70a75015609a807506260d041ae864f0ad501461a08169050e114c026c7ad008101261548049033e013423b840f00a215941c0857280a30aa4024819f009a11dc207837f086a0c3402882050a6901461548049033e19aa026c2bf101101261c785250092220c0de823b09b101263c888310ec1011e2a2802b0a95010e189854880771514015c04109020ecc242802b0a9e00ec28b404186ba18bc1d1403f867a1f62015c02b08860332015c41104fe0cfc1ae85490cea00ac2a3403b904a13e2008c169002100d628781d70a3900c601884050076000c4008034807700c40828031000600ec20280cb006e0b6439884ca80771014065850909e605dc01b82d9115201da01ac52509de144c2bb81ed0a0d00c601b803506aa0e740e480030062145402d82a9019900d6001853480670d7416c827f101900c602a8652805f11f416a86f080570af4119827f01d900a619e837f112e082c2228447015e0ecc22a811503d60cea013c2dd086a160c3f8402588a211643d84005800a02a2011c239000b000c002400986ba06c2002c4a100a200140f1848a800b12440048005093e221424087d3092e132c249845109310026028819f0012123c0f184a101960b24246400983be0142002c49d0922001400480ca800b008c05c8005091e127419e84a1004e118424a87d909310016248849d067a1284018802f006600d405d8073000a122a011c4a1093a0d7419e8031005e009c0118025006600d42488029091e03a40eb80bb0916078c373800502ae05fc1444029871e21f2004c02f006605240b38008803f058c26a401d89a2032a00ac0030a0500460b78000801f075c0d1400d846601f2004c17300031d74004878301ba037c39b877700021db40ab8151000f000c065400180020034414877e8003001c0a48001011a1d34004878301ae1d5404780dd0e6e003c3bf80ab05421dec112877d0ce221aa007c03f0fd5001e0208101001a1dfc05b808d0e9a00243c180d70eaa023c06e8737003a001c07380eb0ece003c333877b055e0134117822b0efa1de440b81f705f90036004878301ae1d54046874d011e02ac4368001011a1d34150877b00121e0c06b875501ba0f24174873704b6099c2fc86710ef9002e0018572800300243c180d70eaa02343a6808f00021dfc04f83d300161df412880dd0e6e0f5c1e4804d0ce201a413c825b102e1dec1d68083105e1de43bf80f903ea0042005c0090f06035c3aa800100861dfa000c0090f06035c06f877701ba1cdc02080b70056000404380be800300243c180d701ba00ac3aa80df011a1d34020877d000200a414281fb0e4a002c3bc8245019a09641b784430332073c0d487748017020c14a83c707221d12000c0090f0603743be8671011a1d3406b87370ef6007c0568217000200ea004c08d0e9a0104004877f016e002c3aa808f001a1cdc011807b002a08fc023877d0ef608ac151877910460efc1ec80a0801b003416a8036801b019400580090efe0034015c22f0456089c00f400d811a1d34005875500121dfc05b8041001a011c142887500de1c943be82610bf220ac1e3878107aa0c1c04b400d801602343a68755011e00a4017877b04c600341eb80990ffa1dca006c3c9081a01e440b810301361c92005c0090efe002c3be800d0e8a0a4c3c0801385da00da006c0d30e6e002c3be82610ce200243bf808d0e9a0104053808b04921dec0148227050a1c942c68078801703543bb80d30e6e00243bf80b7011a1d340208087045e08fc1ba80470ef61db40ab82a301610026046874d053e02543aa80d30e6e00240598745060e0f441e983d70efa0f041e4800b001a1c92005c04900e201e412d85af0482000c02c4009905e018c04a8755011a1d3414f80ab003a0104048802b01ca004c2b3806f0e4a1df40058008812b02343a6829f013a1df4021c08d0e9a023c04f83d3079a02e44178567012a010a04ec29f05de0942015c02b011a1d3414f80ab012202741ec83e30ace20b4156409181aa1ddc0698737011a1d3414f80410e8a022c1e8877d010e024405fc04706ea1db40ab80b182a2128a04cc08d01321d32056c77b0636097406e8782808301043ae409b8efa21443bc409785261d1204ac7550e8a030c06082530f0102463a28213045e08a4112877f0ef21dec05681f704c60a741068413079a000c04b408d81b21cdc05880e501221d14068875501b61e0c037807f010e1c94060877d04c210f443485f90f021de41e38291079e1dfc056808c81230244058809a810709ac0fc87370ce221ca021c7cb0e8900ee14a8744801b010c1298781057602d43b980b10e9a0254153803b019e0034150877b04ce020c14b400d817e003406180c902f21d543ba82110ecd033e3c182eb006d015629886bd0d0e)) (q (ReplayFast.packedGroup 5 0xbc01a86970a96007c1dc87f10df500d6001803a803f00d40dc81bf003d00d60df8013802a00d40238012804f000c2a64025804e00940094049809200da02cc23305861cd415b4049807201242bb404780b2011c0dc8508804b0094052400f804a003a02cc02500cd0156012812c80a300942ba404d804a135a025c0250a9d011e0128510808700942914041804a150201fc0250a6500ee0128570807300942bc4035804a0732013c1d1004b000c01b8443002a00940b5854d011214c2012c003006e00e41c18053004a145c28e82a9097e009c1888487061a146c419820503e1009602980030072011c001803700721ec423187ad04ea0e9c3f8853b000600dc01c87b108c61eb444280cb006a009407f852c8073000c2928037088614d401285508067000c35340318ff60e9a016c1570072032a015c5350a4e031c29740218006005601b801509ee141c2808021007e1412010c501002a005c22184f4803f007c0108505059e00b2010c5010a0e005427b833d0fb200da00fc01509ea005c280401589f2141c00f82bb002a032c0158505059e008427a402b805613c4283803705b213e4145801f057611a4238838f06860b4402184fc802b141c27c801f05760da43ea823309ea0b3c28281e5002900ae2838037006200ac2824031806213d4167801e8063007c15d850709f2008611987d506c613fa00fc0370a02141c00f84f1005a0084282402d8a02141c27980090742133200fc5010a0e00dc016850509e600240eb84cd003e00c2016c5070a0200dc010c2d906ba0cf412784f500421044016838504aa13f2016c2bf0a0e0b6414c402b80d613ca00fc2bd006500760b780010196007400f802a80370c542bb40138006004c3a3802d10921d42009c76100761d84016875100261d64020806f010a01ec03f80010e761c9c02587910156087c026825b04be1e340fc878b00a20f4c1eb83c10792006c407816110c10146009875900961e4401687510156204a026c02d048e1d42025c0130eb21d84020807b00fe012c393873b04ee0a54149878b04861e5440f80c504b6097c10d878d03ea017a020c85b0ec1004e3b080d700821e54009879680831d84149879101ae00dc1778796805b00b402987968077159c3c7402d81b61d82015c01d0a3d0086242842a802f005c120819b05ca0ba43d14017848209ea008c8250b660102007c54106ca15aa004c00909020102004c03b0b1200241d9847f06ee06f41f384af0f5e2094028803b002e0d040b4835d090a120c2448449082210841db870f001e00440f982a505ba00da008c011021607ca008c22103e606141f983f507ee) (q (ReplayFast.packedGroup 4 0x1efc00e40018006000429285210a3a145c021812b098e067c10c800a8003000c0ef812b098e001409f819f0fca02e400380cb07de0b94005800105d200d40f4876501ee02d40c3400780060084029801b00920da400f831f000e00bc2334007808601840284005800604ac3f280b9098e067c0108053000a001c00b801b00160d8400783a3003e120411883b30c6a14e402a8050801f15dc01c800f089e0d5c29a401f86d20e8c24087d309d1006e28b802700c2154200bc00b06b20cbc00783a309020ecc29c804300a207640b381810061003e292803908ae0c34180801a800b007c02980fb02561f9405e80b9098e067c00181df004203bc0118017000a0d64005802b001e0e8c2bb85250072150c014856c801f12142408449076614e4007402b804e012c3558550800b04ac002812901c6013c005814706a200d200bc00b02aa005c002802b0199008e05e83ef06d6008c0a18192803f04ac3f28003098e008400f803305ca1184005800702ce0004402804501261fbc08b822d0abe00f200fc12b0fca077c263801f0016000c01b802d01a61d9201bc003045a00d62af8316803f04ac00181df0fca131c09a80e101c605f442b800b023200b4139805d0abe015a004c04d0012010a005c00b006e00d400f845f005f0e1c010401f806e) (ReplayFast.packedGroup 2 0x30016004c0ef8013000a000400e4005801200140cf800700261ecc05c8025002a14e400884710aa210a402c85350cee101427482350a8500262928005033e001c00a83870d4e0062003c0130072010c004812b009600140ce819f01720b8c03e800d046a00fc02084050c8a032a002c0130be6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13043 : (runProg 6 (evenMask 217) (s13043,get4 s13043 0) p13043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h45 h64 h78 h79 h90 h91 h96 h106 h109 h112 h120 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u128 := (R (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) u127 127)
  have good : Claims4 f s13043 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u106 Z1743 106),Z3595,(R (R Z5336 u90 90) u120 120)⟩,⟨(R u68 Z372 68),Z2053,Z3882,(R (R Z5591 u96 96) u112 112)⟩,⟨(R Z966 u115 115),(R (R Z2608 u113 113) u122 122),(R (R (R Z4795 u78 78) u90 90) u120 120),(R (R (R Z5846 u112 112) u115 115) u127 127)⟩,⟨Z1407,(R u57 Z2948 57),(R Z5072 u127 127),(R (R Z7684 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u4 Z1837 4),Z3719,(R (R (R Z5383 u90 90) u107 107) u112 112)⟩,⟨(R (R Z518 u15 15) u27 27),Z2198,(R (R Z4048 u78 78) u127 127),(R (R (R Z5635 u96 96) u112 112) u124 124)⟩,⟨(R u53 Z1032 53),(R u53 Z2725 53),(R (R (R Z4835 u78 78) u96 96) u124 124),(R Z6787 u16 16)⟩,⟨Z1501,(R (R Z3209 u122 122) u125 125),(R Z5137 u127 127),(R (R Z7839 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z171 68),Z1924,Z3776,(R (R Z5512 u96 96) u107 107)⟩,⟨Z657,(R u45 Z2352 45),(R (R Z4671 u112 112) u127 127),(R Z5687 u112 112)⟩,⟨Z1116,(R u53 Z2757 53),(R Z4857 u78 78),(R (R Z7036 u64 64) u128 128)⟩,⟨Z1517,Z3373,(R Z5228 u112 112),Z1517⟩⟩,⟨⟨(R Z279 u78 78),Z1986,Z3854,(R Z5557 u107 107)⟩,⟨(R u79 Z744 79),(R u45 Z2412 45),(R Z4772 u78 78),(R (R Z5749 u120 120) u127 127)⟩,⟨Z1183,(R u53 Z2810 53),(R (R Z4891 u78 78) u124 124),(R (R (R Z7452 u16 16) u64 64) u128 128)⟩,⟨(R u79 Z1593 79),Z3489,(R (R Z5281 u107 107) u120 120),(R u79 Z1593 79)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1773,Z3615,(R (R (R Z5343 u90 90) u96 96) u107 107)⟩,⟨(R u68 Z379 68),(R (R Z2082 u112 112) u120 120),Z3886,(R Z5596 u96 96)⟩,⟨(R u4 Z987 4),(R Z2635 u59 59),(R (R Z4813 u78 78) u96 96),(R (R (R Z5851 u112 112) u124 124) u127 127)⟩,⟨Z1447,(R (R Z3073 u59 59) u64 64),(R (R Z5081 u90 90) u112 112),(R (R Z7740 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u68 Z1857 68),Z3733,(R (R (R Z5389 u90 90) u107 107) u127 127)⟩,⟨(R u4 Z554 4),Z2248,(R Z4520 u107 107),(R (R (R Z5646 u96 96) u115 115) u127 127)⟩,⟨(R u117 Z1053 117),(R u53 Z2732 53),(R (R Z4840 u78 78) u107 107),(R (R Z6862 u64 64) u128 128)⟩,⟨Z1505,(R (R Z3235 u61 61) u64 64),(R (R Z5164 u107 107) u127 127),Z1505⟩⟩,⟨⟨(R u1 Z176 1),Z1942,Z3789,(R Z5519 u96 96)⟩,⟨Z671,Z2362,(R (R Z4720 u120 120) u127 127),(R (R Z5692 u112 112) u127 127)⟩,⟨Z1129,(R u53 Z2762 53),(R (R (R Z4871 u78 78) u107 107) u115 115),(R (R Z7171 u64 64) u128 128)⟩,⟨Z1535,Z3386,(R Z5235 u96 96),Z1535⟩⟩,⟨⟨(R Z303 u15 15),Z2014,Z3861,(R (R Z5568 u112 112) u120 120)⟩,⟨(R u1 Z814 1),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R Z4780 u78 78) u120 120),(R (R Z5800 u107 107) u112 112)⟩,⟨Z1197,(R u53 Z2821 53),(R (R (R Z4895 u78 78) u115 115) u124 124),(R (R Z7565 u64 64) u128 128)⟩,⟨Z1611,Z3531,(R (R Z5295 u112 112) u124 124),Z1611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z1815 u107 107) u115 115),Z3641,(R (R Z5350 u90 90) u96 96)⟩,⟨(R u65 Z415 65),(R u106 Z2173 106),(R (R Z4000 u78 78) u96 96),(R Z5606 u96 96)⟩,⟨(R u68 Z1008 68),Z2668,(R Z4824 u78 78),(R (R (R Z5865 u115 115) u120 120) u127 127)⟩,⟨(R Z1472 u61 61),(R (R Z3179 u61 61) u64 64),(R Z5115 u96 96),(R (R Z7762 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z161 68),Z1871,Z3739,(R (R Z5401 u90 90) u112 112)⟩,⟨(R u68 Z577 68),(R (R u45 Z2316 45) u61 61),(R (R Z4593 u107 107) u112 112),(R (R Z5650 u96 96) u124 124)⟩,⟨(R u117 Z1067 117),(R u117 Z2741 117),(R (R Z4846 u78 78) u124 124),(R (R Z6883 u64 64) u128 128)⟩,⟨Z1509,Z3325,(R (R Z5177 u112 112) u127 127),Z1509⟩⟩,⟨⟨(R u65 Z206 65),Z1963,Z3823,(R Z5527 u115 115)⟩,⟨(R u79 Z732 79),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z4755 u78 78) u96 96),(R (R Z5704 u120 120) u127 127)⟩,⟨Z1146,(R u117 Z2786 117),(R (R (R Z4875 u78 78) u107 107) u127 127),(R (R Z7256 u64 64) u128 128)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z3422,(R (R Z5244 u96 96) u124 124),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩⟩,⟨⟨(R u4 Z335 4),Z2027,Z3873,(R (R Z5577 u115 115) u120 120)⟩,⟨Z864,(R Z2475 u64 64),(R (R Z4785 u78 78) u90 90),(R (R (R Z5813 u107 107) u120 120) u127 127)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z2883 u64 64),(R (R Z4899 u78 78) u120 120),(R (R Z7632 u64 64) u128 128)⟩,⟨(R (R Z1630 u16 16) u64 64),Z3564,(R (R Z5307 u120 120) u124 124),(R (R Z1630 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u4 Z1827 4),Z3671,(R (R Z5359 u90 90) u120 120)⟩,⟨(R Z464 u42 42),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R Z4024 u78 78) u112 112),(R (R Z5623 u96 96) u107 107)⟩,⟨(R u68 Z1016 68),(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z4831 u78 78) u96 96) u112 112),(R (R Z6489 u64 64) u128 128)⟩,⟨(R Z1497 u125 125),(R Z3183 u61 61),(R Z5125 u96 96),(R (R Z7795 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z167 68),(R u117 Z1903 117),Z3759,(R (R (R Z5414 u90 90) u120 120) u127 127)⟩,⟨Z599,(R (R u45 Z2321 45) u61 61),(R (R Z4662 u112 112) u124 124),(R (R Z5675 u107 107) u115 115)⟩,⟨Z1098,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4852 u78 78) u112 112),Z6997⟩,⟨Z1513,Z3341,(R (R Z5189 u120 120) u127 127),Z1513⟩⟩,⟨⟨Z250,Z1974,Z3830,(R Z5535 u112 112)⟩,⟨(R u79 Z736 79),(R u45 Z2404 45),(R (R Z4767 u78 78) u127 127),(R (R Z5734 u112 112) u120 120)⟩,⟨Z1179,Z2806,(R (R (R Z4886 u78 78) u112 112) u124 124),(R (R Z7361 u64 64) u128 128)⟩,⟨Z1562,Z3430,(R Z5255 u124 124),Z1562⟩⟩,⟨⟨(R u68 Z361 68),Z2032,Z3877,(R Z5582 u120 120)⟩,⟨(R Z911 u90 90),(R u57 (R u53 Z2518 53) 57),(R (R (R Z4790 u78 78) u90 90) u107 107),(R (R Z5842 u112 112) u127 127)⟩,⟨Z1302,(R u57 Z2918 57),(R (R Z4903 u78 78) u127 127),(R (R Z7666 u64 64) u128 128)⟩,⟨(R u65 Z1689 65),Z3589,(R (R Z5327 u90 90) u96 96),(R u65 Z1689 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1744,Z3596,(R (R Z5339 u90 90) u127 127)⟩,⟨(R u68 Z373 68),(R (R Z2077 u112 112) u120 120),Z3883,(R Z5592 u96 96)⟩,⟨(R u4 Z973 4),(R (R Z2610 u113 113) u122 122),(R (R (R Z4796 u78 78) u90 90) u124 124),(R (R Z5848 u112 112) u120 120)⟩,⟨(R Z1415 u27 27),(R u57 Z2950 57),(R Z5074 u90 90),(R (R Z7686 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u68 Z1848 68),Z3725,(R (R (R Z5385 u90 90) u107 107) u115 115)⟩,⟨(R (R Z519 u15 15) u27 27),Z2207,(R Z4220 u107 107),(R (R Z5636 u96 96) u112 112)⟩,⟨(R u53 Z1038 53),(R u53 Z2728 53),(R (R Z4836 u78 78) u96 96),(R (R (R Z6792 u16 16) u64 64) u128 128)⟩,⟨Z1502,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z5139 u107 107),(R (R Z7841 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z172 68),Z1935,Z3784,(R (R Z5514 u96 96) u112 112)⟩,⟨Z659,(R u45 Z2356 45),(R (R Z4693 u115 115) u120 120),(R (R Z5689 u112 112) u120 120)⟩,⟨Z1117,(R u53 Z2758 53),(R (R Z4858 u78 78) u127 127),(R (R (R Z7081 u16 16) u64 64) u128 128)⟩,⟨Z1518,Z3380,(R Z5231 u120 120),Z1518⟩⟩,⟨⟨(R Z280 u78 78),Z1995,Z3858,(R (R Z5558 u107 107) u127 127)⟩,⟨(R u79 Z746 79),(R u45 Z2413 45),(R (R Z4775 u78 78) u107 107),(R (R (R Z5797 u107 107) u112 112) u115 115)⟩,⟨Z1184,(R u53 Z2817 53),(R Z4892 u78 78),(R (R (R Z7485 u16 16) u64 64) u128 128)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z3505,(R Z5283 u107 107),(R u91 (R u79 Z1596 79) 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z1782,Z3619,(R (R (R Z5345 u90 90) u96 96) u112 112)⟩,⟨(R u1 Z389 1),(R u57 (R u45 Z2095 45) 57),(R Z3984 u78 78),(R (R Z5597 u96 96) u127 127)⟩,⟨(R u4 Z990 4),(R Z2639 u59 59),(R Z4814 u78 78),(R (R Z5852 u112 112) u127 127)⟩,⟨(R Z1469 u61 61),(R (R Z3074 u59 59) u64 64),(R (R Z5087 u90 90) u127 127),(R (R Z7747 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z157 4),(R u68 Z1859 68),Z3735,(R (R (R Z5398 u90 90) u112 112) u115 115)⟩,⟨(R u4 Z555 4),Z2249,(R Z4526 u112 112),(R (R (R Z5647 u96 96) u120 120) u124 124)⟩,⟨(R u117 Z1058 117),(R u53 Z2735 53),(R (R Z4842 u78 78) u112 112),(R (R Z6873 u64 64) u128 128)⟩,⟨Z1506,(R (R Z3237 u59 59) u61 61),(R (R Z5174 u112 112) u120 120),Z1506⟩⟩,⟨⟨(R u1 Z180 1),Z1945,Z3801,(R (R Z5520 u96 96) u127 127)⟩,⟨(R Z675 u16 16),Z2363,(R Z4751 u78 78),(R (R Z5698 u115 115) u120 120)⟩,⟨Z1134,(R u53 Z2763 53),(R (R (R Z4872 u78 78) u107 107) u120 120),(R (R Z7172 u64 64) u128 128)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z3390,(R (R Z5238 u96 96) u107 107),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩⟩,⟨⟨(R Z307 u15 15),Z2021,Z3863,(R (R Z5569 u112 112) u124 124)⟩,⟨(R u65 Z840 65),Z2455,(R (R Z4781 u78 78) u124 124),(R (R (R Z5801 u107 107) u112 112) u127 127)⟩,⟨Z1205,(R u117 Z2848 117),(R (R Z4896 u78 78) u115 115),(R (R Z7566 u64 64) u128 128)⟩,⟨Z1617,Z3534,(R Z5296 u112 112),Z1617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z1818,Z3644,(R (R (R Z5351 u90 90) u96 96) u127 127)⟩,⟨(R u65 Z418 65),(R u106 Z2175 106),(R Z4004 u78 78),(R (R Z5607 u96 96) u127 127)⟩,⟨(R u68 Z1012 68),Z2671,(R (R Z4825 u78 78) u127 127),(R (R Z5869 u120 120) u124 124)⟩,⟨Z1481,(R (R Z3180 u61 61) u64 64),(R (R Z5118 u96 96) u107 107),Z7763⟩⟩,⟨⟨(R u68 Z162 68),(R u53 (R u45 Z1879 45) 53),Z3741,(R (R (R Z5402 u90 90) u112 112) u127 127)⟩,⟨(R u68 Z583 68),(R (R u45 Z2318 45) u61 61),(R (R Z4595 u107 107) u112 112),(R (R (R Z5651 u96 96) u124 124) u127 127)⟩,⟨(R u117 Z1069 117),(R u117 Z2744 117),(R Z4847 u78 78),(R (R (R Z6945 u16 16) u64 64) u128 128)⟩,⟨Z1510,Z3331,(R (R Z5183 u115 115) u120 120),Z1510⟩⟩,⟨⟨Z228,Z1965,Z3826,(R Z5529 u124 124)⟩,⟨(R u79 Z733 79),Z2401,(R (R Z4761 u78 78) u112 112),(R (R Z5706 u124 124) u127 127)⟩,⟨Z1151,(R u117 Z2787 117),(R (R Z4883 u78 78) u112 112),(R (R Z7291 u64 64) u128 128)⟩,⟨Z1553,Z3424,(R Z5245 u96 96),Z1553⟩⟩,⟨⟨(R u4 Z341 4),Z2028,Z3874,(R Z5579 u115 115)⟩,⟨Z882,(R (R Z2477 u16 16) u64 64),(R (R (R Z4786 u78 78) u90 90) u96 96),(R (R (R Z5815 u107 107) u124 124) u127 127)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z2884 u64 64),(R (R (R Z4900 u78 78) u120 120) u127 127),(R (R Z7642 u64 64) u128 128)⟩,⟨(R (R Z1632 u16 16) u64 64),Z3582,(R Z5308 u120 120),(R (R Z1632 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u4 Z1831 4),Z3675,(R (R Z5360 u90 90) u124 124)⟩,⟨(R (R Z487 u78 78) u90 90),Z2191,(R (R Z4031 u78 78) u115 115),(R (R (R Z5624 u96 96) u107 107) u127 127)⟩,⟨Z1023,(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R Z4832 u78 78) u96 96),(R (R Z6730 u64 64) u128 128)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z5126 u96 96) u127 127),(R (R Z7796 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z168 68),(R u117 Z1907 117),Z3761,(R (R Z5415 u90 90) u124 124)⟩,⟨(R u45 Z609 45),Z2348,(R (R Z4664 u112 112) u124 124),(R (R Z5676 u107 107) u120 120)⟩,⟨Z1100,(R u53 Z2754 53),(R (R Z4854 u78 78) u115 115),(R (R Z7000 u64 64) u128 128)⟩,⟨Z1514,Z3353,(R (R Z5199 u90 90) u107 107),Z1514⟩⟩,⟨⟨Z251,Z1977,Z3832,(R (R Z5552 u107 107) u112 112)⟩,⟨(R u79 Z738 79),Z2406,(R (R Z4768 u78 78) u90 90),(R (R Z5735 u112 112) u124 124)⟩,⟨Z1180,(R u53 Z2807 53),(R (R Z4887 u78 78) u112 112),(R Z7425 u16 16)⟩,⟨Z1568,Z3451,(R Z5257 u127 127),Z1568⟩⟩,⟨⟨(R u68 Z365 68),Z2033,Z3878,(R (R Z5583 u120 120) u127 127)⟩,⟨Z917,Z2576,(R (R (R Z4792 u78 78) u90 90) u112 112),(R (R (R Z5843 u112 112) u115 115) u120 120)⟩,⟨Z1310,(R u57 Z2928 57),(R Z5064 u107 107),(R (R Z7672 u64 64) u128 128)⟩,⟨(R u65 Z1698 65),Z3591,(R Z5328 u90 90),(R u65 Z1698 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u106 Z1755 106),Z3613,(R (R Z5340 u90 90) u96 96)⟩,⟨(R u68 Z377 68),(R Z2078 u112 112),Z3884,(R (R Z5594 u96 96) u120 120)⟩,⟨(R u4 Z976 4),(R (R Z2611 u113 113) u122 122),(R (R Z4797 u78 78) u90 90),(R (R (R Z5849 u112 112) u120 120) u127 127)⟩,⟨(R Z1418 u27 27),(R u57 Z2951 57),(R (R Z5075 u90 90) u96 96),(R (R Z7731 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u68 Z1851 68),Z3729,(R (R (R Z5386 u90 90) u107 107) u120 120)⟩,⟨(R u91 (R u79 Z531 79) 91),(R Z2212 u59 59),(R Z4480 u107 107),(R (R (R Z5637 u96 96) u112 112) u127 127)⟩,⟨(R u53 Z1041 53),(R u53 Z2729 53),(R (R (R Z4837 u78 78) u96 96) u127 127),(R (R Z6828 u64 64) u128 128)⟩,⟨Z1503,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z5158 u107 107) u112 112),(R (R Z7850 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z173 68),Z1937,Z3786,(R (R Z5516 u96 96) u115 115)⟩,⟨Z661,(R u45 Z2357 45),(R (R Z4694 u115 115) u120 120),(R (R Z5690 u112 112) u124 124)⟩,⟨Z1119,(R u53 Z2760 53),(R (R (R Z4869 u78 78) u107 107) u112 112),(R (R Z7117 u64 64) u128 128)⟩,⟨Z1519,Z3384,Z5233,Z1519⟩⟩,⟨⟨Z281,Z1998,Z3859,(R Z5566 u112 112)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R u45 Z2415 45),(R (R Z4777 u78 78) u112 112),(R (R (R Z5798 u107 107) u112 112) u120 120)⟩,⟨Z1186,(R u53 Z2818 53),(R (R Z4893 u78 78) u127 127),(R (R (R Z7487 u16 16) u64 64) u128 128)⟩,⟨Z1607,Z3527,(R (R Z5284 u107 107) u127 127),Z1607⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z1787,Z3620,(R (R (R Z5348 u90 90) u96 96) u120 120)⟩,⟨(R u1 Z392 1),(R u57 (R u45 Z2100 45) 57),(R (R Z3988 u78 78) u90 90),(R (R Z5599 u96 96) u107 107)⟩,⟨(R u68 Z999 68),Z2666,(R (R Z4819 u78 78) u112 112),(R (R (R Z5863 u115 115) u120 120) u124 124)⟩,⟨(R Z1470 u61 61),(R (R Z3075 u59 59) u64 64),(R Z5102 u96 96),(R (R Z7753 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z158 4),(R u68 Z1860 68),Z3737,(R (R (R Z5399 u90 90) u112 112) u120 120)⟩,⟨(R u4 Z561 4),(R Z2264 u42 42),(R Z4550 u127 127),(R (R Z5648 u96 96) u120 120)⟩,⟨(R u117 Z1062 117),(R (R u53 Z2736 53) u61 61),(R (R Z4844 u78 78) u115 115),(R (R Z6880 u64 64) u128 128)⟩,⟨Z1507,Z3319,(R (R Z5175 u112 112) u124 124),Z1507⟩⟩,⟨⟨(R u1 Z186 1),Z1948,Z3806,(R Z5523 u107 107)⟩,⟨(R Z676 u16 16),Z2364,(R (R Z4752 u78 78) u90 90),(R (R Z5701 u115 115) u127 127)⟩,⟨Z1135,(R u117 Z2784 117),(R (R (R Z4873 u78 78) u107 107) u124 124),(R (R Z7237 u64 64) u128 128)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z3413,(R (R Z5240 u96 96) u112 112),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩⟩,⟨⟨(R u79 Z327 79),Z2025,Z3866,(R Z5570 u112 112)⟩,⟨(R u65 Z843 65),Z2456,(R Z4782 u78 78),(R (R (R Z5810 u107 107) u115 115) u127 127)⟩,⟨(R Z1229 u96 96),(R Z2880 u64 64),(R (R (R Z4897 u78 78) u115 115) u127 127),(R (R Z7577 u64 64) u128 128)⟩,⟨(R Z1628 u64 64),Z3540,(R (R Z5297 u112 112) u127 127),(R Z1628 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u4 Z1822 4),Z3647,(R (R Z5354 u90 90) u107 107)⟩,⟨Z440,(R u106 Z2177 106),(R Z4008 u78 78),(R (R (R Z5618 u96 96) u107 107) u112 112)⟩,⟨(R u68 Z1013 68),Z2677,(R (R Z4826 u78 78) u96 96),(R (R (R Z5870 u120 120) u124 124) u127 127)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z3181 u61 61) u64 64),(R (R Z5120 u96 96) u112 112),(R (R Z7765 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z163 68),(R u53 (R u45 Z1885 45) 53),Z3756,(R (R (R Z5408 u90 90) u115 115) u120 120)⟩,⟨(R u68 Z589 68),(R (R u45 Z2319 45) u61 61),(R (R Z4617 u107 107) u127 127),(R (R Z5652 u96 96) u127 127)⟩,⟨Z1076,(R u117 Z2745 117),(R (R Z4848 u78 78) u127 127),(R (R Z6970 u64 64) u128 128)⟩,⟨Z1511,Z3337,(R (R Z5187 u120 120) u124 124),Z1511⟩⟩,⟨⟨Z248,Z1971,Z3828,(R Z5531 u127 127)⟩,⟨(R u79 Z734 79),(R u45 Z2402 45),(R (R Z4764 u78 78) u120 120),(R (R Z5718 u107 107) u112 112)⟩,⟨Z1162,(R u117 Z2788 117),(R (R (R Z4884 u78 78) u112 112) u115 115),(R (R Z7342 u64 64) u128 128)⟩,⟨Z1555,Z3425,(R (R Z5246 u96 96) u127 127),Z1555⟩⟩,⟨⟨(R u4 Z347 4),Z2029,Z3875,(R (R Z5580 u115 115) u127 127)⟩,⟨Z888,(R (R Z2478 u16 16) u64 64),(R (R Z4787 u78 78) u90 90),(R (R Z5816 u107 107) u127 127)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2885 u64 64),(R (R Z4901 u78 78) u124 124),(R (R Z7651 u64 64) u128 128)⟩,⟨Z1659,Z3585,(R (R Z5309 u120 120) u127 127),Z1659⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u4 Z1833 4),Z3684,(R (R Z5362 u90 90) u127 127)⟩,⟨(R (R Z514 u15 15) u27 27),Z2194,(R (R Z4036 u78 78) u120 120),(R (R (R Z5633 u96 96) u112 112) u115 115)⟩,⟨(R u53 Z1027 53),(R u53 Z2721 53),(R (R (R Z4833 u78 78) u96 96) u115 115),(R Z6779 u16 16)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z5129 u107 107),(R (R Z7807 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z169 68),(R u117 Z1909 117),Z3762,(R (R Z5417 u90 90) u127 127)⟩,⟨(R u79 Z637 79),(R u45 Z2350 45),(R (R Z4669 u112 112) u127 127),(R (R Z5677 u107 107) u124 124)⟩,⟨Z1102,(R u53 Z2755 53),(R (R Z4855 u78 78) u120 120),(R (R Z7008 u64 64) u128 128)⟩,⟨Z1515,Z3355,(R (R Z5207 u90 90) u127 127),Z1515⟩⟩,⟨⟨(R Z275 u78 78),Z1982,Z3835,(R (R Z5554 u107 107) u115 115)⟩,⟨(R u79 Z740 79),Z2407,(R Z4770 u78 78),(R Z5736 u112 112)⟩,⟨Z1181,(R u53 Z2808 53),(R (R (R Z4888 u78 78) u112 112) u127 127),(R (R (R Z7433 u16 16) u64 64) u128 128)⟩,⟨(R u91 Z1590 91),Z3456,(R (R Z5278 u107 107) u112 112),(R u91 Z1590 91)⟩⟩,⟨⟨(R u68 Z367 68),Z2038,Z3880,(R Z5586 u127 127)⟩,⟨(R Z938 u27 27),Z2582,(R (R Z4793 u78 78) u90 90),(R (R (R Z5844 u112 112) u115 115) u124 124)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R (R u57 Z2929 57) u59 59) u61 61),(R Z5066 u112 112),(R (R Z7677 u64 64) u128 128)⟩,⟨Z1712,Z3593,(R (R Z5331 u90 90) u107 107),Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1765,Z3614,(R (R Z5341 u90 90) u96 96)⟩,⟨(R u68 Z378 68),(R (R Z2080 u112 112) u120 120),Z3885,(R (R Z5595 u96 96) u124 124)⟩,⟨(R u4 Z978 4),(R Z2634 u59 59),(R (R (R Z4798 u78 78) u90 90) u127 127),(R (R Z5850 u112 112) u124 124)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R u57 Z2953 57),(R (R Z5079 u90 90) u107 107),(R (R Z7732 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u68 Z1853 68),Z3732,(R (R Z5388 u90 90) u107 107)⟩,⟨(R u4 Z548 4),Z2242,(R Z4509 u127 127),(R (R (R Z5643 u96 96) u115 115) u120 120)⟩,⟨(R u53 Z1043 53),(R u53 Z2731 53),(R Z4838 u78 78),(R (R Z6847 u64 64) u128 128)⟩,⟨Z1504,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z5161 u107 107) u120 120),(R (R Z7852 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z174 68),Z1939,Z3787,(R (R Z5517 u96 96) u120 120)⟩,⟨Z670,(R u45 Z2358 45),(R (R Z4695 u115 115) u120 120),(R Z5691 u112 112)⟩,⟨Z1125,(R u53 Z2761 53),(R (R Z4870 u78 78) u107 107),(R (R Z7136 u64 64) u128 128)⟩,⟨Z1520,Z3385,(R Z5234 u127 127),Z1520⟩⟩,⟨⟨(R Z302 u15 15),Z2008,Z3860,(R (R Z5567 u112 112) u115 115)⟩,⟨Z811,Z2418,(R Z4778 u78 78),(R (R (R Z5799 u107 107) u112 112) u124 124)⟩,⟨Z1191,(R u53 Z2820 53),(R (R (R Z4894 u78 78) u115 115) u120 120),(R (R Z7511 u64 64) u128 128)⟩,⟨Z1608,Z3528,(R (R Z5294 u112 112) u120 120),Z1608⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z1813 u107 107),Z3633,(R (R (R Z5349 u90 90) u96 96) u124 124)⟩,⟨(R u1 Z398 1),(R u57 (R u45 Z2102 45) 57),(R Z3996 u78 78),(R (R Z5605 u96 96) u124 124)⟩,⟨(R u68 Z1002 68),Z2667,(R (R Z4821 u78 78) u115 115),(R (R Z5864 u115 115) u120 120)⟩,⟨(R Z1471 u61 61),Z3158,Z5113,(R (R Z7758 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z160 68),(R u68 Z1862 68),Z3738,(R (R (R Z5400 u90 90) u112 112) u124 124)⟩,⟨(R u4 Z566 4),(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z4552 u127 127),(R (R (R Z5649 u96 96) u120 120) u127 127)⟩,⟨(R u117 Z1064 117),(R u117 Z2737 117),(R (R Z4845 u78 78) u120 120),(R (R Z6882 u64 64) u128 128)⟩,⟨Z1508,Z3322,(R Z5176 u112 112),Z1508⟩⟩,⟨⟨(R u65 Z202 65),Z1949,Z3809,(R Z5525 u112 112)⟩,⟨(R Z678 u16 16),(R u106 Z2391 106),(R Z4754 u78 78),(R (R Z5702 u120 120) u124 124)⟩,⟨Z1137,(R u117 Z2785 117),(R (R Z4874 u78 78) u107 107),Z7253⟩,⟨(R (R Z1550 u78 78) u96 96),Z3415,(R (R Z5243 u96 96) u120 120),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨Z334,Z2026,Z3868,(R (R Z5571 u112 112) u127 127)⟩,⟨(R (R Z859 u89 89) u113 113),Z2459,(R (R Z4783 u78 78) u127 127),(R (R Z5812 u107 107) u120 120)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2881 u64 64),(R (R (R Z4898 u78 78) u120 120) u124 124),(R (R Z7604 u64 64) u128 128)⟩,⟨(R (R Z1629 u16 16) u64 64),Z3547,(R (R Z5303 u115 115) u120 120),(R (R Z1629 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u4 Z1825 4),Z3651,(R (R Z5356 u90 90) u112 112)⟩,⟨(R Z462 u42 42),(R u106 (R Z2184 u105 105) 106),(R (R Z4016 u78 78) u107 107),(R (R (R Z5621 u96 96) u107 107) u120 120)⟩,⟨(R u68 Z1015 68),(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z4829 u78 78) u96 96) u107 107),(R (R Z5872 u124 124) u127 127)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z3182 u61 61) u64 64),(R (R Z5123 u96 96) u120 120),(R (R Z7767 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z165 68),(R u117 Z1900 117),Z3758,(R (R (R Z5412 u90 90) u120 120) u124 124)⟩,⟨(R u68 Z590 68),(R (R u45 Z2320 45) u61 61),(R (R Z4620 u107 107) u127 127),(R Z5654 u107 107)⟩,⟨Z1097,(R u117 Z2751 117),(R (R Z4850 u78 78) u107 107),(R (R Z6981 u64 64) u128 128)⟩,⟨Z1512,Z3339,(R Z5188 u120 120),Z1512⟩⟩,⟨⟨Z249,Z1973,Z3829,(R Z5533 u107 107)⟩,⟨(R u79 Z735 79),(R u45 Z2403 45),(R Z4766 u78 78),(R (R Z5724 u107 107) u127 127)⟩,⟨Z1176,(R u117 Z2789 117),(R (R (R Z4885 u78 78) u112 112) u120 120),Z7358⟩,⟨Z1557,Z3427,(R Z5249 u107 107),Z1557⟩⟩,⟨⟨(R u4 Z353 4),Z2030,Z3876,(R (R Z5581 u120 120) u124 124)⟩,⟨Z903,(R u57 (R u53 Z2512 53) 57),(R (R Z4788 u78 78) u90 90),(R (R Z5840 u112 112) u124 124)⟩,⟨(R u57 Z1242 57),(R u57 Z2917 57),(R (R (R Z4902 u78 78) u124 124) u127 127),(R (R Z7659 u64 64) u128 128)⟩,⟨(R u1 Z1663 1),Z3586,(R Z5312 u127 127),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u4 Z1836 4),Z3691,(R (R Z5364 u90 90) u107 107)⟩,⟨(R Z515 u15 15),Z2196,(R Z4044 u78 78),(R (R (R Z5634 u96 96) u112 112) u120 120)⟩,⟨(R u53 Z1030 53),(R u53 Z2724 53),(R (R (R Z4834 u78 78) u96 96) u120 120),(R Z6782 u16 16)⟩,⟨Z1500,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z5131 u112 112),(R (R Z7814 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z170 68),(R u117 Z1913 117),Z3763,(R Z5509 u96 96)⟩,⟨(R u79 Z639 79),(R u45 Z2351 45),(R (R Z4670 u112 112) u127 127),(R (R Z5679 u107 107) u127 127)⟩,⟨Z1113,(R u53 Z2756 53),(R (R Z4856 u78 78) u124 124),(R (R Z7035 u64 64) u128 128)⟩,⟨Z1516,Z3357,(R Z5226 u107 107),Z1516⟩⟩,⟨⟨(R Z276 u78 78),Z1984,Z3837,(R (R Z5555 u107 107) u120 120)⟩,⟨(R u79 Z741 79),Z2409,(R (R Z4771 u78 78) u96 96),(R (R Z5737 u112 112) u127 127)⟩,⟨Z1182,(R u53 Z2809 53),(R (R Z4889 u78 78) u115 115),(R Z7449 u16 16)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z3458,(R (R Z5280 u107 107) u115 115),(R u91 (R u79 Z1591 79) 91)⟩⟩,⟨⟨(R u68 Z371 68),Z2044,Z3881,(R (R Z5589 u96 96) u107 107)⟩,⟨(R u91 Z954 91),(R (R Z2607 u113 113) u122 122),(R (R (R Z4794 u78 78) u90 90) u115 115),(R (R Z5845 u112 112) u115 115)⟩,⟨Z1394,(R u57 Z2947 57),Z5071,(R (R Z7681 u64 64) u128 128)⟩,⟨(R Z1734 u42 42),Z3594,(R (R Z5333 u90 90) u112 112),(R Z1734 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13043 ok13043)
