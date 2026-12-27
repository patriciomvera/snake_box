import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s24533 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408255) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 139648580960334) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 9372063014101892137072) (lf 62127843434513) (lf 62127843434513)) (node (lf 132506789224625) (lf 1044917583901622294) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1646761) (lf 837765197262700590) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 1144031961552699436) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 124807186710560) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164280) (lf 118758396592166) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403111059) (lf 119855693643854) (lf 10403111059) (lf 10403111059)) (node (lf 12819325087) (lf 8855355991966666555450) (lf 12819325087) (lf 12819325087)) (node (lf 1859779) (lf 16845946950) (lf 1859779) (lf 1859779)) (lf 3227925)) (node (node (lf 122606218076303) (lf 1135039056419192944) (lf 122606218076303) (lf 122606218076303)) (node (lf 5436416069) (lf 1026938369496236110) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 792711602964267022) (lf 909387) (lf 909387)) (lf 3342673))) (node (node (node (lf 1204363) (lf 112160790339660) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 1117018062517633124) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151171) (lf 1022439170599796748) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 8560226081394077073430) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 1116988374160179246) (lf 1155085) (lf 1155085)) (node (lf 16577405079) (lf 1144050653250650156) (lf 16577405079) (lf 16577405079)) (node (lf 16711885001) (lf 1022431475628900388) (lf 16711885001) (lf 16711885001)) (node (lf 2089211) (lf 114361557975096) (lf 2089211) (lf 2089211))) (node (node (lf 14429659287) (lf 981902375571374166) (lf 14429659287) (lf 14429659287)) (node (lf 140200551768223) (lf 9371909862027747311674) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731273252903) (lf 7674512144379207122956) (lf 57731273252903) (lf 57731273252903)) (lf 3293473)) (node (node (lf 87650737709102135901454371) (lf 1144052852877934716) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1663051) (lf 1135033558256894030) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 8560136005003482988558) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342685))) (node (node (node (lf 1105927) (lf 138549069389948) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 1026916379263352876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443449493) (lf 16845488142) (lf 16443449493) (lf 16443449493)) (node (lf 9224480056518695862450) (lf 12616957984) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 711647915559436422) (lf 1080966174210916410) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1405189058262794264) (lf 9371864819434403758126) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 191321265094732) (lf 936845487771353136) (lf 191321265094732) (lf 191321265094732)) (node (lf 115457101795695841518534718) (lf 8560181070686570725444) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10268893333) (lf 1080983766396960858) (lf 10268893333) (lf 10268893333)) (node (lf 8338874188302428700867) (lf 9372026955618059157562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 7674593209172499939340) (lf 66527500755017) (lf 66527500755017)) (lf 3473717)) (node (node (lf 10846892702916925472774) (lf 963865988372807726) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388872717) (lf 9150621006130030886998) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 84672327663636) (lf 15906676941) (lf 15906676941)) (lf 3457387))) (node (node (node (lf 335897) (lf 125353251864620) (lf 335897) (lf 335897)) (node (lf 62125695688745) (lf 963882476215304236) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 1022413882503069718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 7674701308757696561188) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 1026932874152804428) (lf 11879456911) (lf 11879456911)) (node (lf 9224227824150619963546) (lf 8486529190285791756334) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699579551) (lf 1022439173821022268) (lf 140202699579551) (lf 140202699579551)) (node (lf 3383707) (lf 127557308317776) (lf 3383707) (lf 3383707))) (node (node (lf 14698373275) (lf 1135032459483644004) (lf 14698373275) (lf 14698373275)) (node (lf 56630151028807) (lf 8855419052257054507084) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835899561) (lf 118756651761676) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)) (node (node (lf 3288670245) (lf 112160789872716) (lf 3288670245) (lf 3288670245)) (node (lf 1062962225558880396) (lf 9372026973210245202010) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194287) (lf 103364025614356) (lf 16175194287) (lf 16175194287)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 10604306437) (lf 286731) (lf 286731)) (node (lf 3959775267) (lf 1080981568917209174) (lf 3959775267) (lf 3959775267)) (node (lf 101553901283135817486237712) (lf 1022398488668962828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 738672808435154966) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812045835) (lf 95666571952174) (lf 1812045835) (lf 1812045835)) (node (lf 4094107669) (lf 1144034160575987756) (lf 4094107669) (lf 4094107669)) (node (lf 1549304248486395928) (lf 6644531232) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 136904835801273) (lf 103365904662576) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 126450682937349) (lf 14161240211) (lf 14161240211)) (node (lf 2089151) (lf 963872580610670650) (lf 2089151) (lf 2089151)) (node (lf 107598678076773038304280644) (lf 1044959922616074328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211543)) (node (node (lf 122608365592727) (lf 1144046255808168048) (lf 122608365592727) (lf 122608365592727)) (node (lf 7047094345) (lf 1135024762163740750) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 9529720846) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178841))) (node (node (node (lf 1597587) (lf 117658348478550) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 1117019162029260902) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728707) (lf 1022399588314824718) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 122055857782806) (lf 2007267) (lf 2007267))) (node (node (lf 9887797121270329483268) (lf 1135002772669693998) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819161239) (lf 7896044228741662457902) (lf 12819161239) (lf 12819161239)) (node (lf 51133398278171) (lf 1022413883576811558) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020088513050675347516) (lf 114361826410556) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429708439) (lf 1117010364258517078) (lf 14429708439) (lf 14429708439)) (node (lf 12685090993) (lf 9150566947541339553850) (lf 12685090993) (lf 12685090993)) (node (lf 128108608413863) (lf 82472767504396) (lf 128108608413863) (lf 128108608413863)) (lf 3211559)) (node (node (lf 8338730055520019054755) (lf 10603839532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 1144046255204073550) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 7674728318260832927758) (lf 7584194637) (lf 7584194637)) (lf 3391845))) (node (node (node (lf 581639) (lf 139648580960263) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 1144009971319816236) (lf 105015240155279) (lf 105015240155279)) (node (lf 134154915823764) (lf 1022408384810631188) (lf 134154915823764) (lf 134154915823764)) (node (lf 991349) (lf 14496235552) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 1135009369739460666) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 1035923578652573742) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 15235153968) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555360443678910) (lf 118760409858116) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14563877013) (lf 1135026961925505114) (lf 14563877013) (lf 14563877013)) (node (lf 97926681079912863791333380) (lf 963882476215320652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 7674674273965792755724) (lf 66528037642281) (lf 66528037642281)) (lf 3309881)) (node (node (lf 10847144907794593103878) (lf 1116988375703683118) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 9298276023513268551766) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 1044916484389994516) (lf 7584211047) (lf 7584211047)) (lf 3375473))) (node (node (node (lf 1187975) (lf 131950321729580) (lf 1187975) (lf 1187975)) (node (lf 11879702697) (lf 1135019264605519916) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881943) (lf 1022435872735952918) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 8560181053094384680996) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1117004866700378188) (lf 14027202705) (lf 14027202705)) (node (lf 4094124077) (lf 9150620984139798331438) (lf 4094124077) (lf 4094124077)) (node (lf 14899937488) (lf 12617474108) (lf 14899937488) (lf 14899937488)) (node (lf 3260681) (lf 127558247841886) (lf 3260681) (lf 3260681))) (node (node (lf 12684845205) (lf 1080990363466727526) (lf 12684845205) (lf 12684845205)) (node (lf 98531217785703672605851654) (lf 8486529206778466173004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063144) (lf 666610812324053006) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661)) (node (node (lf 7046832169) (lf 1035940075085283404) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784583) (lf 9371981942711529554020) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974385) (lf 7674737328758622568468) (lf 1974385) (lf 1974385)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 138547525812229) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 1026940572411920474) (lf 12550758563) (lf 12550758563)) (node (lf 16174948557) (lf 1022408384273760268) (lf 16174948557) (lf 16174948557)) (node (lf 958563) (lf 96767089967126) (lf 958563) (lf 958563))) (node (node (lf 10403029131) (lf 981880385338818606) (lf 10403029131) (lf 10403029131)) (node (lf 11363716799950966112292) (lf 1080990361923141676) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 14564384969) (lf 2056224) (lf 14564384969) (lf 14564384969)) (node (lf 9187586568371679461560) (lf 108863462883376) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10268876947) (lf 131948912164871) (lf 10268876947) (lf 10268876947)) (node (lf 12819325103) (lf 1116994970222968890) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644037) (lf 14898978910) (lf 134705812644037) (lf 134705812644037)) (lf 3162395)) (node (node (lf 999903581552459918) (lf 1135043454599921784) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14564270279) (lf 1117012562409111630) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 7674593210272011567118) (lf 1941675) (lf 1941675)) (lf 3293529))) (node (node (node (lf 106501) (lf 119857371734106) (lf 106501) (lf 106501)) (node (lf 34637904994343) (lf 1135039058096914544) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 1022418280012775438) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 104463939911706) (lf 2023651) (lf 2023651))) (node (node (lf 1171471) (lf 102263641718842) (lf 1171471) (lf 1171471)) (node (lf 1107989974287270054) (lf 8855274920576303972398) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825607806998102042) (lf 1022431475763118118) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548161054703804) (lf 127555966140476) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825410071) (lf 1144031961552699397) (lf 3825410071) (lf 3825410071)) (node (lf 12752191664) (lf 9298185936127558189114) (lf 12752191664) (lf 12752191664)) (node (lf 9076870068535266394278) (lf 9395503116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375405)) (node (node (lf 6778363941) (lf 126454441230380) (lf 6778363941) (lf 6778363941)) (node (lf 14698504331) (lf 8486484176279750525014) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 114358739402766) (lf 7315693613) (lf 7315693613)) (lf 3359079))) (node (node (node (lf 1630343) (lf 102263507337260) (lf 1630343) (lf 1630343)) (node (lf 7010555477762724118670) (lf 981886979388424236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 936830092997951508) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 15570108448) (lf 16712114405) (lf 16712114405))) (node (node (lf 5435957263) (lf 1144016568994218042) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124558541550665770) (lf 8043744282121173909550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114587355) (lf 936849884207251512) (lf 17114587355) (lf 17114587355)) (node (lf 3162371) (lf 8560226107782356140102) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707979) (lf 1144034161180262490) (lf 50031738707979) (lf 50031738707979)) (node (lf 13758931139) (lf 1135019264605536332) (lf 13758931139) (lf 13758931139)) (node (lf 128108608659657) (lf 104463000387596) (lf 128108608659657) (lf 128108608659657)) (lf 3440955)) (node (node (lf 15503515811) (lf 102265185222714) (lf 15503515811) (lf 15503515811)) (node (lf 100344827939109294114947084) (lf 8855464095949909688410) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 738671708923527188) (lf 8523735143) (lf 8523735143)) (lf 3482023))) (node (node (node (lf 1187973) (lf 136348502523948) (lf 1187973) (lf 1187973)) (node (lf 16174686353) (lf 131948912164908) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 1022418280818081818) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 999889283538714660) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812111379) (lf 1135019264605519879) (lf 1812111379) (lf 1812111379)) (node (lf 1548475) (lf 9372026949020989390894) (lf 1548475) (lf 1548475)) (node (lf 1769680) (lf 12751495230) (lf 1769680) (lf 1769680)) (lf 3195149)) (node (node (lf 10335977612) (lf 1135033558861054054) (lf 10335977612) (lf 10335977612)) (node (lf 1035937878814244998) (lf 8855473095452583051340) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052578913616040) (lf 675618011578810382) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408207)) (node (node (lf 12416524455) (lf 1144026466142371916) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 9372063007504822370404) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225344864161882050265136) (lf 114359142055956) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 10604306476) (lf 1138823) (lf 1138823)) (node (lf 33538393350187) (lf 1135026963469008986) (lf 33538393350187) (lf 33538393350187)) (node (lf 16174948497) (lf 1022421578413490188) (lf 16174948497) (lf 16174948497)) (node (lf 974931) (lf 101165136543766) (lf 974931) (lf 974931))) (node (node (lf 13624270987) (lf 1035923580867362862) (lf 13624270987) (lf 13624270987)) (node (lf 12416606359) (lf 1117024657037197356) (lf 12416606359) (lf 12416606359)) (node (lf 2040025) (lf 1022420480512458788) (lf 2040025) (lf 2040025)) (node (lf 1040507) (lf 122057602613296) (lf 1040507) (lf 1040507))) (node (node (lf 1252013892092182534) (lf 138547525812302) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 140200551866543) (lf 8486466146488078221370) (lf 140200551866543) (lf 140200551866543)) (node (lf 8707908163813707907236) (lf 7674485122781442850828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178785)) (node (node (lf 19327623192) (lf 1144050653854679160) (lf 19327623192) (lf 19327623192)) (node (lf 15638012101) (lf 1117018059967332430) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 8560081961807954444302) (lf 1958059) (lf 1958059)) (lf 3490139))) (node (node (node (lf 1155205) (lf 131951999623280) (lf 1155205) (lf 1155205)) (node (lf 34637770743847) (lf 1144052854421438588) (lf 34637770743847) (lf 34637770743847)) (node (lf 14564352149) (lf 1022431474152505358) (lf 14564352149) (lf 14564352149)) (node (lf 2056403) (lf 11006148640) (lf 2056403) (lf 2056403))) (node (node (lf 9961593089371192508422) (lf 981886982408585274) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1107989973884518550) (lf 7896125293534955274286) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126021967331803290) (lf 1022418282294476848) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14093884496544902529118) (lf 118760007204926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893717) (lf 1026940570734198874) (lf 5972893717) (lf 5972893717)) (node (lf 13356277955) (lf 9298194943326812946490) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 738667310877016076) (lf 1908841) (lf 1908841)) (lf 3457327)) (node (node (lf 125355399856260) (lf 139648580960300) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458688581) (lf 9371927891819419615318) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177957) (lf 127552879132686) (lf 16175177957) (lf 16175177957)) (lf 3342697))) (node (node (node (lf 598023) (lf 117656670355500) (lf 598023) (lf 598023)) (node (lf 8781505959783715618958) (lf 1116994970222805036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 15234924564) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 101166076067876) (lf 2007269) (lf 2007269))) (node (node (lf 3288604689) (lf 963882479503720524) (lf 3288604689) (lf 3288604689)) (node (lf 105016045559963) (lf 9371909855430677545006) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587295) (lf 15235219512) (lf 17114587295) (lf 17114587295)) (node (lf 3293443) (lf 122059079008326) (lf 3293443) (lf 3293443))) (node (node (lf 12550660251) (lf 1117018060839911524) (lf 12550660251) (lf 12550660251)) (node (lf 15369609413) (lf 9150548943038434689100) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803301) (lf 8560181039900245147660) (lf 136905372803301) (lf 136905372803301)) (lf 3211583)) (node (node (lf 2751782949) (lf 1080966175754420282) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 9298194960918998990938) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 7674638249566820237332) (lf 8523735087) (lf 8523735087)) (lf 3424627))) (node (node (node (lf 1253521) (lf 139646432804869) (lf 1253521) (lf 1253521)) (node (lf 1532083) (lf 1026938369496236076) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571222) (lf 1044959918455324698) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023639) (lf 101166210285606) (lf 2023639) (lf 2023639))) (node (node (lf 10134659219) (lf 1144026463994478599) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705583) (lf 918836583800078394) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 1022431477910601798) (lf 811075) (lf 811075)) (lf 3244303)) (node (node (lf 12617678988) (lf 1144040758115811430) (lf 12617678988) (lf 12617678988)) (node (lf 4899528773) (lf 9372026965513663807564) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 7305586271203111387150) (lf 893003) (lf 893003)) (lf 3178833)) (node (node (lf 15637749925) (lf 126454441230414) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644899552838074382) (lf 9298276032309361573990) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192074449) (lf 6789095455934860443670) (lf 132507192074449) (lf 132507192074449)) (lf 3506557))))) (node (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 981902377114878038) (lf 3154485291) (lf 3154485291)) (node (lf 62127843418185) (lf 9372081028500401651824) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587536) (lf 10066591766) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7379454317793767374980) (lf 918829990421299246) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825623077) (lf 1026940568519524396) (lf 3825623077) (lf 3825623077)) (node (lf 66526426882121) (lf 104460248924192) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466033208) (lf 122056931524646) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013723795) (lf 119855827861582) (lf 12013723795) (lf 12013723795)) (node (lf 17114325179) (lf 9150503897146556252218) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 1022435876628267088) (lf 1859747) (lf 1859747)) (lf 3277077)) (node (node (lf 122608365592731) (lf 1135039055815114759) (lf 122608365592731) (lf 122608365592731)) (node (lf 5973286981) (lf 1035945568885194830) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 828740400520101902) (lf 909355) (lf 909355)) (lf 3424599))) (node (node (node (lf 1335435) (lf 10604290126) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 1135032461027147876) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586627) (lf 1044959917515800588) (lf 6107586627) (lf 6107586627)) (node (lf 111830139851395718072385586) (lf 114359276273686) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 42334217707533) (lf 1135002771930857477) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819259559) (lf 1144052852273938476) (lf 12819259559) (lf 12819259559)) (node (lf 16711884953) (lf 1022435873675477028) (lf 16711884953) (lf 16711884953)) (node (lf 2056411) (lf 104466221613116) (lf 2056411) (lf 2056411))) (node (node (lf 10671546515) (lf 1026938371710943318) (lf 10671546515) (lf 10671546515)) (node (lf 12819341497) (lf 8412697184591615311930) (lf 12819341497) (lf 12819341497)) (node (lf 108203214782563847118798918) (lf 675616912067182604) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326241)) (node (node (lf 11208532131) (lf 95668115193900) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 1144040757645852750) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 103363622961166) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 122887) (lf 138549069316103) (lf 122887) (lf 122887)) (node (lf 97318524510351) (lf 1080959575597105196) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443285653) (lf 1022399588717477908) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 13288128544) (lf 2007157) (lf 2007157))) (node (node (lf 783705509597364358) (lf 1116994971095728186) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515689) (lf 963865983540903982) (lf 1515689) (lf 1515689)) (node (lf 191323345494092) (lf 1022435874480783408) (lf 191323345494092) (lf 191323345494092)) (node (lf 140204310257855) (lf 108864805060676) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416393367) (lf 1117012563281772634) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 9298276008120105762874) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7231916387398939181068) (lf 66528037642341) (lf 66528037642341)) (lf 3522869)) (node (node (lf 88859811084653856798556166) (lf 981880386882322478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625501773) (lf 9298194958719975735382) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980484301) (lf 828743699054985236) (lf 16980484301) (lf 16980484301)) (lf 3506539))) (node (node (node (lf 598041) (lf 126450682658821) (lf 598041) (lf 598041)) (node (lf 11215841098488869093392) (lf 1026932871938015276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 1022420479572934678) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800663) (lf 7674728330355460833316) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 1035940073407561804) (lf 14026940559) (lf 14026940559)) (node (lf 9224218816401005428890) (lf 9150611976940543574062) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144036915530088606) (lf 1044959920737026108) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178761) (lf 14496268376) (lf 3178761) (lf 3178761))) (node (node (lf 120409073901723) (lf 1144039658604183652) (lf 120409073901723) (lf 120409073901723)) (node (lf 47834057990211) (lf 9150566957436944203852) (lf 47834057990211) (lf 47834057990211)) (node (lf 136905372803273) (lf 9395994636) (lf 136905372803273) (lf 136905372803273)) (lf 3178821)) (node (node (lf 3825541157) (lf 963882481047224396) (lf 3825541157) (lf 3825541157)) (node (lf 1062963875027648652) (lf 9298276025712291807322) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718439) (lf 7674701299961603538964) (lf 17114718439) (lf 17114718439)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 95666571689989) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 1117010365936238678) (lf 11745452195) (lf 11745452195)) (node (lf 12396716465226540187664) (lf 1022399588180606988) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1085498367650955440) (lf 8560027923010472411158) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1812062219) (lf 963865986695086126) (lf 1812062219) (lf 1812062219)) (node (lf 3825508373) (lf 1080989262411497516) (lf 3825508373) (lf 3825508373)) (node (lf 1777879) (lf 127558583386144) (lf 1777879) (lf 1777879)) (node (lf 1121531563521933528) (lf 104465416306736) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7748434236364146507923) (lf 126452763508814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226783) (lf 981886979388588090) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 15235481688) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227927)) (node (node (lf 855771350710796430) (lf 1135043453861691397) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047159881) (lf 1144031961552699470) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 7674584203072756809742) (lf 1958125) (lf 1958125)) (lf 3211609))) (node (node (node (lf 1597603) (lf 119857371365381) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 1135033560538775654) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 1022407284896333838) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 127553416003606) (lf 2007251) (lf 2007251))) (node (node (lf 13758472331) (lf 1144009971790233646) (lf 13758472331) (lf 13758472331)) (node (lf 16577454231) (lf 8043618181331607306286) (lf 16577454231) (lf 16577454231)) (node (lf 50033349713947) (lf 1022420480646676518) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675216444) (lf 118759872987196) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7895918115861830975622) (lf 1117010364392734806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104466222612656) (lf 9298140900131284402234) (lf 104466222612656) (lf 104466222612656)) (node (lf 131407143297191) (lf 828739301008474124) (lf 131407143297191) (lf 131407143297191)) (lf 3227943)) (node (node (lf 1351717) (lf 117658348077100) (lf 1351717) (lf 1351717)) (node (lf 14698520779) (lf 1135043453861691470) (lf 14698520779) (lf 14698520779)) (node (lf 7584194605) (lf 107761669537806) (lf 7584194605) (lf 7584194605)) (lf 3424613))) (node (node (node (lf 1171591) (lf 139648581034110) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 918836583665713196) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098997070428668052) (lf 1022418280415428628) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566565) (lf 127550328897568) (lf 8389566565) (lf 8389566565))) (node (node (lf 1140973581) (lf 1144016568389681157) (lf 1140973581) (lf 1140973581)) (node (lf 16711622809) (lf 1080959575597367342) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451407) (lf 16845766704) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443547838) (lf 13154091076) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14564139161) (lf 1144034160575987717) (lf 14564139161) (lf 14564139161)) (node (lf 11953940559313576148996) (lf 981896874993238092) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 8560117989505461846028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326265)) (node (node (lf 15503532199) (lf 1135002774213197870) (lf 15503532199) (lf 15503532199)) (node (lf 59929625468941) (lf 9372062999808240975958) (lf 59929625468941) (lf 59929625468941)) (node (lf 8523751535) (lf 9932374036) (lf 8523751535) (lf 8523751535)) (lf 3408241))) (node (node (node (lf 1253511) (lf 131950455947308) (lf 1253511) (lf 1253511)) (node (lf 11879702673) (lf 1144026463994478636) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 1044959918186889238) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 108862657576996) (lf 16712130775) (lf 16712130775))) (node (node (lf 936845489248256140) (lf 1117004866834595916) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8389107771) (lf 9298194936729743179822) (lf 8389107771) (lf 8389107771)) (node (lf 1818840) (lf 16845865020) (lf 1818840) (lf 1818840)) (lf 3293449)) (node (node (lf 12684845197) (lf 1117019160351539302) (lf 12684845197) (lf 12684845197)) (node (lf 98531217821732469624815622) (lf 8855464088253328293964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 7674512145478718750734) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342663)) (node (node (lf 7046897705) (lf 1080976071359070284) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 9150666049822886068324) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 8560181044298291658772) (lf 62129454063665) (lf 62129454063665)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 138547391594503) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 1035947771666677850) (lf 12550758539) (lf 12550758539)) (node (lf 14027432081) (lf 1022413881831981068) (lf 14027432081) (lf 14027432081)) (node (lf 958547) (lf 7674674279463350894614) (lf 958547) (lf 958547))) (node (node (lf 11476770955) (lf 1026916381478387758) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950966112276) (lf 1117019159478976556) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16711885015) (lf 1022408385884373028) (lf 16711885015) (lf 16711885015)) (node (lf 1121531562716496056) (lf 114361021104176) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1220755) (lf 131950455947342) (lf 1220755) (lf 1220755)) (node (lf 12819325087) (lf 1135009369000886330) (lf 12819325087) (lf 12819325087)) (node (lf 130307497435301) (lf 15235530846) (lf 130307497435301) (lf 130307497435301)) (lf 3244315)) (node (node (lf 999903581552427150) (lf 1144050653250650117) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15638012103) (lf 1135026961187029070) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 8560036925811680657422) (lf 1958115) (lf 1958115)) (lf 3359067))) (node (node (node (lf 172037) (lf 125354929856612) (lf 172037) (lf 172037)) (node (lf 26941189316623) (lf 1144046257351671920) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 1022420479036063758) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 8560226083593100328986) (lf 2023635) (lf 2023635))) (node (node (lf 43433863553039) (lf 963872583764852794) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287270038) (lf 9150422825756193669166) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610245001371) (lf 1022435873809694758) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105000128700) (lf 107764890763326) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 5972893719) (lf 1144031962022789206) (lf 5972893719) (lf 5972893719)) (node (lf 12617973936) (lf 9371972912422530613306) (lf 12617973936) (lf 12617973936)) (node (lf 8781695141208057757862) (lf 6936714439023520940044) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440941)) (node (node (lf 92370051022980) (lf 131951999451180) (lf 92370051022980) (lf 92370051022980)) (node (lf 981896882577490058) (lf 8855419057754612645974) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389501005) (lf 118756785979406) (lf 8389501005) (lf 8389501005)) (lf 3408231))) (node (node (node (lf 139271) (lf 112159112134700) (lf 139271) (lf 139271)) (node (lf 8781505959783715651750) (lf 1026922976333217836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106587207) (lf 1022431474555158548) (lf 48934106587207) (lf 48934106587207)) (node (lf 2040053) (lf 91270471270436) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 112159112151116) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550600218) (lf 8855401021365870575662) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070879) (lf 1022431476971077688) (lf 14967070879) (lf 14967070879)) (node (lf 3195139) (lf 114362497499206) (lf 3195139) (lf 3195139))) (node (node (lf 1270064574753816586) (lf 1035953267547095140) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 125907840311491) (lf 1144026463994495052) (lf 125907840311491) (lf 125907840311491)) (node (lf 136905372803303) (lf 7674728317161321299980) (lf 136905372803303) (lf 136905372803303)) (lf 3473723)) (node (node (lf 15503581351) (lf 963872585442574394) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939107644646129676) (lf 9150612001129799385178) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 8560027921910960783380) (lf 7449927759) (lf 7449927759)) (lf 3539313))) (node (node (node (lf 1253509) (lf 138546786959365) (lf 1253509) (lf 1253509)) (node (lf 1080961229026295952) (lf 136347495546924) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804116066455) (lf 1022425977399590938) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089207) (lf 122056797306916) (lf 2089207) (lf 2089207))) (node (node (lf 1812127763) (lf 1135019265344110668) (lf 1812127763) (lf 1812127763)) (node (lf 16980091067) (lf 9298276001523035996206) (lf 16980091067) (lf 16980091067)) (node (lf 1859683) (lf 1022431477776384068) (lf 1859683) (lf 1859683)) (lf 3244301)) (node (node (lf 12617728148) (lf 1135033558256893959) (lf 12617728148) (lf 12617728148)) (node (lf 8486466154191170060422) (lf 9150621000632472748108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 6051207674188580175886) (lf 909421) (lf 909421)) (lf 3440975)) (node (node (lf 15637749927) (lf 117658348077134) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465414) (lf 9372081021903331885156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 122055723565076) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 95668115922990) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 1144034162723766362) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080978823225868432) (lf 1022425976460066828) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974899) (lf 103364159832086) (lf 974899) (lf 974899))) (node (node (lf 11476885643) (lf 1080959577006932014) (lf 11476885643) (lf 11476885643)) (node (lf 12819308711) (lf 1135039055815114796) (lf 12819308711) (lf 12819308711)) (node (lf 1777817) (lf 1022424878559035428) (lf 1777817) (lf 1777817)) (node (lf 1007707) (lf 127555160834096) (lf 1007707) (lf 1007707))) (node (node (lf 10256777027746147745798) (lf 139646903238734) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 140200551866527) (lf 8855401027962940342330) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003056068993060733092) (lf 78074720927756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211553)) (node (node (lf 19327623184) (lf 1144052852273938437) (lf 19327623184) (lf 19327623184)) (node (lf 14564335817) (lf 1144039658134208590) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 96766553096206) (lf 1859787) (lf 1859787)) (lf 3539291))) (node (node (node (lf 1220741) (lf 131951999639664) (lf 1220741) (lf 1220741)) (node (lf 25841409253391) (lf 837765192095219756) (lf 25841409253391) (lf 25841409253391)) (node (lf 14161584277) (lf 1022435872199081998) (lf 14161584277) (lf 14161584277)) (node (lf 1859795) (lf 936845484885409824) (lf 1859795) (lf 1859795))) (node (node (lf 96216999387275) (lf 1026922978548154426) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515577) (lf 8043699246124900122670) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 1022425978875985968) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529086) (lf 12751437886) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825475609) (lf 1035947767908483077) (lf 3825475609) (lf 3825475609)) (node (lf 13624713411) (lf 9371981919621785370682) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 8191093036038052151308) (lf 62129454243941) (lf 62129454243941)) (lf 3309873)) (node (node (lf 125355601207428) (lf 837765198806204462) (lf 125355601207428) (lf 125355601207428)) (node (lf 42336231399437) (lf 9150611998930776129622) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 675621310113693716) (lf 16980517101) (lf 16980517101)) (lf 3359083))) (node (node (node (lf 204817) (lf 117656804573228) (lf 204817) (lf 204817)) (node (lf 8781505959233624260750) (lf 1135009369000722476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 1022401787874983958) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 7231970443788607258660) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 981896874993221637) (lf 5436088337) (lf 5436088337)) (node (lf 105015911276699) (lf 8412697177994545545262) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612375) (lf 1022425979681292348) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326211) (lf 127556637229126) (lf 3326211) (lf 3326211))) (node (node (lf 14698143899) (lf 1117018059967332359) (lf 14698143899) (lf 14698143899)) (node (lf 8412634141899923931268) (lf 9298122895628379537484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388489) (lf 108861046964236) (lf 132506789388489) (lf 132506789388489)) (lf 3244351)) (node (node (lf 3288670247) (lf 1116994972773449786) (lf 3288670247) (lf 3288670247)) (node (lf 1062963875027697860) (lf 9371981937213971415130) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449731119) (lf 96766955749396) (lf 7449731119) (lf 7449731119)) (lf 3473779))) (node (node (node (lf 1384593) (lf 139646903238700) (lf 1384593) (lf 1384593)) (node (lf 1466531) (lf 1080981565829988396) (lf 1466531) (lf 1466531)) (node (lf 9076770979996205891734) (lf 10335576090) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 103365233573926) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 1144026464598868044) (lf 10403094675) (lf 10403094675)) (node (lf 174830805049390) (lf 7896125300132025040954) (lf 174830805049390) (lf 174830805049390)) (node (lf 811043) (lf 1022435875957178438) (lf 811043) (lf 811043)) (lf 3326223)) (node (node (lf 87421577519247) (lf 1144040757645852679) (lf 87421577519247) (lf 87421577519247)) (node (lf 5436416071) (lf 9298276018015710412876) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 7674521152677973508110) (lf 892971) (lf 892971)) (lf 3211601)) (node (node (lf 12416589993) (lf 131951999451214) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 9372063008604333998182) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 828744798566613014) (lf 132507191877809) (lf 132507191877809)) (lf 3539325))))) (node (node (node (node (node (lf 548871) (lf 3473791) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 1026938373388664918) (lf 3959791659) (lf 3959791659)) (node (lf 62127843418129) (lf 9372081032898448162936) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587504) (lf 6789140491931134230550) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1138699) (lf 918829990555516974) (lf 1138699) (lf 1138699)) (node (lf 3422855189) (lf 1117012562409111596) (lf 3422855189) (lf 3422855189)) (node (lf 66526426882073) (lf 107758783856672) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 127554489745446) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161207443) (lf 125353251864654) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 9298077849736501100602) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1044959922079203408) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 105014031999119) (lf 1135039056553410672) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047028805) (lf 1080981565829988430) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 936826793187606542) (lf 811083) (lf 811083)) (lf 3473751))) (node (node (node (lf 1597579) (lf 10604306510) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 1144039660281905252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761491) (lf 15234859020) (lf 1761491) (lf 1761491)) (node (lf 2023669) (lf 118757322850326) (lf 2023669) (lf 2023669))) (node (node (lf 9887652990688889487364) (lf 1135002772535476270) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819259543) (lf 7527109347266800336942) (lf 12819259543) (lf 12819259543)) (node (lf 1794139) (lf 1044959919126413348) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 107764756545596) (lf 2056379) (lf 2056379))) (node (node (lf 118208171532435) (lf 1080981567239487574) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819341489) (lf 8486484160886587736122) (lf 12819341489) (lf 12819341489)) (node (lf 108203214782563847118798886) (lf 6051207673089068548108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522851)) (node (node (lf 11476967587) (lf 102265185058860) (lf 11476967587) (lf 11476967587)) (node (lf 6107537483) (lf 1117024657037197390) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 8560145012202737745934) (lf 7584194661) (lf 7584194661)) (lf 3514795))) (node (node (node (lf 188423) (lf 138549069406332) (lf 188423) (lf 188423)) (node (lf 105015240155303) (lf 1116988373152940076) (lf 105015240155303) (lf 105015240155303)) (node (lf 134154915823812) (lf 1022401787740766228) (lf 134154915823812) (lf 134154915823812)) (node (lf 8389599349) (lf 1044949469739221024) (lf 8389599349) (lf 8389599349))) (node (node (lf 783713206245908614) (lf 1116994971229945914) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1515673) (lf 981880382318821422) (lf 1515673) (lf 1515673)) (node (lf 1826911) (lf 1044959919931719728) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 8560226106682844512324) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14563877015) (lf 1117012563415990362) (lf 14563877015) (lf 14563877015)) (node (lf 55530505183301) (lf 9372062984415078187066) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227497) (lf 7674638245168773726220) (lf 62129454227497) (lf 62129454227497)) (lf 3227961)) (node (node (lf 10847144904496058220550) (lf 1035923582410866734) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132727140365) (lf 9298239994716249522262) (lf 51132727140365) (lf 51132727140365)) (node (lf 1135039063399366860) (lf 936830091722489876) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3539307))) (node (node (node (lf 598057) (lf 126452763508780) (lf 598057) (lf 598057)) (node (lf 91882494582086001678942224) (lf 1080976068271767596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038389123694614) (lf 1022425977131155478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 882795693092667428) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 1035940073541779532) (lf 11879456909) (lf 11879456909)) (node (lf 9224227823600260169882) (lf 9298185929530488422446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967054545) (lf 12617277500) (lf 14967054545) (lf 14967054545)) (node (lf 3211529) (lf 122060286967896) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 1144039658738401380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630151012419) (lf 9298140910026889052236) (lf 56630151012419) (lf 56630151012419)) (node (lf 136905372803241) (lf 122055186694156) (lf 136905372803241) (lf 136905372803241)) (lf 3195205)) (node (node (lf 7046766629) (lf 981896879556739148) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784587) (lf 9372063002007264231514) (lf 52232238784587) (lf 52232238784587)) (node (lf 16040911023) (lf 104463537258516) (lf 16040911023) (lf 16040911023)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 95666437472263) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 1135024764445753430) (lf 12550791339) (lf 12550791339)) (node (lf 12396716465226405969936) (lf 1022401787203895308) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085497268139327664) (lf 91269531746326) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5033385995) (lf 963865986829303854) (lf 5033385995) (lf 5033385995)) (node (lf 4093943829) (lf 1135032458745249836) (lf 4093943829) (lf 4093943829)) (node (lf 16711885015) (lf 811040) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933496) (lf 7674728336952530599984) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1220629) (lf 126452897726542) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 1035930175722340410) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076771388835266596) (lf 16846094424) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277079)) (node (node (lf 999886538786652302) (lf 1135043454465704056) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13490512069) (lf 1035947767908483150) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 8560027918612425900046) (lf 1941731) (lf 1941731)) (lf 3227993))) (node (node (node (lf 7158066364012550996100) (lf 119857371717722) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 1144040759793533030) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698602707) (lf 1022408384407977998) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 96767358402586) (lf 2007219) (lf 2007219))) (node (node (lf 13758505101) (lf 1144009971319816199) (lf 13758505101) (lf 13758505101)) (node (lf 16577257623) (lf 8412553062806469427246) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825608357357961290) (lf 1022425978204897318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852565098911132447113276) (lf 12617220156) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910037) (lf 1135024762768031830) (lf 1677910037) (lf 1677910037)) (node (lf 12752224440) (lf 9371927876426256826426) (lf 12752224440) (lf 12752224440)) (node (lf 135805189808295) (lf 936825693675978764) (lf 135805189808295) (lf 135805189808295)) (lf 3260711)) (node (node (lf 3020202019) (lf 119857371365420) (lf 3020202019) (lf 3020202019)) (node (lf 13758980235) (lf 1144050653250650190) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 8560181040999756775438) (lf 8389501029) (lf 8389501029)) (lf 3457381))) (node (node (node (lf 1237127) (lf 95666437472300) (lf 1237127) (lf 1237127)) (node (lf 105015105904783) (lf 102259816349740) (lf 105015105904783) (lf 105015105904783)) (node (lf 134154513055892) (lf 1022420479438716948) (lf 134154513055892) (lf 134154513055892)) (node (lf 1024117) (lf 753696) (lf 1024117) (lf 1024117))) (node (node (lf 2214731791) (lf 1144016568860000314) (lf 2214731791) (lf 2214731791)) (node (lf 1531963) (lf 1116988373153202222) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 1022420481854636088) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555359906676926) (lf 122058944790596) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1269787) (lf 1144034161046044762) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 1035940071326990412) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789404901) (lf 103363488743436) (lf 132506789404901) (lf 132506789404901)) (lf 3359035)) (node (node (lf 11745419427) (lf 1144009973467955246) (lf 11745419427) (lf 11745419427)) (node (lf 100344827939109294114947140) (lf 9372081014206750490710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211023) (lf 6789140490831622602772) (lf 7584211023) (lf 7584211023)) (lf 3441009))) (node (node (node (lf 1384583) (lf 136348368306220) (lf 1384583) (lf 1384583)) (node (lf 16174686383) (lf 119852807864364) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631447) (lf 1022407285701640218) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 936838888621211684) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 1135019264605519877) (lf 1204243) (lf 1204243)) (node (lf 68723570860077) (lf 9371981913024715604014) (lf 68723570860077) (lf 68723570860077)) (node (lf 1818832) (lf 936853182742134846) (lf 1818832) (lf 1818832)) (lf 3326217)) (node (node (lf 12684796045) (lf 1117019160485757030) (lf 12684796045) (lf 12684796045)) (node (lf 127008023044291) (lf 9150611993433217990732) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150634525732254580904) (lf 8559955861018387841038) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457357)) (node (node (lf 11342766245) (lf 1117004868378099788) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784527) (lf 9372026978707803340900) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 108861583835156) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 139647037456389) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 1080983767940464730) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178579089) (lf 1022418279878557708) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 828744800982728726) (lf 958515) (lf 958515))) (node (node (lf 13624254603) (lf 1035923578652311557) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950563344404) (lf 1135033558256893996) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 14564384921) (lf 1022413883442593828) (lf 14564384921) (lf 14564384921)) (node (lf 1121530463204868280) (lf 118759067680816) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1253525) (lf 136348368306254) (lf 1253525) (lf 1253525)) (node (lf 17114325179) (lf 1144016568389845050) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 15571116136) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277083)) (node (node (lf 158331889188880) (lf 1144050653720461432) (lf 158331889188880) (lf 158331889188880)) (node (lf 14027399365) (lf 1144034160575987790) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 91268994875406) (lf 2056431) (lf 2056431)) (lf 3391835))) (node (node (node (lf 303109) (lf 125354929872996) (lf 303109) (lf 303109)) (node (lf 34637904994319) (lf 1135043456143425656) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 1022425976594284558) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 114359544709146) (lf 2023603) (lf 2023603))) (node (node (lf 43433863536651) (lf 963872583899070522) (lf 43433863536651) (lf 43433863536651)) (node (lf 1107986675349635222) (lf 9297996778346138517550) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126021967331868874) (lf 1044959919260631078) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1139548161054703804) (lf 108864402407486) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214797333) (lf 1144031961552699399) (lf 2214797333) (lf 2214797333)) (node (lf 1597507) (lf 8855473085556978401338) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 7231862344203410636812) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457325)) (node (node (lf 1026913085091496068) (lf 136350046027820) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 9150566962934502342742) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 9530212366) (lf 8389500973) (lf 8389500973)) (lf 3424615))) (node (node (node (lf 204807) (lf 8926117932) (lf 204807) (lf 204807)) (node (lf 8781442908838841073806) (lf 1035930175722176556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587159) (lf 1022439171136667668) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549861) (lf 7674638258362913259556) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288473613) (lf 112159246368844) (lf 3288473613) (lf 3288473613)) (node (lf 94905178115550791936065562) (lf 9150548926545760272430) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587351) (lf 1022435875017654328) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 118760544075846) (lf 3227907) (lf 3227907))) (node (node (lf 10671579283) (lf 1035953267681312868) (lf 10671579283) (lf 10671579283)) (node (lf 13758963909) (lf 8043744298613848326220) (lf 13758963909) (lf 13758963909)) (node (lf 132506789404873) (lf 8560172032700990390284) (lf 132506789404873) (lf 132506789404873)) (lf 3522875)) (node (node (lf 8486285992611741450374) (lf 981886983952089146) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 9371972930014716657754) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 90169885884436) (lf 7449927727) (lf 7449927727)) (lf 3359091))) (node (node (node (lf 1384581) (lf 138547391594540) (lf 1384581) (lf 1384581)) (node (lf 1466419) (lf 138546787237932) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1022431474957811738) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 127554355527716) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422740499) (lf 1144026463994478597) (lf 3422740499) (lf 3422740499)) (node (lf 2072765) (lf 9372062977818008420398) (lf 2072765) (lf 2072765)) (node (lf 827491) (lf 1044959921273897028) (lf 827491) (lf 827491)) (lf 3260685)) (node (node (lf 12617728140) (lf 1135033558995271782) (lf 12617728140) (lf 12617728140)) (node (lf 1035945575462789254) (lf 9298194953222417596492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893027) (lf 6124994650483552600078) (lf 893027) (lf 893027)) (lf 3457359)) (node (node (lf 11879653541) (lf 119857371365454) (lf 11879653541) (lf 11879653541)) (node (lf 100949364581849158054887438) (lf 9298240003512342544486) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488242360368) (lf 127553281785876) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 102265185689658) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 1035953269224816740) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 1022431474018287628) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 104463671476246) (lf 811091) (lf 811091))) (node (node (lf 13624369291) (lf 1080959577141149742) (lf 13624369291) (lf 13624369291)) (node (lf 12819308695) (lf 1144046255204073516) (lf 12819308695) (lf 12819308695)) (node (lf 16711885001) (lf 1022425978070679588) (lf 16711885001) (lf 16711885001)) (node (lf 1007675) (lf 103366441533496) (lf 1007675) (lf 1007675))) (node (node (lf 1252047977019793414) (lf 139647037456462) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12819226783) (lf 9150548933142830039098) (lf 12819226783) (lf 12819226783)) (node (lf 9003074083391570215076) (lf 666609712812425228) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244321)) (node (node (lf 158331889188880) (lf 1144052852743716988) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638077641) (lf 1080990361923141710) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 8560117990604973473806) (lf 1859755) (lf 1859755)) (lf 3195229))) (node (node (node (lf 1351813) (lf 136350046150776) (lf 1351813) (lf 1351813)) (node (lf 34637770743823) (lf 918829986595848236) (lf 34637770743823) (lf 34637770743823)) (node (lf 16443449541) (lf 1044959917650018318) (lf 16443449541) (lf 16443449541)) (node (lf 1859763) (lf 11811553312) (lf 1859763) (lf 1859763))) (node (node (lf 96217938927759) (lf 1035930177937129530) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 9150503890549486485550) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956382669815962) (lf 936845486160740400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902398014) (lf 127556100358206) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972959257) (lf 1035947770123173978) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 9150666026733141884986) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 8560027917512914272268) (lf 66527500755045) (lf 66527500755045)) (lf 3375413)) (node (node (lf 1368103) (lf 918829992099020846) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 9371972927815693402198) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177933) (lf 6789077440436839301140) (lf 16175177933) (lf 16175177933)) (lf 3391851))) (node (node (node (lf 335889) (lf 119855693643820) (lf 335889) (lf 335889)) (node (lf 1450033) (lf 1144016568389681196) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1022407285433204758) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 846766896073637924) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 981896877879017548) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029098) (lf 9298140893534214635566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245099679) (lf 1022431477239513148) (lf 122610245099679) (lf 122610245099679)) (node (lf 3416479) (lf 13959397456) (lf 3416479) (lf 3416479))) (node (node (lf 14698111123) (lf 1117018060974129252) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 9371909871923351961676) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 8560226075896518934540) (lf 132506789388457) (lf 132506789388457)) (lf 3309887)) (node (node (lf 3825541159) (lf 1135009371282964538) (lf 3825541159) (lf 3825541159)) (node (lf 936861435992506508) (lf 9150666044325327929434) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194343) (lf 8560117993903508357140) (lf 16175194343) (lf 16175194343)) (lf 3506547))) (node (node (node (lf 1646737) (lf 139646432804871) (lf 1646737) (lf 1646737)) (node (lf 1466515) (lf 1117010363385823276) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061472918) (lf 15234973722) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 108862791794726) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 117656670355534) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 8043699252721969889338) (lf 1564859) (lf 1564859)) (node (lf 1876195) (lf 1044959921408114758) (lf 1876195) (lf 1876195)) (lf 3178773)) (node (node (lf 105014032031895) (lf 1144040758250029158) (lf 105014032031895) (lf 105014032031895)) (node (lf 5973286983) (lf 9372062994310682837068) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 82472901722126) (lf 909411) (lf 909411)) (lf 3244369)) (node (node (lf 15637815465) (lf 136350046027854) (lf 15637815465) (lf 15637815465)) (node (lf 62127843434573) (lf 9372081023002843512934) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856721) (lf 936831191234117654) (lf 132507057856721) (lf 132507057856721)) (lf 3359103))))) (node (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 1035945572643422294) (lf 3959808043) (lf 3959808043)) (node (lf 12396576851988690042896) (lf 1022395190134030348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8892402629997261095088) (lf 7674584207470803320854) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1006739467) (lf 95666437734446) (lf 1006739467) (lf 1006739467)) (node (lf 4094107685) (lf 1135026961187029036) (lf 4094107685) (lf 4094107685)) (node (lf 1549287205854838808) (lf 124808529051680) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 136905775325369) (lf 101166881374256) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 125353386082382) (lf 12013756563) (lf 12013756563)) (node (lf 1564831) (lf 9371864826031473524794) (lf 1564831) (lf 1564831)) (node (lf 57731139018789) (lf 15235416144) (lf 57731139018789) (lf 57731139018789)) (lf 3162391)) (node (node (lf 122606218043535) (lf 1144046255673950320) (lf 122606218043535) (lf 122606218043535)) (node (lf 5973352521) (lf 1117010363385823310) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 1044913185855111182) (lf 811051) (lf 811051)) (lf 3490135))) (node (node (node (lf 1335443) (lf 117658348462166) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 1080990365010231398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1794259) (lf 1022398488803180558) (lf 1794259) (lf 1794259)) (node (lf 2056437) (lf 10067083286) (lf 2056437) (lf 2056437))) (node (node (lf 9887797105876965343236) (lf 1135002771930857479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12013854871) (lf 837765193437495342) (lf 12013854871) (lf 12013854871)) (node (lf 52233044189211) (lf 15235055652) (lf 52233044189211) (lf 52233044189211)) (node (lf 14020088513050675347548) (lf 108864268189756) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429642899) (lf 1080981567373705302) (lf 14429642899) (lf 14429642899)) (node (lf 12819308721) (lf 8855419042361449857082) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563297027211302) (lf 6789077436038792790028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162407)) (node (node (lf 12013838499) (lf 112160789856300) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 1135039055815114830) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 104463134605326) (lf 8389533805) (lf 8389533805)) (lf 3375461))) (node (node (node (lf 319495) (lf 139648581017726) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 1135002771930857516) (lf 97318524477583) (lf 97318524477583)) (node (lf 118761350267028) (lf 1022407285298987028) (lf 118761350267028) (lf 118761350267028)) (node (lf 8121131109) (lf 13959299104) (lf 8121131109) (lf 8121131109))) (node (node (lf 783713206178758790) (lf 1135009369605242938) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2039993) (lf 1026916379263615022) (lf 2039993) (lf 2039993)) (node (lf 52232909938767) (lf 11811971120) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555360443678942) (lf 114362363281476) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416393365) (lf 1135026961791287386) (lf 12416393365) (lf 12416393365)) (node (lf 11953832472922519257092) (lf 9372080998813587701818) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642313) (lf 96766418878476) (lf 66528037642313) (lf 66528037642313)) (lf 3277113)) (node (node (lf 10847144907794660253702) (lf 1080959578684653614) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132458639373) (lf 9372026971011221946454) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 81370034733076) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726508) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 1117004865827602476) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 1022431474689376278) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114800375) (lf 8191237164420267802660) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940557) (lf 1080976069681348684) (lf 14026940557) (lf 14026940557)) (node (lf 1548349) (lf 9371972905825460846638) (lf 1548349) (lf 1548349)) (node (lf 14899937488) (lf 15235252284) (lf 14899937488) (lf 14899937488)) (node (lf 3227913) (lf 127557845188696) (lf 3227913) (lf 3227913))) (node (node (lf 10403094669) (lf 1080990363332509798) (lf 10403094669) (lf 10403094669)) (node (lf 56630687948871) (lf 9371927886321861476428) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063176) (lf 127552744914956) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227973)) (node (node (lf 3825606697) (lf 1026932875830526028) (lf 3825606697) (lf 3825606697)) (node (lf 44535523139599) (lf 9372081016405773746266) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718383) (lf 7674728321559367811092) (lf 17114718383) (lf 17114718383)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726469) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1144031963700510806) (lf 11745452171) (lf 11745452171)) (node (lf 14027432137) (lf 1022407284762116108) (lf 14027432137) (lf 14027432137)) (node (lf 974965) (lf 6789194535126662774806) (lf 974965) (lf 974965))) (node (node (lf 9597722763) (lf 981880385204600878) (lf 9597722763) (lf 9597722763)) (node (lf 7852040213) (lf 1144039658134208556) (lf 7852040213) (lf 7852040213)) (node (lf 14564384921) (lf 1859616) (lf 14564384921) (lf 14564384921)) (node (lf 1121531563521802424) (lf 107763951239216) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1243006692703223812) (lf 131950321729614) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 17114325151) (lf 1080966172667134010) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132933) (lf 1859676) (lf 130307766132933) (lf 130307766132933)) (lf 3326231)) (node (node (lf 999903581552459926) (lf 1135043453861691399) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14027399367) (lf 1080983764853276750) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 90169483231246) (lf 1941707) (lf 1941707)) (lf 3277145))) (node (node (node (lf 1089541) (lf 119857371365383) (lf 1089541) (lf 1089541)) (node (lf 26941189349391) (lf 1117024659587399792) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134467) (lf 1022413881966198798) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 103364428267546) (lf 2056439) (lf 2056439))) (node (node (lf 918813498284261508) (lf 918836587625283642) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 855785096216887446) (lf 8486340039101441851438) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584816600607743361050) (lf 936839988602601510) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139105000128748) (lf 122058407919676) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2214797335) (lf 1135024762902249558) (lf 2214797335) (lf 2214797335)) (node (lf 12752224432) (lf 9150611983537613340730) (lf 12752224432) (lf 12752224432)) (node (lf 9076870068535266394310) (lf 1044912086343483404) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309863)) (node (node (lf 3020234789) (lf 125354929586220) (lf 3020234789) (lf 3020234789)) (node (lf 14698504387) (lf 1144052852273938510) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 108861181181966) (lf 7315693645) (lf 7315693645)) (lf 3539301))) (node (node (node (lf 1368199) (lf 95666571690028) (lf 1368199) (lf 1368199)) (node (lf 131404458745999) (lf 963872580610506796) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154915709076) (lf 1022425976996937748) (lf 134154915709076) (lf 134154915709076)) (node (lf 958565) (lf 14898937888) (lf 958565) (lf 958565))) (node (node (lf 3288473615) (lf 1144016568389681159) (lf 3288473615) (lf 3288473615)) (node (lf 34638710399003) (lf 1135002771931119662) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967070935) (lf 1022425979412856888) (lf 14967070935) (lf 14967070935)) (node (lf 9408965512754617893054) (lf 127556503011396) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 50031738707987) (lf 1144034160575987719) (lf 50031738707987) (lf 50031738707987)) (node (lf 11953940561512800755716) (lf 1080976068271784012) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835916005) (lf 7674701295563557027852) (lf 136904835916005) (lf 136904835916005)) (lf 3391803)) (node (node (lf 127005338427555) (lf 918836589168787514) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827885064449117683724) (lf 8486529214475047567450) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 7231862348601457147924) (lf 7584210991) (lf 7584210991)) (lf 3457393))) (node (node (node (lf 1646727) (lf 136347495268359) (lf 1646727) (lf 1646727)) (node (lf 16174686377) (lf 125351037091884) (lf 16174686377) (lf 16174686377)) (node (lf 118211661586583) (lf 1022413882771505178) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 114360215797796) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 1135019265209892940) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 9298239972726016966702) (lf 8389107757) (lf 8389107757)) (node (lf 14899937488) (lf 1022435875420307518) (lf 14899937488) (lf 14899937488)) (lf 3178765)) (node (node (lf 103364428988556) (lf 1135033558256893957) (lf 103364428988556) (lf 103364428988556)) (node (lf 963880284776317062) (lf 9371972922318135263308) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579047833768) (lf 81373390077966) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359055)) (node (node (lf 11879653543) (lf 1135019266887614540) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 9298276031209849946212) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510992432) (lf 8560226080294565445652) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 10604290092) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1117012564959494234) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948553) (lf 1022420478901846028) (lf 16174948553) (lf 16174948553)) (node (lf 974947) (lf 8560117995003019984918) (lf 974947) (lf 974947))) (node (node (lf 10403045515) (lf 1035923580733145134) (lf 10403045515) (lf 10403045515)) (node (lf 11363716799950965997588) (lf 1144040757645852716) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1777865) (lf 1022418281489170468) (lf 1777865) (lf 1777865)) (node (lf 1024123) (lf 11811913776) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 136348502523982) (lf 1237015) (lf 1237015)) (node (lf 105015911243935) (lf 8043744288718243676218) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229092) (lf 639588115048153100) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293467)) (node (node (lf 158331889188880) (lf 1144050653250650119) (lf 158331889188880) (lf 158331889188880)) (node (lf 14564270277) (lf 1080989262411497550) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 7674638246268285353998) (lf 1958091) (lf 1958091)) (lf 3440987))) (node (node (node (lf 565253) (lf 126454441500774) (lf 565253) (lf 565253)) (node (lf 61027123601455) (lf 1144050655398183032) (lf 61027123601455) (lf 61027123601455)) (node (lf 14564352197) (lf 936826794463068174) (lf 14564352197) (lf 14564352197)) (node (lf 2056419) (lf 127553684439066) (lf 2056419) (lf 2056419))) (node (node (lf 9961448974183116652550) (lf 981886982274367546) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1107989974287171734) (lf 9371783754641110941742) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126021967331868826) (lf 15235072038) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2089087) (lf 114361960628286) (lf 2089087) (lf 2089087))) (node (node (lf 3825410069) (lf 1144031962157006934) (lf 3825410069) (lf 3825410069)) (node (lf 4765294659) (lf 9150620990736868098106) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 7674584201973245181964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522861)) (node (node (lf 1026913085091496068) (lf 138549069316140) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921869) (lf 9298140915524447191126) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 122055320911886) (lf 7315497005) (lf 7315497005)) (lf 3457383))) (node (node (node (lf 335879) (lf 9060335660) (lf 335879) (lf 335879)) (node (lf 8781505959783715651726) (lf 1080966172666970156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775721031) (lf 1044959918052671508) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072821) (lf 96768029491236) (lf 2072821) (lf 2072821))) (node (node (lf 5435957261) (lf 963882479369502796) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124557991190806554) (lf 9298122879135705120814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967038111) (lf 1044959920468590648) (lf 14967038111) (lf 14967038111)) (node (lf 3260675) (lf 13288308806) (lf 3260675) (lf 3260675))) (node (node (lf 10671579275) (lf 1080989263820882020) (lf 10671579275) (lf 10671579275)) (node (lf 125907840344261) (lf 8855401037858544992332) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404841) (lf 107761535320076) (lf 132506789404841) (lf 132506789404841)) (lf 3162431)) (node (node (lf 1384489) (lf 1035930179480633402) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 9150621008329054142554) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 7674593213570546450452) (lf 8523735119) (lf 8523735119)) (lf 3391859))) (node (node (node (lf 1646725) (lf 138547525812268) (lf 1646725) (lf 1646725)) (node (lf 483379) (lf 139646433083436) (lf 483379) (lf 483379)) (node (lf 8191327264458147414166) (lf 84669039869978) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023655) (lf 96768163708966) (lf 2023655) (lf 2023655))) (node (node (lf 5570256915) (lf 1144026464464650316) (lf 5570256915) (lf 5570256915)) (node (lf 1564735) (lf 9372080992216517935150) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 15235317828) (lf 843875) (lf 843875)) (lf 3162383)) (node (node (lf 103364428988556) (lf 1144040757645852677) (lf 103364428988556) (lf 103364428988556)) (node (lf 1035945575395639430) (lf 9371981929517390020684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1007725) (lf 6789077437138304417806) (lf 1007725) (lf 1007725)) (lf 3490127)) (node (node (lf 12416524453) (lf 125354929586254) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465358) (lf 9372026979807314968678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312604388730732592) (lf 6051225692985136201750) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 112160790323276) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1080989265498603620) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1022435872064864268) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 108861718052886) (lf 811059) (lf 811059))) (node (node (lf 7453250302387237781643) (lf 1116988374025961518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416508055) (lf 1135043453861691436) (lf 12416508055) (lf 12416508055)) (node (lf 16711884953) (lf 936838889090973732) (lf 16711884953) (lf 16711884953)) (node (lf 2072827) (lf 108863999754296) (lf 2072827) (lf 2072827))) (node (node (lf 10671562903) (lf 981902375437156438) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 9298122885732774887482) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (lf 3277089)) (node (node (lf 2617548835) (lf 1144052852273938439) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 1117019159478976590) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 101164599672846) (lf 1663147) (lf 1663147)) (lf 3277149))) (node (node (node (lf 1613957) (lf 138549069316101) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 95662746484780) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564237461) (lf 15234875406) (lf 14564237461) (lf 14564237461)) (node (lf 1728691) (lf 101161244229664) (lf 1728691) (lf 1728691))) (node (node (lf 96217938911371) (lf 1080966174076698682) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639513) (lf 9298077843139431333934) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605901) (lf 1022431476434206768) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544365527102) (lf 7674737355146901635140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5973155865) (lf 1080983766262743130) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 9298239979323086733370) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 90169349013516) (lf 66528037642343) (lf 66528037642343)) (lf 3424565)) (node (node (lf 56628003266595) (lf 95668115456046) (lf 56628003266595) (lf 56628003266595)) (node (lf 51132727140421) (lf 8855473100950141190230) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484325) (lf 82473304375316) (lf 16980484325) (lf 16980484325)) (lf 3441003))) (node (node (node (lf 598033) (lf 119855827861548) (lf 598033) (lf 598033)) (node (lf 62125695688749) (lf 112155421147180) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 1022408384944848918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 103365099356196) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 981896874993221639) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029082) (lf 9371927869829187059758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612319) (lf 1022435875286089788) (lf 140202699612319) (lf 140202699612319)) (node (lf 3514795) (lf 122059750096976) (lf 3514795) (lf 3514795))) (node (node (lf 14698111115) (lf 1135032459349426276) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 8486484170782192386124) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 114358605185036) (lf 136904835899593) (lf 136904835899593)) (lf 3350935)) (node (node (lf 7046766631) (lf 1144016570537721914) (lf 7046766631) (lf 7046766631)) (node (lf 1062963875027697804) (lf 9298239996915272777818) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114734831) (lf 101165002326036) (lf 17114734831) (lf 17114734831)) (lf 3252619))) (node (node (node (lf 1384601) (lf 837765197128482862) (lf 1384601) (lf 1384601)) (node (lf 12550824099) (lf 1135024762163740716) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 91266109194272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164312) (lf 114360350015526) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161191059) (lf 117656804573262) (lf 14161191059) (lf 14161191059)) (node (lf 12819325103) (lf 8486421110491804434490) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 15235334214) (lf 1892579) (lf 1892579)) (lf 3195157)) (node (node (lf 122606218076311) (lf 1135039055815114757) (lf 122606218076311) (lf 122606218076311)) (node (lf 7047028807) (lf 9372081008709192351820) (lf 7047028807) (lf 7047028807)) (node (lf 1007727) (lf 84671925010446) (lf 1007727) (lf 1007727)) (lf 3260753)) (node (node (lf 15637881001) (lf 138549069316174) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434569) (lf 9298276037806919712880) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 82469546360854) (lf 132507057660081) (lf 132507057660081)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p24533 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166c04f8f5ca05b05e40b98091015d40ae2e885248133038c04c80c0a0531a6c34e8b2aa04f27fc2668a0ca04b19442ac868aa04716c40d88224a0431a6c34c8be6a03f014423b4f1389ae3c4a34ac66b0ca6123434746938d26189434a501d89e23f6e2508fdaa03701b400e81b6a033013402782b88dc31a5c37050179de61e9a80ac20720270be42ec87fd8d2e1ff2806c03b007e4032808c64b0b5a1aa634b86a8a01f0a4411287418e821cd63e88734a01b1264223500b807200fc20883e28d571a5c3554eff840e3bfa120c1bd04ba0902804c1b11cbd401e2ee86049e7f07ac3a347fd8d523cfc3fe47758fa21dd23a6c4c90d711b86370874ca00b0a443d6c7ad0fa21d02801c7ab0fce1cca800c1b119313ffe0ec8cb49fab3f540334ffd848609241724ffb80ce3f540544ff98bbe1b227fbc2c71feb0c1c1984ff38bba14c27f8c66b1fdf124c3454fed8bc209b43024feb858e19b4346451589fa14523dac7b50fce1dca7f4c2790561145632885590a293f9e24684749fcb1f443d64fe38ba2148a373c7df0dce019a391c781032e1d7c3914fe188163eee7dd80669fbf1eac3f387f49fbb050c0414245848a07523c4c7890e0f1fac3834fdb8946020a3ebc7f30fae188a45ec2eb11791ba637480669fb3065c7e5cfcb0e151bfe3f686fe9faf0bac52e4fd59f8e1b927e9c71d03393cde077811a8de3065479b86f09fa3193c3ecc7e70fb2188a3c6c7df0f193f3e38c86f78fd61bda7e6c1970f1a3f2e3ef871c9e8b199422f8f450a453f263bd8fc78fda1bc27d8cfc709923ec27e3cbb7099a2e4a7e2c2c70d193f0e20c80829f830bbc529462f858e18bc31384990d1d2e0626484cb17011c8639d819d0f461c8279ec7b70e811ba6374810f0f8e1c0a3c7c0671e7a1e3a7ddcfbb0dcd3efe1c3813d091210347dec78d1f771f7c3be4fb9865218124b2c96312ca020a7dbc0e301053ed60a580829f6709b41984fb189962e227d7c27104de020a7d5c5e104ad1ad634f86b485a70b4c7d584b0889f10b419f836e888f111c315844e9f5b0cfc19c84449f571d543b0879a9f531a8433785e30d911abe34f86ae9f073e0c36447838fce1e0a3bbc7a50eed3e9e76685071ce53e962e584c90cc63be27d1c0e901053e863b087548f6f1f443db4ef589b23bd23fec7fd0e9a1aee34c86bb0c360b427cfcf170fdd3e762f7825d04a51dbe3ff876e9e8f13dc7a34f9b85e23dda7ccc6610ba21ae27cbc59b0c7612ea7cac3670a453d9607080c08d6316ec3584ef18916138a777c39901050a061d58427097509fe3528eef05c63bc413f82811ec93e4e38c87118fd61c427c8c19706fa3e3e38f8f8d9e7a019a777c6a50b3e08441098eee9f171c743a2c7df0e893e261788f6c8f2307e42b747498f221e8c3a44f87883e11827b8c48b1ee13e1608f80829f0718d416e4f818b961ae27bfc5e10c111f063e085889efb177c3634f7b8ce21b1a7b1c6a50c7e09fc1408f6309791fc63528161097212dc2cf863f05c91b7636e87f09ef30ff42f94f538d360e942d98f528dc31b843f786a89eef1a9410682ff05c13dd610685a09ee70d641ed4f6d82b23db27b8c42508f11e4e3ff87928d7f1a6435f46b38cae1aca7b7c5d70d7d1b362ef86cc9edb1a9413c831305bd10ae214842b005911f633c8129057111de23e863308ed3dae34c86610ba21aea293c4f70a4d3da624584e89ecf13fc28181d49df33be435c47bb8dc21eec2c447998b121fbc3ff87ba8dbf1b7c3cc4f078b6612fc26586991ece1a9c3f786e10f261ff47834f6789960e9c2eb86990c1e184c35c8f1509591e563f987949ecb0ec47b1c3af00590ea61d683a900593d8635c8f159e2a1e527afcf4910053d76280850300593d6e33184cd0d713d663fb876d8fa21db27abc7f10fe61f2a7aacef30f913d4e40086dd0f2a1ff437087ef097e1a9c30984ac9ea3172c7a7c6990d753d3679f87fc9e9718fc23f4f4384f20bc47a14f498fce1ed23dec7bd0b113d1e1b385269e8b1edc3e887849e8716642ca82fd05b91ae634c86b88d5f195c3574f418f263cfe3ff87ee8e731f4439c47478582019c3a38f3d8f8e1ba279dc33906e106d601e81ed03693ce637f8f378fda1c6a07fc42d096d03f607f80fd0c813cd633c812a9dd719dc7754f338076051c04141b5834606d2798c051067a0dba797c38d071e0f6a0f8c04f03e2020a796c3ab0b413cae028839301053ca672885eb1c8d3c9e27f86a10cde1902792c40f01053c8e26c84ea9e43179c18686c89e3f1a7c2df86550d613c7616482cb01053c6e1ce80829e331d4435687ef0dc21d343ea82d10b0e188a3a8c5750af6188c16887d90fce1d4278bc7ff0e993c5636e88009ddb3bb425e450d89ea193c2d8850c9e2704a423c4f1189fa1452787c70b0fbe1be2786c6790c813c2e0d5825d04493c26094818e9e0f1a642eb83a70d7218642564f0589fa0d6428e4f038c9a16d417786a89e0320043a7c7f30e9d3bfe13b82d08a1b06c42864efd8d321e4c3ca86e10dba1fbc40086a70ae61ae277dc6990bb2080c35d8ef98b1220043dec7f30f793bde32285b30d513bd6350830f0d993bce3ff87fc8d6b195c35a4ef1897618fc1714eef89763bb6219843500593bae27f85e503a614da2b4c6730d9d159e2b380810ad1) (q (ReplayFast.packedGroup 6 0x3bcc78b86ba856b18f431882b4a1971a7486487c10ea6201435d50c98c2e187c863cf4f218b3c0416850c383ea06da860c1f7036d3bbe01f8eee9fc30e1c06d8fe0a17f023c05750bd8f561a022bcc4c90af138ee06780cd1c7542ee04580b89b03036c0688d809f7707647dd50b999f632cc2908d08885f10bc23c4f6b8cc23dac7af87a88fdb0e343f650b78f56200a85acc57051a3292786c35d08c91a9635282791e1942ce2ec86c0a16309e417e82de85c30c0c17882df05c218d42cc86c8a15f1bd438147d18cb61af218cc3190fa142b60e982b8a15704040954f4d8cb63d3216ec27905fa0b72854c1b10c9e142a853c61b0d81429617587c2a1470b1c19650a18ce63c8284fc65d0fb1427613d81d4a13715ec16a509981a602a284bc1b1052142362d9908c951716b42da8a8aa12b1b743565093874e176c1fc4f4d8d4e3d3435e50918b0a12b2845c64d0b6a422a847c6670d9541262d99048a11b16d4532508b85de1ab23ffc5db0ffd422639287ee9f1f3e3c0ca47d18bce08343e850878afa1ae2842c449088e19641ad5083884a1122840c351088909fe0b0827ea0ff081413b82d49f773eec20445798cb619142bc507d8b5a192c353507b875612d2815c54f205541e633785e30d8d41de29c852e9dfb0bfc82545799dfa12b42bc85810d4e3d3435c5075875617041ac904309ca0f6a839c4810cfd41c67a686a8a0df069c0d9506d82c20bc413f506b86720dba834c5e30cde14dc29781f30ae1419e21284448177083c05d82569c87391c72183eb1b1141960808f34a0c71e542564067868e1da403350618c8e142282fc77f0fc141763d585390cfd416e7248e4308b2380a1abc5c106ae3c4282cc8010f2a3efa82bc7d710011276329849d0d1d415636e87e2a0a70fec1f9505183fe15aa827c6470a7a1a02826c1ff0add412e10682dc818f025c063502b8b8240aa133c6e50e76099a824cf410d59411e0f581dd0f9d411617a86b2a087109c820c359088940fe32c8f10a07b0d64212848b0cb211127b9c5c11ee540ee04b80c0a0731264349426b84d609a40415037884e12d281ac30d0bce15a216bc27705ad40ce2d986a6a063170432c902b86b23c427fec6451ff716cc25f8fbf1e821a9a7f1c0e301893efe20f84bf1f4b0e942564f9583fa15aa7c1c3a709593d16267842d09693cde2d686ac9e33081c16b4f1383ea06ca77fc1fd0add3bb63c1845e8fff080c3e047f39d02148476a47ed86720dca3f5c53d0cfd1f9e0188ffa85a71a7416947e58d323e923efc6971e311f7627b8f448ea31a8c77645778aee1d423edc0db1f7d1f563328f948fa31a847c147cf89ee40aa3e3c6791e251f163528ffc8f871a7477f47b1808a3cda3d4c4f71fc5091602782448a1313d4284452389ee148a1a6c03706990d2601b8348868f00dc1a3434b806e0d2a052c0310149029e01880a6815300c4054411b808a046a08ec045023904660228118816f010c05b40b9808602e20e1c0470385071602381c48383011c0e041c9808e07221a7c037069d071e02381c6821f00cc087436980920da21b5c04906d51af634c86bc8a4b13dc29247a58fe61ea2392c7ff0e491dfe3ff87b08daf1f1c36b472d8f8e1cb237ac7c70de91d9e3e3877e8dab1f7c36a47618fbe1d9a395c7df0e551c2e3ef870a8e031f7c38041a18ec206823a1c7610e851cde3b087368f0f1e943c347c18fa21f023dcc7d10f9d1eae3f387e48e7f1f9c39f47a18fce1eaa3afc75f0f411da63af87688f471d7c3dc47818ebe1e023b5c75f0ed51d763d1875c8e771e8c39d472f8f461cba369c7ed0da51e763f6879c8ecb1fb43b246d18fd61b423abc7eb0ead1c9e3f587268c471f7431147bf8fb6188a392c7d50c4516263e285888ddb1f0c2c446eb8f7e16220d0c7250341019e37680668dcb1bac03346e38dca019a36dc6e300cd003e36d800e8daf1b5c00746d98db2003a36ac6d5001d1b4e369800e8eab1d543b0900b900e1b027b7c6991edd0b4634e82d085af1a7416b42d58d3a0b52353c6970d4d1ab634b86ac9def1a5c77b46c18d321b02258c69b096112b634d84ac895f1a6c257450b89ea142a7fcc6a11ff13d960258f649fe713fc7f946cd8b7a402a227c051089d1ac635086cc8d3f1a7c3584f7d8d423df27bdc6a11ef53cd60268f348d671a7c3594f3b80a23cea7adc5d71eb503fe35180fe9e431a8479041d5809e07521b9c05106e50dde028837686e301441b8436f80a20dba1bac05106e91b2e35086ca8d931a8436446c78d421b1a367c6a10d9d15a6350856889731a8c25c44b78d4612da172c6a505c912f635184bc896b1a8c25a44bb8d4612ea0d4c50303510d0628083408187012c06140c78096031a29bc4ff0a6d04ae026812a818b012c06240c180960302057c039015d145e27e85168a3713f428d453589fe14d2299c4ff0a6514c627f85308a5f13fc29741b3807a06ca0ddc03d037506de01e81b6837300f40dc435b807e0d6a16ec6a505b90b7e35282de85c31a9417042e38d4a0b8a781c6971e05146627e85188a3b13f428e409980960262814c6972051408634b902085031a8c140501b807a406a28ac5b90a293e5e3518f969ecf013c7b342218442087469f46d18da2003a218c3730a020cfc320442f885e10c4016502f8b3a) (ReplayFast.packedGroup 6 0x412a881c5a5220546ce21684db09693eae1368faaa363169c87f51af8c8a44f28d6c5dd0a5d137e26f86ca8e1303bc38451ab825a43728d4c5b90a2d43861eb80ae8213042487051a7878a468e04391a2a34b159c782c5c11e09465e11f9196a347032c05351a1806e0e047c6519f8de2029a8cec3910105457e045915ea337061c866519981c603028cbc521038d465620a835aa327415434251918e1e0daa787cf0f0231463e1c7836ea31b0e4c1b7518b8112029a8c4c13522f53f660978fd90235461e0ff80829fff109c25d4709825a1c247ff5185810e032c05c5183870245bc8be5181820604aa7c5c1951f160b02155c14b03e10a9615282ab0c8145fe1c8836ea2fb1c6c0ce517b81de3ce28bcc17b22b545de07c8185025545d60fc8f2aa2df3f1c3b2916ea2e719cc3655171884e12da425c84b108e020a8b7c3c7068e002c053516d8092438a8b5c0130036020a8b2c0110032020a0bfc17f22c945a61e380a6a2cf0cec1ad45278fae1ecc29350d780920cdc0334095826a435a049c093012a16828b2c46922b5458e019819d0e361c7437f91618dce000c08741ed847e02da0d1c1ed0345457e1f580b88dd300cc374515d866e14841b4515b828a42aa125c6450d51090e121824b0b4145660bf90aaa2af116408d5155828a11a40955153825e03cc7ec811888db11b4082812aa2a3109424686530895453e06c8f8e9e73065c79c810ea0d70e348354f1b81d23c6a8a6c08b016d452e3d287b2a293025c7ae4ccd809a013c15a4c4d989a325c666828d189530e60668c38a28f04b47ffc0ef023133d629d8b7299e733cc67a83811a09342e6858fff19494306381810ea13713f428190c2989b426c6268287188d426e144828b1931342e0f281df1925326e01b8035193533ce1c4838519e5307606980db183930b60238043185932d604780c2995331c466281db196931c60f481df195114ae1c8852a98db1f043a982d48f13046c3c4848692b713f428190c090df31c4636828b18891e8e097811a8f1f01240228c648e9718c431d84ff0a020dc423d46879a2a342c33e8cd88a970e7c2b6452d89fa140c0fc81b68a5713fc280846706e512761ca835a88df00ec23744738e4e1b6a237c0fb01223d7221bc7f70fde1ee478b909b0bd905760af815d005910c62e5865b1e9d015602280551af901663c7848680ab01240238daf1b2a10c4294852b0a5a11bc02a868b0d0e1a3202acc3f1882011c6ca80491b5e10c4296846f0a5211cc02a8db3054e072c21b81a30a3501562398505008e365414f8d9f009236bc21885291b72147c02a805900ae19f42a587a30e960b02239c0471b2a0a7c6cf80491b5e10c42948db9036a363c2398db30cfa256c0d8886e88e7011c6ca81b51b1e30fc62080491b5e10c4296846f054e190421c914688df01246d780471b2a10c42948db90cb20a7c0da8d9f093a363a218c0471b2a01246d7804d188230fc15682a7053e367c218846b08de1a546d98659036a11cc6c791491b7110c66cf80471b2a01246d784310ca619640da8d8f08e636e424ed1491b6611048a3447383e6452a218c0491b5e1fb46cf80471b2a3104218808107220e4c24e8db3034636e46d58d8f0a3611ca8a5c3930ad9452632c865308e636ac2219147851635ba239c67d0a0e256a237c46f08e619028a2c30b0661450e3c68486a1b33cd486c41a3834606ca8a0c51d03f23c42883c647220d3d8e2ff85fb0b411d461d584b8842718fc7b142118b3e08441098750a27f107c2585101a2021f82824cfbf097e412289ed0710d7118367d7860b8c1a162c3054f418b7a104430147d589ee1f52257cf41095d44ee291867f06ba120423a51398efe1fba89bc7f70f7217b27b1c4bd07623d8a89ac42d08e91d36331874ca2671b74354513187f614e42f6512f8a8619fa896c2870a1544ae40187ab0cfd3c1632c8f04a253133c07f5127899e41ea882d1050cfd449633f905f0a45448e34087ab0f9944862a685dd0c05447e2ef8f7aa23b1f043df511ba16e3d3a363c4d10d8d44662a78690a22f0d9c7ad84cd222b20143ba83f2a227081416851118a7209742f7510f8a7240c2886c7a50f95442e85e8802a213150c28591050d01441e2a18508a20b1e943f147d38e6e1f4a2b0c5c107b60f8478880e70ac2157c04151038a761422880cef30d7143fe32682eb0d5143f67aa86b8a1f703340ca46878d121a1c14f8530820704140818640a1f31dac37d50f78416073c87ac5e504a50f8e0a2846b02550f761f1858f07b91c8e06d8723080d1c161bc8337021e1c141a341c38a42070a879c0db1fa5019601880d70db50176032806100ba3f367e684869dcf16e42b6470f8ed61c3a39dc337068d1b962f186ce84cb1b9439d82648fe71fcc77350f1823200340e050ef8e0a043a876c42702b612da875c3ab206d43a631286330891439e2f383210ad11c163b48704a1cb1a242b750e386fe1b9a7a5c67902523d2c23e46358cee17940e98530856f0f541ec85a0855f0adc31a82ae886f10dc21e8640a17f037c85f50e1820e190286fc02906dd4376077810ea1b70a8414c8640a1b30a9c32050d781e2043a86ac47106dd1c2638486ff021d434e00380a6a1a303bc08786fd0e0e1ec2867c0f302a6046c3858712a19b023c06f80c08d77))) (q (ReplayFast.packedGroup 6 0x17041d4802d06a60f6a032c6d100c941c62bd9070a557177433a854d0a5d4aa638c81989f3f0b447cf86aca503177494052a783363232903d2070a6d4a962d386a6a54701e413952a1809a012c0c54c8389f6320c0cdc14f02a21b5c0cd529f8dae32340cdc71f0333066402d819aa223082c88852818b724a0294ec20724fd4a6e34e82051ef30e8c7bc52998a7e148a94bc65b1f013c5678a874ca52b172c3a650918d361ae4401909110014a4e27f85671a29400e8019022a52309dc14a528f84ba0aec198528d85f210c23d6c1b121521eb414a4f7f84da3dfa945c2770cb6431e17c85d9040e431a141c50b05061a02944c7d90f2e12b2943c69909ee174488e46b58b761ad2942cf170f4d4a0e107825aa5031534302527f8bb60e8c3dd527d858a0cc2924c3a7249149ee13682509f9709e477ec2f11df904767e5811c9ddb3bb440152798bb246ba788c5b91e2149de2da91aea3d710cc8f584b482bf057c1d884bca4eb07348fe522d89ee48b216fc2f105bd404e17682050b6a404a937c2f924dd42c60b082f12161422613b908921fd49ce2d287c0a4e305cc0bc809102c948a633983091ff146ce0d3864089bb09ec91440ff82b603fa26dd1b30b2e136a07fc4dd01fd187e3a7861f0f793cc60a08f30a1231f643ca9090a4df17647a7526d8cee3fca935c5cb0b4e41c2934cf151f0543262c390c89ef716c488e4415882a07c27bac193031e025c06145e78d42179c7ba44df8ce60c7c26f44e189c21b2a26dc4db1ef5499e2f1852ea4cb00fc01e851c8643179c19086cea4c70eac1ef526189ee174c1d387c0a13f153431a4f0b89ee427a28bcf0b0a2d1fee05081748e871d0c3fd525f8b36190292ec31d1f39496e56f81d317b5187e2c3861f05a149661fd84e8835309ec0d481cd034a165c8fe5111839e444292bc3891f1d495632891f6a4a70e2437352518cd214ba927c13b1f1d49361d187c0a4971cac0e252498bb61f02923c04f00a214da396c1c10e5a1c32922c14d1e11490e1d283d09f933f2420352418b9214fc32e8524a47f0584894523d81723f3e7e78196a4770224069919ea47314fc32e8680a46f17342f7521b89ee486a120c677048148d63db87d49f0b16c428440bd8322063c05e8f848dd71eac375523382b6134c25b523189ee174c3e0522f885a1902916c5d30f753c2626b8f08a45700ac1a991f6a45309f401645358cee14d2913c5cd244148960e982b0a3eb18d48fa8eea84af0a6c12b52238b4a150c2f6522187fa17b2886d10d0bd9487e269815b0ea148762c287d8a43719943ec5219837a0aec15852178bc619bc29850f38dce43ca1dbc3b70be548560148164a42704240b24f2d8b7a3cb2908c0e5015d3de62db87c0842717347bc42118422084c17151098b4a4422907c7250f4d48362c5859707b5482e2e785eea413153c3348530a0970c44825520780a20db4016477f8efe1f22902c145025543d60e990f4a15b19dc8564be98a7e2fa2901c04d0096064a900cba917c247fe2638bc6a3fb094c7b2825aa3f745042b78f1085bf056416f51f98cba172429f852520be1a028fbc51d228206ca18bc20d062e0b92831c74d083e13248318800a3eb07fc1c985708483177430382411fe547ce0e991e505720ac401491f1828604aa8f7c1d30cee18d4158853905761a02888c5e504a6444429851ed8a7217ba798c0f9025506a610581cd0351113e31a8eeb0726113c79884ba897316b4325850a886b10cc0ae84b7097210d48f5c3b1005910ce21983af09693c962098f24a3d316942a18fe50f72441c1df85eca3cf442c2184c6d8d3a31b28eac6670d913e762f2863503a614e47ce45838fde160c8ea51e59dd6463431a5127885a449a8f1c58b0c4a1b22891d1230bdd4786177820304be3c0c81191df8e6e1fea838d0711e9d3f0e20b8fc2a3bb43fc7cf90a4a3b70c2c197511384ee0ba4889444383fa110a293c4f70a4d458e09a91628ac319442b04fcd827a3f3286bc37921ad476609a8f389fc304f47f042c1827e0b027ecc0f31fb1465e0ef9196a35f196c8d7516f81a645ba8ebc12f032d445e2eb9116a19315f486451c78716471a8afc0d122bd45761c2915ca2af04cc8ab410f826a043a0e1c1df038543960ff90e4a09f197482741a189f60682372c66f0dc945de0a09176a20f169488347d58ba61f52890c5b9224143561c790d49c77034471d4d8181ba3602823c661208d42362d3908ca05719448154a8b8b4e2a2a821c65920851f3e33087ce8f6304b43d847a98cc21ea2122c1ef048901560218054996b037c65a45c38b861ad279dc38d1e75475678b82d08d3f0bd434f457b8ae615ec8634f7782b23dda8e9c6770a6d1b9627086e49f6b07ec7da51d18cb2146a221cfaf0add10ee21d84430c810b0633e82c0a39f19d429a4fe3830e3f8a8e6c04f03a200b28e5c0e32077060481d51c9892611da09cc0f10272043a8e3c13f0cfa1222002c0370ec21b9c00283468f3f1bd43cf51c5a0d2159a870c0e721c13c6e0fe8f1a8137027404d85a0a38719648d443cd8b660e9425f83cca38319c47fc51bf87460f328dec62b0c661a3a8ddc38f06e146e65078a01098e286a357c5bb0d5d3c3e85d80f31e1d0966003811884a309642cc8250a36f13dc2e487baa36b201c35f504b84f2) (q (ReplayFast.packedGroup 6 0x408c3a08290a67f0e5c224533b800e043a346d33f09fe13f43468567058e18c431e933b05611a3627e8bed09fe2fdc34682c70ff6256c29e8ca503622a728a4c10122911a3627e8bed09fe2fdc31886290d1a1fec29e8d14a67f0c1c519533d83de0cc299dc63109fa13fc314856703e61a3c1cf856aa17b13f485e530f85860b1c2c6859d0b260b7419486050c1249461ce90c4a48f1354365519d826a065285ec4250cb21a927dbc39b1f6d3dd685e87f49cdf3a4c737821f1abd0c5e26b8f7486270564189827902520c5c03880110186062a2bcc41f0af145d66d883f11da53b7e76f8ed907d636da88bc3a3222d1fae32e87ea9a9f175c9874d4984761ef26a0c5e30cde491a2a9c55324a11fc601e91748f3f029c3cf84c0897b35046a7829b1a91058e3f8923f02c50846489890f0059058e0b184bd0fe20844600ca09099a27ea108c4c51312261c108416382c61fc625e8b41161e13344ec80ff163512f625e830f13b20c0c25ec4bd098a1fc225ec9d902b612f4319908e897b131425e85971de92ffe22b84591c512fae043923c97bb10e422090da974b01448ce421182c20bc41084b3d82864562517ceeb1f5a47923fdc7fb145d2a663c684888ff71fec18f8c008ff73e2459e8beb17ba41145ff8a99040a0bb42da8ba5074e175c34d87fb0c9a1aa487387f70c2e1f0299cc2ed040a0be47c1c5d90c2918763c9861d1f053dde1788f76a66f07ec1395335897e40ca78fc2ef2279047e183811e97d74b4451747fb97d61fec59e4beb9f1228ba3fdc8010dba2a643fd8f0317fd1fee10288010e9e201439a82f51e3e09dc1748beb05aa16c40d8814d0ff608a2999c38f06e53e7e13b864d1f3d3d1e3328f46a4bf1a8c92f84bc83a307448e9527384be084a921c4f524e51e6627a85ad0f324042370c6e105a9431627f84fd0ad91ff62d984bf248518563fe93330c2a4312999cf4f0c1e1ff2998cfa903a94cbe2d386a8a65b185416a522f8b5e192c25f86ac867b14dc298833d23193d1e2e98f46a0e302440164f198d4648ba3aac30504a609ac09082c5055d160e310861905f21d5478c457b8af641c42c186a8a65714f43ea4ad18cbe0d9c2e98ad0a4431734910531d89ea4c7294ec69d253944ee32e913aa6530eac1ed53278b3e0f6a992ce8f0a0e395a125d05504954c8e1848fa8a64314f43d4512593ba0be44e54ad18a7a4492562cad1099a2b12910c5432441035611480d504494c7e0f184b8a63b16c43ff531b864e182a98cc48107f613c2239c65b252e42dc89741c788e6071a98bc63515ad4c2e17c86bea44b081c924521986063fe2853c4cb1edd0b4634c85d707461f043a98805214e0b42909c53b1451461e29d87d4a2e703a420d508f861e423a292c7f50f561fdc3db865d0c8618b4312852524321a02885c62d0c4a4892363c5df0d8d439e2eb84cb0d71423e26c86ca863f136418f507b9396097c4db4f878cb6442c94b4b3b8932194c3474b3987220dca133c26703ce07a43404b378136484a59ac09702c92c9608a844696330fac7114b0d8cb20d641ee91411e492bfe184917293af0e748c3478593ae41143c24aaf8b96418a52ac6631f011e1659c930b167613643c28b37061e423a3c2d30b1676136497f8b190c8a0c3c77a86cb0b2e18cc586878515fe4c5425a8b248f0b4c2c59d84d921ce2abc98b8b350b4e2c3418786cb0c664bfc58c865f0d2e41ec59284c7074e344427584ed0902104c7ba811714aa3e1c3ff8784863f0c7c8b95317a6162cec2ef8ef4a62b131c7fd411f823e0b141595313893213c2988c4c91ff94c2e58692ff1632175c26686630d72200436e930aa61f196c35c530d8a7242a2985cf0314a94c2624984ea8f8f10943e350f1a16e1d32385c70b0e5643c2983c087016d4b0e1cb803f009603847da416382c64b0a83ec4b91fbe41f2982c383070e0f32981c4c72091145e2dc92810a9a145a979c5bd25e54c0607786e8a52713f4949522b8b8248aa796c6a31e590b060f582c0a0eb196483a52bf8cc64afa16fc30105bd42a62d890a8a1cb0e7c87252ff89ae4b1a802c5b1215206c480252fd826a1ba297dc6c70c6612d297cc4d921cd4bde2cb84b4a5eb13dc88e52678cde499a979c4110c111e5e3cb879b0fb23e842c382d4a0f7134483d52f18aea43fa977c2e915454bb620884f088c701240228462a5d717345d745bf8b7e4992372c30f0dc94ba6515853f14611386338830f09c14b9e0ad818ca23f135488f52e5840e0b42109c5a904254b8e19c835aa5c3172c2f652df81a63e3a96ec5a914d14b6e32c903106b214e483984448f1304cc3c452d986fe3e3a96bc449089a125c1ad524d8b66493283ad07521d54a7e27c84fb253d4b562cb83e0a583187425584058d3a08142d587c08807100c2028058a25f191c8975269a582132c93452d383fe182a968c15b25854b3e32385af0a154b361369144a577104495d52cb88f219d479d52c9884a122c23b84790c4a19d479d844aa58f122c27552c58a7e1f52961c4d322e116ee2dd8feca583175c26586c0a57f175c26686c0959f176456752bd8b1e165c30252bb8b7a3dfa567c5d7159d14ce2ee8532a573104427652b784da476a95ac5cb0bae27ea959c0ab02ae05d2958c67f0bda4abe2409258a55b02ac1d683de86a7) (ReplayFast.packedGroup 6 0x40bc79d917708ea1d547f140bb99b630f461d8c07186230b41c580310cfa3cfa058ccf709e20e5431d86290892044c2808503007e30d4026802d010a13f41ad83b5022a339c64784ff0162338c95981b91e62114405d86ef1e763262377d349019a010c80d91a30de61bbc37386f7027a335414e829f19de07b465940bb809a164c0eb8d0b1ece020c15480e90175406e9a48c23183e303c09e9352986b13c427e8503186a06e464780cd09fe33dc1ca874b0fda3264634878f19ce4d2480d8c23183e302c60d8c0f08b24d4e0f28058a03733dc6739349191e033427e8501072a0d6c1da808723461bcc37786e70dee3d9c11580b6986b13fc67b84f1072a1d2c3f6863b0c521124089811519ce323c27e85032036336c0dc8c34a037323c67b8ce7072a18ec314844909fe1d2c3f68c9926b200fc27e9353186a406c8175353991e034c01884ff19ee0e543a587ed0f1e00fc02580e30106075c9a95359980e307c6058c1b19b611643c48c0ca6af03640698c12a6a731a47c74c99993233ec1c58cfc98d304f40978c68986b4d243c78c3d187630ac6038c29186a0e2c09e81e501a64d4622c8058995b01240238caca69f020403692ac99ab04f409d8cd4a69300d40188c0e9ecf075c7b38d0a9873036c61c5347984e313c629872387d61c8a9a1c033006a311a956c03f0c7613f42c685010c520d6c22492ad02263d729a0cc6b06fe31923c4c0f30f11037e025803f0b3613f42c68501072e052c1ad80df07bd3cce0ff8f329a130554684533f9e7633e2980c12d2601433e253845d219d3e5627e84ff0c023e52999c2ed0d594c3e31d84fd0a0218a499f835aa60f13fc79d4cc99a2a332468352ef8ba244f2673c4fd0a020e5467352a985f203127f5c04d02023faa942c707255145b622c8fd8a287450c37950b581f23d72838c0f9269d336e0258cdaa00313fc28093329fd7140c280803920e1091e0f782471ecd3f860f4916c9faf07fc34492509f73032c9834f9781b6065a684c1571eb91c86327864d1519098e06c872104c530be06680d9185d338e01d934699c314f429d87fa99bf012c027825a99bb17bc7ab932e99b700ec2818501012e03ec0164cb7819a3f3c05b4cab819a3f3c8a64ca59fae4bbc5a34c9b98be31ac2908c6499330dfc1be8d089903345465b852119fd1a7e68a8cf70a0e329a346c39d09e1031634680c50c521a7a619c73704512fa68549285222505761cf815c8d0f07fc928415d83fa4312062c15d0d0e07fc34685e90c62164c2ce863d09fa163427f82c70ada4944279895b00fa0e4c1cf8c9b194a0b745f48fd71932337466f8cdb00923dfc3049349064e32ac15c8c8103b23f841f583e9186633840c380c4994b164c2c683290c112fa60ae895b0b3a13f416e93508d0f0574343868d17d232947cb8ce297d305743468be9194b164c2c68fb897d30574343859d0c7a13f4671895b194a3fac0b382e317d23f5e1778fd69fd71a1c0ae895b194a338c2ce8c2304462a8c16e8fd69f2f256c85a44f389fa13fc0ff83990ad9092e1258680856b07cc0ea415d9f2e1a1c15a8feb261e1a348008ccd09fa0bc419882f7060a05749a08b3282bb16d434b84f309fa444c3a98fe52152258c573815d17aa48945cd530f8d1a0ad48008feb0d0e13f45f990a90f4e3c5c1788b4722260bdc19850018c6218f41929001056132560f181e71929400627f850320013fae15a82f115461a34318863d09fe140c7f582f705620cc4800c26f04da07527f5c697199a1a3427984fd09fe2a3c43d8a9714ba16b47d98a490baa429410387530f82057454483a714ed3ece1828fb2856b3e5c66686870d1a18ec2ce862905ba3fac15a826f04e24004551887b14ba3134175814119c63ebc777839f0889400631e86310d1a3fac136826f1ece0ac417b859d05ba3e5c8004feb8b3a0b747cb84fd06560bdc1828feb200313f48008b4717d24d0a800c4fd1e060bbc3f78c991e2e06c48898b329fd72a3c5518a4914ba16b48ee46878c5214e47f5868699cf0f5c1ad474189fe140423583728d0f339c27e900117e2258c3a085390d0e1a32800c7410a721a3427f935519ce40045fd8687a6ae1a1a800c74119ce4d4c29e868d0c6218f427e84ff0a0609bc13681b71ece4c3c15882fd064a2d141769000a6af0ad40a28ccd0b2616347d7839b0c054d564bc853d13294c3e550853d152d465601f84fd0a020e548ca8f1c8e831d04673c5390b1a1a342c986048e830aec9a9868d09fa13fc12e935506524c3c3a08a8f05de339a3a0d3570a7a1e143a08a96a6af2a845a2874185de1d029aac5390c523faa9a9c6290a7213f45f984ff17fa14f47f58c04856b18c431e84ff0a060acc12282b4a6a32d1c5f48aa326870ba464c4be997e606c4551468d97d20b1c27f84fd0ace1a327cbc4fd0a0606e2346c68d0c523fac7cb4be98c6213f427f8be91676159a5f4cbe926864a4a5f4c68d26862fa20aec5030a0205729a7c18722a94d362e485cd1745037e06f8082852309dc1758290a697329c66c828b18b14d260f98f669f2f4a4c5f4c4ff17d105760ae8f96a68f05a4089816d205d2fa65f485430a762fea5f4c4fd09fe2fa45f84cc98bd633229a2c6310c7a092412382b0a68718c431484990d214d060d88ca68e8309dc32782050362)))) (q (q (ReplayFast.packedGroup 6 0x7c420a81c126021bbc6378feb18c11bee37480610296163403184f303be33dc21f930f0b360f7c647810b026a0ed41cb803f09fe1bc405681f118e21bbc24587ed19751bc60858cf700c20e5c6478cfd0e821e02377c033071217ac206877d0e024582374c0610296163403184f319ee10fc987859b07be0e5c01f84ff197e34140f480ad03e232c402386e906fe33e424587ec8dd3323c67b8061087e077c2c6930f0b360f7c085813503824c0463a8feb18cd13ce0308cf70dd21a2427946e983be33dc030839709fa13fc37785670ad612340eb81f90fda1bc4647810b22c60dec37446f18216334c1458ca08ddf018c2c9858d0c111ba60858c9d0516333a155d19d0215077e0318c8f01b6036465f410b99ee018421f8c5880c733dc030843f261e0e5c01f859b0b1a018c1ef80e91f2a042c62b8407189e1ba40f581df18960aac62446e9991e042c67b8061087e1ba4625813b00c630240698031072e1634987859b07be3e5462b804925b11ba6647806319ee018421f810b1812034c01883970b1a4c3c2cd83df1f2a315c07483b5007e4b0c7da8c27009a010402891a31886313c379812f21c5042e67b806100c6323c08580d3019a301c961909b182a0a2c607410b82161bbc647410b99ee018c27f878f0df6042c79d8c1a82171e3c37d86f1191e04d467b8061072e163421f930f0b36018c1ef8f95076a00fc08580a7010a000400386e9231221bc02687411eba0404639486f89fe3cec9a0478f99ee01841cb858d087e4c3c2cd806307be3e541da8c8f007e308c08591a318f230f402591490f03462463546fb8092323c09a858d19ee018421f930f0b36018c1ef80e9076a0e5c01f837f0de24c043748007014e302c84d804d181e3ed41458c148de3163467b8061087e4c3c2cd806307be03a41cb803f03d607940ef86f1182a0aac60846f199ee01841cb858d087e4c3c2cd806307be3e541da91a32136342c1238c2a8ddf04d43784407a60e33da085c0d3012a42bc8c540638a0613f48618cf719ce018421f8c8f00c6036c61c8c5319424b0c1458cd280c71bbc0b58cf719ce018421f930f076a323c3c78c53188a042c613886f0df61bdc3c08719032e018c203930707d6313a437ccf700c210fc27f915f1e76313a085c50309fa430c67b8061087e1e3c6238ce718a61bbc0b59343072e323c01f863b0c7a012c047824725863d746248c4b0216011c0ec813b0e82313c1bd90f28f1f33dc647803f0f1e012c0478f5d01da47623c7ccf719ce323c3c78c290a0613f48618cf700c210fc072803f072e3ed4377816b10dd30a607891d88f1f323c09a804d00a230b48c48cf700c210fc98783b5191e3194614837b0e451bbe072850309fa430c67b8ce700c20e5c647803f0dde1e3c9618fb5187201346188c5d051a318a618d189191d30b66478c392312319a3edc37b1f191eb61bf8f8c8f1f33dc030850309fa430c21f8c4c8eab1bfc3a5c71b03311bbe67b8061087e140c27e90c3268603946738397191e00fc62980db0dde01340a287411f6a020c6278c4b03ae01241bd924e8ddf33dc030843f0a0613f48618c43189a323c0978cf700c210fc6738c5301ca4c3c1da8397007e4b0c7da8051189e0dec9a3441589fa140c65490c31a15070607886e8836b00240e040bb83fe3bba058c04d216902a632787ac80c3323c67b803f0c7613f427f85010c5201841cc835b089204541da852d0152339c0b380ad269e4ab4862856b1e5601340258041009e19ec2f48c69187202c46818ca319f630ec659837b006a0fac7dd40b18fb631d467c916d18cd02a6030863b0a0233dc27e862908920e641ad8c8f0b3616341ef8f95016202a4661813d19ee0e642c684fd0a020d6c2cd83df09fe02ec2089050817733dc1cc858d09fa14041ad859b07be3e54647935702260ed401f8503199a00b4042919e815302c4647806119ee0e642c684fd0a020d6c2cd83df1f2a4d5c31d86290892044c1da803f0a0602a4026802d010a029c7e3871b017633540ce40bb873213f427f9051232a13ca054ccf7007e01841cc84fd0a020d6c31d862908920454296858d0b360f7c0da80b1191e3e549ab9349076a13fc3a58c690fda02ec651821f015106d67ca84fd09fe075c64a81e103b615ac64b8415192502ee3c780a9043e317405d8c9c81531bc405440b180c233dc1cc858d09fa14041ad859b07be02c460f40bb86fa4d42058ccf707323e54609852d181e07849a48c8f027a33dc1cc8f9526ae13fc79d8c1b00923e42030cc8f19ee00fc318863b0c7a13fc31484f1072a339c2248115186a01340588061019203640698083180e304c79d824703f60ac49a291771fc611d2030ccf7007e13c4673863b0c520e542248113186a1404281804d005a021427e835b076a323c27f80bb00c204f466a8c1f12b60a7c79d80a7194632cc85c86f3033e492a05dccf7007e13c4673863b0c520e542248115022630d405885010a060134016808509fa0d6c1da80bb036a336c6848c3d1876301c798838b014e11448a141b58a0233dc01f804d09fa0e541ad83b519ce323c27f902f01c63cec0418c9903ae13f437781b526923e3c0248c732476306a377c6310c7a0ac44ad9349195a3e3a05dc04d19ee0e540898ce7007e18c42c9863b0b3a13fc14e82a90176) (q (ReplayFast.packedGroup 6 0x111c1ee86cd055613942b890eb06423e9c77443218d6e0c841a7478185ca196c3a0848109161e043f087ef225e239c35788531e0623ba3c0c8d705ca3bcc7ad88d28e8300ec01f84468e5b00e401f8d671d9e0f047704729836241f238ac647007600fc401870f8f5619fc24084468b7701d403b856d0b7625c2378c5d72279167629f89528a4b24fc2a1893884971914146828b04950b9601e807500ee167480689950de2261c25682e511ee3c142b8803b007200fc155844707ba1394875894d06423ba2172d0450b3a1bc44c3900d132a267432284ad00ea01dc387894d074a12fc99a87f50fde1eac3c982e50cb215c431a89790b920c1429244ad80e601c401e803f00ea01dc29c854323a22592172c59d201a2654322807300e200ec01f807500ee070c256841d0c320b92387c59d0de2403401d803f084e1c3c32c844c8e1f26544ce8645130e1c3c95287f70f7216a44b1922112351c3e21383b5130e2654038803b007200fc03a8077089a19644b185711236106c2a183fd1d8a0f1c6ae46f18b3a1bc436688f68de3167437886af13391bc62ce86f1129a12fc2ce900d0df6258c43d908b0fee3f9485485390c6a4d5237dc03d007e19642dc851c8de31674377c4272466211a374c6e91cca39c41e084e51cd91ba601e803f078e0f1473384e51cc51b3e01c803d007e34e469a8d3b077e139469b4655884e00ec01f8657089916fe27a8fd08b3b3c84296c03b007e141e3128633089913ce46b84c911b90b8e27a87bb0e62408a0e1c2e30386020c01d84c509e604a496444f389e60b8c0e18083098a40d4190834f098a43b2279c2e30386020c262903509e60c84968894c89e74bfc171447f92ca13344824407a1520ba4801434f923e13344804321869e1324190434f9266132c47e4321898e246a171c1c30106131481a82e310950b96839844a85c7208c2668827055700ec01f848b088d092632a85be8387131481a81c300960134124884a84af013c025859f0b2e096a0e1c04b009a13140e1824704930c740c942479052133441241c380a2013c02684c50cf211fc31f842d05720c7441284cb1061067e41684c9104d06168d183eb1f9105561c692e2824b03448d0412388721104320410b8a86172c2d6865b1f0220148d78f871fca44b2058c309248d018e03083430c7618a4226405b87220dc2029c05f00c2034c066806300b630746038257048e308c60880c518360cdc2908053181602c460680f302160dac38787a28217031460d845d08b230842728c1e816301840628c1b066e336c8e58c09184211748c887b080a7034c02d8063183a095c61180cd180e091c60880c518361484058804b2292014a058c06109fa13fc01e810b12a5014e02d80d300c6033460382471822307412b8c23018a306c290804b00c218c431d859d0c7a13f427f8c0d00a600ec0a080b1182e0b8c3c282cf183209240c291771fc611d47db81f5143a042e2838c0e8163014c01d80b100b6034c03180cd180e091c6088c1d04ae308c0628c1b0a42018484d8c0f0a0e0c9431885930b3a18f427e84ff18320b943c28a1d030e02fc36792a915c1014e069805b181a018c0668c07048e304460e82571846031460d85210096018427e84ff2136303c283805312a63d740918a1c80a7016c0698063019a301c1238c11181e067c0308c1d04ae308c2838c0901e2031460d8521066e014c02f803709fa13fc042800f0dae28743b58715030e45741b58153098e308202dc0c900b630e404780610686166c2c683db015d016e0668c3f00b6018c0258039011e3d740aa8f6480b7012c01c808f1eba018c12382570a0613f48618053019218f408580c304561f1420380c5024a016c653412581da01842cd863b09fe316c62e8c5f18ca326c0cf833703861e1425d82ab0e51031627f85012375016e03084070a0e023c06480c300c63d9402580391eba091c318863b0c7a13f427f86290162466c092925f06424004062805b18aa31246278b810a422f3a02dc0610a0e012c01c808f1eba03b402d805f019202bc1da90ef069e0182203c06304ae3452155c061006e13f427f819f0a0e1b4c0a88bce84af0e747ca410b811e012c01c8f5d250a03b402d811881bf1cb408c4063a6ae30bc0258039011e3d7403083430c7618a4089844c80c3323c08581350066018c67b8061087e4c3c1da80df19ce4d5c12b840705561c6c38e81df18263f8460d42ab991e33dc06f8ce700c64d5c1554257991e33dc06f8ce700c64d5c085813509e6095c8be8c8f19ee018421f806326ae042c98783b503be3054145852d181d095e6478cf700c210fc06f8ce700c64d5c0858135261e0ed412b44f3991e33dc030843f01be339c0319357021604d498783b51fae095e611917d03bf3f1c37f933b014d037e0318cf700c210fc987859b0b1a0f7c0ef84f301be1ba46828cc504ae079c66b46e981be018c37786e903d607a465c46ef99ee13fc1c4837f267d1ba60ef810b22c6323a06fc58d09e6077c67b8061087e4c3c2cd83df0dd2037c37782578de201241bd86fa81bf018c0308cf70b26167427f850303ae32a406f825703a91bee647810b026a07049808c791fd631aa377c6e90df60dec02480610296163403184f303be33dc21f930f0b360f7c647810b026a0ed41cb803f015a) (ReplayFast.packedGroup 6 0x14541a2c98d0cb61b3c190c277218d00be03986af102609241448203007600e4017803d0362408c39987a10a1a42a41c283211cae375469f83291cb238e409b81eb25bd0c8601e8e5e851301cc35788748493070c124889b00e6229435a81c300e60bd44524249838601cc452824911260a240d8884c8513185403981c3114a00ec01c803d007e0c8417385c311060a2468f8dcf078e3742144c1c30492224c32782892212403444f4321838601cc45281c3007200f401f82f50b8634cc72d8883078e3972189c2eb02c5067e01d803902b205ba0b1c2f909e501ce0b185e9007600e40178017007a00fc03a8077033e01cc2258827088e403419083131e0a0f742b884e51c9e0dbc7748e731aca37cc76681351db2079406990d6862700ec01f84470902067c039882708960c8480681630b9600f447486450f6211cc29c91d111c101ce32c865302c600ec01f8447055612041dc87ef00e63bcc189419f82c6067c1a283b98c8621549974345833e058c2e5803b0072209c1a2878107724cbc1dec2e702f10ee6322900d12850d16413844b123e193499a419f8fde3bcc01d803f201a067c32c844705561204039831392523d6c48a40738fde3bcc3fa87ab02c61adc039807100ea01dc32d9297225e11fa133c13f00b1067e80687ef1e2e3bcc0b185cb0386112c41382670f02222c4948847252e067c45942678fde3c5c77981630386223c4a18847252e22dc0cfcf89033d058e1338163055624920b1c1c304ce226c2ec81630d321e0449f88270cb2243c4ab83a31eb621a498e880485e70bbc2d984f503620bcc286831321161fdc39a83450f810c4e1dc83c718661622179c2ef0b661e9c3d787a10f761cdc3fa8229077a422a133c6fb0c9a058c0e1826705e60c4c4478f07110d0c4e01d803902c20bc40bb42f38c9a099c3a3886110aa40443f78ef305e60c4c40b47478c9a099c0b185b3007600fc3a382ef0f1e196c331895922a2248a3c7c5d90d6e01cc038807500ee44f4419831308fd1d1e17782030bb2058c34c90110f321fdc7f28747077614323a3d0110fee1cd40b182030b6606c4114426782c616cc133878f10a21d1c45d478f85d640523a3c4f50bb216cc34c82031e061fdc7f287350f820bbc0d8850d068b0eec114426782c616cc0e1802f101a2134449887f0c2a0bbc78181b1040a09dc3fb87f51fca1cd439f87ab0a1a42a411280d505220a541a281eb026e099c3a347418cb61a0a30ac1c3007600fc32d8663113e4544445416382c6185436688528aa717742a9461582c621a2279c2071f050e86176861482c716ec32685b503860e8444d8f030ff6176480987ef05de46bc45f8ef302c620e449f83130e9a24921d0c2ef0b6a1a640e186fb0d9a23a444188e10e821764101848b235e1e6440f84f307421e3a42ac2e70a49211e17c90a4905b14e497047c589ca0f7238ac8050f724b82387c7352045147601e803f0b821472374c5cb0bdd1b3e4638f891081195e178832e8b7719b41638b3a8a2b00fc4af8515130114b6022930088ff11fc4914525807600e40bc41c3a01a070a1a7c6531f890bce42c8f5b10a90b962e585a72279086617a8178838701cc038803b007e01d403b834f208a195c10c865905ca257c0d881c305e61b3c22342f3807600f401f86e9088d0b9632b834f04320bcc78187ef1de6196415582e50d3214942eb83a31eb622cc491820505d61e62292c2e500e601c400b807500ee070c8f28f9912150bce10c862d1df908661798649208a08641798827128e0d3c1d286570b6e14947e588c68a4b209c4a3844b125a107c172865b002e081413b928723ca25c210cc2190cae0bcc1a785251e060864413865705ca0bcc039807100ea01dc3fb87ef1fca3bcc85481c312724a5c37d893e8a4b0b94322865b007600fc99a870f0fe908662258827069e195c2db82e505e6196c34c803d007e14e48e8852d0c8a16ec2928939123e09b427a932512020c842eb8f5b227a201410c8f788b770b9478384bf0af223f2296c03f007a14e48e8844b208a0bcc00b807712be1c5429e85e10b760dbc296852e889700ec01f84250916112a38ac95f0a86260232bd04505ca0bcc32d803b002e00fc03b86570bc21bec43a88610c8a2154223852d0556120442c836f1eb62b4438a907710c9195e822834f05ca1f1432c8875104e195c42e4827807600fc213844c8f8b0b94179865b10d221842a1871510aa0aac7ad88588f1f109c26984b48caf3c1c42a465589924122179c34f05ca00ec01f82ab12520bcc4ac82490cb21bec4c6844d0ff6109c2e5878112850bce1558929069e0b9401d8039007e13d42d7878f131a195c3578655089a1fec4a1841d0b960e943f284c90e9a20043ca84b1029a21b40bb820505e6230a3c7c34f0b5e0b94325886d055624a433189150bae133478f4781874a12fc831434f85ca00ec01c803d007e01d403b878111d23c141a789588f030b9401e803f0f021e3c470824923a2196437d88ef0a72239c32285cb0f63196c01d803f088e0aac226848111ae109c33f90f111b91e3e35b807300e200ec01c802f002e00f401f807500ee3c1422383dd0d9a0aac272857112ae248c1b7847f1aca393c7748df31d9a3b6409a80d30a92435a3c0c2e5007600e401e803f00ea01dc2828781069f))) (q (ReplayFast.packedGroup 6 0x16d4999433d8b2e0cf228cc5d90b051456338924687eb10941fa450d8cc24a1a279c67723e512f63279004814f1a6c92440178cb6479a005c03721ad001619c918e80030f0400286f3014e00040058016895b036c3ed410585720ac408291f0891b4a5c80b910688ff109424681c288db03bc096870488971894315847a87eb0144026848d0cd611ea1e4c13d02761a0a1dec9b113520d9c4d543bb840a0bb499686a88773062409542318462076c385431b828611b486d42e38aae401a159c0111e390aae00889d685230334614428f8cee19e431986250fda0dd41c88444850b19b4348424b884a19ac7f3424980fa01ec2b7423d8cbe17341b3853f046f148c3da83f2845b0abc84e82b283ab133450141c38ca6112206ac0d3231502d61c083891d8101de01980311a3901d61d185cd07e501c68a587d4807f19ac3298fee807b16ac101825f044900ee174820504ee06c432785b10fee1fd43f78fe50e6a1cfc78b850d044a0354148829505aa0e140f38137038100e6008804d1fb900be2aa8602802f00dc1e0838100cd00561f58eda802701cc6dc4011845a00bc82281c3007600f400980391f5201dc00a80710022229444188970b4e005c44f865d1bea092c73a4015807a00fc28d91e30a31004603b801500ea070c01780391f520754039801080ef00bc01c8fa9046e005401f807500ee15ac2b791d50b164952039cebd047e3a12038c02f00723ea4009822d046e0924038801712d614ec4ac40178072005c017407191c614ec47040118072004403881c30186369400a8075038600bc01c8fa903aa004403880c3007600f46c98d8d1ada08c4146828b1b3236841948d9c80730c240174013805e0c2411b8013047a255c017932300e61fec11688e7002f00e401f91d50b164b52009c237208a260411e89570b5a13d400a80110026005c10881c3113600bc03a807726460dc42b58967051e1fec05a892509c220e205ac65d0c9a1a5c116801100e2070c061803b007200f43ea83670f661edc6ac8deb1b5a39a436e8285051a02d405987bf0d5a107c3cf428f846e00bc333908f107108f6116823711ce00f4782422d845a08dc487807100ee0ed420d802f00ea4c8c485823d122a15bc29f872c847b00bc333908f104508b60388077046e0ed420d81c3007200f403a822d11360ff41398e6f109908b611685b704060aac1d1802f046e411411e83fd13021a5c78187f7246241e44b3423d80e208dc0e1807504e601dc1da841b0022030c01c828f04be08f410f831b1a310a3e2db820300e208dc0e1807504e6176c1d18077076a106c822803b007a33046ec8e55197a0a3c14687bd1ef21f2c3fb85f30d522602155c071046e070c03a82730bb60e8c03b83b5083600ec01e803f098a0eec155831b045a080c1dc8cc11d1a376472a8cbd051a3de43fb82e2845b08dc8228869045a21d21ddc02f046e41141fe898110d2193417784d509a22494981893e85c700f40388077046e0ed420d8e55007637641478cbd1982411401f83c9078e0b8c3de87cb0d5a26044af85f10a7247421dcc02f046e00f411a825f043e0ee441c431b807600e401e8d211a6e35141458235046612f2155c071046e070c03a82730bb60e8c03b83b5083600440619045007600e401e803f1b5234646c58d6b0556365c1fb83c9043e0a341478771212a21d211ec237208a26042d9864d0d2e176c0388077076a106c01780110386030c01c803d007e327c7318d8b1a6e0f1c41c90330fee1fbc926929d047a22fc18d8e6087730c3c730422d87fa16a40388077046e0ed420d803b007a00fc34b864d045a1aa435383b9078e398c1468de6877300ec01c803d1a420a3469b42ab807200fc6d483c71a3108b61fe85a90bb60e8c0388077046e0ed420d802f0022070c061801500ea1fdc3f787750f7217cc2f6853905560fd461b835d24fe499c11681d51b210aae1fe85a9007600f411a822f046649fc6578ced18a2327c14d828b19a100be0178237130e0ee43fa87ab208a00bc4ce864d005e00ec01f900d0556111c4ca8933090212b432f867e877300bc11b8987208a26742d3864d007600e41de86a8862b19cc18a8fe8846f1494178802f046e48a437d8962846f48a41dc852505ce00bc466887b046e1bbc4a64237840e4114017899d0b5a1a5c36688f7097e48bc17982371f3d0ee601781c3245222aa11bc7f7046e1c3a1a2c67306121b22144ce891a8e088c72b424980e616720cfc64f212d01ce2a1853d12cd00be01786b305ea00be039819f005e070c038803d00ea09cc72b407380e600bc4c082890491067e039802f13020924144807310ea0d14039802f130209242ec8699038601c401c803f00ea080c2d581b104e6257c7478d47198e19440cf851d0f9623bc1dd87bc868b01cc1248039131a196c1dc8d4710ea088c1a28e88877300bc0e1807100ea09ca144c25f10e9067e01e803f24ca146c2d191ec805f0924039802f033e0a24806898d0cb60d1619082f1118d0a260178073033e0a242f4803d068a402428a434580e600bc1248345033f00bc14482e700e6067a017c02f051200e41dc844b043e0bd46a6444b851200bc1dc803d05ea397a1dcc039007a0882017c02f05ce1ad4039802f05ce0a240cfc2e9118e067c420402f849217a403986af005e) (q (ReplayFast.packedGroup 6 0x22ce459812f0276383c2f58e16808f011c6a148e9a356239e1458e0691c700cc01a80311a3d238601292148547485c1518f2691af235c510853f143923760c090cc880f27f44e889f71352150c20348d78a86484a45dc02702c922de2c89326916704bc09d8e12845b19cc11648ab811648f2233c06d1a8222ac23390308087011402144ad81b6495a05ac0db032e1c7438f86e7095a02d22aac9ed13d2279c2aa89e2915720dc414883d104a155441a45f781b217da06ec0dd0bed225604a8df9051637da381d1ab0dfa1bfc383871b032a036c06688b68deb04d445546e3825e04740ca452d9bfa1c246e240dd81ba22520fec1fd08cd025e04b9198808f35542f58d528087011c0218d748713426c0fa91b3036507ae02781ef010507960f58ddd03ca37320f5c1e303d6374a03bc3891b8e01dc6b48dbb1a3a370c4598dc88713034406d8d6883bf077c1c483ff0a5a0a2c6a58beb1b3914b669e8beb1b19077e0ef852d22f6385c0f28e048a5b078c0f587091c15077e019852d03be0a2c70a8d771a4e469c0218fd483bf14b40198d251ae638241e2804303be1b8a379c3fb10de1bcc8d587030dea235c45d8e3f1a56469c6c148d79c96361c8d38d2e8de70fec43786f31ae1234e748845120d523368ac8e2c918f372c3848e02914b036c4524137826e04d40968dfa81c3012c07048c3a2ca02ba45fc8bf1dc20dfc76948bf87120dec76d48bb871207ac296486f90de22ec06b80d11a2d22ee69680cb1b0921be06980db019a3462110c0db044221ba379c0430066348c7008dff1bf6469c09b86f2916f451c6bd48b3a34e0e24022813103d63f523f6c12f0fd922ae09d812f1b7922960668db08bef38ec6c08d968beb17dc2b985f4913f169c3228cdc8523366c71e8ddb052238b244dc399067205542a7837090ef169c2d58876912f3ea436485670b1647ea44ac0cf1b09119e2b78d4101050cfe233833e9127060459a4231825e08c2445c0431af10cfe835836f067e11321c5c38b1da91eb602487ac8de7222c3794067806e019a447ce7903b63a1a3a3c1450e8d222e0f59252910f19247c348838cea11ea43fceeb23ca41ac01591f690f709dc1748407251e12f2004c23300110f0643d83c11ac60efc6ab43c187820f14765487b9d8e357c1e38edc90eb366c1f58e9085133b7c1f683e91b5d08866b783eb1bd900061c08000843f0a24110821e90df377c6b78dc11b7e04c4787486d86be0fca434c35100592106250884090cb039499b48638a7e44ea1d0c205074100ee3fb8fe5007642a2430c3a70b9a162242ec5b5267121662cf859909a24bea008c04b002106960d281b290ab18b431f844490a7038c025814b0555214607787a2909b1a5c844407f80fe4a8a40bc4f504ee1a74332920f102d2106251826b2289038607080829073013402782ae83e7013c0f980828373069c0dc48278b9e17342e48ac880fb01f40408272903f38b471a85eb1c6d1c862c8858b19bd1bc617b832e8d57207c8228a8d0de21c8417586ab14f24bfc4d746ab904e2a3c35587ef1de63d6c53746f1a08a2a3441c8a83097e298c5468827151e1c8417589af25fe29e433184c90642290495d8a6f15161bc241cc427246626ba40fc81f14a520ce1d783b10059209e57f84d9135d208e32084450686018240fcf89135d205e29d90a8902733848869102901f1794106831103a63e6c8fe809704b5047e08f8ff6901b1534788470b81a6454a118c2311fa50ede2d487b9076e1f022c0c5810afa4a2206fc1eb263d00260ed870b0df202dc003800901bd1fb60658fcf1f711f6e17c90b28f970c1c19644af874a4cd425f84ae8127024c05745578396155c936411f823e10aa3dfc31d02523bac0e985e5215a0db426e80bf25051ed612f920a852f193414b47b18cd6124c81243158b660c523d7ce751cd61484729479f8ca61264333868e8f33039c20d47819a52358422c8d5a8d9f106427843cf874616a41fe83ce8c371f547af8f5a87a719b4163868f0c5a1a4c7fb811f0d9a13ba18ac031006e0e9425f83d285930b2c164870f09e10a5e01a803305d64a42114c229208a25ba114c2970c9a08a214bc2ef10c508a643185b50f321fdc39a8031006a08a41018895040a1e14367893b0fde3bcc3fa873f121200cc14a82970c360aec873897720963e6c18a816b02d2068c68f46cf8f321fdc39a88630b6a203c01880350f0208a410286cf0f091e66781886286570c1c195478f82c23ffa3c0c2e7101e0bb413f8784802300447db474780222e9239bc01116191836008860c8e670044903435380220d4a26ec01109b91cb600891ea817b004405e470f80223c9221ac011086909fe008827e8e0b00447e146fb80224732377c0111f69110e00884428d9f004483646cd80223c6a2b0c0110ac110be008842e84d7004413546b5802240b2348c011203919c60088fda885700447d743a980220ea21d9c011085507c600881f0805b004401640838022020a10fcd4d043e397a04ec09d076518563258f368be3428499845c380220e6c7d145b182620462256c04909590eee2da83ba83bf034c0ef42f38d2e0bca2cec0d323ad162634b87988b07169491045558c8e2b42292c69b244902a62d880a880eb0ff403a412580860492058c6710161101e10284068a3b) (ReplayFast.packedGroup 6 0xe7c1cd860a84a70c1c161833084933e848da42458d32198482b8f98846f18542d685250fed086678087da83fb16b435541f58bae16dc102911305a23e8430b900a83cb32044aa41df866e0de41b541d5a5d228d208dc7190e361c1c7e390d30235070607987a281af097c52e400181ae0002082c63f020906e634d9260834f16ac3da41858996075205ec31d017904de2e982368217192408541098cea1cca07ec645265d03ee06d91d881d7443428540778dea01da072cf511eaa1ba2070c58b0b22094a063c8331ffd024687e85f280ef33d45b64073851245d476f403180622bfa023d1891bb5010e5d083a717b100c6039807702ce00c403b843f0f8900c6039807702ce01cc03b80fb0062060406384d1112605a418c403189a201dc21f85e909321394018850309fe13f42c986310a5603ac3648cc9048a038484d8cc8806319cc03b8441087e17a424c849700620c2444b403180e601dc21c86a1088205a426c86b3087e17a4018851b008617143628090808701dc220843f0a36126427284d91f52248c1e08136806301cc03b8441087210fc272817f0d42190444581a3034e0e240d98043242e0eb401881d703ee248c459804681c30f0434f8c8116d1024632082db166d01de039807711ba17a4039849901c2136403b8063012209847d4866f01ca05ac268830324e103961cf86a10052042432c836f01d502462f4849900e6038403b8091015e4c8c12440e1830a40c424b849b09ca13640398077093205fc07e80e503d6485c070418589ca01cc03b809102fe484407ec0dd075a0a448c481fc81c3235c6dc8e511c5637d4066918880ef01cc0708077093201cc2f484d901fa09847d4817905b21394130866f0bc613fc35083dd030a41ac075418587ba17042889263166d03f6272849900ee0ed426c80fd07ba41ac933813790de22fc46b8ee11ace36e40c28eda81fb40c403b40eb873e471203bc21900e601dc070c4d92142031a03bc063092e126c0bc807301c2134426c88e122fe17a424c84e502fe1a8403b91c50372196417b86c30d8a0c3459b850f0e0501de45d80eb06523c4c07e80770a5903f609b837f10de238c07e81e503be1bca0d2c1a50a261682075c86f075a03ac0b281d7117e458c14841b99f520e7c77f8932820734c472683c51c8d03f645f825a81c30bc40bc40d5819a034c68d40b59c221c246ed40738bd201cc26c84e5020605240e086c3093202d41cf826107c235041ee81f502da02b47998332816b10fc1ee86a107b6110421c8641015a02ac0b680fd054640c40dc85e91246235c05a80d500da09ec1a040b59d363ac473a80e11db5011e05a8f8f008e239a12dc8a51f1d070626c810309ca01cc0e090cd0779070617085e90292125c21f83dd116e483407281eb04b605b40e042e1887e0f740b6832e84c30e7c2b781f923490706432832c82070c24170817100e602b424c84d909ca098486680550205005600a8ee0820709747d48923090217a424d849700c60e5c2338443087a0d6404188bf0206235c20381d7118e37d47708e3708020702130cfa9124613640b890cd00aa01cc27283b50bd2037419890e5117e0eb41488555006604d47c782611b363a4c3918e908aab207c1d68291026a32ac6d88d9b0bd636e21dec43f07b90e5e90685070d910886097813b1c3107f67158e110bd6388a06ec5f701b907ee1638309045901ce039817302ea125c0a48309065e0cb407281fb22ca48420fac0e503f9038610e83bc81ab0c34139407381aa12642f4849700e60e5c77f4073844205b424b84d9087e03540a4849909ca120419282e11f523cc412e807311ae101c2aa83fd1c6639146ae870b1c4101ce7d491d1207e068c0fa858b0b22038412d874b078236e403989bc8e970f044f6853f13d1035611085e90932139426c80d5073e24cc21f82f7061a0c0c17a816d0e0723f41e0892481ab10fc0b683ad103e03547e3874a81ab1c0c1e080d48e07351c6b385eb1abd08b6850822c872f0c947d44291925a376a110c497093613642f48499052213940b880e50652484485f88c303fa07ac012802103ea485c59c9205064a04dc46381990e321c6c39386ff04420e5c6eb8def1bc635ac8cb8de88443066438d86ff0e060882148c4e509b205c48668497093217a4148830912673ea482683308523207c1d685f718520a44496cdf50bd637c2494c64d209124964f789cf23ba26f244acf9302a521a60fc906e8e0746ac44a43ad9e5238f2004c1310011027e1d6809e867b3c147b981a306790f86835835920d10f6e2c6859b07b50ea62c6859b07c10d061d4886906810dfe0228702808f02d41bf8f8e806300dc018804682070514081400b8276002a081c6a1025619cc08146f58a8614fc5b441378dea04da491c39106e9247e1df800a9237081463649158b964d32430c20505da21820b2d16b22ca0592151c4390545243e4d282eb136d242e54f82eb14b124264ed890585d226d21a0c02d07660d021bfc38506fe3afa480c2eb05de293247ec5a70b564b7247bc5a7226e23ba0e0c135038123be326932e91d304ec7c548bb804622ea3c8c39f0f21239e76883791d89222e064903b10dd1c0e024888a826f04dc6dd81311b851bce38188e71c250e5e47487031c250cfe21e8397087e0cfa03bc6f300ed))))) (q (q (q (ReplayFast.packedGroup 6 0x12861b384f70d3a107c1d387d70a4e44743b884a10aed1cde68885608df716d435446ef8cc61d34264841f1dd91bae2e687ba8c730e9c0f846279e063f7c2e244498c4e18e422444578cba115a24ac13321a112462488495085505be798816e8c5b09b47bf830503a60382158c62d056118de8dc86372372061426489f28d4b174c88e431985f20c6234fc0d31f991a3e7ad8b8e8d0f2c5c7ad8b0a8cdf14e4913464f89f61b522abd2cd0aae3dfa31dc6eb0d09155e20c841706d504de332813686e310b420b8679226a11e41b881210aad18de0c289f48c530df47e64467899627fa005c00b08cd0a9600582a48127002c0494607801646020d2c00b0349179e00590da8247002c09145a180162f722cdc00b1e31026e005809a8b33002c2f3459380163cb221dc00b0875090e00582428b1b002c7b14581801643622bfc00b0d490ade00582b68acf002c2d045578aae1c12298c5b50b6629aa16bc20705ad039612e80e4885f049c21745138ff6353c4fd45038b221664301447b874e08f2124c24914650c6e005866b0d2a00fc18d889b08f504060809065226a04aa280c5d10a7a44ea27fd231145913f62dc860688df1a3c20ac65d07b5101e09e81331c050f6e2e492988763282c7ad89fc875318d43c243a18b2e0ec437d8530850b002c142438996fa0ff45d6437f8cb6198c50542d18cb61a02124c9f107fa2802118c65b1ee907c626482d083cb0bac203415d8bb219ba082c5d9049103a606c8230818b18cc08240778bca0e22030c0612121018e327881680c315fc2c0405b8b821cda029c5b50741002e31b8053009e01443ff805b076a323c20a800b12b6079202dc05b00a618dc3ff858d0b2601a4028806f0836140c3024053991e014c02d85131a1e01842c685930c0a03a41cd842b0292426c9a540618b36163427f850100ee1d2c03b841300c20d0c1d483b509ca166c31d84b5073613f427f8063093611bc38781d70016256c0f88d13190231f434f873a80ef0e6c0308077078e1e6461240778c6e01dc9494053991e016c31b84ff09fa159c289815d018a49440eb859325e63f5c687863b00c2140431492d700160f1c1bf816d1849002e029806119fe002c66c405b8a2613fc280805b0dde343c030834307b6164c2c686871916321c1df860300ef18dc27f84fd00ee2dac6708b708e77129c5e7468780a61bbc6878061103e164c2c6860300c20d0c67983db0c6e13f427f8d151a0e01dc31b806109fa13fc1df868716d62dc43be8ce10ec21cec67e46ef8a2618dc0ae88228d0f0efc206437f8c6e0dfa281c04f09fa140c86181e481d303a41cd86ee86ff1a1c1bf48238c6e164c27e858d09fe18242b3481f877e341a0f2c061068613f427f869f03c9204e33292ee8c6f1264289c6370a251ffe037806d21891f160c48f308f6b44843cb43b387661122292c525111d0ae618482c30ce60ae23cbc60b1dce18223acc6090be3182c2ee856c857317c415c474b9e5e0dc23a1c65b22361a0a06bc0d7156d1cce1be83831d850ad629482b48e47121c7de840a885f11dc028842e8c5718943158478832704a418381928e17081434e922c8e13197c3ea905f0d091ace3598be884930be412492e486ef248c1bb4703874616a43e046518d3217641018ef88abf40c435543578ca2157c1ab40eb8b4a03aa168c41f05a11bd637a84cb09922e1237acb8f099a2eca379cac50992132c561437380560dca1bbcfad06ed15ae32292a4881f16d43ff4269a576126432986f309e2104c20782b306621a4c8de8269208215aa379c66909320b2459d46c98c8a1b0e3268c048d670bdc43d46b18b56097c1018226848b13dc122468fa0be48e2337c20705f2432a1c4c20b071119b6322867e8bc7196c3318b1c89473bac2f190ac894308fc849411f823e0b1c7fb83070946128441c842a85c7020c21582e284cf169c322853f0cba4cbc44f87f70fea1edc3dc87ab2482148c2f692390cfe076c1b0840104cd14de3f78ef31f321fdc3dc87b70cc2148c1f492e0839f17940e7853685071eac32485a50a860a0c2df423789ea08da320c3a725e918f618786b08c63196478846158da61d622fbc4f908421f622b1c5630961178e08b8f0c8b8b150c854413786ce04da2b1c69d0f2d047e3368307058e1a3c34988390c5a158c08f45138c62144a2c5d0110d5216d435544578b4e19142e5932f227a1fdc3fa87b70f5614fc3d484570cfd1586326884c8ab719a432891188aab4174401421985f208643e1452d86b21582004c0cf001114ae2c785970c0514960ee81e71ced146e50c82eb13a9144e314863d0c76208a288c55d0ab6020a04fc20f013d0e5622383952109143e8cc8025231d119e00c801d042a0ada221c90f05d20bbc4ee402d8766420401643418a720aec1a0443d852a1d0c35444078c9a09dc37043e19dc6389c22c8ed687bb03bc97e43bd8c6611121d6c2ef14ad0bfe2e48812841b083417f8faa872f0bac19041fd8b6a07f21c4c1cf04a90dfe300833286d70b1416180828683192416d43198c8a3d32170c2ef14950b6e32d91010d010b66323868085a3172c78a84b0850b436c14242af819a22aa049c0e701250a8e2c785970c1108b61848fa9045a4cf415742919c3e38ac2908e0c851316d410286e084c335f41198e0c84b7) (q (ReplayFast.packedGroup 6 0x36bc035806900da01bc46183b508d900966c480251b3e013c6ca804d1afa0c8c1948da701d2000a01cc37906fa36ac21f8db2804b00740368025006f06cc6c74025804a01346be828b050e35bc6d1816d02d2362406a8fd91afd00960268d7d00a236bc22c8db3009e36540ee813100aa00946d8837b1b6a362445283dd1ade10fc48f8daa804b01346be80511b5e11746db845909ca36ca008c393056a14a41b9400d809200dc1bc8f8e8007000c0068e95027a38f2006c0031c7a04ec74380251c2204d46ed8ccb0b41000e0128e1100063a5471e800d1c5a05fc276801102fa00e41984011804a38440018e95001a38b40a2848b215500360428e3d001a0abc0088d9a810b000c74a80251c22021471e800d055e02d46cd400d9d2e000c74a808509ca3a642538e3d004a384400680b51b36022c87d83f10e323a4438883e301da054a05ac4e501c6030401092c7240900360068011804a38440018e95010a05141298010801b3a5c0018e95010a139474c84a7029a38f40128e111b36064404590fb07e21c6474887110e4e11ac49181530a3e0aa414e800d1cee14940e240859c7a000c74a8e97004a384474984ed01b606d47cb84691a8e1c6438d871f0dee1d943b38085016a06240c38e8b1b3621d48a6917f20d608ac11f802b066a3a3c73b83bf024a0e041a482b5081a151474d40b5828a04ac866802922fe21d2042ce3d1d2e3a4c7cb87190dee06d46a380db09da009470890bb0f61000e24080251c2238f427584f10ffe1e240fb8e3d004a384424084eb0ffe065c38e87450006376c278814101f23cc48ac83b9030e38b47458d9b027232ac6a3823f01ce39dc14f8e8705823a6c02fc39d03e5000e24080251c22000c0a18e3d09d613c43ff878923b23f34078805e800702147438033090200947088e3d09d613c408787ff0f12000c0cb8f8f015f1c7415e8a98810b12040128e110dfe1c6c71e84eb0ffe065a02fc4511199011e2a482bd2245009671e8025010a13940238e951d1e017c83582a71d22376c22c8494810b02142784047804a38f40978e9709ca3a540238d9b019a46240cb8ddb0e3602dc6a3816722a638b2023c02509ca3a5471e8117239638b409c8d47219a32d405a816d23b5009671e812f008a3a5c74c84eb09da00940238d9b01c602bc747803701e6376c0a4816702d200446a381d701a616741e38f8f0e360e141bc8fc71d363a4484c87f1043d03ce097875521b902be40f843f015e376c37e870710a102be21f91ab1bb5011e0978e97019a43ec38c871b0dee3f1c0238d47010e46148b483f11d1e3a44245906a808f033402340859c7a04bc74b8e9309da036c7cb871b1f8e021471680af1b36469c6a3804782ce011a057c12f1d2e3e5c38f87670e361e7406d8181067e43346a383c502361034228803109c6129426040859c7a3a4c06d9152804b38b40798e3d1d2e139474c84a7004a351c2ce80891129009674b8e2d09ca3a642538e3d022e332c08e80250ea24ae40428a15006218da042c18f031a32d4126824f056d009671e8e2d1d2e139474c811d01ce04bc0578025010a45fc8678e90823b114494281c080bf135c2288e3d027a0e6c02f8789032e0474708439b9c7a0e6c6a390cd0ee2366a1cdc69f1c790a9e1538d4702ce38b4835848f1d210a9e069906b1d2205ae1be84591f9904e674b813d01a6065c38d80b71d1e1bfc38c8707027202246ed816b1c2203cc7ec915711a505ae3c4816b03ef11447e6416b828203e409e81970e321bdc66587c502563a2c0c38d9b03da39dc15682a7087502de1c1916e8073052c01c80d3102e351c0fb816702d6395c6ed828d1d1100e61cd88231c220a740bd8e8b1b36066438c86f7053e39dc0f6823f010e351c073803903ae02da411c12f008e059c21f8d471d1e45f474b83c71f8e45bc8d183851b36214c74d481f88a211740028e90902f036c0668e930022366a19fc38706f60e0474a8e91067e3a3a3ffc0d3019a351c3d8d19b1b351e261c1837d1d1e3a4419c90d4891f0df423cc4590f1104860908679091e11e2125c60109e105563d884930fae18bc32984250ffe055418d824a8fff194c24990668637135c18d47d789324bb20dac3c5247502de37b8727036a02da3ddc0f302311e6611a8cb68ee303347e6455b80fa45ca215c49b092e10aa2a0c3610a823daa222c44505de0bac528444596560ba4543440f8d2e103a0cfc2ef033d08962da86fb23be08921c6c04d203d0a16212824b0916194c1c68285113611121c6c48b049610942ca86531f5a11141c68f3b06b6156c14f920888a7116c2298e2488ab3b5422a8e1e8943199425047619e860d123a5c35920cd07d617482f903e914762d492268953174c27b83a70d3a16d4102891b0e1644743f784a90a3915de2a68ff3034646a2054c10d01510f4e1e985768e77191432d926a87a7278c1e98f8915f50f4e18f8b5d07a62d242eb84c50e762d5c2d382eb235e16ec5ac473b863e2d741e98b490bae131408f8b5914c20bac93b43d387a60c7c5ae811f25a22d645308b550cb63c0c3f78ef321ce2d221e9c31f16ba23645ab85a71f122bec183873b16b20b1c1e990a310820b9c0b18ab88e772d5c18f8f8915f64b445aa8b5d0b96169c17591af09962d222bbd04516b5149e382842b0c11) (ReplayFast.packedGroup 6 0x3e1c29c853f0a6a2432055c051009601cc4128015860e480a009c0b31a8201b403780130ade00540f98f23043602ac26a883d036a20dc29f81b683e700540f9821b8436136441d421b815600520f9c051009600c426a8072802b006c00c801d003e084400a81d9891600c20dbc051009e013476d87f308b20a4200acf231049004e0098015061e20ea00ac015006213c20dac927105204ce0188f22815701440258072802b014402684d52391004e0db8515002635040288825105202ac41b4013802600540a1883a802b005417b80131a82013c025806d00de06d42b78143106e04cc41e41b585ee199c0da401585ee004c0ec82570e421662009cd4100a2012c036806f214207cc33d856f0026227444c853f004a3b6c77083eb1111004e0368d4100de07cc33d856f002a1914025821b0026009411f80de84370bdc6a0801d009a25a446085d5107620e426f82b915fe13844a08275098a249c48982eb016907ce17b81b7036620f200ac015208a2462009cd41002614fc486401385ee013c0258012826714fc00940159a8201340368015208a07ec4c8401580da3504037867b0ade428403482730266005444c886702b7097c001413385ee261417a832e802b0144025853f002a0092059c0b302b604cc0f981f78ce63fe20f9c91d038e064444441c785f220940a188b0826702cc75b815b026637940288eb506f6012c01280d10bd2071c3be840a838f013470e8701235504ce0598eb700a23ad41bd804b004a03440268e1d02b617a40f981c71d6610fc75c845902661c8a0f9c0d108121de43bd86f71f8e42ec8d18e3102ce35420e3c3bf1d7504e617c813882b7037c025802500a202cc0e2823f02b6064435788a88383012c0128051009a07020adc0b302b5070658c8e1e82b7037c025802500a2071411f8073098a07040c8888d1036056c0a18891254222041d3841f109e0534258879b0dbe3e843fc83ba8383037c0258051038201ca0e2ceb707d63ad20e0c1912382012c012806b00d20134036806f02aa0c5c267884b107a20c440d88190cb60e9c11f85b519e23bea0dbc4d909d904e609c88c8816702cc098c4c509d9037e025802500a2013c73e83eb1cfd02ce059806b00d201b40378309060e212a059c6af2626012c01282f700da01bc0e28f6f100a20043db80b303e6070406f896101f215b410f897481bf1b747f282f700da01bc0db80df01f215b206fc6dd0bae1a64025802500a2013c45f85330452255427a90110b5a037c0988ed31cfe0fbc3de823b11320c4445e413180960094028804f0082013406883eb07ce387c73e87bd026208ec0e341b78c8a1edc34c804b004a0144027806d00de147c2b6821f03ee088476983e70b160144027801d00da07f40db86ab2462086c3d7422187d6148473f41f783ee3daa10fc53d264207de1f58ee083834c4c05981f305ee3dbc40086dd100a3f940358069003e01b4037899112ba40440e0896d044616f4475835b11860f020e0c051009e14cc29c81c083e70bdc7b788010dba200c3d588051fca175c025802500a2013c0eb81f31322257480881f712da14cc29c8327097221c410e800283ef01b4037851f0ada4c6a0f9c65b03e619140fb82da83e70144027896105b2413c29c853312e902ce17b8f6f100a1edc98981f3132202cc324821e81670bdc89089750a8216e415d9047102201440258025008201347bf88a90166390c1108f8e83e744840f98307106d07ce98981f3060e20f2111d31304463dfc450422385ee3dbc40287b7208e01440258025016623a472141f385ee3dbc40287b70c8a150410f81f300960094059904705ee014402682230a72186c7b583eb1c461b8c72142238096009405982bb00a2013c020804d0c160a4419281311c863e3c3e58808843f175c025802500a20b6c0eb81f78a724c6a0f9c2f70b72175c7bf884f00a622040ecc1431035075e75083eb1d3d071617b891712321f44402880310023f943d586dd038a241c890890d10ae174417b805305fa22c20e2c65b00a2013c80881c50a7214f4299890c838b191434081c1850e12e20dac279203106ce163883882b7056c9504191809e012c93d413982720c044224139827221120c7c95111720be444841898cb608620c0c4d7109505b6269883682870c0409cc159254104ae028804d12fa24dc2128882824f0144026844b084a419c441834312da25d42468f0712aa40f4472412592924b44422411d86ce25d208dc04b009a4b9a08bc64d1e3d043e245838c81f3014402785dd23a503ce32d912b086103b683d8a3081d314fc20a877f0be9035659f82e9153503062ef8592816f17341d183fd07ed02d610384a081570d9c75a409f89362c92042c4770c5610949659066807319e47ce81d31dd61794888820f06da042426e8127215900de055809e806b18941de4025806a00946d140359b1200740368037010a36ac01a8039051a35ba01cc0511b5e01346be8167007210fc6bf84791b6500d60428dab009e36540ec8035009a35f409780511b5e015406a828d1ade00e421f93511b6502160278d9503b201346be812f00a236bc02a8379010a346c06a82230fce0f1c6da4085810a35bc0b3806b00d201b403788c3009a35fc0288daf066e0de46be812f076a0d1c3b187070f7502160268d7d00a2))) (q (ReplayFast.packedGroup 6 0x7c41d801b1281004e182800a8013002c00480150cc6007400983fb009e012c02085a7009a0974182825080834114092801f8016002400a8663208a007400983fb009e012c00f80410616094412e8877009b172c04840418082007c00480150cc6411400e8845103a3e0440086dd2361010600f800b002a00240a18f9b029a07c41d38824803f002c025801f0286083441d401f8016411400e8009003e0c2c0c889851182244c43585d70b6a009617691af0b761fea00fc015083e002433190450026211441d881d0822018c4128821097e49a2005d0450012007c4548acf208a002c037801300d2106c00a8919001204e495f88010f2a21148228919002a0074025804d243e25241d3806b227d002e00a90451232002409c92bf100a1dd400e801307f6104447983a307e603e4005401f803e004c020841100120054331801d004a222441288d50bb2071c26986c120b2240a012c0130082104400480150cc600740128821110a050c45787db10021d3c4234025803e010400a800900a24afc07c802480a3007c020805900121adc02884e300c642c440e405180121adc0a184d31e0e063a012c3a30012175c00a801d00260fec40288010eea1e541f98fbf06ce05b4055401f802601042088015003a00241fd8051003e154c0d982f7004a222444288990bae4afc1d183672229009602885530026104400480150cc600742ec86c1100a20043ba8795004a01b408f882080db005400e801307f60e8c7df83f306ce02ac08d8836804b005400e882511aa046c7df8902803f0074027804b003e0bdc90180251d0608fc40d401f802601042088009002a007400f891711d64afc40087951f7e20f408d8944803f002400a8663003a1a64028804b009a19143e88025003e393c7148ed91a22200c06691d70902116c3d587190d061f6438380f50b610106020889d00d201b406582730005010600480150cc6007400983fb00a2012c02685cb0b4e3e0440287b90be617b40f48025019e032c444880b008213947278e291db2475c09787ad0e3d010600a80510082013482d80dd1f1e0d7c1c540dd825e04f471240cb8096009400a801d00260144027804d04c208cc7418e7d09ca1164740401580b220a48228059028622d44978015111a0c2c9508191029a249c42d8877016708140f240158096013400a806b829a0c1c0c5401580b2050c45a820700120be400a84d3124223fc1d3801d0a320bac169401d80b20024262801d09920054414401d898a007400a8830803b007402cc059021d018e00482f705f2064440d405989ae131400984e5099e41144128831108a0144026844b0012004c1fd8f071042104441d85a707ea419c81e8127068620d432682fe803f01440268ee517fe3b6200ec009098a046c123401988a61152005c11d12310026004800b009a350403681fa801748a46a0801307f601a4036800b0612145413992f9206a13142688825106e20c441e883b08f620a2005caff00de004c034841b208a350400e804d098a135426884d900160b9c178801921420d1415c85c704ea21144148825106e20c441e881d1036191405a401980da134403784d900d2004c20d800b05e20b9c26a8d410ade4114198830d206220dc00f80590032217c20f885a80b3251420f892a803f136440c84d5003224ac4ae87fb00c6231200cc4d91a8220ec413853f108a227c12f881a80171a84009806b00d201b4037832f0d8a0c0c1868165001605d2004c009002601ac034805100960134036806f004a037c00c84e51dc6389476a8e49025e03340cb884b0e36134c26b8fc70eca24744a88937097e0d7c1b188fb23460d1c3c083d71d91006606f801300d601a4025804d00da01bc96384eb126e12644258999023606340ac86450cbe25440a688d1083e12bc47d8411131224742d384c70e6d00260098009082223ec06f848100d601a4036806f09d6006449b801f097e02cc4a8401980d601a4036806f030100262408013009a006420380088033012c012806900a2013403780cd0196416c69889370896419c1eb841a8013004c1fd898901be193400c89990012169c240881500a2013c020804d00b2197c82d8f8f0a920af434087e90f7217b42e385c923a625f202cc01307f6262406f864d003226640048481102a0104036806f0256016428f853f00ba15bc7284009809600942408051009e0134241837d025639f470f846f001203a200cc4810026037c025802500a20064026867b07ea037449b8951003e416c25f813d019a067438d871d1f8e1e348d184890f02438439940dfa08a268206ec06f00d601b403480b3a5a2212a055c93d06ce240a00fc051009a0f8200dc4d30235004e05980130036006400e801f107606541084013836a004c05584c500960094035806900a201b403780df032a212c06e81c5047e206c0d988391dd620f415d88370c9214fc7c340dd80da01a40e080df00960094059805101ba075c0048003060a09ca06ec06b00da01a40378013032a212c05584c505ee3dbc40287b91012070406f804b004a014402083271c86000c06e812f03b608cc1318f8f0b560ffc41688be832b070406f804b004a014472188a5025e065438c86f70e0e06dc18381c4836f09640f641b5802602ac2628051009e2474412830710720aec16389170c92) (q (ReplayFast.packedGroup 6 0x126459d903921d215949898115009d008601080270cf210ba025c3ab01be127c821401f84de09c400f804a811f191c3f5408b884a0482043c7a1050502160c787b480af175c29b4055834a06ea025c01d04961a4a00fc26f04e2007c165826f009d00464ef82eb1471003631282b0800f122c042400581a24532000c0011c3600146f080ef025a39040258f38800b00140008e1b1c8204bc0258ead000e3534006843f09ca3a948c18ea8801b3ab4720804b098a000470d812f1d5613c41fd800d239638bc7ec923b08a211641e38ea720d63a92006c0011c3639040978ce919ca368c3f68087032e1c6438d86f71f8e02e48d180a50746176c1e582030dda1ddc0b583f2800f001c720804b0002454c70d400782ce38ba002ce410096000470d8eaf025e065c38c871b0e0e3f1c006845108ba3a9c8a981191c5e001c0b38ead09da35348b480051d4900360008e1b1c8204bc02581970e363f1c38c870709d63f643d18e2f000e059c7568d4d22d210fc752400180aa39040258011055a0a8473d8e9d03ba04ec0cc80011bc210fc752800d051e3a9a008ce410022012c02b8197011e00046f087cb1e61000638d86ff0e321bdc00880011c82476404a80071c5e02e4045408f9c8200440258057032e1c6c37f87190dee33ac14f8299053a39ec75181231bc2476404a80071c5e07b4045d1791b45015e7208ceb027604d474e8de10532048a025c0d3011e3532000c0011d5e015c025805508d6022c75383f11b4605ec0b9408b80ae022c02580011d5e11ac75383f11b46433404b81768117012c0008eaf1d5213bc1f4846b1d4d012e00084eb00ae012c8ad81728097390402b8de1026a0004757804b02fa05ec7518da3019a0fb41f88ea91d4e0e3c1ba90fb0e321bdc27591d9000e05e40f680e71cf6072c3a3404b9c82015c6f08e2f01e2012c02b8de11c5e03c472080fb1d51012e02591d880af0154220843919d6179c152832c80ab0004275404b99d6036406980cd1d1235346d190bf196a0f541ec824280234b1c000c0db1c8233ac0258ea700022cf414e8e2f1d4600440558da300aa04d42d08de080ab32ac11f80548023390406d8001167a38bc14e8ea301923aac09e81970e321bdc0088da3011607b402ac29f1cf500460c390cd02dd00060258ea701b639040648e9d0276051475580c30022061c835850f219a3cc47528ea91a9a02bc02b80008023012c75381451d56030c7208e9d0276036c06480551b4602bc0a087c522b23a8c717819719561c74115823f0e8a39ec16080111d6105160258ea701b605148bf802907720cb2055c391030e437c8aa404b809605fc71780ab1bc203c472080c923b102ae0bf8e2f028a036c67587c520e23a8c6d185a10116390474e813b055e32dc3cc83eb047e3a2475480ab1cf5012e06d8e4101923aac09e819d02823cc43e29159030e3a8c71781971b461c6438e8cab0dee1d1411a823f22be3a2473d8ea9053e012c74e82c11d610676755837d1c82012406d80c91bc202bc59e8c291c5d02be6f08eab1c8200cc09e8f8f1d3a390409e80af0339036e72080c908a211a475584710c523a9a064c0d3019a35348cd8da281870e1c0f990d51d51023e0668da3217e03346d1808f01b23a2406d8ea9019233ac1ea83d9018507ee8e1849c83e70df41c18ea706723a920f7c4f909ee0df41b440c38486030a055c1ef015507a689c86fa83b7172c97541d7807a1f4c0d3413389c204ca0e3c2851ee1071632e85a90a7e0f6c3bf922683833d5c2c141b18a8606c407541b7836226e20dac4110fae17c497941b38822182a0cac69b074e1baa0c8c6d72181063e2ac84fc831702b400d411f831626ec262811f09b22a9c55b9045156a353c40086dd031d062e0c58aa90322065455584c7154d06560c8818b155240dc2cb8aa7099a2adc77a89ba8323411455a89bb0316047c96884eb09da2aac0c88aa508222ac45538a3b0b4e00c42e682ef235e2ada0c8c18b15523ff408f418b831626ec0c880ff155506460ca8191154a3c1c5534191891606540c889bb09ae13a41fd811f0cb62ac42d3903d155a2a9c2a1871521cd06560588ab68323447c55b818d15562a9c783848b25da2a920c6c4cf258d047e559818d156e2a9c0ca8aa90cc6133408f8ab11f02200436e8190823f2acc08f89ba832b2acc4dd819389261f1a0c8d045156a063e7818a3a831b199c84789ba8317411455a4181883e1324122410f81963eca074c02f0bba03a403d810e805f177420b802e82eb0bb4102822482db131417391ae8253135c1838129032613b4071831682cb1764985415985d208620a1c4990cd202f605e8b3a8273453c25685f28073081c0f24009801200e2095c0090855049e00487be824b00242ab411d8012124208dc00906e1043e004852681f300241d940f5801209a2074c00905c5037e004852c81bb0024288402d801200b2065c00906d5031e00480c68177002405d40bd80120b22055c0090b85024600482aa81070024799405b8012016a037c0090c1901b6004835280d700243964069801202f2031c0090e1d0166004843480a3002413f404f80121c12025c0090d990106004826a803f0024348401d801219c200dc0090105005600482b2802716a4337400b8b9a099a004c00b0012004c0c840098012) (ReplayFast.packedGroup 6 0x3c141c440538bd201b40068af5049e172c02982f70bd205cc102819f0fde3bcc2d581e5029a3c240148f5b1599067e781824e80db047c7c48172801b00342f4830f02e501a63f786e501fe01a40368127033e07dc7c48b2883ef3bcc3c984cb21ce429c1d3861905ee4914258419f8b562bd45a28be50406029c1788ce480db3e2458840698fde3c5c08d402984e60c2458e834906522f2c53e85b510ba2b5403487fb0b96014c17b83530fee3f943dc81f71f3a19dc31a8eeb2222067c1078539231a2e1c5dd88f70a3a00a41fd806d07a50d4e03487fb069223bc13941f7978213dc1848b1d14fa0ca45e580690ff6172c5058405170e4a6c1d381f6833f4c3431a406984e629f41948bcb06122c7442e8ad5040a16d41a4819f0b7209b47bf8fed250219341ce855d178207942e88661029a44f450584c500d1067e1398a7d06522f2c1848b1d10ba2b54136834904e62eec80887f50e7e29f41948bcb06122c741a9805305ee0cc415d8277033d0d4e1948bcb0bae2e1a1a4c309163a0bac139432982b60c3c505430985e23db450542e18ce64862164c20705f2176435d422d8612056a0fbcbb5243e0f4a0b9c0b30ff5056e850800c816b0bb4254404180820cc2006c31f03ee003405a82c9142902d63b0800d1f52145412389c7144e27ec50489d90bb6131c03c407d942a12fc4f5407985d6193413b80b4801b145401884f1001a08b416182c500c613ac268855b02b5003628a803109d6136433984d109e21a8479882e100f205cc0ad832900fa01fc0f5800d0c0d0b86855807f24f90b2626886cb0ad218cc97b415b8a2a00c47918fa90ec20b24170815b13610b8628a8fa90ec20b24170815b13550b8627b8fa90ec20b24332800301da097c2d389ad134a107c2b042c98592047c4d189c5050a270c4df82050b560e9c91887f721fd063e25f81348267273c9688afd02662c1c0c785bb1606196c32282e1139e0d8c1a4813306a62c1a1b1c133160e0d6e264835086a7175c57c4351a5fe0f4a1a4d13d0b6a292a170c2e1031d0d1e32984990d1644c42784133939e136431e81331601031618280c4868b0bd48d7433f96124bfc4e8433982564bb219bd2b91de24bb20a5c419082e032a00dc39f0296006a077d04501dd0c9e822902683b741140ed40eda08a03b206ad04501a90c968228444864741143644317a08a1b0a188d0450a350c0e822912483ab41140ea4043a08a010a180d04511f90bfe822890a85eb411422142e3a08a3292169d045262d0b2e8228ace8593411481442c7a08a408215cd0451f610ade8228842856b411441f42b3a08a262a158d045131d0abe8228972855b41144cf42aba08a228a154d04512fd0a9e8228bf2854b41144cd42a1a08a229a14fd04511e10a768228adc853341145754291a08a2832147d04515ad0a368228b12851741145c44287a08a27fa142d04513950a0e8228bee84ff411454f427ba08a2dea13cd045175509ce8228bc884d741145a14269a08a2c7a133d04517c509968228a1884c741145954261a08a2eda12cd04517b1095e82289dc84a741145154251a08a2fe2127d04515e509368228c04849741145d04247a08a28c2122d04515ed090e8228bc2847f41145e6423ba08a2d1a119d04517f908968228bc4844741145d34221a08a2bba10fd045175d086e8228b7e84234114601420da08a2a8a105d04510e507ce8228b3e83db41145c941d9a08a2f9a0e6d04517bd072e8228bf4837741144c141a9a08a2d420d2d045157d067682289ee832f41145b2418fa08a2c120c3d04516e905fe82288ec82fb4114534417ba08a291a0bcd04514fd05de8228a7482df41144db416ba08a296a0b3d0451529057e8228a9a82af41145114145a08a2b920a0d045166100468228010827b09dc34b880310021f6436e92f0827719cc36340c190b2030209ac3a721161fdc3f7861d081d04be29c84e3256101268228a38808b01240228464825b080c39a83b70d6103ee34c8ef3210e1c92073c649220a42a203cc07901ce03ea040c4f70cba1a9203dc08100f6106a066c6190f2612c2035d129099e01ac06641238cc6133402640bf8a7214fc091403782ae02fc01b41238752047a090c12710fd046e102827722260b5417b92448187132c061411989861d7c0074107822a018a07dd0ab1e6205c2077ca1908ce28e206dc2ef13590316267842d1e8a01640af81a8817327b478389fc8167411406d8a3513b646c43f78ef3017228dc2f480c5142e02cc0a691290761031605c8a37146a276c8d887ef1de64a545058f170fee1ee42d38313139209dc17585cb136a03141828009145213dc330856081b728d400082ef136902e605c80d9a08a28d205cc0d913fa135450580310172285c326931513da13c41fd89b501b6037e177800185e2000206dc9b50b9a276c484886111ee443c51040d983b213aa05cc4d109b602e2035c63f04f6041c03540d38b6619148c986ac819f033c13240cd8cf2166a064c2770c921f62059c7fb136a169c059401d803a13aa062c20525820b52061c1b9100a3e6205cc03109d502be78186aa8157122c2678433023613a2011c0590046082c93a81cd0b2e3d1406284b4814b4b4c0da40979fca418204ac3510899007e00f8330804f009c24c801589e2106420b8014804f)))) (q (q (ReplayFast.packedGroup 6 0x2cec3298ff1192205d204bc64d01bd019e2e685e902e601640338097097e00446a7880523d202da008c64501be286c32c90b1225228944ef8011029a150c8d88277086d025e03385e902e6016432285a708a21a9c3fb80970f72037c2c186591449037e245906700d60d0c50d83cd1eb24cd205bc5e902e6122c212880510023d4c3ba86dd00ea3bdc33c835d08ea133c50890bd0621019e2f4817300b2169c24584250b9a019c0488659207a27c46a788050eea1ee42f685390a7e27a4841806b0cea27941d383f3022a044c1ae91cf110614bc2ca8580812328946a788010dba02ba033c6450b4e150c07585ed0f923bcc94b81b680b317a40b985cd0092353c40287b900b2067481e922302ad01662f481730092353c40287b90426147429c806703a9015e01185e900a60124148832700ae06742d483a307fa01640b98d4f047a048c40282530f72147429c80678bd218d407640598046014c02b819d07fa16a402482910b9a3d6c88b880504a61ee405b405780a6012414883270046015c7ad88050f6e050c129861b230e14e4818815680af0ed414886630d320adc2f481730c92353c40288031fca1edc3dc87ab258a094c02b81570b4a150c2468473010e4b84374850b07061214210840103c2019a02bc6490cb240c42e0835925b614e42a8816f23ee48ac319836f034e073c1424053804617342f4805300b2015c04880df14aa198c402880310021ee43d586dd028605cc087810b015d043e32285a720ea04bc81840df81be050c1bf40df8d72200436e80de81231314875818480af016402985a700460244503810f140a14ec02b410f8b4e40c429c805780ae037e78189aa8123016402980231eb6200436e80df206214e430d809081bf01640118f5b10021b7440287b7015e461c048cf031361016602c8a0f00a6008c2e68091144a196481885c106b2450406f8551013e04260c5805a81bf008c83a8a1b074e283c20f90310a72138c31b8a2d06ce1f7495781368123169c2e6864b012228b48c3853b0f663d243d286dd0f9a12e499785ef043a26e2048c9b923c2203c4e6405993be09dc3268a0f00a6169c34b80230b9a17a487f87f70fea1ee43d5805909c6286c20f83a7243628b44dc8861080a289430b9031205614e4958817280b3169c87f884920ea289401d89b880a701644dc80590b4e014c4f8864d00464c5450d90b113be43fc3fb87b90fde09dc00883a324e60a2438589cd029a113c516405980a6008c04880df1eb6200436e88050eea13348d881331e0e0ff488b807513aa1e141ae903700b2165c0e840df9eb6200436e84cd01ba3c0c4d6864d1ff6269a06ec16122e1024602980231eb6201440086dd0f721dd426684e301220ff488b807506ba147429c821304ba46c447782e700a21e141978333053614d205bc669068d02468d890b10265014e01185cd141e0f4c7838a0300a61314048409787fa0e8c3fb87ef0eda1dd43dc8ef3237e0f4405b807504263dbc7cc82351f7243e40ef40918b4e01bc85889d280df1934175913d0b760dfa029c02307a63c1c5019171029a05844e9864d04ee0bac14489aa80470a1c02989fb0b4e008c33c80b114024ad432680df13a243fc18987f70fea05944df87b70f721eac2628305001227e427b86610ac2107443185bb13f9008e14389f300a627ec2d3864d045a280495a866301be2744175832124d644f44df82f7098a008c31b4053812e2784084848b13e6126c240802713fa0a1c09581f700de139420c90370b1e4af4074809101ba27e419989f705ce014a037c109091627cc04b89e103ee04ac01389fd0cbe125c24d8481050e01bc1518539206e19b426284d10fc61f8450086dd1de63bdc35e82e70de1025e01389fd0212122c4f9865f092e126c2408287082204ac03792f3054614e49068f730cda0d0c4fb87e90b5a025a084c22d02122784208802713fa280432d810f035e4aec4df41af8bb21ae426284e6821f200436e81ae82130a1c01389fd0c8a043c4f98425223e02ac50089f50cb64cd43fb87f50fde1edc3d58ef30cf2037c4e8926f137e09b42f08305021227e47cc84c503f611d206fc28701be26a20fdc35d0cb6109414386450a3e174428085231e7627dc29c8630821f07dc0fd8a01050e16cc01389fd09d613142788419082e043c06589bf0bb246bc173832d05fa274442e89a883f7134427541f788a20a1c01389fd0c8a27d47fd84c50c6e19cc7be41af850e3c0c4d441658b4e1fdc3f787b91de63e6435f8a5502ca27e417b89f3001226fa084d0f723de43d40e9827d041e04220cfc9c72516276204ec4b3067602720bac47f0ca6122c83384250732020c27584f108260c6a096cb29168a132c58840bd879212b2036c06d05fd02ce32482bd035e403a015c02b03f5023e27c864e80d3126405e4053a0224154047400d801a014c059820304be3e240368175204600f40d5812d04d62cbc034864d1e0a00a4099865525a22ca2096c6990b9e097c2d5816305f20a0c88990c91e0a1d4c096827a80d3097c2e785ab1f1209ac78187f70f7217cc3f78ef300da1a6410180690f0a3e648db83e5162105d603687310e6a0b243fb8f0304d501b617782e904d50036029800d049a02cc7c48b4505da23bc3fb87b904be173c2d585f3062e05d40d591e117e2) (q (ReplayFast.packedGroup 6 0x14e405c87b31002020c3cf80c1178e3e645df40c1810203045d48813173903063ea8f5b17ed020e8188083028e02b402d40b98c9a44ca04fd02b207a40c429c80810136027c3c28b1b14ae2c3c3ea864d03d1027e815810d207a40c429c8f050356020404f85b5021a3c140d5864d04ee10f204fc081152229c453d864d04ee0a5479e87d481370bac1d6408181024bfc1234081810208b41084081844a026c1128663010208841238f8903e6035410c4081848e16ec040409d89ea3dea040c08125a20732040c2251f120c7c10887fb0136088c1d38225083e175c324866303e609dc34e815f01aa08142b18151029e02042ba87d91006353a040c22b055206ec88e808109f213ec0e586d90daa074c397871d0392066463f409b899a088a02fc263053a0c94190405585961b0201cc03901b100ae136826f00be04ac27884110c0217fc2fd804f09d602e40b482f1013e112404e809b0b1a01540158214817309bc09584f1009e17ec2ff8411022a05c422480928157105c278405f825609bc13880ab022a017a055d2ed0d69026625f8728812f05e41758a4e80ef09a4174817880e71e14174816680e330045194049845a012202eca37049a0bac13b8323132e264c9688aa117ca16d410286fb00760a240a781510fee1fbc5f887350cb22eb40dc8bfb0a2e1fec94f819480a3009c01c86450002129425f90331c9a1fdc3fa87ef0eda1eac3c98ef3062a008c00c9315109201445078fa5091618642788ee307920fec982805d25be1ff2037c22d00de27c432280270002008c26585d700e246bc1738333065e0aec17b87430902052c27840718b6a269a037c027045a00e2028c4c509d6122c31b4039946e01440008039094a01ca028c155146e025c01c848b09e100e620880b88033132c6a740018046025c038802f0b66000400c803900a2286c31b85d7062246ba028c9d50b66056c17b830d23ba270a01cc00100e200bc04b801900720b8450d403994060e8c2d986970d6e175c0c28f5b09c646bc4028d1105ce1f0410082dc803316cc00c85d7007203740b680508073175c2d98039099a0d1202fc04f09e100e62eb865b0b66274c01c82c5058601bc027813080733ecc1cb89c08033006409d8a0e803342c41d185b30c8a0ed409d89df00be27341038019029a00e200cc4270976163c2cb80190c1204ac2784019884e12ec1d7858f096e0e8c2d986450d2e0ed4272918f072a3cc400c811501d209dc0408a2c80bf109c2f0826d0156053425b84bb098a167c1d782a3257a0fec20c809909ca14e412a8395026e017c0888a2d00ee031a055c0ab13bd02ee176828881571a5c18289b9040a0bb437086a904ea1fdc27984fe812f008c88f80ab1436175c9638071005e16cc00084c501b646ba017c071000209940558291045a012401185d71eb62014017858f0b7205bc0ab84f525361e3c12b402f81761774148822d0092008c7ad88030f5620143ba88010bae0e8c19386a30cb61a641da802f0182055c27a85af0c8e1ef41008567075e459c1b780cf0c0614e404b867e819f08b402485d70d3213d47ad8801074616bc3de88030f5620143ba8fe5056a0adc1fd841907e60fdc1af80e30c8e196c2f485390c020b6c33f92cf0006079c2428217045e033a071d2bd235a14cc01a849b03d5030611680490bae44842a683fb07e60d7433b91ac81770a44116804900463d6c40287b70eea20042eb83a3064e1a8c34c825309ee186c88b83670a7a3d1c29c83fb07f2055c281852b0b72159c32c83770bc23b5c14283c31a9101c60008071033a09942de8411224e4ca41488343004602ec83a8156817708b40248f5b100a1edc7f286472656094c2ee8f410a723e140b74071800201c44f2822d0176000450d865b0822191401192b909e21314240811d036615546a740bb882201ce27184ec80e3191403980bb0b7a104401191272652030450783ab068610447b98a250b5a0ce497981b30bba14e451680710a1102ee039813b13e101ce039802301761fbc7798f5b01560f4a05dc0730176191437d89a681770b9c02882eb026501ce01185d70cb619142de84110756449c9319329219a41ac03984c50d72200436e8f7306aa162c97682e702560294199400181b2285c00089ed018210441d59127146e02ec1d888010dba40447b98a208003285c09d80bb146e03642d986970002276c0b189c904da26d4011820521fe0e8c2eb82f30fee48c451092811451000600080bb85ce241402889da816f0364024816f0cb60562052c2a31ee6029200ac6890029025e24084f080cf08140b7405986ce094a01fc0b1007e091c50a89eb1e0e28ca01fc0b100b2025c058805900ce02c405b866b017627941fe803f098a071a05dc0b1099600fc1fd9312816f02c402c85a70b9a10940b980b713ca132c8d782ef134d02de0b985a70b9a1144783882f105615fc18889d51dee1cec189800b0fee0bdc4e18a130f72002204bc6430ca619640b98097016e27944f384cb021502de0b985cd07fa3c1c50881b11359025e4f88a1b144a12fc0e0903280cf02c4124809713e101660ce80ef00ce0ff402c4067804602c40ce80ef07fa00fe0338695007e109424581c3028e194c833845103fe02ec0ba84f100c6038c6868c4111361dc41be8d0080cf008c02b80670cd6) (ReplayFast.packedGroup 6 0x95c17e802500ce095c4028fe5005e16ec06c816f0b8a42f40ab406780ce01c416688010e9e0202038c80500b216ec06c80490d3201c429c80a7004602542a1810702ae18d48188285033a081c381409580921a642dd80d90cb6200c05380c9100a01640a38265012a12ac2d180670f8102562dd80710a7208b40778095018202dc142409580560252053c0490aea1614038853909ee094c31a828502ba0b3417a407190061eac40287b9009216ec06c865b014e184433f8681027e0af424084f502ae196427b82530aea00bc33c8451056e0ad40248071033a04bc20192e0814f200c3d585bb01b2012432d86490d020aec0538253029a03ac14281430046034410480db0249050e402805905020674011929b02dd03ae02488050f6e029c12987cf005e06fc0c680d1809220143db87a900460d941b0802f10061eac22885bb01b2196c15b82b504ca05440a786d30f16192433f8681057e121a053c02f031a0344103802301b6012417c802f100a016434c822d04ca03bc1d380a70b46052c3ba873901d603541ae90530285036e0178425029a200c3d588050f72016402485bb01b2196c34c851d033a0a0413283a72486055c32492da81a3053440287b900b2008c068851d033a0a0413283a7080a05ba068c02f050a3bac1ae88030f5601242dd80d90cb6036c0ab864705b219fc0a4818d01ee188409f8023100a1dd44038059045a0adc15a826501de0e9c0a8842307e60fe41c3800501a21be436a86e70412078c0ee81a0829316ec06c88030092196c34c80c880b30164024402f809200bc02cc5d7004500be02c84a50b7608b402b802e80b3008c148814900b2008c148814906ba08b402b8265074e01247ad88050d3219dc7758111050a03540a5c157263a05ba0a4c22d052205242408049064e008c7ad8265074e138c402877524b20fca0a4c04900460a447ad826510061eac11686ef06ba0d9c12980570cee01242dd80d90cb6044429c80d50cfe191c0ab4147894a16ec017408184ee0bd416a402581020092031c063004900060008024807f17a401f406f80de0092017c02f004901460288024802b0054012402b80560092052c0a50049050e1208024827b0cdc012407b8bd201ea025c04b004904ee3ac8024804f009c012401f803e009209bc1b5004904be2bb802482571f5c01241259f660092091c125004904763168024822f1e5c0124085810a0092088d1ad0049043e15180248213096c01241078bd2075203fc5e900fd03fe367802481eb203401240eda4da0092075d2ab004903a67bf802481c74adc01240dda502009206dd09f0049013e027802481ab153401240cf8bfa0092063c5f9004903062f08024817316f401240ab8b720092054c5650049027e2f485708137106401240958c0a0092041c60b00490206015865680fb193409e40718cb21d2a031c497015500e601c8172809700ac7fa401b83fe006a019c033032100d679a83a0804b00947c48062804b009497f8062804b0094587808100fa1fec3228071004a012c252891101062e147fe8b4f006a2e5c538809b007602e203ec06300e2009402584a5010201f45d48083170a198c32682eb209208645a78acb061603d203ec025161d01c618f80638046009601280631f124bfc52b80710bae012c265807d14f6290c185809f0096020404d91af0c9a1fec82480f514c901f62eb804b074e020434b820705f2027c53d92bf1002026c30f4071863e2a72031c9b3004b01c404085b5009612940318025141200fc06a84cb0bae01f48d780c680fb0bbc0404025810216d402580950996175c0128ad309ae4c2403e40258bae012c26580810b6a02a47bb8025163502a604085b509ae4c243fd91af1eee030204ac31f25fe2f1a031c0710096020426380cf01aa0c7c578830b1eee2d04176806301ea24a45bc406381020bb4102804b08a20e9c326930300c62de406d85d317ee141404082ed23ea479431a910b0852025429c82770151036e2c4808081ab271c8508a32819f012c26380810b6a175c331811680fb1fec17791ae80e3033c04085b500960e9c25285bb0ff6035450484c70cbe08b451985790ca213d4038807c81ab02043fd86450096129418f808301aa2f1c20f865f01b63fec03140db8406176c02583a701021a5c04e827505be09dc5a040d58ff602042da82ef24f1033e02583a7094a020434b92ff016200fc5198035143e4c744028019018f1fec034c66b00d1030604d8080813f020404f81fc80c72de401a8bec8097018c06080ff0102133c02585bb01ba28cc3fd89d9018a0bac0cf40c180c64bfc50a406380c603047c48a14818308b40408b2705d62ecc3268be101821fbc779868e8183020480886a917a216cc01a8b6080e300d450f4063a5a242c402580810b761fec03880630a26200436e809b0102191405cc0810d52162c04fc0352119018e519804b89a22bfa01ac035207a3c1481881f906b2141c223849909361e44031833c806b40c4025903d006a125c34640359e0a40c40fc83590ade027c01a81490211027e782903103f2041c19e40838dea02e2025d03d06ae012c04f86f501061e7c90040b9a3fe2ea204fd0311e0a0204434809f01720bbc06040b9813e3c1481888690172030616f89b2817302042da80810c9a0d5c815903d2062))) (q (q (ReplayFast.packedGroup 6 0x5e02380fd00320b9c0138001015e005c16792ff120218e403140af808e03f4028c0270099005e02386450002005c02880f28033011c07e856b004e006400484bf009b008419240198032011c07e865b004e00842d38901064a132c026825d015e14e42a190311f81006602380fd003209742f580af85ce009c0008021008e1914480832509963e1c15d832a8033011c07e85cb004e00842d38901064a006440287b90bde14e42a1890107fa002481880ae80bb022c12f8106808f011c0008f8900b9011e000804725fe00a2023c5a7008e43fc3f78ef300424a547ad8b90808f00040138a59001a0c2c2e5802116522c4409683a70c9a01b41728047248a178a0aac5c500f501de2e2807680bb03ac116805c825b08b4096414b845a0c8a06bc22d01ad05261168914828f08b41714143845a496a09fc22d058d04f6116897a826708b44a7412f845a252a091c22d10f104661168a5c822f08b41534113845a2bb2088c22d1159042e1168b20821308b45c54107845a2b62082c22d12690406116893081ff08b45d140f9845a2c5207ac22d15e903be1168bac81d708b45a240e5845a2f92071c22d1659037e11688ce81bb08b446540db845a2b7a06cc22d177103461168bda819b08b45ca40cb845a0932062c22d04890306116823e817708b411d40b9845a08ca05bc22d043d02c6116820c814f08b40ec409f845a2a8204bc22d149102561168a76812308b4544408b845a2a02040c22d152d01f6116887c80f708b45994077845a2ef203ac22d173501c61168ae680df08b45ea40698cb201a2035d10f001101a606a80f520d60442033c205040e05ea031c07705de025a02cc02103d9014e131874d04d100ee1ff803a805b014c01640579f12047a029c11301f1011e02386130c1e3d842584047a65e0b9406687ee80770e9c436401384ee192432d8699083e001c064814d0075004600881db00024bfc008823b001200840ec83a5047e107c009814d04ee16ec12686490cbe0b8c02385628027004411f80130476002412282070b7609dc01081d9083e0e9434e82a5055a16a412686490cbe447401dc4fb09f24a9c63d403189f613e463b819b1911004e000831d002200840ec80090b760934018814d1e1208fc10f803b098e071403a82330ede18d43e48012806300840ec83a500624bfc11f913f008f131c10f403b86ba0d9c775823280631e6c7d0823b041a0b8c83f4011816200c4008400b87460e940f640098012002c116821a8017000418f803b1f12002c099403b8002002418f8f89026600845b3804703260f4c20f800904ee193447c869723621fd490d8a6b16ee19a41a7803b0a9e2dba023c00106a20004004831f1f1204cc8d887f504ee2df432285a700422d9c47a88f90d2e107c32f85f70fb2161c27d92a703c9002e00482770c9a0bac298800b005e049417b91dd1581002e004806314d616ec5be802b05760b1416180cb009e03fc0418481091614e41e984bd0cbe2dbc34280dd0fd22ddc91a8b528013009c2dd80090266011c326800b05d609dc0828001157a008432d8abb25fe28f41e986fb083e015a028c65b057619f4025832b0b4e0392005c0470c9a04cc13b80210012011c0058abb147a132405d800107a605341838f088017011c175885d2516299a004c5bb0266011c175800100120144262805306b6008402388df11b62d8c5af845700162d2a004c04700a2131402985a70b960c1401081330c9a0bac99787f70fde1ee4779800907a63d6c2648b4a80a70c1406085bb005600bc93e82c3009e13a408e8109022d0146000805100422d2c09980470b762d8c3228d4f10021b748d880e302460b9c055858a80a3014c02c8b4d0cc204cc02380511f3101660298133008e049c1e98663083e297c32682771e06015e07d87ee80a70c7402981271dd60f4c835841f0cc63bac1ae85d71eb61bbc40184810f06215425140538b76011c32685d70266014c5b982eb0cc20b9489e85a30245014e09980470cb60064028d2ff07a6107c03e4047808e0002024c41f04ee192406482d70bee320a023c03f07a600840cb84c9004e04cc331817d008e05640d24047835200840cb83a70092012c02382c50586013a024c027026605f4102803f07a60a7c0bf830103e21f945578151029e13e427d8118808f16ec13d8027026605f4102803f07a600840cb841f024604742d181870c9209dc286403fa5fe000201cc4d7000100d605c83de805f00ac19840279f120002012c649008d008e8e3874905810086968800080233c8c0004007883e48740f84001845a00040128007137200bc02b903d00d2009c5124007800200944f88011000e193451b865326260fec06f8056800f00044f88011000e015a008c0510049001e011800113e200942e6803f07fa12940084001804a000401180530916109401c803f099e12dc2dd808b00423d140358433000e3da40808659237601ec1c7809f006900e6012800100a6008c89380690072012402c84cb0c4e26b202cc10b00490126012800100a640f489380231422132c04840278c4e00e2000c02f004a009c00080231e0e00ac037402f804e0004252813c804b019c02485bb01b2196c02c80250d7200bc116923f01dd019e02485bb01b2196c02c80251e9e1ae4017822d06060314077402580ce) (ReplayFast.packedGroup 6 0x3141038677083e1a7405b8007074e176c08b809d0161001e0018068800b012c00040038b76000c003827f000e00341158027000609ac102800f0002008413382b3056200442e5827909960e9c0618251024e3bac8f2802906ba0cd494a87e503e2201427d814f02a21dd436a83f907e61be4002400f8006001c2d5827e800f006401f8027004200442e58003004a001c4018431252a005c0294007804a004432d80270042000c02f80010006004401080270032009401f82b9252e20143dc865b0d32107c043800702820a3402b816b034e49cc03540078032107c0008003002200841838025007e0ae494b88010e9e20143dc87830c92004c32d869904ee032400385f700c2053c0a8800f005a0aaa007c4fb008a000c00786d70ed61d7c38684c30b62118423280230a3a07ba012c031004a200a018c03f004200440018030804b00cc000801305760afc15e86490032009401f83070022196c010800305724a5c40288010e9e00dc8858a2e806f1dd43b68027004200442e5869900061e14157822904b2059c0398043049609dc20f803b040a0274202907f20c617dc27d814f02a2003c36887690ebe1b6c1a584c301460f3a019c00100260aec183849b092e010200cc025007e004c15d8001060e004432d80210006098401b86490516439c40187ab00320a3c169910b0a7241cc5174025807e004432d800309ee00941458003004e09a401082610022172c1d390e7100a10140bc40258a7e009c00880030c36192402c828d04ee0602009c0030002004c01280370c9200ca012c0250002008400880030c6a049c29c82b9110d00de97f82428067000418380210022000c29f91f908de3e1c0de835d098a3d2c15c403185724a5a009c451004a08ac01380210022000c32482b91f0e02fc01280110042000c29c853f0c6a0abc1148259252a004c40140258022196c0138021000600fc012803100bd00960128019804e000c1348063003100c60089295100620143dc841f0992009400083070cb6009c34c8003006219240b58f87010e14e40a09031001249cc14640318006004494a880310021d3c016c2f9083e196c2648783008a1a640ac820b00910096008865b0002008434c80030542015c14e92ff0c920a3c13b84c9252a107c07d88030e7a1f8400385f701921d040a7815109f61214019817b05d20a4a00cc011251a20043a782f90f85005e17c829c8023000c0138011002e170405d82770d3a000418380cb0c9241d481886591e0a029c29c80b1028e06ac0d188690b5608140eb847d018a0304090865f083e02e40a48641016d005e00180270002005c97f80c0802f000c0008011019602ec34e8277022e487c05384f50c92197c20f87250f4e17140584003808e005c00080210006024401380e3009a1fbc78b81470236036432f87f50c8a1a5c13b85f70fee3f942e2806f222641fc102812f02661cfc3dc87350b4e1964012801901e203dc14982950fb2078c15f857d005a036c0d3854702723232016c6970002008401380170006038c13b8047009a1fd432280910fde3c5c0a3811b01b2197c83f87f70e6a04cc09791130bee169c1028fe50b8a01bc012801901ee1f642be8f0b01a21ee4090859124b900960488307011202343588227236e036c12e80d102860384090401982a61c4c38b86d50eba06b401e82fa8007011c0008027002e01343fa86450b4e1a5c97f8003023201f4091808b04ee197c20f85f70fb216fc2c384fb0d5607940a6814f02a200c436884bf0e321d8c004834d03320d64642400380024bfc0138017028e011c02687ef1e2e1fdc3dc87351fca169c001810b00ee081483f9113029a053c0a88019020e01742e786b1034e00f42f980a10a7206ac1fd817123a210fc2784019802e04140808047004e01343f785a704560bec084875b011e0652001c027002e011c000804d0fea1eac3fb87b90f6e3f9418386450b4e197c001822b0032055405f80f90cb2147491b867f258a002412e84810f0a00dc87b802c8033009c00b8147000608ac20f80470cbe01343f78f170fea1cfc32285a70d2e09dc14b907f2226158478585f7029e054417d84fb0eb61d5c39586d50e32072409e819903a631fa001c0470cbe009c00b81470006081420f80470cbe009c00b804d0fde3c5c3fa873f0c8a169c34b8277052e41fc88985610bee05340a7815109f615f4012811100310096023865f004e005c02687f50c8a1a5c2fb87830e7e1fdc3dc87350b4e1ac412f81a7014202cc2f9854702e20434149867d057e118c0324003804e005c0a38047000201343fa87ab0fee1ee439a8fe50c8a169c06e80df02aa035c02b80030b9e1ac40d3807f0be6009405083fb017a016c0818008809b051c07e40198c2a0bea00bc0170fde3bcc0269295008e196c87380190a7e14e400080510c6a4bfc5c140518002005c3f780471de6013432d90e7252a014494692ff1585014600b87ef1de6013494a80470cb6439c013833e809b005c3f78ef3004e000401092ff0d0e169c02380510002008497f804d002e1fbc779929702c61bca026c047003214fc29c80170fde3bcc010863517623d6c5c64019808e005c3f78ef3252e13143fa87ab0fee1ee432d85cb0c8a169c9584017804e011c32280fd00320bb400b85390a86013499a855f0011)) (q (ReplayFast.packedGroup 5 0x2b343308158800f000c00281ff009e00ac08784f100360044004800d01aa00840098481004e0aec29c8007028e003c06680ef01fe12fc32e80d28023000c0568034801f000c29c8013000a0aec0ff8027009e13c4240839f0042003406a80ab01d200ac04285c7000e052c00784ed098a00440488081012e01e400081290115004600185390026001415d81ff004e013c2788481073e008400680d5015603a401580850b8e001c0a5800f04ee004406d80f50226197405a4011800614e40098005057607fc02784f10902008400680d5000e052c276801101ca0344384803901b10046001800503fe013c278839f0056001c27684c5026a12fc0528008801f001c09f80eb023203e4071811f0f0a19742da83a7040613dc31d400d80060084009800503fe013c278839f09da1314013802b0a7204ec09b854b0b46002408e800f000e051c00a800d0022005c245810a802f001c29c86b30122007c04b4011800e01bc03884bf0021003e001800503fe013c00984f10a960474015839f026e002409d85a3004213b42628027002e003c355801d150a01b413f8a59148a007e25f8236801f000c009800503fe009c02784ed098a13c41cf8021005604ec2d181370012152c08e8017057614e400f82e90d6607d40a2800f15c5007e001800503fe00ac02784f1073e04dc00480210026009c29c801d16522cbc04c826a803b000c009800503fe009c02784ed098a13c41cf8021005604ec2d181370012152c08e80170bae0d0200bc0050576004c29c8019002e0a345888901001d005e0098539002e1acc32d8b98803305dc5368a4d147e29cc25f8318802f14e417482190d662b1a00ac539012a03e43598074800b000c002401380060054095862f0152007c989809b018e033c0278093003a00040c1811502e1003601385bb001a01b41929311028d003632680270b76004c0068b230caa01ea006c0030b76005c0378bd3001a0c4c15d812515b5005e32680228027000c326801700261acc17b802f05760064011c13120910066048800d1509004e13b864d17d2004c04886630af5004e32a80130cbe027a00bc64d002e195425f87290231005e0718b2914a213c4331848101cd004e20f84bf0fbd004603a81350d55003e32282d105b61f8c2b99132801b19141188ef6800f001c2dd80ca800f00fc0608021014e107c01380bb04ee1a7432f8649000e02e427b921b0c461dcc3c380b7074e131c2e9836707e64c6422f40078006192401f80c10cbe0084053841f004e02ec13b869d000e03b429c80d5022e13d439287a7215202c2003c03f0182197c01380bb0c920084053827703a6) (ReplayFast.packedGroup 3 0x1000600ac0258003000a0b14161804f0105001600282c5000600ac00281ff009e043c009802709e213b4240839f00361314010800d0156035404280e90b8e00440048007001616cc2db801504fe05ec0b58661003242dc3ed400b827e004c29c800f0016005427b8661003a00643f480170f82019c146401d84fe09ac0ac824e8033001415d85390c921a1200bc6610fd21f843db92311de61f3c03380550472047a00ac07304a21e140c48298801f001415d80130a72193400782db002a2f5c574818f15250056330864d00da44f2007c013003224048d78b11173e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24533 : (runProg 6 (evenMask 217) (s24533,get4 s24533 0) p24533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h48 h64 h78 h80 h86 h90 h91 h96 h103 h106 h112 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24533 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z5011 u15 15) u103 103),Z1023,Z1023⟩,⟨Z2040,Z5870,Z2040,Z2040⟩,⟨Z2904,(R Z7200 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z173 68),Z4200,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R Z5164 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z6310 u80 80),Z2242,Z2242⟩,⟨(R Z3074 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4522 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1582 96),Z5528,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6652 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3415⟩,⟨⟨Z746,Z4714,Z746,Z746⟩,⟨(R u4 Z1831 4),(R Z5719 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),(R Z6934 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4076 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1090,(R Z5044 u15 15),Z1090,Z1090⟩,⟨(R u57 Z2097 57),Z6018,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2928 57),Z7281,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z228,Z4244,Z228,Z228⟩,⟨(R u91 Z1377 91),(R Z5191 u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 Z2285 112),Z6378,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7722 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4592,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1599,Z5558,Z1599,Z1599⟩,⟨Z2623,Z6742,Z2623,Z2623⟩,Z3473⟩,⟨⟨Z833,Z4732,Z833,Z833⟩,⟨Z1871,(R Z5745 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6999,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3749⟩⟩,⟨⟨⟨Z88,(R Z4114 u15 15),Z88,Z88⟩,⟨Z1151,(R Z5067 u86 86),Z1151,Z1151⟩,⟨(R u106 Z2178 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2945 121),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z329 u103 103),Z4408,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5257,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6471,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3237,Z7801,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z574 68),Z4636,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1706,Z5583,Z1706,Z1706⟩,⟨Z2674,Z6812,Z2674,Z2674⟩,Z3568⟩,⟨⟨(R Z938 u27 27),(R Z4928 u15 15),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1937,Z5808,Z1937,Z1937⟩,⟨(R u117 Z2785 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4166 u86 86),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1189,(R Z5129 u86 86),Z1189,Z1189⟩,⟨Z2212,Z6186,Z2212,Z2212⟩,⟨(R u57 Z3010 57),Z7533,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4490,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1497,Z5298,Z1497,Z1497⟩,⟨Z2446,Z6558,Z2446,Z2446⟩,⟨Z3341,(R (R Z7842 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z635 78),Z4688,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1771,Z5683,Z1771,Z1771⟩,⟨Z2707,(R (R Z6877 u64 64) u128 128),Z2707,Z2707⟩,Z3620⟩,⟨⟨(R u4 Z982 4),(R (R Z4991 u15 15) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1975 u110 110),Z5834,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2836 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3898 u15 15),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1041 53),(R Z5025 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2053,Z5958,Z2053,Z2053⟩,⟨(R Z2909 u128 128),(R Z7211 u110 110),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4212 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u26 Z1300 26),(R Z5171 u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z6333 u80 80) u110 110),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3098,(R (R Z7651 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z431 65),(R Z4533 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5533 u103 103),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2581,Z6682,Z2581,Z2581⟩,Z3424⟩,⟨⟨Z750,Z4720,Z750,Z750⟩,⟨(R u4 Z1837 4),(R Z5723 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4088 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R Z5048 u15 15),Z1101,Z1101⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6034,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2932 121),(R (R Z7291 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4248,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u91 Z1384 91),Z5226,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2302,Z6402,Z2302,Z2302⟩,⟨(R Z3180 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u91 Z538 91),Z4610,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u96 Z1643 96),Z5563,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2649,(R (R Z6763 u64 64) u128 128),Z2649,Z2649⟩,Z3500⟩,⟨⟨Z859,(R (R (R Z4910 u15 15) u86 86) u103 103),Z859,Z859⟩,⟨(R u117 Z1903 117),(R Z5749 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),Z7010,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4119 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,(R Z5072 u86 86),Z1163,Z1163⟩,⟨(R (R u106 Z2185 106) u110 110),Z6118,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 (R u26 Z2950 26) 57),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨Z334,Z4416,Z334,Z334⟩,⟨(R u96 Z1438 96),(R Z5263 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2413,(R (R Z6490 u64 64) u128 128),Z2413,Z2413⟩,⟨(R Z3259 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4644,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1735,(R Z5654 u103 103),Z1735,Z1735⟩,⟨Z2684,Z6833,Z2684,Z2684⟩,Z3586⟩,⟨⟨(R Z943 u27 27),(R Z4934 u15 15),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1943,Z5814,Z1943,Z1943⟩,⟨(R u53 Z2807 53),(R Z7080 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4174 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1213 96),(R Z5136 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2222,Z6214,Z2222,Z2222⟩,⟨(R u121 Z3027 121),Z7550,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4502,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u26 Z1505 26),Z5304,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R (R Z6567 u64 64) u128 128),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,⟨Z3355,(R (R Z7852 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z684 78),Z4696,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨Z2714,(R Z6886 u80 80),Z2714,Z2714⟩,Z3641⟩,⟨⟨(R u4 Z989 4),(R Z4997 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1982,Z5856,Z1982,Z1982⟩,⟨Z2859,Z7152,Z2859,Z2859⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3966,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R Z5030 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u112 Z2070 112),Z5978,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2916 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4224,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u26 Z1310 26),(R Z5183 u86 86),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u112 Z2273 112),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3102,(R (R Z7672 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u106 Z470 106),(R Z4539 u103 103),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1590 91),(R Z5539 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2600,(R (R Z6705 u64 64) u128 128),Z2600,Z2600⟩,Z3441⟩,⟨⟨(R Z755 u80 80),Z4724,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u68 Z1853 68),(R Z5729 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z6965,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4092 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,(R Z5052 u15 15),Z1134,Z1134⟩,⟨(R u121 Z2125 121),Z6058,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z281,(R Z4380 u103 103),Z281,Z281⟩,⟨(R u91 Z1389 91),Z5231,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2321,Z6426,Z2321,Z2321⟩,⟨(R Z3206 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4617,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5575,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2661,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2661,Z2661⟩,Z3527⟩,⟨⟨(R u26 Z882 26),(R (R Z4916 u15 15) u86 86),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u117 Z1917 117),Z5791,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4134 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1176,(R Z5107 u86 86),Z1176,Z1176⟩,⟨Z2189,Z6145,Z2189,Z2189⟩,⟨(R u121 Z2974 121),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4420,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1469,Z5277,Z1469,Z1469⟩,⟨(R u112 Z2430 112),Z6509,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3317,Z7821,Z3317,Z3317⟩⟩,⟨⟨Z619,Z4648,Z619,Z619⟩,⟨(R u106 Z1743 106),(R Z5661 u103 103),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2695,(R (R Z6855 u64 64) u128 128),Z2695,Z2695⟩,Z3593⟩,⟨⟨(R u91 Z958 91),(R (R Z4968 u15 15) u103 103),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1948,Z5824,Z1948,Z1948⟩,⟨(R u53 Z2817 53),(R Z7091 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4180 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1228 96),(R (R Z5144 u86 86) u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2233,Z6250,Z2233,Z2233⟩,⟨(R u121 Z3037 121),(R Z7561 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4507,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5309,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R Z6597 u64 64) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩,Z3373⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4702,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R Z1814 u103 103),Z5698,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2718,(R Z6902 u80 80),Z2718,Z2718⟩,Z3682⟩,⟨⟨(R u68 Z1004 68),(R Z5001 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1995,Z5861,Z1995,Z1995⟩,⟨Z2882,(R (R Z7162 u64 64) u128 128),Z2882,Z2882⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4052 u15 15) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1078,(R Z5034 u15 15),Z1078,Z1078⟩,⟨(R u112 Z2076 112),Z5994,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2921 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4236,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1370 91),(R Z5187 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6362,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7686 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4548 u103 103),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1594,Z5554,Z1594,Z1594⟩,⟨Z2609,Z6725,Z2609,Z2609⟩,Z3469⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z4728,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1860 68),(R Z5740 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z6980,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4106 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1140,(R Z5056 u15 15),Z1140,Z1140⟩,⟨(R u106 Z2166 106),Z6078,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2940 121),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4392,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1393 91),Z5249,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2345 u110 110),Z6450,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3232 u64 64),(R (R Z7790 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4626,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R Z6802 u110 110),Z2666,Z2666⟩,Z3540⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4920 u15 15) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1929,Z5795,Z1929,Z1929⟩,⟨(R u117 Z2780 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4154 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1180,(R Z5112 u86 86),Z1180,Z1180⟩,⟨Z2198,(R (R Z6166 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7521 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4480,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1476,Z5284,Z1476,Z1476⟩,⟨(R u112 Z2437 112),(R (R Z6530 u64 64) u128 128),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3325,(R (R Z7831 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z628 78),Z4682,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u106 Z1755 106),Z5677,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2703,Z6867,Z2703,Z2703⟩,Z3608⟩,⟨⟨(R u4 Z973 4),(R Z4975 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,Z5830,Z1966,Z1966⟩,⟨(R u53 Z2821 53),Z7112,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4185 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5159 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2238,Z6286,Z2238,Z2238⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7587 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4511,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1568,(R Z5521 u103 103),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6630,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3385⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4706,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u4 Z1822 4),Z5704,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z6910,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3689⟩,⟨⟨(R u68 Z1012 68),(R (R Z5007 u15 15) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2003,Z5866,Z2003,Z2003⟩,⟨Z2891,Z7177,Z2891,Z2891⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R Z5021 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2042,Z5871,Z2042,Z2042⟩,⟨(R Z2906 u128 128),(R (R (R Z7201 u64 64) u80 80) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z174 68),Z4206,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u26 Z1290 26),(R Z5166 u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2250,(R Z6313 u80 80),Z2250,Z2250⟩,⟨(R Z3075 u64 64),(R (R Z7631 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4524 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1583 96),Z5529,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6654,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3417⟩,⟨⟨Z747,Z4715,Z747,Z747⟩,⟨(R u4 Z1833 4),(R Z5720 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R Z6935 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4078 u15 15) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,(R Z5045 u15 15),Z1093,Z1093⟩,⟨(R u57 Z2100 57),Z6022,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2929 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z244,Z4245,Z244,Z244⟩,⟨(R u91 Z1378 91),(R Z5192 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 Z2287 112),Z6382,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7740 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4598,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u96 Z1633 96),Z5560,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2634,(R Z6749 u80 80),Z2634,Z2634⟩,Z3475⟩,⟨⟨(R u65 Z840 65),(R (R Z4904 u15 15) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),(R Z5746 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R (R Z7000 u64 64) u128 128),Z2753,Z2753⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4115 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1158,(R Z5069 u86 86),Z1158,Z1158⟩,⟨(R u106 Z2182 106),Z6102,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,(R (R (R Z7473 u64 64) u80 80) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z330 u103 103),Z4410,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5259 u103 103),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6474,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3256,(R (R Z7802 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z580 68),Z4638,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1712,Z5584,Z1712,Z1712⟩,⟨Z2677,Z6821,Z2677,Z2677⟩,Z3570⟩,⟨⟨Z940,(R Z4929 u15 15),Z940,Z940⟩,⟨Z1938,Z5809,Z1938,Z1938⟩,⟨(R u117 Z2787 117),(R Z7071 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4169 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1203 u32 32),(R Z5132 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2213,Z6194,Z2213,Z2213⟩,⟨(R u57 Z3011 57),Z7540,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4494,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1498,Z5300,Z1498,Z1498⟩,⟨(R Z2453 u103 103),Z6562,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3351,(R (R (R Z7845 u64 64) u110 110) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z641,Z4690,Z641,Z641⟩,⟨Z1776,Z5684,Z1776,Z1776⟩,⟨Z2709,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2709,Z2709⟩,Z3632⟩,⟨⟨(R u4 Z984 4),(R Z4993 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1976 u110 110),Z5835,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2843 117),Z7139,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3906,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),(R Z5026 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2055 u48 48),Z5962,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2910 u128 128),Z7213,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z186 1),Z4218,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u26 Z1302 26),(R Z5179 u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6342 u80 80),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3099 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z436,(R Z4534 u103 103),Z436,Z436⟩,⟨(R u96 Z1587 96),(R Z5534 u103 103),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2582,(R (R Z6686 u64 64) u128 128),Z2582,Z2582⟩,Z3425⟩,⟨⟨(R Z752 u80 80),Z4721,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u4 Z1838 4),(R Z5724 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z6953,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4089 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,(R Z5049 u15 15),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6046,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2933 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4250,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u91 Z1386 91),Z5227,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2313,Z6410,Z2313,Z2313⟩,⟨(R Z3181 u64 64),(R (R Z7762 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z541,Z4612,Z541,Z541⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5564,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2658,(R Z6782 u80 80),Z2658,Z2658⟩,Z3501⟩,⟨⟨Z864,(R (R Z4912 u15 15) u86 86),Z864,Z864⟩,⟨(R u117 Z1905 117),(R Z5750 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2757 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4120 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,(R Z5103 u86 86),Z1165,Z1165⟩,⟨(R u106 Z2186 106),Z6126,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2951 57),(R (R Z7484 u80 80) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4417,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1439 96),(R Z5264 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2415,(R (R Z6492 u64 64) u128 128),Z2415,Z2415⟩,⟨(R Z3260 u128 128),(R (R (R Z7814 u64 64) u110 110) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4645,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1736 u42 42),(R Z5655 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2690,Z6837,Z2690,Z2690⟩,Z3587⟩,⟨⟨(R u91 Z952 91),(R Z4935 u15 15),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1944,Z5815,Z1944,Z1944⟩,⟨(R u53 Z2808 53),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4176 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1216 96),(R Z5137 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2224,Z6226,Z2224,Z2224⟩,⟨(R u121 Z3028 121),(R (R Z7551 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4504,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u26 Z1507 26),Z5305,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R Z6568 u64 64) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z3357⟩,⟨⟨(R u78 Z686 78),Z4698,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1789,Z5694,Z1789,Z1789⟩,⟨Z2715,Z6895,Z2715,Z2715⟩,Z3651⟩,⟨⟨(R u4 Z990 4),(R Z4998 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,Z5857,Z1984,Z1984⟩,⟨Z2878,Z7156,Z2878,Z2878⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R Z5031 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u112 Z2071 112),Z5982,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2917 57),Z7242,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4230,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u26 Z1311 26),(R Z5184 u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u112 Z2274 112),Z6350,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3103 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4540 u103 103),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1591 91),(R Z5540 u103 103),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2605,(R (R Z6706 u64 64) u128 128),Z2605,Z2605⟩,Z3445⟩,⟨⟨(R Z756 u80 80),Z4725,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u68 Z1854 68),(R Z5730 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z6969,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4098 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R Z5053 u15 15),Z1135,Z1135⟩,⟨(R u121 Z2126 121),Z6062,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z7386,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z291,Z4386,Z291,Z291⟩,⟨(R u91 Z1390 91),Z5232,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,Z6430,Z2336,Z2336⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7775 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4618,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5576,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2662,Z6796,Z2662,Z2662⟩,Z3530⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4917 u15 15) u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1919 u103 103),Z5792,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2761 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4142 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1177,(R Z5109 u86 86),Z1177,Z1177⟩,⟨Z2191,Z6146,Z2191,Z2191⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7500 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4470 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1471,Z5281,Z1471,Z1471⟩,⟨(R u112 Z2431 112),Z6510,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3319,(R (R Z7822 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4674,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1744,(R Z5662 u103 103),Z1744,Z1744⟩,⟨Z2697,Z6857,Z2697,Z2697⟩,Z3594⟩,⟨⟨(R u91 Z961 91),(R Z4970 u15 15),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1949,Z5825,Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z7093,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4181 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1231 u86 86),(R (R Z5145 u86 86) u103 103),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2235,Z6266,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7565 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4508,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u78 Z1536 78),Z5310,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2507,Z6606,Z2507,Z2507⟩,Z3375⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4703,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1815,Z5699,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6903,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3683⟩,⟨⟨(R u68 Z1006 68),(R (R Z5003 u15 15) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1998,Z5862,Z1998,Z1998⟩,⟨(R Z2883 u64 64),(R (R Z7171 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4056 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1081,(R Z5035 u15 15),Z1081,Z1081⟩,⟨(R Z2079 u103 103),Z6002,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2922 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4238,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1372 91),(R Z5188 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6370,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7687 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4550 u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1595,Z5555,Z1595,Z1595⟩,⟨Z2610,(R (R Z6730 u64 64) u128 128),Z2610,Z2610⟩,Z3470⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z4729,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1862 68),(R Z5742 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4108 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1141,(R Z5059 u86 86),Z1141,Z1141⟩,⟨(R u106 Z2171 106),Z6082,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2942 121),(R Z7428 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z310,Z4398,Z310,Z310⟩,⟨Z1394,Z5250,Z1394,Z1394⟩,⟨(R Z2346 u110 110),Z6466,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3233 u64 64),(R (R (R Z7793 u64 64) u110 110) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4629,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1692 65),Z5580,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z6803,Z2667,Z2667⟩,Z3550⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4923 u15 15),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1931,Z5804,Z1931,Z1931⟩,⟨(R u117 Z2781 117),(R Z7038 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4156 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1181,(R Z5113 u86 86),Z1181,Z1181⟩,⟨Z2204,Z6170,Z2204,Z2204⟩,⟨(R u57 Z3000 57),Z7523,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4481,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1485,Z5286,Z1485,Z1485⟩,⟨Z2439,Z6542,Z2439,Z2439⟩,⟨Z3327,(R (R Z7832 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z629 78),Z4683,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1761,Z5678,Z1761,Z1761⟩,⟨Z2704,(R (R Z6868 u64 64) u128 128),Z2704,Z2704⟩,Z3609⟩,⟨⟨(R u4 Z976 4),(R Z4976 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1971 u110 110),Z5831,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2822 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4186 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5161 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2239,(R (R Z6289 u64 64) u128 128),Z2239,Z2239⟩,⟨Z3052,(R (R Z7596 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z418 65),Z4512,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5523,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6634,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3390⟩,⟨⟨Z742,Z4707,Z742,Z742⟩,⟨(R u4 Z1825 4),Z5705,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6911,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3690⟩,⟨⟨(R u68 Z1013 68),(R (R Z5008 u15 15) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,Z5867,Z2030,Z2030⟩,⟨Z2895,(R Z7191 u80 80),Z2895,Z2895⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),(R Z5023 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2046,Z5872,Z2046,Z2046⟩,⟨(R Z2907 u128 128),Z7204,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z175,Z4208,Z175,Z175⟩,⟨(R u26 Z1296 26),(R Z5169 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2252,(R Z6317 u80 80),Z2252,Z2252⟩,⟨Z3076,(R (R Z7632 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z428 65),(R Z4530 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5530,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2560,Z6666,Z2560,Z2560⟩,Z3420⟩,⟨⟨Z748,Z4716,Z748,Z748⟩,⟨(R u4 Z1834 4),(R Z5721 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R Z6940 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4080 u15 15) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R Z5046 u15 15),Z1098,Z1098⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6026 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2930 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4246,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1379 91),Z5223,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2295,Z6394,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7747 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z532,Z4606,Z532,Z532⟩,⟨(R u96 Z1634 96),Z5561,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2635,Z6750,Z2635,Z2635⟩,Z3486⟩,⟨⟨(R u65 Z843 65),(R (R Z4907 u15 15) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1879 53),(R Z5747 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z7007,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4116 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1160,(R Z5070 u86 86),Z1160,Z1160⟩,⟨(R (R u106 Z2183 106) u110 110),Z6106,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2947 57),(R Z7477 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z332 u103 103),Z4412,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5260 u103 103),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨Z3257,Z7806,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z581 68),Z4640,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1724,Z5585,Z1724,Z1724⟩,⟨Z2679,Z6823,Z2679,Z2679⟩,Z3583⟩,⟨⟨(R Z941 u27 27),(R Z4932 u15 15),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1939,Z5812,Z1939,Z1939⟩,⟨(R Z2805 u86 86),(R Z7076 u80 80),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4170 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1205,(R Z5134 u86 86),Z1205,Z1205⟩,⟨Z2215,Z6206,Z2215,Z2215⟩,⟨(R u57 Z3013 57),(R Z7542 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4496,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1499,Z5301,Z1499,Z1499⟩,⟨(R u112 Z2485 112),(R (R Z6565 u64 64) u128 128),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3352,(R (R Z7847 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z651,Z4692,Z651,Z651⟩,⟨Z1777,Z5685,Z1777,Z1777⟩,⟨Z2710,(R (R Z6882 u64 64) u128 128),Z2710,Z2710⟩,Z3633⟩,⟨⟨(R u4 Z986 4),(R Z4994 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1979,Z5836,Z1979,Z1979⟩,⟨(R u117 Z2845 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3907,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R Z5027 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2056 u48 48),Z5966,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2911 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z193 1),Z4220,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u26 Z1305 26),(R Z5181 u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u106 Z2271 106),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3100 u128 128),Z7661,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z440,(R Z4536 u103 103),Z440,Z440⟩,⟨(R u96 Z1588 96),(R Z5537 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2585,(R (R Z6688 u64 64) u128 128),Z2585,Z2585⟩,Z3427⟩,⟨⟨(R Z753 u80 80),Z4722,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u68 Z1848 68),(R Z5727 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z6957,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4090 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1130,(R Z5050 u15 15),Z1130,Z1130⟩,⟨(R u121 Z2121 121),Z6050,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4251,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u91 Z1387 91),Z5229,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2316,Z6422,Z2316,Z2316⟩,⟨Z3183,(R (R (R Z7765 u64 64) u110 110) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z548 4),Z4614,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5565,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2659,(R Z6787 u80 80),Z2659,Z2659⟩,Z3503⟩,⟨⟨(R u26 Z869 26),(R (R Z4913 u15 15) u86 86),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u117 Z1907 117),(R Z5751 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),Z7020,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4122 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1169,(R (R Z5104 u86 86) u103 103),Z1169,Z1169⟩,⟨(R (R u106 Z2187 106) u110 110),Z6130,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 (R u26 Z2953 26) 57),(R (R (R (R Z7485 u64 64) u80 80) u110 110) u128 128),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4418,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1447,(R Z5265 u103 103),Z1447,Z1447⟩,⟨Z2418,Z6494,Z2418,Z2418⟩,⟨(R Z3261 u128 128),(R (R Z7816 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z599,Z4646,Z599,Z599⟩,⟨(R Z1737 u42 42),(R Z5658 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2693,(R (R Z6847 u64 64) u128 128),Z2693,Z2693⟩,Z3589⟩,⟨⟨(R u91 Z954 91),(R Z4936 u15 15),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1945,Z5816,Z1945,Z1945⟩,⟨(R u53 Z2809 53),Z7084,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4178 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1217 96),(R (R Z5140 u86 86) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2228,Z6238,Z2228,Z2228⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7553 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z387,Z4505,Z387,Z387⟩,⟨Z1509,Z5306,Z1509,Z1509⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),Z6577,(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩,Z3359⟩,⟨⟨(R u78 Z695 78),Z4700,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1805,Z5695,Z1805,Z1805⟩,⟨Z2716,Z6899,Z2716,Z2716⟩,Z3675⟩,⟨⟨(R u68 Z999 68),(R Z4999 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1986,Z5859,Z1986,Z1986⟩,⟨(R Z2880 u64 64),(R (R Z7157 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R Z5032 u15 15),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2072,Z5986,Z2072,Z2072⟩,⟨(R u57 Z2918 57),(R Z7244 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4233,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u26 Z1313 26),(R Z5185 u86 86),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u112 Z2275 112),Z6354,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3104 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4542 u103 103),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1592 91),(R Z5541 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2607,(R (R Z6710 u64 64) u128 128),Z2607,Z2607⟩,Z3446⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4726,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1857 68),(R Z5731 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4100 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,(R Z5054 u15 15),Z1137,Z1137⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z297,Z4388,Z297,Z297⟩,⟨(R u91 Z1391 91),Z5233,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2342 u110 110),Z6442,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3209 u110 110),(R (R Z7781 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z557 4),Z4619,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1659,Z5577,Z1659,Z1659⟩,⟨Z2663,Z6798,Z2663,Z2663⟩,Z3531⟩,⟨⟨(R Z913 u86 86),(R (R Z4918 u15 15) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1924,Z5793,Z1924,Z1924⟩,⟨(R u53 Z2762 53),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4146 u86 86) u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1178,(R Z5110 u86 86),Z1178,Z1178⟩,⟨Z2193,Z6158,Z2193,Z2193⟩,⟨(R u121 Z2977 121),Z7506,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4472 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1472,Z5282,Z1472,Z1472⟩,⟨(R u112 Z2433 112),Z6514,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3321,(R (R Z7826 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z626 78),Z4676,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u106 Z1749 106),Z5672,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2698,Z6861,Z2698,Z2698⟩,Z3596⟩,⟨⟨Z966,(R Z4971 u15 15),Z966,Z966⟩,⟨Z1954,Z5827,Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4182 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1235,(R (R Z5146 u86 86) u103 103),Z1235,Z1235⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨(R u121 Z3039 121),(R (R Z7566 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4509,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5311,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6622,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3376⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4704,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R Z1816 u103 103),Z5700,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2722 53),Z6904,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3684⟩,⟨⟨(R u68 Z1008 68),(R (R Z5004 u15 15) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2000,Z5864,Z2000,Z2000⟩,⟨(R Z2884 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4068 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1087,(R Z5042 u15 15),Z1087,Z1087⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4240,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1373 91),(R Z5189 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2282 106),Z6374,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7696 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4552 u103 103),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1596 91),Z5556,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2611,(R Z6733 u80 80),Z2611,Z2611⟩,Z3471⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4730,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u68 Z1863 68),(R Z5743 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),Z6990,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4112 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1143,(R Z5061 u86 86),Z1143,Z1143⟩,⟨(R u106 Z2176 106),Z6094,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2943 121),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z315,Z4404,Z315,Z315⟩,⟨(R u26 Z1409 26),Z5255,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2347,Z6469,Z2347,Z2347⟩,⟨(R Z3234 u64 64),(R (R Z7796 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4632,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),Z5581,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z6804,Z2668,Z2668⟩,Z3563⟩,⟨⟨Z917,(R Z4925 u15 15),Z917,Z917⟩,⟨Z1933,Z5806,Z1933,Z1933⟩,⟨(R u117 Z2782 117),Z7042,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4158 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1182,(R Z5114 u86 86),Z1182,Z1182⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,⟨(R u57 Z3001 57),(R Z7527 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4482,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1495,Z5290,Z1495,Z1495⟩,⟨Z2440,Z6546,Z2440,Z2440⟩,⟨Z3331,(R (R (R Z7839 u64 64) u110 110) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z632 78),Z4684,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1765,Z5679,Z1765,Z1765⟩,⟨Z2705,Z6872,Z2705,Z2705⟩,Z3611⟩,⟨⟨(R u4 Z978 4),(R Z4977 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1972 u110 110),Z5832,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2833 117),Z7126,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4187 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5162 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2240,(R (R Z6290 u64 64) u128 128),Z2240,Z2240⟩,⟨Z3072,(R (R Z7617 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z421 65),(R Z4518 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5524,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3412⟩,⟨⟨Z743,Z4708,Z743,Z743⟩,⟨(R u4 Z1827 4),Z5706,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3691⟩,⟨⟨(R u68 Z1015 68),(R (R Z5009 u15 15) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2033,Z5868,Z2033,Z2033⟩,⟨Z2897,(R Z7196 u80 80),Z2897,Z2897⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R Z5024 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2052 u48 48),Z5954,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2908,Z7209,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z176 1),(R Z4210 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u26 Z1299 26),(R Z5170 u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6326 u80 80),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3088,(R (R Z7642 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z430 65),(R Z4532 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5531,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2576,(R (R Z6670 u64 64) u128 128),Z2576,Z2576⟩,Z3422⟩,⟨⟨Z749,Z4718,Z749,Z749⟩,⟨(R u4 Z1836 4),(R Z5722 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R Z6944 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4086 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R Z5047 u15 15),Z1100,Z1100⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6030,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2931 121),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4247,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1381 91),(R Z5224 u103 103),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2299,(R (R Z6398 u64 64) u128 128),Z2299,Z2299⟩,⟨(R Z3179 u64 64),(R (R Z7753 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4608,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1637 96),Z5562,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2639,Z6753,Z2639,Z2639⟩,Z3498⟩,⟨⟨(R u65 Z845 65),(R (R Z4909 u15 15) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),(R Z5748 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4118 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R Z5071 u86 86),Z1161,Z1161⟩,⟨(R (R u106 Z2184 106) u110 110),Z6114,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2948 57),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z333 u103 103),Z4414,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5262 u103 103),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2412,(R (R Z6489 u64 64) u128 128),Z2412,Z2412⟩,⟨(R Z3258 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4642,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1734 u42 42),Z5586,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2683,(R (R Z6828 u64 64) u128 128),Z2683,Z2683⟩,Z3585⟩,⟨⟨(R Z942 u27 27),(R Z4933 u15 15),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1942,Z5813,Z1942,Z1942⟩,⟨Z2806,(R (R Z7078 u80 80) u110 110),Z2806,Z2806⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4172 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),(R Z5135 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2220,Z6210,Z2220,Z2220⟩,⟨(R u121 Z3026 121),Z7543,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4498,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1500,Z5302,Z1500,Z1500⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R Z6566 u64 64) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,⟨Z3353,(R (R Z7848 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z683 78),Z4694,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1782,Z5686,Z1782,Z1782⟩,⟨Z2713,(R (R Z6883 u64 64) u128 128),Z2713,Z2713⟩,Z3635⟩,⟨⟨(R u4 Z987 4),(R Z4996 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1981,Z5837,Z1981,Z1981⟩,⟨(R u117 Z2847 117),Z7146,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3954,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1065 117),(R Z5028 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u112 Z2067 112),Z5974,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2914 57),Z7227,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4222,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u26 Z1308 26),(R Z5182 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u106 Z2272 106),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3101 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4538 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1589 96),(R Z5538 u103 103),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2598,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2598,Z2598⟩,Z3430⟩,⟨⟨(R Z754 u80 80),Z4723,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u68 Z1851 68),(R Z5728 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3729⟩⟩,⟨⟨⟨Z35,(R Z4091 u15 15),Z35,Z35⟩,⟨Z1132,(R Z5051 u15 15),Z1132,Z1132⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4376,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u91 Z1388 91),Z5230,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2320,Z6425,Z2320,Z2320⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7767 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4616,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5574,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2660,(R Z6791 u80 80),Z2660,Z2660⟩,Z3505⟩,⟨⟨(R u26 Z875 26),(R (R Z4915 u15 15) u86 86),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u117 Z1914 117),(R Z5752 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4124 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1175,(R Z5106 u86 86),Z1175,Z1175⟩,⟨(R (R u106 Z2188 106) u110 110),Z6142,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 (R u26 Z2955 26) 57),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4419,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1450,(R Z5266 u103 103),Z1450,Z1450⟩,⟨(R u112 Z2428 112),Z6506,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3263,(R (R Z7817 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z618,Z4647,Z618,Z618⟩,⟨(R Z1738 u42 42),(R Z5659 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2694,Z6850,Z2694,Z2694⟩,Z3591⟩,⟨⟨Z956,(R Z4967 u15 15),Z956,Z956⟩,⟨Z1947,Z5823,Z1947,Z1947⟩,⟨(R u53 Z2810 53),Z7087,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4179 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1226 96),(R (R Z5142 u86 86) u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2230,Z6246,Z2230,Z2230⟩,⟨(R u121 Z3036 121),(R (R Z7556 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4506,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u26 Z1518 26),Z5308,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6582,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3372⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4701,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1813 u103 103),Z5697,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2717,(R (R Z6900 u64 64) u128 128),Z2717,Z2717⟩,Z3680⟩,⟨⟨(R u68 Z1002 68),(R Z5000 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1990,Z5860,Z1990,Z1990⟩,⟨(R Z2881 u64 64),Z7161,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4050 u15 15) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5033 u15 15),Z1077,Z1077⟩,⟨(R u112 Z2073 112),Z5990,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2920 57),Z7246,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4234,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u26 Z1314 26),(R Z5186 u86 86),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6358,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z493,(R Z4544 u103 103),Z493,Z493⟩,⟨Z1593,Z5551,Z1593,Z1593⟩,⟨Z2608,(R Z6716 u80 80),Z2608,Z2608⟩,Z3447⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4727,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u68 Z1859 68),(R Z5739 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z6976,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4104 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1138,(R Z5055 u15 15),Z1138,Z1138⟩,⟨(R u106 Z2164 106),Z6077,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2939 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4390,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u91 Z1392 91),Z5234,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2344 u110 110),(R (R Z6446 u64 64) u128 128),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3211,(R (R Z7786 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z560 4),Z4620,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u1 Z1663 1),Z5578,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6800,Z2665,Z2665⟩,Z3534⟩,⟨⟨(R Z914 u90 90),(R (R Z4919 u15 15) u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1928,Z5794,Z1928,Z1928⟩,⟨(R u53 Z2763 53),(R (R Z7035 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4148 u86 86) u103 103),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1179,(R Z5111 u86 86),Z1179,Z1179⟩,⟨Z2194,Z6162,Z2194,Z2194⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7511 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4478,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1473,Z5283,Z1473,Z1473⟩,⟨(R u112 Z2434 112),Z6526,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3323,(R (R (R Z7829 u64 64) u110 110) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z627 78),Z4678,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1750,Z5676,Z1750,Z1750⟩,⟨Z2699,(R (R Z6862 u64 64) u128 128),Z2699,Z2699⟩,Z3606⟩,⟨⟨Z970,(R Z4974 u15 15),Z970,Z970⟩,⟨Z1963,Z5829,Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z7101,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4184 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5147 u86 86) u103 103),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2237,(R Z6277 u110 110),Z2237,Z2237⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7577 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4510,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6626 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4705,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1817 u103 103),Z5701,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2723 53),Z6906,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3686⟩,⟨⟨(R u68 Z1010 68),(R (R Z5006 u15 15) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2001,Z5865,Z2001,Z2001⟩,⟨(R Z2885 u64 64),Z7174,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4074 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5043 u15 15),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6010,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z225,Z4242,Z225,Z225⟩,⟨(R u91 Z1375 91),(R Z5190 u86 86),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2284 106),Z6377,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7717 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4590,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1598 91),Z5557,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2613,Z6734,Z2613,Z2613⟩,Z3472⟩,⟨⟨(R u1 Z814 1),Z4731,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),(R Z5744 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4113 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R (R Z5062 u86 86) u103 103),Z1146,Z1146⟩,⟨(R u106 Z2177 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2944 121),(R (R Z7440 u80 80) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z321,Z4406,Z321,Z321⟩,⟨(R u26 Z1410 26),Z5256,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2356,Z6470,Z2356,Z2356⟩,⟨(R Z3235 u64 64),Z7797,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4634,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),Z5582,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R (R Z6805 u64 64) u128 128),Z2671,Z2671⟩,Z3566⟩,⟨⟨Z930,(R (R Z4926 u15 15) u103 103),Z930,Z930⟩,⟨Z1935,Z5807,Z1935,Z1935⟩,⟨(R u117 Z2784 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4160 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1186,(R (R Z5127 u86 86) u103 103),Z1186,Z1186⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨(R u57 Z3002 57),(R (R Z7530 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4483,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1496,Z5291,Z1496,Z1496⟩,⟨Z2443,Z6550,Z2443,Z2443⟩,⟨Z3337,(R (R Z7841 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z634 78),Z4686,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1770,Z5682,Z1770,Z1770⟩,⟨Z2706,(R (R Z6873 u64 64) u128 128),Z2706,Z2706⟩,Z3613⟩,⟨⟨(R u4 Z980 4),(R Z4978 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1974 u110 110),Z5833,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2834 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4198,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1279 121),(R Z5163 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,(R Z6297 u80 80),Z2241,Z2241⟩,⟨(R Z3073 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4520 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1581 96),Z5527,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6650 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3413⟩,⟨⟨Z744,Z4713,Z744,Z744⟩,⟨(R u4 Z1828 4),Z5707,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2727 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3692⟩,⟨⟨(R u68 Z1016 68),(R (R Z5010 u15 15) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2036,Z5869,Z2036,Z2036⟩,⟨Z2901,(R (R Z7198 u80 80) u110 110),Z2901,Z2901⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24533 ok24533)
