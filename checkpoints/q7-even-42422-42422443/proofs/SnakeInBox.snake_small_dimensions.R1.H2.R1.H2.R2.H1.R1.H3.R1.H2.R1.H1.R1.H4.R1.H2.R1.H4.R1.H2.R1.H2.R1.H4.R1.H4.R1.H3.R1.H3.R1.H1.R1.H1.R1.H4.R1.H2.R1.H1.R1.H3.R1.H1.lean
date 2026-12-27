import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s35751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359031) (lf 936836688792256538) (lf 90117)) (node (lf 88255274414894044227608580) (lf 125351037075463) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023044291) (lf 8855364991469339918380) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 6493974566855176880140) (lf 893027) (lf 893027))) (node (node (lf 1646737) (lf 3408231) (lf 1153022670414479392) (lf 1646737)) (node (lf 24741897609229) (lf 837756396002066460) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 9371873829932193398836) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992464) (lf 7305586271203111387150) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 125353386082332) (lf 1153022670817132582) (lf 11879456909)) (node (lf 7583703081) (lf 131948912148508) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215052822) (lf 9298194943326812946490) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249001705) (lf 675621314274443284) (lf 17249001705) (lf 17249001705))) (node (node (lf 14564139161) (lf 1144008872278605868) (lf 107764756758596) (lf 14564139161)) (node (lf 1414197357163397146) (lf 837756397210255390) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 140752254075040) (lf 936826794463068174) (lf 140752254075040) (lf 140752254075040)) (node (lf 3547567) (lf 990873288190951444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138823) (lf 3408193) (lf 936849882931986458) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1135020364117164037) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 954862088726413358) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 6494001588452941152268) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 3457393) (lf 1153030366995988512) (lf 13624270987)) (node (lf 130304812916909) (lf 963864884028997660) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843418129) (lf 1026922976333217846) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 140747018027022) (lf 974965) (lf 974965))) (node (node (lf 945853788350218387) (lf 783713205506916382) (lf 882808892869345328) (lf 945853788350218387)) (node (lf 3959857203) (lf 1035945568885194780) (lf 3959857203) (lf 3959857203)) (node (lf 189121973370904) (lf 1035945568885194828) (lf 189121973370904) (lf 189121973370904)) (node (lf 1153056760913527000) (lf 6493974571253223391252) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10478164982626875817996) (lf 1144009971790233646) (lf 990906279982235728) (lf 10478164982626875817996)) (node (lf 138551150198956) (lf 9298086841542593069086) (lf 138551150198956) (lf 138551150198956)) (node (lf 130307766132933) (lf 140749300326448) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260687) (lf 7674566193072293806102) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1220741) (lf 3490125) (lf 107758448312346) (lf 1220741)) (node (lf 3825541157) (lf 139652204896382) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 116559910109230) (lf 13893198019) (lf 13893198019)) (node (lf 16175177957) (lf 990895281510514700) (lf 16175177957) (lf 16175177957))) (node (node (lf 43433863667727) (lf 3539325) (lf 1153012775078117412) (lf 43433863667727)) (node (lf 11142049619144025096206) (lf 1144009971319816220) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1745107) (lf 139652204838966) (lf 1745107) (lf 1745107)) (node (lf 2023603) (lf 792711606051405838) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 1080950780913909790) (lf 7674737344151785357360) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 774706000950558750) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832787659) (lf 8855401038958056620110) (lf 14832787659) (lf 14832787659)) (node (lf 139104127525053) (lf 1153012774004375572) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014166282391) (lf 117656670355510) (lf 972885277960503364) (lf 105014166282391)) (node (lf 175925618933792) (lf 9298239963929923944478) (lf 175925618933792) (lf 175925618933792)) (node (lf 131407277777095) (lf 6789068428839538032652) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244315) (lf 104466222333974) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598033) (lf 3277145) (lf 1153011675298037792) (lf 598033)) (node (lf 3154485291) (lf 1080990361923141637) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 8855473078959908634670) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735087) (lf 990868890144440332) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 95666437472284) (lf 104464611262500) (lf 1187857)) (node (lf 131403384938639) (lf 138546787041308) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206549) (lf 1144016568389828666) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 7969885230639977381902) (lf 16443547861) (lf 16443547861))) (node (node (lf 5972893719) (lf 927836086473162757) (lf 972881985465417784) (lf 5972893719)) (node (lf 31339772698647) (lf 9371729702649489375262) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364418591) (lf 1135039061720793200) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204243271870) (lf 103364025892884) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805829777) (lf 1080966174076698682) (lf 990906273539784784) (lf 10805829777)) (node (lf 125908377215173) (lf 963864884029079596) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960348811304) (lf 675616916227932172) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309863) (lf 1153030366324899862) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3522871) (lf 1044923081459761178) (lf 548871)) (node (lf 99517413531813) (lf 131948912148487) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 1026937274816561196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 7674566187574735667212) (lf 909411) (lf 909411))) (node (node (lf 7379454317793767374980) (lf 3178857) (lf 990895282852692000) (lf 7379454317793767374980)) (node (lf 11068532859376786292772) (lf 963857187447488540) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 131405666967695) (lf 1135023666410520628) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191877809) (lf 675618015739559950) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 126452897726492) (lf 972881984257458214) (lf 14027202705)) (node (lf 132503030849705) (lf 963883575726948380) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441649815) (lf 9372080998813587701818) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798329) (lf 792714901499101204) (lf 16577798329) (lf 16577798329))) (node (node (lf 10404224881745549475850) (lf 95666437718062) (lf 140750777450566) (lf 10404224881745549475850)) (node (lf 105016045559979) (lf 8855274911780210950174) (lf 105016045559979) (lf 105016045559979)) (node (lf 827491) (lf 124805307432986) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 1153049057888632852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3178821) (lf 114361826410522) (lf 1335435)) (node (lf 127005338427555) (lf 117661972340822) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 963865983540707374) (lf 14564270279) (lf 14564270279)) (node (lf 1071986468854513834) (lf 6789194529629104635916) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 42334217805837) (lf 3391859) (lf 972865486751203360) (lf 42334217805837)) (node (lf 130303739076749) (lf 1144008871808172060) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226405969936) (lf 14227701814) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974947) (lf 7674566188674247294990) (lf 974947) (lf 974947))) (node (node (lf 10182836929063844724740) (lf 86870478733342) (lf 990895283926433840) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 1035953265466703900) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 1135032458745249868) (lf 14564384981) (lf 14564384981)) (node (lf 1153056760108089528) (lf 7674566191972782178324) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 18144022454287) (lf 116560312565767) (lf 120959030509660) (lf 18144022454287)) (node (lf 140200551866527) (lf 1035944473131794462) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 140753059471464) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 1153009475603660822) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3490127) (lf 114355518177306) (lf 188423)) (node (lf 7046897705) (lf 1080981565829988359) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 8855364992568851546158) (lf 1663115) (lf 1663115)) (node (lf 15906676909) (lf 972881982512627724) (lf 15906676909) (lf 15906676909))) (node (node (lf 113809185431691) (lf 3441023) (lf 7231916400593078714404) (lf 113809185431691)) (node (lf 11142328842320922066958) (lf 963869282075574300) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134467) (lf 1144031961552699446) (lf 14430134467) (lf 14430134467)) (node (lf 1108019663920054450) (lf 1153022669206519822) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118207768879251) (lf 1134993976576671774) (lf 8560226095687728234544) (lf 118207768879251)) (node (lf 103916265447573) (lf 7895981169550786134046) (lf 103916265447573) (lf 103916265447573)) (node (lf 14765670602) (lf 9298239990318203011150) (lf 14765670602) (lf 14765670602)) (node (lf 1139544861982818492) (lf 792714904586289172) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 104464343359638) (lf 131950321729590) (lf 1153049061109858372) (lf 104464343359638)) (node (lf 13356277955) (lf 783720898263105580) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 7674512144379207122956) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490079) (lf 103364160110614) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014184452) (lf 3244383) (lf 747685505382268960) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 1144040757645852677) (lf 3959808043) (lf 3959808043)) (node (lf 44535523139599) (lf 9372080992216517935150) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194319) (lf 5534689832924518449166) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957263) (lf 8925921308) (lf 7969930278730879074340) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 116560715268124) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9002984002601856041108) (lf 9298086856935755857978) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 8117504219226196017166) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825475609) (lf 963864887183458348) (lf 936849883871707192) (lf 3825475609)) (node (lf 11437512780695877238806) (lf 954862087652671518) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832836817) (lf 9298194958719975735382) (lf 14832836817) (lf 14832836817)) (node (lf 17249067249) (lf 990896381559013396) (lf 17249067249) (lf 17249067249))) (node (node (lf 11208532131) (lf 1135009369605242938) (lf 1153049061915164752) (lf 11208532131)) (node (lf 1026937276495052932) (lf 1144008871808253996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608659625) (lf 792710503452590092) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457325) (lf 1153040261929697302) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 140748628738074) (lf 286739)) (node (lf 8412490009117514285188) (lf 116562057609221) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 8855401020266358947884) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 8560009903114404757516) (lf 614443) (lf 614443))) (node (node (lf 2885787659) (lf 3342697) (lf 936853186835775520) (lf 2885787659)) (node (lf 103915728511147) (lf 1134993975837704220) (lf 103915728511147) (lf 103915728511147)) (node (lf 936862535504150670) (lf 9298122882434240004148) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141303419314385) (lf 792711602964217870) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1812111379) (lf 138547391594524) (lf 891803991993270310) (lf 1812111379)) (node (lf 797232803100295312) (lf 1144027563506122780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108004270019068102) (lf 1135020364117164108) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17248985273) (lf 936830091722440724) (lf 17248985273) (lf 17248985273))) (node (node (lf 51129505521691) (lf 963865986695086126) (lf 140751985410136) (lf 51129505521691)) (node (lf 103366643826858) (lf 963857187447865374) (lf 103366643826858) (lf 103366643826858)) (node (lf 1859779) (lf 124807187578918) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 936831191234068502) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3342661) (lf 127555966140442) (lf 1597603)) (node (lf 1035923583082487942) (lf 126458065108997) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 7600896323561772761134) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 1153018271025725452) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017453136398098436) (lf 3187075) (lf 1153042461624074272) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 95662612267036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448465) (lf 116562057609270) (lf 14027448465) (lf 14027448465)) (node (lf 679987) (lf 7674584203072756809742) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 116558836850718) (lf 882809992380973104) (lf 810731505810817156)) (node (lf 1482805) (lf 1080990361923141660) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 963886882314960974) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 8560009907512451268628) (lf 1007675) (lf 1007675))) (node (node (lf 52229017165839) (lf 1035926879268028468) (lf 140753059168360) (lf 52229017165839)) (node (lf 139650796044446) (lf 8855401012569777553438) (lf 139650796044446) (lf 139650796044446)) (node (lf 8707908163813707907236) (lf 7674485122781442850828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162391) (lf 846773497035620374) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3260753) (lf 1044953867785797658) (lf 1237127)) (node (lf 15637749927) (lf 1035953267547095140) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 1035944474205536302) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 7674737324360576057356) (lf 7584211047) (lf 7584211047))) (node (node (lf 113810124955787) (lf 95666437472263) (lf 1153018272636338212) (lf 113810124955787)) (node (lf 105015240155303) (lf 1144013269854748700) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311307530437) (lf 1144052852273938486) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852564533) (lf 882809990099271694) (lf 7852564533) (lf 7852564533))) (node (node (lf 7895918115861830975622) (lf 810742499852582956) (lf 1153042462697816112) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 6641611579735509680158) (lf 103915996881045) (lf 103915996881045)) (node (lf 191321264979996) (lf 1080981572541087830) (lf 191321264979996) (lf 191321264979996)) (node (lf 1720444884832141406) (lf 7969822183543728963604) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1318945) (lf 138547525812278) (lf 8560226107782356140102) (lf 1318945)) (node (lf 14161600707) (lf 9371729710346070769708) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 8559955859918876213260) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277089) (lf 972881983183716374) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384583) (lf 3514795) (lf 7674638256163890004000) (lf 1384583)) (node (lf 12550774955) (lf 1144046255204073479) (lf 12550774955) (lf 12550774955)) (node (lf 52232104534087) (lf 837768491838160948) (lf 52232104534087) (lf 52232104534087)) (node (lf 16040911023) (lf 7674512145478718750734) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 113258623778844) (lf 846773498109362214) (lf 3288604689)) (node (lf 1450033) (lf 1080966172666970140) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1080980471284629562) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 1153040261392826382) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 1035922479140667397) (lf 1153049060304551992) (lf 10805780631)) (node (lf 3825655833) (lf 9371756724247253647390) (lf 3825655833) (lf 3825655833)) (node (lf 14832771233) (lf 9372081014206750490710) (lf 14832771233) (lf 14832771233)) (node (lf 2105597) (lf 8117459186528457113620) (lf 2105597) (lf 2105597))) (node (node (lf 12013887651) (lf 14228168780) (lf 140752253075548) (lf 12013887651)) (node (lf 56630687948871) (lf 927836086473424940) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 936825693675929612) (lf 15638257833) (lf 15638257833)) (node (lf 3408175) (lf 140747555454998) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 96763331870746) (lf 1138821)) (node (lf 30239724216359) (lf 1026933971449659397) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416069) (lf 9371981911925203976236) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 7231862344203410636812) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 3285391) (lf 1044939577892864032) (lf 9597722763)) (node (lf 103915728511141) (lf 837764092583575580) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 9298239976024551850036) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 972855590743392270) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 139646432673799) (lf 7674674293757002055728) (lf 12013707411)) (node (lf 1080961229026295952) (lf 131955623329820) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108004270018969750) (lf 131955623329868) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17248887001) (lf 1044916484389945364) (lf 17248887001) (lf 17248887001))) (node (node (lf 18143888187405) (lf 1080959577006932014) (lf 140753059151976) (lf 18143888187405)) (node (lf 139100906021037) (lf 954876381304045598) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280644) (lf 124807187660848) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326221) (lf 140747554897942) (lf 3326221) (lf 3326221)))) (node (node (node (lf 172037) (lf 3260743) (lf 118760007204890) (lf 172037)) (node (lf 3288670247) (lf 131955623518320) (lf 3288670247) (lf 3288670247)) (node (lf 8560262142083443769540) (lf 8486340039101441851438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693613) (lf 828739303558807564) (lf 7315693613) (lf 7315693613))) (node (node (lf 94567463469188) (lf 3416479) (lf 6789149506826970382372) (lf 94567463469188)) (node (lf 1433647) (lf 1026916379263352860) (lf 1433647) (lf 1433647)) (node (lf 1080978823360086160) (lf 117661971955766) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007251) (lf 1153012773601722382) (lf 2007251) (lf 2007251))) (node (node (lf 954862087250813060) (lf 1026907585385365534) (lf 140750240481328) (lf 954862087250813060)) (node (lf 11363716797751741530148) (lf 1144046255204073500) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564368537) (lf 1135023668155351118) (lf 14564368537) (lf 14564368537)) (node (lf 1711436586065690716) (lf 7969732111551181389844) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 52228882882575) (lf 1144013270325116980) (lf 7969930296323065118788) (lf 52228882882575)) (node (lf 175925618933792) (lf 9371972897029367824414) (lf 175925618933792) (lf 175925618933792)) (node (lf 57731273252903) (lf 666609712409772044) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 1153018271696814102) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598023) (lf 3473751) (lf 127550328913946) (lf 598023)) (node (lf 12416589993) (lf 1135032458745249797) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 8855401021365870575662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 1153035863212032012) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600770206283894702214) (lf 86863432089607) (lf 104466222448676) (lf 7600770206283894702214)) (node (lf 131404458762415) (lf 14227521564) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510599237781) (lf 1026922976333365306) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007221) (lf 7305793436785970806798) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 94563100622853) (lf 936852088934760504) (lf 1253401)) (node (lf 9002857885867424759956) (lf 7600842271570151194654) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353237) (lf 1144039663905783908) (lf 16980353237) (lf 16980353237)) (node (lf 140754603131118) (lf 104466222317588) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 2214830105) (lf 102259682131975) (lf 1153042464174211142) (lf 2214830105)) (node (lf 11953832472922519257092) (lf 9297969755648862617644) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243941) (lf 7305586270103599759372) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309861) (lf 882787996645490710) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384581) (lf 3457381) (lf 846777895753285664) (lf 1384581)) (node (lf 11745452171) (lf 774706000279355420) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465414) (lf 963869282075770932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762097385646) (lf 5903633721598635327502) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805715087) (lf 14227308551) (lf 1153018272770555942) (lf 10805715087)) (node (lf 7583703087) (lf 14227701788) (lf 7583703087) (lf 7583703087)) (node (lf 52232641470487) (lf 8855401027962940342330) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023639) (lf 1153049057485979662) (lf 2023639) (lf 2023639))) (node (node (lf 12416393365) (lf 1080958476085460999) (lf 12752224350) (lf 12416393365)) (node (lf 101716906541208) (lf 116558836187166) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248755873) (lf 9372081028500401651824) (lf 17248755873) (lf 17248755873)) (node (lf 3260675) (lf 1153035863748902932) (lf 3260675) (lf 3260675))) (node (node (lf 55528894341157) (lf 117653516156935) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1135001672419475500) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175145161) (lf 1044912086343434252) (lf 16175145161) (lf 16175145161)) (node (lf 3375413) (lf 792721498568917018) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 972865486348091418) (lf 548869)) (node (lf 99517413499043) (lf 126450682920965) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 9298086849239174463532) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007725) (lf 6789122472035066576908) (lf 1007725) (lf 1007725))) (node (node (lf 1384601) (lf 3424615) (lf 104466222415904) (lf 1384601)) (node (lf 26941055082509) (lf 86866519113756) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 963886880570130484) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 7674521152677973508110) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940557) (lf 126450682527749) (lf 104466222465062) (lf 14026940557)) (node (lf 7583703057) (lf 138546787221532) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038389123694614) (lf 9371981919621785370682) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001689) (lf 1153003977911222292) (lf 17249001689) (lf 17249001689))) (node (node (lf 7969822190145161576596) (lf 810743599364210734) (lf 140750643232836) (lf 7969822190145161576596)) (node (lf 11585104749883086422042) (lf 7600896314765679738910) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752254009504) (lf 140752723230734) (lf 140752254009504) (lf 140752254009504)) (node (lf 3383707) (lf 1153042460818767892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 3522881) (lf 101161378447386) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1135020364721520718) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 9297969756748374245422) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 855775198061051916) (lf 1859787) (lf 1859787))) (node (node (lf 909820592747806859) (lf 3482023) (lf 7969930276531855818784) (lf 909820592747806859)) (node (lf 130304007577741) (lf 1035922479140667420) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 1035930175722176566) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 6493974567954688507918) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 783713205641134110) (lf 891816092124102704) (lf 1220629)) (node (lf 3959873587) (lf 1080981565829988380) (lf 3959873587) (lf 3959873587)) (node (lf 1549287205854838808) (lf 1080981565829988428) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153056760913526968) (lf 6789122476433113088020) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10478164982626875768844) (lf 98964972421172) (lf 114361960742992) (lf 10478164982626875768844)) (node (lf 138551150149804) (lf 9371873817837565493278) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307766132901) (lf 12751495262) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326223) (lf 7969714098252183502870) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1351813) (lf 3408207) (lf 990900775847247898) (lf 1351813)) (node (lf 7046766629) (lf 139652204912766) (lf 7046766629) (lf 7046766629)) (node (lf 1695947) (lf 963865983540887598) (lf 1695947) (lf 1695947)) (node (lf 16980517101) (lf 103363489021964) (lf 16980517101) (lf 16980517101))) (node (node (lf 81604190059559036492267526) (lf 3359103) (lf 6789194542823244169252) (lf 81604190059559036492267526)) (node (lf 11142328842871013457958) (lf 98959670804508) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14295916739) (lf 1035945568885194806) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 1153018271159943182) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 1080950781048127518) (lf 891809489551409200) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 774706002426953758) (lf 101716973740181) (lf 101716973740181)) (node (lf 14765670602) (lf 9298122896727891165262) (lf 14765670602) (lf 14765670602)) (node (lf 1153060609204256988) (lf 6789194534027151147028) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 105014166282383) (lf 125353251864630) (lf 8560262135479863541828) (lf 105014166282383)) (node (lf 1597507) (lf 9372026940224896368670) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 846758103201513484) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277083) (lf 891816090379272214) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335897) (lf 3293529) (lf 6494001599448057430048) (lf 335897)) (node (lf 3020251171) (lf 1080990363332509798) (lf 3020251171) (lf 3020251171)) (node (lf 100344827939109294114897932) (lf 9371981913024715604014) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 1153042460281896972) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 95666571690012) (lf 140750240383012) (lf 1140973581)) (node (lf 131404458745999) (lf 139646432886812) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406084) (lf 954876383183093818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547829) (lf 8117459183229922230286) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 927836090164428844) (lf 104465953439800) (lf 2214797333)) (node (lf 11437233557518980268054) (lf 810734797969588254) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 69825364353055) (lf 1144046260975550576) (lf 69825364353055) (lf 69825364353055)) (node (lf 17249067261) (lf 1044938477575929876) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521290481808) (lf 1080966172666970119) (lf 1153042464845299792) (lf 88521290481808)) (node (lf 954873085387358340) (lf 1035922479140749356) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282160193960214593576) (lf 1153003977374351372) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375405) (lf 936831192174034966) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 140748226035738) (lf 155659)) (node (lf 125905692598437) (lf 138546787221509) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093574) (lf 1080980470345105452) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 7969714092754625363980) (lf 909387) (lf 909387))) (node (node (lf 1138699) (lf 3211625) (lf 103364831199264) (lf 1138699)) (node (lf 11068532859376786292748) (lf 1026907583170199580) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 113813078204559) (lf 1144030865665278004) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057856721) (lf 1153003977508569102) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638256168252850316) (lf 131950321729564) (lf 104464745480230) (lf 7674638256168252850316)) (node (lf 132503030849681) (lf 1026933971449659420) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804250415255) (lf 116562057609292) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577667257) (lf 828743699054936084) (lf 16577667257) (lf 16577667257))) (node (node (lf 10404224882845061103626) (lf 927837189676056622) (lf 114361826525264) (lf 10404224882845061103626)) (node (lf 855787295844221098) (lf 9371783745845017919518) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 843875) (lf 1022413883174158368) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 720658405899059222) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3195205) (lf 118759872987162) (lf 1597579)) (node (lf 783718705347707014) (lf 125358553464837) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 1135002771930923054) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 846773496364531724) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 8560262115688654241824) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 810743593928343580) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448521) (lf 117653516156982) (lf 14027448521) (lf 14027448521)) (node (lf 974899) (lf 720654012013346830) (lf 974899) (lf 974899))) (node (node (lf 10182836931263069331460) (lf 86870478913566) (lf 103365904941104) (lf 10182836931263069331460)) (node (lf 12550824099) (lf 1080989262411497500) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 1144040757645852748) (lf 14564384981) (lf 14564384981)) (node (lf 1153055660596461752) (lf 7969714097152671875092) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 52229017165851) (lf 1026919680013271092) (lf 140752253861980) (lf 52229017165851)) (node (lf 140200551768223) (lf 1080980469405581342) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307497435301) (lf 5903597691702104670220) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277077) (lf 738672808569372694) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3178833) (lf 140751447654426) (lf 319495)) (node (lf 11342766245) (lf 1135024762163740677) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 9298086850338686091310) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484269) (lf 104463000649740) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938927759) (lf 3473791) (lf 7674638258362913259556) (lf 96217938927759)) (node (lf 97318524510375) (lf 1026919677798285340) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 1135032458745249846) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 104466222268430) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 1144001175697211422) (lf 1153035865627951152) (lf 118208171548823)) (node (lf 101716973625493) (lf 8855211861385427648542) (lf 101716973625493) (lf 101716973625493)) (node (lf 1720522) (lf 9372026966613175435342) (lf 1720522) (lf 1720522)) (node (lf 2089087) (lf 1153018271562596372) (lf 2089087) (lf 2089087))) (node (node (lf 104464343359630) (lf 131948911968263) (lf 7969930297422576746566) (lf 104464343359630)) (node (lf 13624713411) (lf 7600842279266732589100) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 7969660049559096819724) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178785) (lf 140750106050582) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1106053) (lf 3277151) (lf 1153012774809681952) (lf 1106053)) (node (lf 3959775267) (lf 1144040758115811430) (lf 3959775267) (lf 3959775267)) (node (lf 52232238784583) (lf 116560312582196) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194287) (lf 5903624714399380570126) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 3624108039) (lf 1153042461892509732) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 963872580610506780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002017000365523092) (lf 963886880972783674) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 936826794127523854) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 1026915279751708677) (lf 972878680890736696) (lf 5972959257)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 17248788697) (lf 9371981935014948159574) (lf 17248788697) (lf 17248788697)) (node (lf 2105599) (lf 104463537520660) (lf 2105599) (lf 2105599))) (node (node (lf 12013838499) (lf 1135009369739460666) (lf 990910671586295896) (lf 12013838499)) (node (lf 1026937276696404100) (lf 837764093791649836) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16175145191) (lf 828739301008424972) (lf 16175145191) (lf 16175145191)) (node (lf 3506477) (lf 990874387702579222) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 828759092217905178) (lf 548883)) (node (lf 8412526037914533249156) (lf 116562058059854) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 9298122878036193493036) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1153009474932572172) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5033271307) (lf 3359083) (lf 972881983854805024) (lf 5033271307)) (node (lf 103915460059301) (lf 1144001175226662940) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071971074416656526) (lf 9371909858729212428340) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132506789224625) (lf 103363622682638) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5570207763) (lf 138547525812252) (lf 936839988267057190) (lf 5570207763)) (node (lf 1080961229026328744) (lf 117661971955740) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 972895731106496662) (lf 117661971955788) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443580633) (lf 972858889278275604) (lf 16443580633) (lf 16443580633))) (node (node (lf 15944730714125) (lf 1026916381478387758) (lf 120958896291932) (lf 15944730714125)) (node (lf 104466155454634) (lf 1035914782559535134) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859747) (lf 936839988602601510) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 990874387567820822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 17181409306) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 126458065363046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335817) (lf 954865387261345838) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 846777894411108364) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 3219847) (lf 1044923081460269088) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 927837185984806940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178595473) (lf 963883575726948406) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395718072385586) (lf 1153011674090078222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954846693886673028) (lf 963857187447488519) (lf 936853187909517360) (lf 954846693886673028)) (node (lf 29140480991253) (lf 1135033558256893980) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384921) (lf 1026937277098262606) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 1153009475469443092) (lf 2072701) (lf 2072701))) (node (node (lf 17044242358287) (lf 1080962874132037637) (lf 7674737355146901635140) (lf 17044242358287)) (node (lf 1144019321196232862) (lf 9298122870339612098590) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003056068993060733092) (lf 639588119208902668) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211543) (lf 7231916392896497319958) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3342673) (lf 140751984590874) (lf 1368199)) (node (lf 11879653541) (lf 1080989262411497477) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1080980470479323182) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 8117459182130410602508) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198697611) (lf 138547525812229) (lf 7305739405685070168100) (lf 113811198697611)) (node (lf 97318524477583) (lf 102258474139676) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311307530389) (lf 927843783054819386) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072821) (lf 972881982646845454) (lf 2072821) (lf 2072821))) (node (node (lf 963853893275631750) (lf 94561624227845) (lf 140749300285488) (lf 963853893275631750)) (node (lf 134702322458773) (lf 783713200205316126) (lf 134702322458773) (lf 134702322458773)) (node (lf 191323345494044) (lf 1135024768069632086) (lf 191323345494044) (lf 191323345494044)) (node (lf 1720444884832075870) (lf 828743701605318676) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 2214846493) (lf 139646903238710) (lf 1153035867104346182) (lf 2214846493)) (node (lf 14161633475) (lf 810742496027377708) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 1153002877862707212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326241) (lf 990896381693231126) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646727) (lf 3375461) (lf 7969786161343779700768) (lf 1646727)) (node (lf 11611234443) (lf 1144052852273938437) (lf 11611234443) (lf 11611234443)) (node (lf 43435743043599) (lf 954865387663999028) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718415) (lf 666610816484802574) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 113258757996572) (lf 7674638259462424887334) (lf 5436088337)) (node (lf 3288719405) (lf 1135009369000722460) (lf 3288719405) (lf 3288719405)) (node (lf 65427317923927) (lf 1135023666813173818) (lf 65427317923927) (lf 65427317923927)) (node (lf 7986667575) (lf 990869989656068110) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 1035922481221517356) (lf 107764891746372) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 837756396002263070) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17248788641) (lf 9371981942711529554020) (lf 17248788641) (lf 17248788641)) (node (lf 17249050865) (lf 891794096388620308) (lf 17249050865) (lf 17249050865))) (node (node (lf 8338730055520019054755) (lf 14227701767) (lf 1153049062720471132) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 116559775891500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145189) (lf 972854491231764492) (lf 16175145189) (lf 16175145189)) (node (lf 3440943) (lf 1153049058022850582) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 140749299908634) (lf 1204357)) (node (lf 56628540153895) (lf 1026933973664432206) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 9298239971626505338924) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 7674584201973245181964) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 3375473) (lf 140750240350240) (lf 11476770955)) (node (lf 97318390243469) (lf 94563100622876) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 102259682132022) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107209818288) (lf 990869989521309710) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161191059) (lf 139647037456412) (lf 8560118009296671146032) (lf 14161191059)) (node (lf 1080961228892078224) (lf 138552693194780) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1108003719927611542) (lf 138552693194828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248886969) (lf 140747420680212) (lf 17248886969) (lf 17248886969))) (node (node (lf 51129505521685) (lf 1080959575597105159) (lf 107764890976324) (lf 51129505521685)) (node (lf 139100905971885) (lf 7896134291938117009438) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280612) (lf 936845486160740400) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 6493974572352735019030) (lf 3162383) (lf 3162383)))) (node (node (node (lf 303109) (lf 3342663) (lf 120959030493210) (lf 303109)) (node (lf 3825541159) (lf 138552693194757) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 8855274920576303972398) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1153022669072302092) (lf 8389501005) (lf 8389501005))) (node (node (lf 94567664820356) (lf 3441021) (lf 855775199671664676) (lf 94567664820356)) (node (lf 26941189349415) (lf 1035923578652311580) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 126458065109046) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 846773496498749454) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1026907585519583262) (lf 7674728336952530599984) (lf 1237015)) (node (lf 11363716797751741530132) (lf 1144052852273938460) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564368537) (lf 1144030867410108494) (lf 14564368537) (lf 14564368537)) (node (lf 14020088513050675347548) (lf 8560027921910960783380) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960966121102983190) (lf 102263507337270) (lf 936856480941473860) (lf 10551960966121102983190)) (node (lf 21475295280) (lf 8855473070163815612446) (lf 21475295280) (lf 21475295280)) (node (lf 108203214782563847118798918) (lf 5903624713299868942348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 846777895082197014) (lf 3326231) (lf 3326231)))) (node (node (node (lf 139269) (lf 3178841) (lf 17180639258) (lf 139269)) (node (lf 15637815465) (lf 1135032459349426276) (lf 15637815465) (lf 15637815465)) (node (lf 100344237589254090412032012) (lf 9298122879135705120814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927759) (lf 8117540246923703418892) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842263877932630150) (lf 86870478536732) (lf 103365099634724) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 117653515976732) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704738771141) (lf 1035930175722324026) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549861) (lf 7674728318260832927758) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 94566926090284) (lf 103366441812024) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 954858789117739038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353237) (lf 1080990368634110054) (lf 16980353237) (lf 16980353237)) (node (lf 1153061708850118846) (lf 936852086518841364) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2214830097) (lf 116560715882554) (lf 140750776680518) (lf 2214830097)) (node (lf 97926681079912863791333380) (lf 94563100704812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 7674521151578461880332) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162407) (lf 1153029266813255702) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3506533) (lf 855785095008026656) (lf 1646725)) (node (lf 12550758563) (lf 783713199668314140) (lf 12550758563) (lf 12550758563)) (node (lf 100949364581849158054887438) (lf 954876382780440628) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1974385) (lf 6493929531958414721038) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 117653515763717) (lf 7231952430489609371686) (lf 11879456911)) (node (lf 3288703017) (lf 117653516156956) (lf 3288703017) (lf 3288703017)) (node (lf 52232641372183) (lf 9298122885732774887482) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 5903633724897170210836) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 1135001672419213317) (lf 127556101046376) (lf 14563877013)) (node (lf 1531963) (lf 963857187447685150) (lf 1531963) (lf 1531963)) (node (lf 17248690337) (lf 1022405085738827788) (lf 17248690337) (lf 17248690337)) (node (lf 3416479) (lf 8117540251321749930004) (lf 3416479) (lf 3416479))) (node (node (lf 88253503491431971867082756) (lf 117656804573260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007083520195) (lf 1144008871808434220) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175145129) (lf 140746883809292) (lf 16175145129) (lf 16175145129)) (node (lf 3424565) (lf 828750296124751898) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 990879885126008858) (lf 90119)) (node (lf 125905692565667) (lf 131948912148485) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 9371873825534146887724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 846764700271378444) (lf 893003) (lf 893003))) (node (node (lf 1646745) (lf 3457383) (lf 936852087324147744) (lf 1646745)) (node (lf 59926403915789) (lf 927828389891653660) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967751) (lf 1026937275353432116) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510795824) (lf 7969669057857863204878) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879587985) (lf 126452763508764) (lf 140750106181670) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 139646433067036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748119) (lf 9298239979323086733370) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001657) (lf 720657306387431444) (lf 17249001657) (lf 17249001657))) (node (node (lf 32437673631771) (lf 95666437537838) (lf 972886383780364358) (lf 32437673631771)) (node (lf 11585104749883086422042) (lf 954865386187603998) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140751985574048) (lf 1022405086275698708) (lf 140751985574048) (lf 140751985574048)) (node (lf 3178761) (lf 1044916484390502420) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3547567) (lf 140749836845082) (lf 1335431)) (node (lf 127004935774371) (lf 1135020364855738446) (lf 127004935774371) (lf 127004935774371)) (node (lf 13490512069) (lf 9371756733043346669614) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 7674593209172499939340) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 3539313) (lf 936836689732173856) (lf 1155085)) (node (lf 103915460010125) (lf 1080958476085461020) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901283135817486237712) (lf 1080966172666970166) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958547) (lf 846764700405596174) (lf 958547) (lf 958547))) (node (node (lf 83417800140907063963435012) (lf 810734803405406238) (lf 936852088397889584) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 1135024762163740700) (lf 12550840499) (lf 12550840499)) (node (lf 1549287205854838808) (lf 1135024762163740748) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153056760913395896) (lf 846764700808249364) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1302559) (lf 98964972601396) (lf 140751448555600) (lf 1302559)) (node (lf 105015911243935) (lf 963886879093735454) (lf 105015911243935) (lf 105015911243935)) (node (lf 134705812644037) (lf 17181728958) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178773) (lf 720658410059857942) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1613957) (lf 3440975) (lf 108857959956506) (lf 1613957)) (node (lf 3825606697) (lf 1035945568885194757) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 954876382377787438) (lf 13893197963) (lf 13893197963)) (node (lf 16175177901) (lf 140750105968652) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370651179753903570950) (lf 3383707) (lf 846773497975144484) (lf 81605370651179753903570950)) (node (lf 11142328842871013457934) (lf 98961147199516) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14295916691) (lf 1080981565829988406) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 7674674275065304383502) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 1134993975837704197) (lf 1153030368069730352) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 7600833264370896437278) (lf 103915996995733) (lf 103915996995733)) (node (lf 1802450) (lf 9298194954321929224270) (lf 1802450) (lf 1802450)) (node (lf 1153060609204256956) (lf 846773496901402644) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 105014031999119) (lf 126450682740741) (lf 1153042464039993412) (lf 105014031999119)) (node (lf 4765294659) (lf 9372080983420424912926) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 855765302456254476) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490077) (lf 936852086653059094) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598041) (lf 3342681) (lf 6789149504627947126816) (lf 598041)) (node (lf 3959791659) (lf 1135033558256893957) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 9298239972726016966702) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 140746884366348) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731791) (lf 98964972404764) (lf 7674728330355460833316) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 102259682131996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117540287063797563540) (lf 8486430117691059191866) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443416757) (lf 891790797853736974) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410069) (lf 116559775629317) (lf 140750240546872) (lf 3825410069)) (node (lf 11437512781245968695334) (lf 6862999530218191224862) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1576312102153994270) (lf 1144052858045317244) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 141304359002353) (lf 140750106034196) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1335331) (lf 1080966174210916410) (lf 1044949469739335760) (lf 1335331)) (node (lf 1026930679425286276) (lf 1080958476085542956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 720652908340920332) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391789) (lf 1153035863883120662) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3227961) (lf 90166262005786) (lf 286731)) (node (lf 125906229502117) (lf 138547391594572) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 1135023665873649708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 8117288045344570212364) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 3260777) (lf 1044938478381236256) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 1035914782559158300) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 131405532684431) (lf 8412679166894570913844) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856689) (lf 720654007852548110) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 131948911755271) (lf 140750240399398) (lf 1204243)) (node (lf 132503030833321) (lf 1080977167783411740) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211661586583) (lf 963883575726948428) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985321) (lf 103364025335828) (lf 17248985321) (lf 17248985321))) (node (node (lf 18143888236565) (lf 116559909863429) (lf 140751448539216) (lf 18143888236565)) (node (lf 104466222637234) (lf 927828389892030494) (lf 104466222637234) (lf 104466222637234)) (node (lf 1876195) (lf 936838889090973732) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 792716001010728982) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3227973) (lf 120958896275482) (lf 1335443)) (node (lf 8486285992611741450374) (lf 125358553735268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1144009971319881774) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 7674638245168773726220) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 1153040262600785952) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 95661135872028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178595529) (lf 138546787221558) (lf 132505178595529) (lf 132505178595529)) (node (lf 811091) (lf 8560009904213916385294) (lf 811091) (lf 811091))) (node (node (lf 117108257235091) (lf 927828393717252126) (lf 1044938479454978096) (lf 117108257235091)) (node (lf 12550824083) (lf 1135032458745249820) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 1135039055815114828) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 8117288049742616723476) (lf 1024123) (lf 1024123))) (node (node (lf 18144022421519) (lf 1026919677798285319) (lf 127556100358238) (lf 18144022421519)) (node (lf 105015844126878) (lf 1135023664934125598) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074085041039229124) (lf 6493893502061884063756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293461) (lf 7305658333195195957270) (lf 3293461) (lf 3293461)))) (node (node (node (lf 581639) (lf 3211601) (lf 990910671452045338) (lf 581639)) (node (lf 11879653543) (lf 1135024762768031830) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 9371873826633658515502) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399366828) (lf 140750240186380) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 113810124972175) (lf 3506559) (lf 7969786163542802956324) (lf 113810124972175)) (node (lf 105015240155307) (lf 1080962874132037660) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728707) (lf 1135033558256894006) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 103363623239694) (lf 8389566565) (lf 8389566565))) (node (node (lf 118208171532435) (lf 1144001175831429150) (lf 1153040263674527792) (lf 118208171532435)) (node (lf 134702591025317) (lf 9297933719155262193694) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 9372081009808703979598) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 846777894947979284) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 855771900802154638) (lf 138546787041285) (lf 8117504250012521594950) (lf 855771900802154638)) (node (lf 14161584323) (lf 954858790057263148) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 8117234002149041668108) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211553) (lf 891817189890899990) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1187975) (lf 3318163) (lf 846773497706709024) (lf 1187975)) (node (lf 11745468587) (lf 1135039055815114757) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 963869282075590708) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 6493920524759159963662) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 9060139036) (lf 140748494979108) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 1026922976333217820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9003002018649834291348) (lf 1026937275756085306) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800631) (lf 1153035863346249742) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 1026915281966759980) (lf 990893079400251448) (lf 5973155865)) (node (lf 3825655861) (lf 8855247890182446678046) (lf 3825655861) (lf 3825655861)) (node (lf 14832836769) (lf 9298239994716249522262) (lf 14832836769) (lf 14832836769)) (node (lf 17249067249) (lf 140750240251924) (lf 17249067249) (lf 17249067249))) (node (node (lf 11476983971) (lf 1144016568860000314) (lf 1153042465382170712) (lf 11476983971)) (node (lf 1630279) (lf 954865387127128108) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 103363488464908) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522861) (lf 1153042460952985622) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 103365904564250) (lf 548899)) (node (lf 8412526040113757855876) (lf 963883575726948359) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 9371909854331165917228) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 6493992581253686394892) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 3391851) (lf 990896382364319776) (lf 1812062219)) (node (lf 95119232770189) (lf 783720896249823260) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416623758) (lf 9298185932829023305780) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818464107210014928) (lf 104463134310414) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812127763) (lf 139646432673797) (lf 140748629196838) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 125358553464860) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108004270019068054) (lf 125358553464908) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443580601) (lf 990873288056193044) (lf 16443580601) (lf 16443580601))) (node (node (lf 51129237069845) (lf 1035923578652311557) (lf 140752253845596) (lf 51129237069845)) (node (lf 103916399665325) (lf 1134993975838081054) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 140752723427366) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 82469680529430) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3211591) (lf 107764890763290) (lf 1089541)) (node (lf 1384489) (lf 131955623329797) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 7896044228741662457902) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 855785093665849356) (lf 8389501029) (lf 8389501029))) (node (node (lf 79174300680324) (lf 3375485) (lf 140748226543648) (lf 79174300680324)) (node (lf 8707709974640019669132) (lf 116559909863452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948553) (lf 1080977167783411766) (lf 16174948553) (lf 16174948553)) (node (lf 2023669) (lf 7674593210272011567118) (lf 2023669) (lf 2023669))) (node (node (lf 7822230218758660702340) (lf 963857190736281630) (lf 972881984928546864) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 1144040757645852700) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368585) (lf 1035944476353019982) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756268) (lf 6789140490831622602772) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 52228882915351) (lf 1080962875541815348) (lf 891820484667686980) (lf 52228882915351)) (node (lf 139650795946142) (lf 9371909846634584522782) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074083391570215076) (lf 1152999579327774732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227927) (lf 7674638250666331865110) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3408215) (lf 120952588042266) (lf 1630343)) (node (lf 12416524453) (lf 1080989263820882020) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 1135023666007867438) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 8117504218126684389388) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198828687) (lf 86863432089605) (lf 8560118002699601379364) (lf 113811198828687)) (node (lf 131403519221927) (lf 5100716060) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510330785989) (lf 116560715415610) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007269) (lf 104463134867470) (lf 2007269) (lf 2007269))) (node (node (lf 963857191877664902) (lf 94566925910060) (lf 1153049059767681072) (lf 963857191877664902)) (node (lf 6936804533563976614036) (lf 6862972508620426952734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810645) (lf 1144031967324389462) (lf 1810645) (lf 1810645)) (node (lf 14093884496544902529118) (lf 8560117993903508357140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214846489) (lf 102259682131973) (lf 972886377472131142) (lf 2214846489)) (node (lf 1613893) (lf 8486313016404165951532) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 5903633720499123699724) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 104463671738390) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187973) (lf 3391845) (lf 792721501656055840) (lf 1187973)) (node (lf 11745452195) (lf 1144052852743716988) (lf 11745452195) (lf 11745452195)) (node (lf 52232104534031) (lf 8855274923874838855732) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718383) (lf 1153002877996924942) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 14227308549) (lf 792724800190939174) (lf 5436219409)) (node (lf 62125695688749) (lf 1144016568389681180) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 1144030866067931194) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089207) (lf 1153042460416114702) (lf 2089207) (lf 2089207))) (node (node (lf 14563877015) (lf 1080958476085460997) (lf 114361961513040) (lf 14563877015)) (node (lf 12416622761) (lf 86866519310366) (lf 12416622761) (lf 12416622761)) (node (lf 17248755921) (lf 9298240003512342544486) (lf 17248755921) (lf 17248755921)) (node (lf 2105585) (lf 8117504222524730900500) (lf 2105585) (lf 2105585))) (node (node (lf 1351717) (lf 14228185164) (lf 140753058463838) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 963864884029259820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 990868890009681932) (lf 15638241481) (lf 15638241481)) (node (lf 3457327) (lf 738678302235164698) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 103366441500698) (lf 1335429)) (node (lf 56628540203047) (lf 1035941170838618117) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 9372026947921477763116) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 8560027917512914272268) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 3408241) (lf 1153029267484344352) (lf 13624254603)) (node (lf 130304007577765) (lf 927836086473162780) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434513) (lf 927843783054671926) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464106941382832) (lf 78071634018318) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013723795) (lf 774706006252159006) (lf 1153022671488221232) (lf 12013723795)) (node (lf 1466419) (lf 139652204838940) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 139652204838988) (lf 1777753) (lf 1777753)) (node (lf 17248755897) (lf 6051252713483388846100) (lf 17248755897) (lf 17248755897))) (node (node (lf 51129505521677) (lf 1135002771930857477) (lf 140750643249220) (lf 51129505521677)) (node (lf 103916332548268) (lf 8486430102297896402974) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598382910851810972958756) (lf 936845487771353136) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211535) (lf 6789122477532624715798) (lf 3211535) (lf 3211535)))) (node (node (node (lf 565253) (lf 3440973) (lf 12751454234) (lf 565253)) (node (lf 7046766631) (lf 138552693268604) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 9297996778346138517550) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 104466222252044) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 3473789) (lf 7674593222366639472676) (lf 1171471)) (node (lf 26941189349391) (lf 1080959575597105180) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839151171) (lf 131955623329846) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 7305703364793423233038) (lf 2023651) (lf 2023651))) (node (node (lf 30238650327059) (lf 1035914784640122910) (lf 7969876242132420296752) (lf 30238650327059)) (node (lf 11363716796102272647188) (lf 6420241643651337650206) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777865) (lf 8412679181188222074958) (lf 1777865) (lf 1777865)) (node (lf 141304224653533) (lf 1153011674492731412) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960966121102950414) (lf 8926101558) (lf 8560226106682844512324) (lf 10551960966121102950414)) (node (lf 21475295264) (lf 9298194927933650157598) (lf 21475295264) (lf 21475295264)) (node (lf 108203214782563847118798886) (lf 6124985642184786214924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162395) (lf 828744801116946454) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204817) (lf 3211609) (lf 140753058463770) (lf 204817)) (node (lf 15637881001) (lf 1144039658604183652) (lf 15637881001) (lf 15637881001)) (node (lf 100344827885064449117683724) (lf 9371909855430677545006) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927727) (lf 972854491634925580) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574581174406) (lf 94566925828124) (lf 140750106165284) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 126450682740764) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311307415701) (lf 1080966172667117626) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549845) (lf 882783598598979598) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214797335) (lf 94563100622855) (lf 140750106329144) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 8855220868584682405918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364418639) (lf 1135033564162654310) (lf 69825364418639) (lf 69825364418639)) (node (lf 140754603131070) (lf 972880883537870868) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 10625473221738958618640) (lf 1026922978548154426) (lf 972891875030270032) (lf 10625473221738958618640)) (node (lf 11953940559313576148996) (lf 927836086473244716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243881) (lf 7969669056758351577100) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3539301) (lf 7674674284960909033504) (lf 1253521)) (node (lf 12550758539) (lf 810734797835190300) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 7896134304032744914996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856716849) (lf 846759202847375374) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940559) (lf 117653515763719) (lf 828753597209968678) (lf 14026940559)) (node (lf 3288702993) (lf 125351037075484) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151174) (lf 9298185936127558189114) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 6789077440436839301140) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 1135001673023848492) (lf 17181425852) (lf 12416458905)) (node (lf 1414197357163462698) (lf 1134993975837900830) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 140752254075088) (lf 792710506875322380) (lf 140752254075088) (lf 140752254075088)) (node (lf 3482023) (lf 972858889681436692) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 125351037075461) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 954876382243569708) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855486620552901755048) (lf 6051252709085342334988) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473717) (lf 103364830691354) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155655) (lf 3473719) (lf 87967238717466) (lf 155655)) (node (lf 125906229436579) (lf 131950321729612) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 963886880033259564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 855771899526119436) (lf 892971) (lf 892971))) (node (node (lf 1646761) (lf 3539303) (lf 972880884343177248) (lf 1646761)) (node (lf 11068262641749675245580) (lf 116558835990556) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912858267791) (lf 1080980470881976372) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 8117243010447808053262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 126450682527751) (lf 882809991709884454) (lf 14027071633)) (node (lf 132503030849709) (lf 116562057609244) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415303) (lf 9372026955618059157562) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798361) (lf 747678904554307604) (lf 16577798361) (lf 16577798361))) (node (node (lf 10404098780955983101962) (lf 837765197128482862) (lf 108864268386374) (lf 10404098780955983101962)) (node (lf 105016045559987) (lf 8486340030305348829214) (lf 105016045559987) (lf 105016045559987)) (node (lf 1153042465383121056) (lf 124804636852246) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3211529) (lf 140747421237268) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3424579) (lf 12752224282) (lf 1204363)) (node (lf 127005338443943) (lf 117661971955717) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399367) (lf 837765192095285294) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 1153012773467504652) (lf 1663147) (lf 1663147))) (node (node (lf 42333143965709) (lf 3359091) (lf 1153035864554209312) (lf 42333143965709)) (node (lf 130304812884133) (lf 1135001672419213340) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716465226540187664) (lf 1135009369000722486) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958515) (lf 855771899660337166) (lf 958515) (lf 958515))) (node (node (lf 10182728842672787832836) (lf 86870344515614) (lf 972880885416919088) (lf 10182728842672787832836)) (node (lf 12148170915) (lf 1144031961552699420) (lf 12148170915) (lf 12148170915)) (node (lf 189121973256216) (lf 1144031961552699468) (lf 189121973256216) (lf 189121973256216)) (node (lf 1108019664322756792) (lf 855771900062990356) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 18144022454295) (lf 116560313229364) (lf 118760007254104) (lf 18144022454295)) (node (lf 140200551866543) (lf 1026937273877037086) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705812644005) (lf 140752723673156) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 8560009908611962896406) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122887) (lf 3457359) (lf 990906273405468698) (lf 122887)) (node (lf 7046832169) (lf 1080981567239487574) (lf 7046832169) (lf 7046832169)) (node (lf 1663171) (lf 7896134300734210031662) (lf 1663171) (lf 1663171)) (node (lf 16980484325) (lf 936853185493598220) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723245044590043142) (lf 3408255) (lf 855780697229885476) (lf 81605370723245044590043142)) (node (lf 11142328842871013425166) (lf 116560312565788) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1761491) (lf 1135024762163740726) (lf 1761491) (lf 1761491)) (node (lf 1728691) (lf 828740403070435342) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279848181766) (lf 1134993976442454046) (lf 936845485825196080) (lf 84023517546408279848181766)) (node (lf 103916265447589) (lf 954857689606094878) (lf 103916265447589) (lf 103916265447589)) (node (lf 1802442) (lf 9371981930616901648462) (lf 1802442) (lf 1802442)) (node (lf 1153060609204125884) (lf 7674638249566820237332) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 87971601760398) (lf 126452763508790) (lf 140750642462788) (lf 87971601760398)) (node (lf 97322144410151951708749891) (lf 783720896786710572) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805324288167) (lf 7231790286609372577804) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408159) (lf 972880883672088598) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598057) (lf 3342685) (lf 855775199403229216) (lf 598057)) (node (lf 3020251147) (lf 1135033558861054054) (lf 3020251147) (lf 3020251147)) (node (lf 52232238784587) (lf 9372026949020989390894) (lf 52232238784587) (lf 52232238784587)) (node (lf 17114734831) (lf 1153049057351761932) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473615) (lf 98965106622492) (lf 7674737337554715590692) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 927843783054671900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406036) (lf 8855364999165921312826) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 1153030365788028942) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 116559776358444) (lf 1153029269094957112) (lf 5972893717)) (node (lf 11437512781245968695318) (lf 7600869293167915466782) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1576329145188204574) (lf 8855473100950141190230) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 17249067261) (lf 936853186030469140) (lf 17249067261) (lf 17249067261))) (node (node (lf 2617548835) (lf 1135009369000722437) (lf 140751447769168) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1135001672419295276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 747674506507796492) (lf 15638257893) (lf 15638257893)) (node (lf 3440941) (lf 972859989193064470) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 104464745021466) (lf 548875)) (node (lf 6641602578041397330052) (lf 139646903238732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1144030865128407084) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 720652912501719052) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 3309929) (lf 140750106132512) (lf 1812045835)) (node (lf 11068532859376786243596) (lf 1080950779503951900) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071971074416656582) (lf 8855401024664405458996) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507057660081) (lf 738668406630465550) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 131950455947292) (lf 1153029267886997542) (lf 1543675923)) (node (lf 132503030833297) (lf 1135020364117164060) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804116066455) (lf 1080977167783411788) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985305) (lf 104463536963604) (lf 17248985305) (lf 17248985305))) (node (node (lf 18143888236557) (lf 116559910576174) (lf 118759873036376) (lf 18143888236557)) (node (lf 104466222637226) (lf 116558836367390) (lf 104466222637226) (lf 104466222637226)) (node (lf 1892579) (lf 140752723410980) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 104463671181334) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3260741) (lf 12617236506) (lf 1597587)) (node (lf 1035920284480454790) (lf 125358553464839) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 837765193303277614) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 792710506539778060) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 990879885260718112) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 837765192095219740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948559) (lf 139646433067062) (lf 16174948559) (lf 16174948559)) (node (lf 811059) (lf 1153009475066789902) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 116558835990533) (lf 140750106263600) (lf 117110136283283)) (node (lf 837768498751226002) (lf 1144039658134208540) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777879) (lf 1144052852273938508) (lf 1777879) (lf 1777879)) (node (lf 1040507) (lf 720657310548230164) (lf 1040507) (lf 1040507))) (node (node (lf 52229017165847) (lf 1035926877187244037) (lf 17181425758) (lf 52229017165847)) (node (lf 139650796044462) (lf 1144030864188882974) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229092) (lf 855762003921321996) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326229) (lf 747680007824130070) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3244369) (lf 118753564753946) (lf 1171591)) (node (lf 12416524455) (lf 1035953265466703877) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 963886880167477294) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 1153029266142167052) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 3539327) (lf 8560081973902582349860) (lf 113811198713999)) (node (lf 97318524510351) (lf 1135006070465789980) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728659) (lf 1135039055815114806) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 140750105985038) (lf 8389566517) (lf 8389566517))) (node (node (lf 711652314142883974) (lf 783720902088310828) (lf 990888681353740336) (lf 711652314142883974)) (node (lf 134702591025301) (lf 9371720695450234617886) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718491165) (lf 1035945576267300950) (lf 68725718491165) (lf 68725718491165)) (node (lf 1720444884832141422) (lf 7674674278363839266836) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 104464276177038) (lf 138547391594550) (lf 936857580453101638) (lf 104464276177038)) (node (lf 13624729795) (lf 9297942734051098345516) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 666609716973174796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244321) (lf 936853186164686870) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253511) (lf 3342687) (lf 7305703374689027883040) (lf 1253511)) (node (lf 11611234467) (lf 1135039056419192944) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784527) (lf 1135006070465806388) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911055) (lf 846758103335731214) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 102263641554972) (lf 6789194543922755797030) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 1035930175722176540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1035944475010842682) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 972855591146553358) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 1026915279751708679) (lf 140749837156408) (lf 10268893333)) (node (lf 3825655849) (lf 9297969747952281223198) (lf 3825655849) (lf 3825655849)) (node (lf 17248788689) (lf 9372026971011221946454) (lf 17248788689) (lf 17248788689)) (node (lf 17249050865) (lf 7969876226739257507860) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013854883) (lf 14227701765) (lf 140751984640088) (lf 12013854883)) (node (lf 47834058006599) (lf 8486340038001930223660) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 104463000092684) (lf 15638257865) (lf 15638257865)) (node (lf 3359023) (lf 1044917583902130198) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 936845484885409818) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 963883579015348302) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 8855473077860397006892) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 846766899294666764) (lf 1941731) (lf 1941731))) (node (node (lf 2885902347) (lf 3457387) (lf 104464342827040) (lf 2885902347)) (node (lf 103915460059277) (lf 94561624227868) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071970524325265550) (lf 9298194940028278063156) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9445818464107210014896) (lf 882783596853805070) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10134659219) (lf 139646903238684) (lf 846777896827027504) (lf 10134659219)) (node (lf 1080961229026328720) (lf 126458065109020) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076770979996205891734) (lf 126458065109068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443449529) (lf 81370168901652) (lf 16443449529) (lf 16443449529))) (node (node (lf 51129237069837) (lf 1035923580733145134) (lf 17181409374) (lf 51129237069837)) (node (lf 139100906021045) (lf 1144001175227039774) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 103365904982064) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 1044917583901573142) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3227975) (lf 114361960628250) (lf 106501)) (node (lf 2751782949) (lf 131955623501936) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 8412553062806469427246) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 7674674273965792755724) (lf 7315693645) (lf 7315693645))) (node (node (lf 774698310208405636) (lf 3391869) (lf 1153049058693939232) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 963865983540641820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948497) (lf 1135020364117164086) (lf 16174948497) (lf 16174948497)) (node (lf 2007267) (lf 747675609777618958) (lf 2007267) (lf 2007267))) (node (node (lf 954862087049461892) (lf 1026907583170199557) (lf 104465416568880) (lf 954862087049461892)) (node (lf 64324987297813) (lf 1135039055815114780) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777877) (lf 1080980472626806862) (lf 1777877) (lf 1777877)) (node (lf 1711436586065756252) (lf 7231862348601457147924) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 52228882915343) (lf 1135006071070359604) (lf 1153030369411907652) (lf 52228882915343)) (node (lf 3825606689) (lf 8855464062964560855070) (lf 3825606689) (lf 3825606689)) (node (lf 1892455) (lf 5534689831825006821388) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 792716004097916950) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3424599) (lf 140752253059098) (lf 204807)) (node (lf 15637749925) (lf 1080989262411497479) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 1144030865262624814) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 936825694615896076) (lf 7584210991) (lf 7584210991))) (node (node (lf 6420178585566483398790) (lf 86870344319004) (lf 1153022670682914852) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 113254932594716) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510599237829) (lf 963872580610654266) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 140750240202766) (lf 2007253) (lf 2007253))) (node (node (lf 963857191810515078) (lf 837764097616855084) (lf 104466222612536) (lf 963857191810515078)) (node (lf 9002857885867424759972) (lf 783713201681711134) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2072797) (lf 1080989269122482276) (lf 2072797) (lf 2072797)) (node (lf 141304358887615) (lf 1153022669609173012) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214846481) (lf 102263507484730) (lf 990900775981645894) (lf 2214846481)) (node (lf 55530505183301) (lf 8855247897879028072492) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 855766401967898636) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 140750240268310) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253509) (lf 3424613) (lf 1153018272367902752) (lf 1253509)) (node (lf 12550791339) (lf 1144052852877934716) (lf 12550791339) (lf 12550791339)) (node (lf 52232104501263) (lf 116560312762420) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040714415) (lf 675618011176157198) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 14228168732) (lf 8560081975002093977638) (lf 9731956877)) (node (lf 3288719401) (lf 113254932774940) (lf 3288719401) (lf 3288719401)) (node (lf 48934106488855) (lf 8486466146488078221370) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 140747018584078) (lf 2023655) (lf 2023655))) (node (node (lf 10805780629) (lf 1080958477495304236) (lf 118760008024152) (lf 10805780629)) (node (lf 12416622745) (lf 927828389891850270) (lf 12416622745) (lf 12416622745)) (node (lf 14564335777) (lf 9372081023002843512934) (lf 14564335777) (lf 14564335777)) (node (lf 3195139) (lf 936830092662407188) (lf 3195139) (lf 3195139))) (node (node (lf 55528894308389) (lf 117653516156933) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 1080958476085723180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241449) (lf 76972122390540) (lf 15638241449) (lf 15638241449)) (node (lf 3309873) (lf 747685501624123418) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 104465953128474) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1080977169192976462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 9372080991117006307372) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 1153011673955860492) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 3441009) (lf 891800693458386976) (lf 11476787339)) (node (lf 103915728511117) (lf 116559775629340) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 963872580610506806) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818463007429755056) (lf 1044913185855062030) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161207443) (lf 774706006386376734) (lf 104466222546992) (lf 14161207443)) (node (lf 3691421747) (lf 1026938369496236060) (lf 3691421747) (lf 3691421747)) (node (lf 1549287205854838808) (lf 1026938369496236108) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 15638143161) (lf 6125039689778361270292) (lf 15638143161) (lf 15638143161))) (node (node (lf 51129237020685) (lf 1135002772535476270) (lf 108864402604102) (lf 51129237020685)) (node (lf 138551150198964) (lf 8855364983772758523934) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076771388835266596) (lf 96763667791920) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 855771900197208086) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155205) (lf 3457357) (lf 17181425690) (lf 1155205)) (node (lf 3288670245) (lf 139652204838917) (lf 3288670245) (lf 3288670245)) (node (lf 5167996995) (lf 9371783754641110941742) (lf 5167996995) (lf 5167996995)) (node (lf 7315497005) (lf 972880883000999948) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789811215) (lf 3506557) (lf 8560036937906308562980) (lf 43432789811215)) (node (lf 26941189316623) (lf 1135002771930857500) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 138552693194806) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 7674638246268285353998) (lf 2023635) (lf 2023635))) (node (node (lf 47832447049751) (lf 1035914784774340638) (lf 1153029268558086192) (lf 47832447049751)) (node (lf 103916265447603) (lf 6641602572536254922782) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777817) (lf 8486466157483194499150) (lf 1777817) (lf 1777817)) (node (lf 141304224522429) (lf 6494001592850987663380) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521357582479) (lf 14228168758) (lf 1153035866970128452) (lf 88521357582479)) (node (lf 21475229728) (lf 9371981904228622581790) (lf 21475229728) (lf 21475229728)) (node (lf 108203214782563297027211302) (lf 6493920523659648335884) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195163) (lf 1153022669743390742) (lf 3195163) (lf 3195163)))) (node (node (node (lf 335889) (lf 3227993) (lf 8560027928508030550048) (lf 335889)) (node (lf 1400875) (lf 1144039658738401380) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 9298185929530488422446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735119) (lf 1153040261258608652) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574514024582) (lf 94567060045852) (lf 936853187104210980) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 131948911968284) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510330671253) (lf 1135009369000869946) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549813) (lf 1153029266276384782) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410071) (lf 94567060308012) (lf 936853188446388280) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 9297942726354516951070) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641437727) (lf 1144040763417411686) (lf 52232641437727) (lf 52232641437727)) (node (lf 140754603065534) (lf 990895282047385620) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 10805829785) (lf 1035930177802911802) (lf 8560262142076933308496) (lf 10805829785)) (node (lf 11953940561512800755716) (lf 116559775711276) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282128667113555558440) (lf 8117243009348296425484) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260711) (lf 891795195900248086) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3359079) (lf 7969822190140798730272) (lf 1384593)) (node (lf 1417261) (lf 86865042718748) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 8855364995867386429492) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 855766402102116366) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715085) (lf 125353251864604) (lf 8560118003799113007142) (lf 10805715085)) (node (lf 7583703085) (lf 126450682920988) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215151126) (lf 8855473085556978401338) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 7969669061156398088212) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 1144008871808172037) (lf 972885284268736580) (lf 14563942553)) (node (lf 1414197357163462682) (lf 1144001175226859550) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 120960776274080) (lf 792710508485935116) (lf 120960776274080) (lf 120960776274080)) (node (lf 3514795) (lf 8560262109091584475156) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 125353251864652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 7896134299634698403884) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 6125039685380314759180) (lf 909421) (lf 909421)) (node (lf 3522869) (lf 104464342319130) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p35751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e5439085cf0a5e4e4a9cac6f70df24e4e53383f114994e462c69390908b220c4578844a7231b542f985aca71f14ac288538d914621e29c5c53709d14d6632c85ba8f1322b43c480688fa7214c0ee881d0fa5129e253935900d14d76034935d03f54e2643b88af11754e1e0b98088a70b216c3d8c8b10f614e0e29f8088a6c305f49b048a9917222a4359536983ba4da43da537fa6fe049c9c0c85d0f4f22cc3d3537f8836149a9bed3650f0d4dee0878142a52305d40a74793a5221e4a9bcc409092d4dde29f9375896e02229b9c321064631ba9b8c36726df23249b6c8af100922ae45788ab0d65217e456885ea6d71f2c3cdc8b10f354da645687cea6cf4d0c40c484d909a4d964598792a6c705fc9b0c10501114d7e0838088a6bb1f543c3535ba43a200a3c5c52700d21e2c43053598f1222b4427535786620de252fca5d14be02229aad20507754d4e0c08088a6a30c1c33582ea89db131c1e8840489cb139435c84eca69f1afc2a1534d87a20f24271534b8c7a1ce2971c67525c54cce379933290af22bc42b5349830209640848088a68f209440d5345900e4d0e4518884a553184c9548818a6830bcc162533f8806173a99ec8c310261aae397874f0d560df299dd24711694ce62a586bf0ec14a9e39892a6a57f18cc95f52ad8b164ab299bc6e90cb21d3299ac6230d861522999c13f06d14cc61f885baa65f1764341532d8322066c787532b918a207a994c2f3077d4c9e3e587bd91621ef28ffc78b00d109f6313827b04fa47fa406c3730f9e22b4406481190da2042985c52926154c9644b8612a647199c3ac52f18c8a110c97853218d72150a98fc13f1fe14c7637e8758a6370fc48ed53198e5a1bac3a853178d8e0cac19692d9a5b2152a3bdc77b116d4c5624d8684a6271b343c1c783116a1cd2988c2770c514c3e13b83a70cea1d843608392a61b035424952efa5de215a985c4bf0a294c262249243260d1d4e3978752a60f09f41c853058cbe1d4a981c6670ebd4c06396863d05e61ce41df92ff916e22e441052fd8cd249e297dc6ed0ea14be61c986c70a894bde26184c5006514661d48760862f03341884313862e01fc18945138a321afc28952f58cc24bce39786ed0e9d4bc63348628a5df22bc46452ed888a110401952eba56e4ba639786e90cb21d3a973c58b0b7d4b962c7866f08061bfc2ea52e3874e1d6a970c251049616ba96fc58f0b2608b2449c7831126184a44ac6130586225445c87f0a5bb1cec96dc613116a231444952d98892111c01952d78732192c15752d585fe1a0a969d2b111914b462c8859300654b3e375855d0e9920fe451883ea59b18cc24d843d0152117a965c683259322dc45c889ca58f480c44d52c58c664abc34187ef118a226a961c65325831cbc3a752bf85fe1a1295ec0d504ee0e9417552bb84ee0baa95cc58d0c9249e295bd2a111851df62c5881510321dec3be87f11102225c16485bf08e6184a95ac5bd25671fcc958c8af11054abe13082f50585482e9058612a55b0fc42df52ab82020c62954c8a3112d4a9e191837ca3f313048fc474d8e5e1d32952c54d0a854a8e2ad86dd0e854a8646288b4a53f1cbc3aa929d058d1fd645187f4a53b1fd445188caa53708ac338822ea533014c115867124c14a5e034880f0f1722643c552958792101a1afc043049607a4109435586aa1aec1af52938f4e4a4645987cca51f131c2a2528d82360464364528b864a0e2a944c0410dae1b6409c5287808205e404452858b9210ac93952838b1e172c31452818dc60d6293fc1e9042149f636c8358a4f70d6437285a507cd49e61388628a4df09b493740b7807e0aa405b527380a649ca93bc053049e022293ac3ad0cea0ec2939c22f00621022938c17d03c549be33882e8a4db01542158088a4d7179c10950b7a16e19fc853526986f2499e36c835ca4cb0d1c1bc526381fe078a059c03f01651f5645987d4a4bf014c92f52618496014c0f4822ea4bf08bc00e8088a4bb014c12682308003003c002800100d20fcc3c28833916220ca3e3c81511721f1a92dc72f0dda1d5292cc4350111495e300873b24ab22d43c18813114e0df430786b28c03180430386b306fa22ac4578816a4a7155429b8580a4a3045c09b524f89821554913524d8cee125a925c4c72422152c924c447080d491e4628812870b1cbc19186ed070a487c3a75245887a117a921c6c70a95490613d827d23fb47f42a5523fa2e638f42299174a47b0e848be52178b121b4431c9216a4770db41de5239864a0d7291bc58d0b5948d630d8748a4671ed4456879ea4631cbc0c2922f84ca0e02411c8cf077e1e063c08822a45b10bc39041bb827e06ea915c7390c0e0df2914c4c7244f110c2a152258886152a911c6cf0c7a1cd2910c4c10a91486e3979220a42b1cbc90d8783116a485440a877b118e48863a887530d4217fc39a521586fe1a9c90a521f918e487645c8814a4371cbc40988c306fe1aac3a8521986420df290bc1f90b3d48561c086070e69484e3cd88b110954846221920f898e152a906c72f0cc209843a78613118e482e45c8894a4130f2421286d50dae0f9a903c2f30cc20eec3a79205903e480e46288c28eff1dfc46641a181520682900c4c70a8547fe2a491fd899a133c01951fb879e10328fcc5590a8547de03e80830635) (ReplayFast.packedGroup 6 0x18d436685be910b1cb40208043110a26c44e386d9064a29ac376835b072a0dac9038972910b198402080430dd24ba446188cb118a228c40f88851c4e1b64192835b06d6249c0e883bc9c4f26ac4d1821d218129ae02080430db248e2493d2e91196228c44286e90cc2010401f87ef043a3d0471390c120d6066447f47ef93861b349d543b9877201ac03c801d04564e840229391273201ac03c801d0456010c02289d31342297453583af13da162432e86f1043a441c85d82690b2e4a9c9b385bc877301ac03c801d04564e8449381d127320d76020804313a626844dc8a6b0db20c9432e821d06ba0d6c1ca836b1302098417982c307724cac3f7492780d601e400e822b27424e6471048e980ea010401f804300f2268c49386d9064a0d741ca831112aa23a417981d31e433fe479081931c0138860358079003a08ac03a8041007e010c4e989a1137229ac36c8325043a0d741ca83111302245c1798e211e7e0664831521988e201149c8806b003a01e411593a1274e440688081d124314ea633484af0929486636792190d9e1cb433093ab0dda0db43a79205a40a0ef2880c077066201e41bc806b00f2007411586cf220248664c993a9132d44063678041007e4eac1b690811eae38ec880819924314eae4e189c7275318d42df53a780d601e400e822b274201149c89399274b01dc198807906f201ac00e822b13a6268452e90fb94d60c7c1b685890cba1bc410e90fb06ca175c40485bd104a221a90cc21d12093fde13492a68e6f1cb439b4f1f84d248626ffcff71bfe064c78f53a383a6010401f933ca74317ac37b916685230a44314539fa542085c17882c2a67b3ccc709819320154bae33484af0d354a862f586650d2d45ee39a92a126793c7678e917aa33b46c42cb919c908f228c4234f1d8b2e45ca526ca4d1c0a064c7fe4a4d831a06646f647838f06204a3f9c8c10f020eea2dfc72d25d61cd2238c4710d861b1435b85bf0bae01149c88a5b0082010c3f9888312fa273c43c89b706b61c7c2748a3c90f307e443c481583f22052238c0452722296c3f988830b7e010c2388a4d136e3c7492f83a121b129364be85d710f2273a238c7f3110625f433584710b7e17ac53380452722296c020804303f226dc36c89cf1e3a497c4f48d8f10362094467939f06b61b04526539f92fa273c4f48d8f1026231440f81d1007e0dac1dc8283074238f292fc277064a0e4a78ec7f3110611c402080431fea3c743f9888312fa11c47fa85bf0bd6299c022939114b618e4335858900821c7c9d18a3d0d3615c42724ff580ee01d41d281e29bfb0c9418e89e9112f1cc4134837c8c274d149ce4471808611c487180452722296c2df85d70fe6220c4be8471139e21e44db93a100ea01e403b85eb00f6497c3358041008637f434d8613147a225c78ec3a106a9225e38f88969bfb01149c88a5b0b7e1fcc441897d08e2273c31c866b0bd6299c2c4939f128e010401f80431222074c6fe8f1d03263fd243cc6390b121b4418f836d0b360ce43fec87911461ff29d0c6390b121b2c36c859b136e21e418f836d11461ff419c480587460e2a238c7f3110625f433585bf0bd6299c022939114b601dc03a8041008601e403d81f9136e1b644e7925f08e21a6c402835b0d820c944f48d8f1036209446793a0949b1d6c52653a1a64629369748a74900b25f40fc89b70db2273c37885d70b120dac38f870927420b9c3ad827714ea27a439786590646363c40c88171036228c4578825110a2014467935906ce1d541f6813b09f6144c52653a192fa07e44db8613147a225e0208043008a13a436383a106b9184e03a801900d609dc1d282e90c52120c06c44718b7e17ac53380452722296c3f9888312fa07e44db86d9139e1bc431c866b0bae162402080430d264e841ad86c1064a27a439882651b1e206440d88a3104a221444b88cf27461d6c53a86590eaa4d6430983ed087611c42478a22a747220c4be89cf13d2363c40c88a3112e0994398866b059a18a421d86130cb6110c51153a18e3e16129cfc2cd074a0eac31489e914ea10ec39882651b1e19649544d8f84ca4a9a441c03f00860c1c13682b0902b1b442c4863905e609842cd828910ee22bc3f347f38b7e17ac533899f0cba175c022939114b616244e786f1043a16f44408883110a22e445788a3102a1fcc403939d136e4e7c6c7897d272b0bcc9ca539f933e01d401f804300f20bc418882c304be09a415a839513d14e7618f836d06c94e6e310869aa56b1fd440c4da98cba1bc410e92b5058d369e46287ee9b1f00fc02182b104be09c44f492a7139d16fe2df80431b1e16fc022939114b6369c2cb8da8a6fb4df40345171859e0b5c1c940b180d24df405850d78cce1d6a2dfc9cf0b7e01149c890d714b543ee0218045217243fc2cb90faa2cf19942e850d78db226dc03b8043008a01e41b6837922e2435c2cb91668b7f16fc53a93998dea4c8a9cbd247103d16fe2df8a23221f19a42578694a18316240218045218216f42cb910ea72b098416145bf8b7e157452693938df214bc39045bf8cbe1cbc022939114b616249c986650cd6299c4cf86e90eaa232c45188850b7e4e5c39045bfa72a273c10e85bea727197c39786950932283421e939308f2212443888cd272e1c843738754a72f14dc51e539387da)) (q (ReplayFast.packedGroup 6 0x1ffe41287fe8fdb20943f6484190e221023e4c8710f911f1643887c490df228c992486d914622821e3c8af078d1fee45787fa90cf22bc43b481d903a21ba432c81d10cd20c640e883090a72074448483b903a2192415c81d10a5209e40e883a8fef21b444747e190da1fda3edc86d0fc11f6643687d88eef22cc3bb47bf916620aa3c7c8b30f7d1e3645887da8d67229c35943c7904e0f1a034c78f00d11e1e3c680688f0b1e1c03447798f0a01a200bc779002d1dde3bb8016a60b1cbc982437d8e620df21bfc73106fd0e0e39883828e771cb439d47398e5a1ce22cdc5890b3516762c4859c8b3f16242cf524980aa4922240c0550901440602791009037191440d529180a24a428b3c58f22cd13b602a84eca6a309b49a8529984964a6294dc05325354b862c692e0a52b015494a52d784e24b5a95ec67725794b3e32f92cea4ff092c93f528584a24a1205bc103016d08ae029822a845b014c116422f80a608ba119c0530465102602a8408881b0154206440780aa101a202c0550809102e02a840aa3f701548fd423180a608c2108c043042102e601f80b8816b00fc05a41f38b2607ca09bc041026d04ce02081328263010409840db809e036a06fc04f01bd17562c785d4a4a30104928415180a205420a9c05102a5055e028815682ab01440aa40dd809e037206bc04f01ad036602780d8817700fc05d4135808204d20a7c051029d04e602081388b5f16342d745b38b1a16ca2e9c58f0ba517462c785d08b9f163c2e7420f8086083a10ac0430429084e021821287cb01141f243e3808a0f8a1f4c04507d10f9e02283e687d701141f552238e5a488a2d8c58d0b6116d62c685b4a20f013c883537f8c824e4296fc05325bd48260229208a6f30ed48d7531b8abe4c6a9b3c6f50eb14cfe06b809f26570284314531380d204943d38786979f4c4c17c82ff179d4c4e63282f31835497e204859107a21b228cecdd51df6064c7c544c98992132c01946258c4a467290cc167007a4dfa8cec62301464b428bdd0f1222e0d847d850d3a11e45741db912e90930db443c81f921a616e485c477f8cb216f23aac72f0cbe11f43aa877f1091441e07e8483220112062409248a203028406c50d7809e014c17450c18b1a16bc391825513d942ee85d855d0ac62eca85dcba120d715846a14ff58daa17cc3904f738c7207e41444f578df219a42c785eb267d14ee36b853b0e49206e187881a9e8345bc1db90b49e7f1ba43758d689cd7070c2c24e279dae0afc88645ad8daa48b42d64df59bea0edc710d01b031e38c26facf57031a40926d2c6f90a2a1ae43924d918df21b5c29587248a67052c2998d909b2b00ac22293789b231be42898515084e0f44203472b8dae4e2a394c7290d6a1caa6c5cd7b0b0d362622280d1014535ee29e938294bb06340cc8df4943705d40b9872493db1c84391893d83020de249cc53f0b09135636b84d50d912416299851291d31b5c26086c891873ddc739846d1ee522de76a91a308da467a441ce8d1b56064c735481b8cd212cc34d44ad8cd217e42568694900b162c32e86f11009204e13487ee900b08742de47ef8cc21e0e396917a8d7b010402286bc8e9f1ae428287248e6b1b3431a84718e5a1cd21dcc58f27410d761ae88830cd611c4396804527220ee43c187ef13ba25b413289c30dda4a9c40d8825119e4ba43a78a510cbe163c2f586f70ba24a8450d86950b9e0b2c24092828fdf11c43c1835d11060ee402293910c6a1b34402872d0c6a1b3439a88b5118a204c02180450b7e438c3f785eb23392016441872d0e6a22d44628813008a4e442df87ef0b1e1bdc6bd47ef8fde25cc6c789de8f0711c41ae888307724e643968045272227b452e898113a618d436687831b1d0ee6474835d110611c402293910082010c6c28d89100a1b64192835b06d6230c1dc872d008200fc021896d11fe438c7b68e4d0506067c1dd92ff26950ee6441872d0d9a18d439a88b71172208401f8043008a438c72685bf0776467414183b89187010c19286d900820d6c1b5804527220e947fa88c312724e8c47f48c38e5a18d436687350b7e22dc45c8821077a0eec17892a1127a074c482480588e20d744748d851b1201149c889ab0c6a1b3440286f70b7e26c2402c47106ba23a46c28d8904ee1cb4022939113561b3431a8735116a231446188831b16201403b80790d760de439192e90bd626c26c5d2e91362163c6bd4d899372497c48b83a51fea4e8c4a54d858dea4b8a3f4c8a30fd123a61ae8077066201e41bc8883074623a26bdc66b0bd6174416892a091d301040218885a1ba3d9419a915c8d7b14dc27243b98bd625ca1aec3b906ba369435e9323075d0d761dc86bd0b1e11c40229391008200fc713888506ba435c1d48d8b11d2248447081d31b0a35ec0c98d8891d3163c442835d075223a26c5c07700ea078a474c06b00f24b7c2c7807511d236446ca821d136224f41ca831112e6241417981d31b1536462c78d9114d608744d8435d9c4207441ae4e278772163c23880452722440435e858f008a4e4499193a4877311c4022939124320ee479f874b00d6007403c822b075e4e848868e270cc21cb43f786ed043a1d3c52888c30c6a4c4a79fc3b9008a4e44035801d00f208ac9d0888580d601e400e822b110a389e4c98997124f) (q (ReplayFast.packedGroup 6 0x1364a79d48b02661b6494654ad8c5e52b2a78c4170f1153be0438318a9db48ec97f94eb8c5e53a63678470a9cf186431382aea9cb192c36f8748a9c7059c08784f70289136e26884db0d9153760ad810f0372049ca6e80c4a9c3121c06d54df8b420f92a6ec7a90f3d536e2d483e6a9b316a41f254d7821e049aa6ac12728fa229aa69c1eb0425534612b802d251a0d4ca67c5a704255336125822aa99714240a954c98daa16baa63c7070d9153160888193024d530e3d0886aa983179c1f247ad8fb21eb23cec08d018a02b49b2879ca97f136409954bd822a061c0a187b50f8116962d284db07cd1e460c387bd0f2152ee04c80f701b11aae90192470d5552e6410881f243a480c35554b78e6252d4437881911961aaaa5ac6a90d5e52ce96094b1a43e0df2a57c103016952b6965873a86730c7c1b68338a95706b40ae94a1022a1e7c3da8142a953107c07984a6a94f0ebc06a83b0a94b4e242cc54a381ce039483854a1812a0312a4fc0f301d23a8a79bc039007a00ec79b549d85be0ed2a4dc669092552663c387f70bc5525e2638514a92b132428a48a38dd24ba496988a2a92709a41625491884a4a7a0fdc1e703f5523e16b80fb0621523619293f187224fc41c6548b82f604e2a44d2b70e71521e1968390a90b03fc05d548382e20552a40c0f901b951fe092947d8f4e1ecaa3dc66f0c5151e607b80baa8ef19843a654758ff60ceaa39c6df072e0c943a2861b072151c609f8f9ea8df090c8ff546d8f2e1eaaa35c07d0631519e8ff9466a8d304fc379945ea8cf218429154658da61c82a31c64b07321d12a30c84d015d517e1b6831f06cd506e130941aa8bb18841c9545b8c961d12a2cc1f507aa16d2a2bc6e50d91515603e8132a8a719bc37f84030b9d51460fc86d10b35513e3308752a89b1c342e7544b8dbe1d12a24c6d30e49511e303873aa88b09b4175544384da18a2a20c1f90671509e31d9426a87f1bd429b8720a87b04fc0aa8ff087171d743af86c1071550ee37f86c8a7cb19bc9f254398daa4f42a1bc6f50eb922e606088b8a86b1bdc2ea54338d9e321a630c66118c150c6367873aa8470c7c3679422a85f1bc43798d66a85b05bc0a7542b841a16baa14c21d0585509e31e8bf6a84b4b4c40253458de20874402934506c9508e2c586f111555086192838ca55f198c957541f8bae1742a0ec6cf0e6d506e0608663058950660d38fd0a82f1acc45a54158f121e7aa09c32306fd50460ba8154a81f093c118438b8c420e2aa06c6e107c9502e65e94098aaa501e2608544a80b1b5c2735403830a0dfaa00c32506b14ffe2b19304a7fb0a9c31453fb82e2053a9fcc20d27ef19242da53f58cee18a29f9c3250d914fc613b83b4a7df231c3bd873aa7db18d4366873aa7d709c494553e984060aba9f3c17d01114f4637b93d0a7cb100c24751f9a3f2186495153e3879a0f8a9f0c6fb0cda1d629efc63d08e14bbe90f875089ff4bbc27f53dd8bae0fb42e753d18bce4b862e785d30c2a19c497093d104554f6e26084e2a7b34adc23853d78ce2173a9eac1eb041d4f4e3268628a7a307a42d753cf879210129e6c47126760dfa9e5c1a71fad4f261f284e2a78f094411553c583de08aa9e1d28d068604c29dfc085010214f49df53c18c3e152a9dfc1e30b094ef61ec883100d1428632386db0e8517d685690a109ee3ea22d6c5f50b594eee13b82eea5bb10f496e53b982e6053a9dbc4b10b094ed612e85fca76709641bc53b182f204c29d7d28d02613d067a09152a75b05143d88778a7571b6c3239256a74f18643a153a58cea4d9a9d1c5370e514e8637788cb11924d0c42b88a309fa175c9c8c51d0e514e2e22191f8a70718ec39c537b8cea4c729bbc63b0e754d8698e861f241d4d6607e80dca69719cc98e533f8c3e1d6296ec72d04d24b72998c6d30e454c962eb8598a5f71bd493552c581f60372957c26110dd124630f8490a53f0f24204527ba4162202935c6730eb1499636992578aae1d0a3bec6630ef902c601b80b0a497011493d522f84aa49aa915c72d24ad481e396922a9e3f013c99f453380de14ca6cac0211b2936a625a937694bb0bd496246038cc24a7a300c6030c01231639792068b5b16342d648b98b1636a2459c6ef266122c602a924a8eff162c3bf474f8d7e1d3a457c19b14b922b63988f1e914f01249bd48a38b164d62450c25926c12266398922e91231cb49a5488f82e60de2446c657255d21fe39792fa90ef095493243818e620e022ccc5890b31049601c81248b77162c2dd41fd807607f20ffc03b03fd07ee01d81fa87b700f41ed43d9807a0f621eec03d07b902be01b80ae815700dc05540ad806e02b20a2c0490289050e0248142828f01240a3414180920502094c0390251030e02380c2818b011c06240c7808e031a110c04b0441087e025821e825700e409543df807a0f7a100c03b0401088e0258222824f00e409343f5809a0fd21fbc04d07ed0fce02683f287f301341fc47518e5e1d422dec58b0b791f9645c87e490eb22e443a46b3918a1aca438c8c510fd20064628800802f226400b482f913220ba3efc8990fbd1f5e44c87d68f2f22643cb4851913222323d0c8990f4120e644c8850906f226441c482d915a20b23eec8ad0fb91ed645687b48f5322b43d44825915a20da404c8251011) (ReplayFast.packedGroup 6 0xb4517822e935b26b40268ee700963ae49428ef9289a56440a9544d8a1e0134773802f005a1024517c04d1dce012c75c85cb0d6a1b6490486d5289a3b7c7598597145d26b60268ee700963ae49428ef90a1e05d40a981170db2482438b86d51cea3b7c764835f1d660cd42cb89ac8a1f012c75c804d1dce360c28781750a1210a40a9802f2a46173420455758886124a287c50f1d5e012c75c804d1dce55d40258eb9009a3b9c6c19581005e00b408e822f0a1a021c204558182e2053c0e08ed68a1f01347738d832b2a1434ac0804d1dce012caba8eb88a1b143428786c8ab2b012c75c9595009a3b9c0f79575045d5656126824f1d860edc76455938f9a1e9c092558180963ae402695811dcd49ce042808324e5560694295812b2305cc394558182a64a140168729049e08baabfc11702de054aabac5c90b9a1c82ab9c1e9041d5136109835f04ae17429e3c5d5278e173a86dc6f7289a1b22721ce4321b60a0c8954ac18e0a1c4436446898d1e1a243144ab780a2013c0e74aaba62e49022e9cab50ba62b045558abf2ae62adc30b8ab10c7611c445a9203259e55d2920c393157b189c92045d38ba62af49ccc76d27314ede3b493b6aabf0ee49509457049a557aa31c6d328c5515e33285eb0d29430636a85f321812ace2c786ff0d3d2ab63d087c29167190c1cb944a8d3f12fca2b469d8d3e185434e47578b1622ca2e9c5d3158255fc1d48a7b2b02131c55b8aad027e133c0ab86bf2af619cc3ab8ab30abe3fc2ac7c17102a156363398518ab1721b496a5589a7be4b2496a5587863e1bcc35952918806514c55c851b0baa4a44128802d0455561609f8fa4ab03174cac08ac0ab0705cc0aa55818dea1dac9e08758aaff174c560957d8dea1dac3ae557b8ed61d62abcc8bd10da1a022e9c65315562afc31785d32af21b9c37486eb15762adc201852f29ed55e65558abf0c2e55de9ec92c0aa7b080ca9e4ab988061bfc28845d395562afc3178ab30ba62aac55f8617098e2adc9ec92ce8ba72aac55f862f2aee2accabc86530c2e174c55d93371196231c423886d0ef61cec2a68ab50a6e139cabd957d0bae176455c87270b1a1b249468325276155f637c8ab715620fc424d843d08f155eeabd86808ba71bdc2e9557b89362ac22e9c61715562afc3178ab30ca655dcabc957b156e4b3c463877b0e762ad42a688cb10da163c364832506560cb429b84e709c604c4042808302ee4f3c115857f0ba612642eb8680aaf7163c5558abf0c2e1bfc3648aad064a0cb4376874d118e1dec39d854d156a14a428a84e702de04c2abcc55d156e55ce2639572aaef1ae4ab9d573156955d69278ab2aae715542a25571aa6e22d2ab7d20f0c4e0e4aab6d3d90e9955ae3bd84709fc30fc47f05569a68e233c96055678886123aab2c5d90ca24b52ab1d3df15292aae3698aaaaac30c4c17f912eaabf0424188555da58218341be555b85fe0a2296ac63325a9554e0ef85310b094ede333931ca743113c145532583c24eda916c3eb086248b2555caab15692abe21883ea95571dc42ad8537254618ac3258647152a2ae45578aab03f24c9427184e50d7e13149d88724a64b2ae430b83d50986167c273887d02461ffc19e831f15592abe55c87470c2e0e5caa98aad155e0f542618d8f09ce20641a4938d264a1ca230bc6cb0d424e8455c86cd0da22afc55a8aab0a6e1dc42ad92a30e8e2ab430b864b0c860e5c54a8abd155e363c9a388cf2aa6130c27383450d921bd49618ac089871afc26187212ab310c41f2555389c6139435f83490e494e869d08ab0aa8b1dcc92b53a1a7422afc32386cb0ee2495a9d0c58d0d961b3c55a8aab0a6e1554260924f09ce138c55983e1087a554455e86550936554c9d0876b1582551455d86f72aaf179c3935545956616dc94a95552a8a2adaaaac3f1259e1574465884708f14e8655a85370d4a1b2c3948d910e4a179c55b86f515760fc4560855d27424b3aaa9cab30d962ad429b84e309ce1b3c555834306921b2437c87050dee2adc9e78abb07e24622aa8c7750c8217cc2d7834b0e514e5e9cb83baa8b320fc3f4845928b20a22aa7c2ff07755536132837caa97175c1788682aa93111c1f25547827e3ea2aa2c6f90a21550e31787390a9a153ca038c40aa830bfca9fc1d310464b02a9ec32524720d5c0bc8132aa7718bc39c55398b5213a243ac875113954de90192c08b3317642cc55358d7e1c9aa99d2c70e9954c626386c8a8571924a1553c58be24f142ea552f823a047ca63c713298d54b60cb81b30f3954ae016802702925252a94d28d2a31549e0b987170e1654960a99523823e047436455218132547e07b80b4904f004c005846d018a0fcc41387a2aa3b043c0945435a86a17f23e9c0f30fa6128aa8dc32706f154660bb8132aa2f19242d75515800a02b2a89c7b10f1a050410f81a50572035aa88c03701de1de2a87c5c50a0e1022a86c68b0d0e18a2a85c199024d5426088818d024d07de0fb83dcaa0f1b8c2da5505904e1eea24ac07d0169124624884948fc301340248fde860b1e1c3f0830490630f644188798aa0710d42198087010a0de436c8720a8d7020ca3540118282004410f55018632096412d8728a9ff1e5405654fd8856102aa7dc6b50d7e139aa7cc67507561d7a8fac67f23e953de2638510a9eb)))) (q (q (ReplayFast.packedGroup 6 0x44b4b218117023a08d46cc85c72c7a49a2b25d6271d755926b21811f1b32090c12490c5222e591e37b834cac8708d40169643225a08f4b1d56439b32590c36c9522ac8b036475d5643822e047435a870906b15906229963f816a38aab1ec11f005a548c1a694ceac7708bc878563983524052a61c3c9084a0f8a2b3c0e908de0314a618566ac6f03bc22980acac6b023c056563388260fca9b4c15d034e4da40a1563184ba0222b17c45508a644a426b9120ac5b093c1bc562b81c6114c237879cac4f0b7c88f561f8be6190434b484faa460542425c769260520e621484048a6b14d489547d3835a1e36a908eba8a6b14d42aa91288bdb13ec1f94535ac5241b429a80f3224a15d489745358bda58a4836894d2c5a14d40ee45edac5217b48364535ac5241b429a85ed8322405229ac84b0a5258a4836962d0a6a14e43e99125109e448441c8f45008217b40458005001a1e3475d809520291e3601e87cb0f1a1f3c0278089046a1e2420e8411225a448c128848721e2036cb0f840a8bdb010401e87cd26ca1f2c3c687cf20da2534b0e8e2b0bda3aec0278089046a589c3c4804d0092448c7d881171359589e11a841d082244b4891825704a2121c86290f12b76102c0f3961f857216dc11045ed807a1f2c3cd87cf008e03142328477224601542058089046a1e2420e912d0bda12e241cc7cd0f4e20e2427c7cd0f4e58a4427906c8fa71f343d385292c5241b44a6962d0a6a1f4c890884f89ba3d1441cd50920291f4e3e888390f9a1efc20c84510fa60f64b0f846507861014891484bac5241b44a6962d01c2212c07b80fd1c5644940ce845503ba1f349b280ad001657647a284dd22421064427494d83564052427d3650f7e589a425c0e12c5241b475d81b1129a040c892846f2c56066c7a284dd2242106422884a3109e212c416879b07b2003c062562bac5a58a483681dd0f9658ac3cd8451018a448400584dd2bb23d12b15d62d2c5241b4b1580c5001657643e98f4508321374890562dac5241b4294853902c605747a28fb1022e054ab15c7a30f3620ac3e5962b09452536b14906d1d7606c407085350a5238ac085819d011a12c44a68477224610149e783c32242115cb0e879526ca20b43e683d92c5701940ee494d811a58a4836819d0f3a031422b879b22421f2c26e81dd02c63d124a5c94d12960222b14c579225d589e22b819d07b2003c0565625847608dc88b834b218953c602694f0ac47006c011808883d707ac1975617ac2e04cab10d28d02650d361a683410d91587e209846b0945587622b80acac37002c05656198262585e944928cac2b135c1f156138df21bdc2045611826a0d0c1a786c8ac1f06bcad5560d896235eab05c66f0ba154260b195088137026c04e8628a9b710c4a6d5573849655cab04c46d0189581e0d982bf018558160d994a0ab8f00e4ae356038072059c20f95c6ac030a8418940af811a114c05755a58c8a5692affc55b0dba1d1aa30c03f01fe0222252c41901d2114c0469461094957f624184890c5157ee1d5822aabf3099435555f78dda0db49aa92c0a9cb0e6ca7255f5879a0fa2245c641221d0b6e245848d0c510b3e16782db0c5157ce04080b4abe313dc0a1428f82220cd40924287850e181c14755ef8b4e0d7aa37c03b02c20124211946eabdb04440ca95eb82ce57a6a268126abcf00ac06d54bf82f652faaf2c22d0052035aaf1c23703ce07faaf0c25d04aa16baaefc4bf0a561b5c27454d582b6043c0da819529a9577634584b8abb7027c16780daabb3066c949c1dd2526049a92cc10924b1575e169822d0052036aaeac4350971574e01e841b23fd574621684df07c5573e04a80c289c30d3c2709598ab9b0abc15a81010169572e12c888ea9571b0c912473f81ca52aa35bc64b0d6e1cfc3b88744ab931364ae155c7a3fe1eac09355c5811e02aaae1c16f022e04caae0c3ab0ec156fe07d82d7063156f6010806d016956ee04c80da8f2703ac0478792a4af11ac2788d308e7f1adc325873f24ad56e60bb8138ab6f058427a95b582864e169c2851eab67038c8ff55b19076149a430c16f10c11e4e055879303b956be92387f8ab5b009c05a55ab82ba050a417c82f0f6d56a605a80270261569e0668492ab4b0c3c34d55a38fee1e1a309c6f1100a087430955a191ca239c044559f91c2238c044559d885a0f92acdc30d04ba1a5aaccc17902710dfe463921d06fd1cfe39f9334ab2f09541585595860e0ebaac8c3070d2d549e31186c30a95532e12e8378a857021404185fc9b071b8ca1540598092016474549a98c2a186c17540599b0601340258ee71d7226a42e485cd00b21c8439185092a4d4e4619a81311ce949ce0f7832ea4a3192491b49a980963ae40268ee71b0626a4117802d03de0164286927302a5016636b8058935b05d4a6549a9809a3b9c043808313523bc42848409005e054a4d4c04b1d72093c128939090c3045c098450f8dca14341a18d9080b3143c0268ee700b2482476f4059a4a239d40268ee7135a142477884ef0a1e012c75c8059135221842ca835f1d66165c19a8ef90e2a3b2202cc4ef000e015c02c83312b0304a4a26c7af1076147a928c50f0db24942517c3c907cd2186004805700b2147c1ee882f10c126b6287804b1d72013477392851df226b4042808702a6) (ReplayFast.packedGroup 6 0x3d14940906d27a3063480a52819e8a4a0480a42b7a98e449a156c2ad0c360ada940c0272c9d49b60119015031a064c8368e2b02e25182934c027202a02fe0c9963e815f3d14013901524d241b4b278f45015e3ec4936923324d241b40b880bf00c6043401380230036571c0708089086a4494077963ea4db36640b383dea46700b491952699e8a40540c68163017e018c086802d2466571c07580e524971e347155233809a012c891965f21e11b96079818d02c604349498691835644aa298cfb11b3254ba1efd52f224d02fe0578fb1005e3664207869122461b94890841b0832449c89281750a12588c2588404815f3d14031810d004e006c0178d990276056c05f912308561b9489080af08361064893912522560d64836853124da060491987b90fb60f7c75d8487080e036c2db85c9057243c48bd822287bf056c20d91270036043420c9125225610ac1ac906d0a6249b491987b70f4201841ef84652c0a40521efc01b24da10ac01783de8a6306bc20c912500c2056c0818e2b033214c43e681dc8a631e9ca85435982fe041cb1140af9b3202fc89186e5224210ac7a2815b009200e40318023005a0d64298807d01c21de43c487b10f2a1c7c2d3906d28c2041c07c8e2b224a3aec057827f041e084419492808a63056c024803900c6006c017926d24661edc29891fea46705fc83681810b4f0434895813b035e583c0a084ef250a45ea298c17f20da10ac07980e5224a3aec24383df8a6210121accd99017e448c37291211e8a00b4893923306b2083c2d385a30b2a056c024803900c6009c92583df0f7e1e1405a8e2b056603bc071826d224a538475d524b804e02d4715845708a644a4892856f225d169e0ad80490072018c070878a86b348cc2d38f45017e448c0ad80490072018c013801b06620ca4106951d06b21eac8ff80e124da02cc0be8e2b01d641b2919c0bf22463d140ad80490072018c016821306620ca4a8e87ab23fe49f400d80e124da00b41bb82128dcb10ac0138023003600b401794db0b524bdc10983290dca492c24ac7090d9102fe7a2802f0d22125489380bf224220be21894d8817f13dc0ad80490072018c0868027005a0f14417951d0662084c2ca83dd10521efc41987b1017e1e12417c4f70092018c08680270f4a1eac41987b123fe02fe1f995f101c2119405f81a52c8912563488495005a20bc10983290e3e49f2917c13b0046006c01680e1011206040bf917b20da08ac072964a905f04ec01685e7045e1c7c8bd4691882a1044893882f224112567a2815b00721254893882f22421a4442ec4fb225520d638c90d28d230f1421b804900c60434011801b028a1edc41b91ff07e60384232808902fe41b407991252baa1a44897482f886e00b401785a904260ca438f924a892b056c086802d29c61ecc3d38495224216a4109833102511256a7187b30f4e056c24a951d0b2a0cc410941f7abe638aa031c063222e09248968241218a08ec8788235005a36640fb944d29a107de0319117047643c411a802d03ee08ba29ad233028112561e294e3105e0f720fbc063222e09048628249225a00b411a81f70bce084a11bc17f28c107de031832924f9018e11b912d04864314016823500c6083c1098649047a43c4115826d0566009c24a837880c708d40168237225a08f4878822f04864314011801b004e07dc97b8063021a3664198812f069a3d142e6812922461ebc41d88350a6a449a41ad2691f62019c031821a846f008c00d802d004e07dc97b82351b3220d47a2885d2246597c8788237218a48bc384834ca45f1c7c10994cf2a7120d60bc9289106921769348fb10e3e449c27b871f224e009c0338063021a148c42e87a7202a049ca84964f20d9086e27b851e83ef49a47d8922f224607dc198821b2b623d149e8871f224d56c610d81f7065208d40168d9902360d3cb1286c921e251362e3822ea7a313dc0338063289a547210dd22f046a00b489695b1047a43c437b822e83ef48bc11a802d2ca607dc8968243047a4314878821327a208ba0fbd653245e448c9348fb100ce08d4016802f1b321c7c89384f703ee16549e8822f21e208dc86294db22420f1441a8f4507ba20a441987b107ee086ca7148358e124a320fbd2691f6208d4016802f1b32084c862823721e208bc2db85c7251a3d14b2b83c500ce13dc1fb88350f4e1efc0fb5653a45e00b435a87152b6308d4896823d21e208bc94d85cea45f08d4016922f225a090c86295b10daa1b6410955b1846a00b4917912d047a43c411786f7048643146cc928d2ca63d1419895b12ca3594489355b1a4d23ec403380632a3a5256ad887aea45f49a47d8806700c608d400d802d1b321c2421587150e3e597c946912721e23d1411b90c5292a48bc198951d0f5e20ecb2e8522a92b49a40138023003600b401794950811597e2e4822eaca7530cb295593ab260772b2ed2691f62596e27a912a83ef019c03181f72a3959660c99634acaf448421883e6acab10ac2045653841e494410956518e3a44bab27c1932c8759247155269846a590c88b817324d20de2b26c023003610b49af564981fe02d2b23c4f12255590e12090c5049244b46cc8235005a08ec878822f0b8e548caf7c6d92bdd58f638587172a4549a6b21811f1b3249a487882372c8e4312934c1732c92)) (q (ReplayFast.packedGroup 6 0x46c08c8027005a36641ec83dd0b2a165c8628213025e0d4c36480b51c56029c37c8b128003018c08680270046006c7a28017225a0d6400091270846031c80a81f7015e05c40a49125020e02242139123009a02fcae34149815e40547a280272c9e031c057817103ee005c8968001224e108c1ac8f4500c6043401380230036571c093804d008e00143d591231d761e5c07c8089084a4484b1b9642815f40547a2906d015e1b9489240af9e8a031c80a906d031a07dc00b912d0002449c211835900c60434057842d2b8e008c00d802f009a011c8918ebb090e03f42028149011102be0fb80c7023e005c8968001224e108c1ac8f4500c60434011801b005e571c026804711f2448c75d84e9084e121c07e86b5015e0222170c1032b5907de1709123018e005c8968001224e108c1ac8f45021a07dc93696472bd107de38782e12246031c80a8017225a0004893842306b23d14013842d22420f143c681f68fa715d41fb47bfac8e448a3c6c0e101d6038ca62906d1d761e940df80d910661194b2383f28e1f0f7c89242e1818e40541ac8f45021a1c3c09394c524da38aca90842705c11c3e00b912d0002449c211835929291a4621384870809171637b85ce8aeb16dc2dc963a8a4306940f143df81de1482063cfb107be031c89581b520290f7e00b912d0002449c1ac87bb107644ac27a83de897b038cb1f43df88461492170d12501d23aea063cfb10002449c1ac810d016f596c0a1400186b2005c8968f450072018c086802d005e000483680b7224610a4170912501e610841ef926d03323ec471580490fa61de43cd87b10286050427784050812119433784bd04560ae4063878c897b45ec38585d087bf005c89682e1224a1084000906d01e602dc891842906b23d1401c8063005e15d4202846507be3ec40ba90152c4612f475d80472c725054a5043df8072018c89580f307bd15d607985091f620f7c89544bda0da03cc7a2803900c60334895894d11b20f6a1efc049035e0f6e8ff87d103b90b8605b91230852005c013802f05c203f42438405080e036c28386712c4e1742170cf45000241b41ac8ebb01ca58e401385c5021a4a4a05bc00120da0d6400b912d1e8a00e403183db224a10cc05b8fb102ea4054b1180e101fa53c475d879f2c725284111c477225502de0138f45000241b41ed91250b8a10cc1ac8017225a018c0868023003600b46cc84bd07be0384075922f01ca022471581411d7606043dc87b3222e1f6c3d3812506620cd486280b7041e0a54afe95bb057215d417082228aeb10cc25c85750d2d0f7e000906d07b6449425e80271e8a171400b912d082e01341ac803900c604343bc87b107bd17160cc94af1c550f7e1ef8140844743c42dc82228b4f44bc38787032a450f7e0268063002e44b420b83591e8a00e48ff87ab021a0494198836d127a445a1edc04d00c6005c896841706b23d14000906d01e6043401783df010a01f41ed91212b8e066cb0a912887b73d1401c804d002e44b420b806306b203cc3c287bf004e0f6a1efcf450072013400b912d082e018c1ac800120da03cc3c287bf004e0f7cb11842f22420f6e1e2964107b601340318017225a105c1ac8f45007203cc8ff87ab021a009c01685950b2e43141098331024a0664b1f43df809a018c00b912d082e0d647a28039000241b407987790f6253c43e7808107be3ec42d381d310ba229a2d3d06d03ba12f60d7912a87bf000483683591e8a49b480a869103b9000689584bd22460f7c7d88049002e44b41409125084205fc1ac8f450072018c27d846b000210bc89083c507e620cc3bc95110a4303a4925400188d613ec02480630046006ca3080891c56038407c951100023aec3cd81b92c1112f61ef8fb10092005c8968281224a10840bf835900c6008c00d842928c2022471580e101f2544475d879b011a44ac0dc846f018910fe0d9818687bf047c2b68544878f064c04780ef26fa58da1accf4502b6059c0b28fb1224e062488b428188660d620c4cd992c79005e7a28023002e06240b1816720da51348934189802e008c0c49127289a1c7c41a4189a50204347a281270f5e20ec0178189224210c42938521082a13bc89194c12ca906267a29281021a049c3d580172466018cae980e12b59005e00b870d225d005e7a28d99002e056c0b383df1f61005e71592811e8a0434011801b005e049c00b80e100c203ac07780e320da449475d843506b2022489381710502448c24394d103110a067d887af1076086a0c4c023003600bc24380afaa56101200bce2b250204347a281270f561e5c3d287bd0f6248cc05790c50072018c0138023003600b40178d971b32571c20794d90b4e1474b01841b082a4494890912307c60f9497b84e70b4215342e295231f624054b2f808f21e202ac0f382850502005c21f845928b220f440c83c7097a051495381888b8b366436085c50812101c2868465090e3ec48958ebb011a53722d3cf45250238aca6c9233021a018cae3840f024e1e943de87b1005e449c2d3912107c658bc892835920da1c1c0868d992a463ec480a808f034e061a2d3c40f005e3664208841922464494a8783592a4641b47d8871f0b4d0f5e207859507ae0f9489054d9821a049c3d58797015a023c80a54d18b8a101aa67c43107c5513621b8236a503) (q (ReplayFast.packedGroup 6 0x5c06c80031f62020c90881548403000c7d881172501005e05780031f62045c7a28039202a018c0d281bf20da06341ed801720d902fe111804d015e000c7d881171e8a00e480a800100fe018c01380bf07f216e4896825704ba431488b812d23fe1e1c3d587d9051e0d4c0c98e2a825b000403f8027097902fe0018fb1009a02bc08b8f450072000403f8063004e20cc25e8778815f000c7d881171e8a36640b38165224e58f488b40039b32000c0ad815f02c23d1488b80bf224d000e057912700061c0c89740038502445c00080af224e04ec03f8063021a009c6cc800304a2095c38990f122f6431494681e71e8a405419a837310161ec4a89814103663aea001c00309de000404380af224e009c011801b005a00bc89683dd025a092c86282010b2a165c89083e709ae4bdc2a24201800613bc140912d07ba00040178087025a092c1ef8061202a431420485b7222e01fc03180271b32177c44587a70faa0d649468f45066a0a3c100819304fe13860598e2a87bf0f7c80a43f5ab46177a1efd12b005e0004043800309de0f742028465225a02bc89383df084210748929121090e0f8c26b8ebb09ba44a404a8f45032a53721efc001005e021c00184ef07ba04b412590c50076102411385b7080a1194896804900fe018c0138d9923fe1e1c3c487ab0fee1e7c2ef96050b2e3aec88f912101ae48240e1928d20da54247a243dd8006217489143598002020c09d86b90d761b6436b813902410a060579650825b1014b058408815f596c00140a7811a02ba001c0a7000641b42bd912e815f038c05640a7a24a029c0ad815f02c23d1488b91271b3202fa053c02f05023d1408c811b015e0124000807f00c60434013812d02861ec40534295852a18a215bc3c52c650a0601c80490002018c08682b707be0a048ff87b308421e9c896825704ba431488b833502510d4e19a81fb04fe02ca15bc7b70503229c096c1a5000641b400080c7810601fc0f140038006405205bd127298e44b2001c003002f03ac715800100fe56b2001c10d26d2000403f8027031e58fa000c001022e40547d8801720da069c0ae8003224a031c75d8095016e449c09681031c56063c140912310ba52f2140c01720da000480a8003224a02dc893812d020638ac0c78281018e3aec08b8fb10046006c01782b709de583420242b7812a07de0ae81a7297902de140801720da031c75d80e50006449400081171f62057480a81a70092018c086802f016e448c15b91292ba2448401e841b2ba61de43db879b03ed0ade072815d034e0434017819103ba4da43e584ef0f36101423294a0816f005c83680c71d76039400191250002045c7d8815d202a069c0248063021a57c420a87b723fe574c01b91211c56040c05b4281802e41b40638ebb01ca000c8928001022e3ec40ae9015034e0124031810d084e10cc2169123224e4484af895d30f6d031e001912501fa031c0a4d5211c55031e00081171f62005c836815d202a069c075818f018e0772096c023003605ec2198088818f02dc890803d0002045c7d8801720da057402480630f9e1f443c495d3081e449c0bd9622816f000c8928001005e10b4b11812d07c5000e00b906d0002045c7d8901502360464031810d004e00bc05780c71c56547c05b8003029244b401780010232046c057801720da03cc08b8fb1202a069c0168ebb056e448c140846d0f3e20942ba83f4856f02dc01e9121002e41b400081171f6240540d3802f084a0f8c26f91290322071c46a40b7805e000408c811b015e005c83680f3022e3ec40ae9015034e0124031810d005a36643bc879b0f6205040a184ef056e448c05b8ebb2942573c23282b9080a1034115808522f60de409786f72c2d02de00081171f62005c836815d009200bc08c811b015e03cc0318779056e448c0869015018e38ac011801b01ee02dc893817b0852022205bc10d00c6000480a81171f62005c836802f0232046c057815d009203cc3bc81a70f6202da15bc001022e3ec4086801720da057480a81a70f6221740a14281812a58220a4c02f0002046408d80af002e41b407981171f62057480a81a70092018c0868d9905021de43d88149224657c415b4281800200b4017803d0076448486294db0b5204bc1094149885604340318001202a045c7d8801720da00bc08c811b015e031c71580f302ba069c011802d0f361ec40a0814309de597c202917b08ca4a1cb0280f71d7502be2078421082644b40579122818f063c047803701e605740d380490ef21ef40c340af9b32106420f91210292449a00bc00102360464011802f1b3205dc00b9125015e588ca308e2b018e108420c841f082644b48909127224605262d2950f0d91031e80a81171f6203e475d81b3011e00dc070804900c60524891846d2c12031c3cf91290f1205842b6912683ef52840a1846509de10120a4c037022e3ec4024901502360464031802f1b3244ac23796050f3e1e240af9117018e44a427096130d91031e22a952c817f1c2c38b928c815f02bcb149126815f103c00081171f624054057965b022e3ec40b0810d2b6902be0da912a814f5444b1f4017800205dc08b8fb10092018c011801b0502041cb269127011244840b0840f086a109c01e912d224613dc1e280a71052005c3bc40a7805a20cc3e940178002) (ReplayFast.packedGroup 6 0xd8483155f384e20c941ca8390a7d70e549f553158caa4c52aeecabd2bb957c62a285470d8e189c1c85339872618843139338abd31afc2a5482d843a20b2aeed3170721576e2ab94e4abb3026c05a55d7879618a2ae8c101017556ee1e583e8a46b48d41c855b18cae1a0aad1c5e72b371bdc2e85581840e00caaaad55520d955a61e583e2a5170e9494555559c56063c80a555180d220ac251554d8daa179ca1c94c30b65319e040808503c52f466338bd118390fd621083f48803015420080328ec31b0436393c10ec1552e8fb9539820a078a633c2ff05e6319aa97c051009e0732a96c07d01b554ae084831aa5f34be4313854697a30be45e8551f8c3e150aa8ec6330515544e9a192e6aa1f158498c530d8cee4c32a85c277074a0e4aa84d2d51126226aa78c6450d35538e3fa8806a7d309bc9f454e18ce20b9caa585d0a9bf175c341528b84ee4a2aa6ec11702a153662eb81f529b1536e3769203248e4b0430692a6a9b318d4366859aa5b3063c1df43298d8e0ca496c43598cae0d62a6bc5450a8e133c2248032a9a3080c0f954cd8ca60bfcafb54c185e609847b954b584d21cd499d92a6a95311c445a92470dda4a9c3069576991b22d43068c8ca73f4e7c1dc54a384da1914314549f88561012997c2f9265d4bf6322844325f95256014826f2b99385e0548e16a8b31fb4460544b8e5215dc34e5375896a4dd2a1fd4e9267622b2a01c321280550b6190954ca22f18bc88b50c58c5e4312949c1632525509e0bc9610a1b7163c86d53f982c65762261c4d109854f1636093c4a7df05aca54525f80aa497a893c6ed224d17b607185ec87bb18bc1ee43598c5e0d62139c1b304e54da608a93688acf02542b353d9812a581a3c9c18f0f254f3e071952c904f03a4413537d8db255429afc0772a554d6e08b942ca6a7197caaa46098c1252d252ec65714b94cae32992f287b3108c1ec44db80a2136a991c1612be102fe22380bea5ef10d4aee529981f6575a94ac6452b354a063b5943e906b040441a474f84ae1d3a93fc43529bd121621584848a6310b4298526d84a2597a934c42f2c291d5e32d8756a4b303a4a51524b81ea527a920c62f284d1dfe374877e914f056c453480b81ee202a140c773050148ce07d95da80b3011c02c4a2f884a28ba917c0f72b75484e37193f8a41310949e74481884e12028bdc1e9253144b62129294a253010c93f5127aad24a9a6ccc2f91b31448617c87f329d5445e9f792f28a6b0ca429a50c5a7b24bca6ccd3971159365e9a388c10e6d3236923837c929b074c1de493d813a02d246cc39b289523562f9937f0cca530c2e7488b8ede518a42ec5ff0c0e52ca41ec25926a520d6129829b063520b6454880306c90d3e0bc8139069e5882414c1030175209637085b290170264a5d867701ad1f4e01681528fa301240b087888f9f08f42cb81e703f91efe04380810cee1e7633483188f1b03ec06d95db26551de633486990eb71864249474f8b52084a387c11102ce065409343d982da149a004c03d105a1e2400483d88dcb484c25145ed88ae1e722d3c6150c420aba2d2c6f90a35166607e80da8aeb096c92c44858b8212142034535864e00ca298c5ab07c9148e018821089c307a4a6644db82e24d7a26bc32306d24d6c1be44bd8ed24c8a22cc67507561d6a1fcc2cf07cf03ec78f43df887a11621eec2ff27be0f5e964868486b30be43414353a8620c7ca0b42ed8d721afc39242e58a261be43a78510851f05dc0f142818c864a8a139d605022a14d2111c2ed0c420b92102c65705890806369874683f7231c90e94128313157c0608e891dde13dc7724149840a07ca096c8bd271a167a08fc62d0b3102fe2668548816f1b1c92040af84e6028a031ceef23ba11b48ea4017830e1ef43d2401588320f1423585ec8007056ca6b40019b32000c7d880010b4e449a000c001082a02dc8914001802a1efc00a84ef015e000c7d881171e8a00e480a8001010601fc0438063021a00bc2028465002e02fc75d8047012a571c3c4818d0f3e41b429080c4817f02bc0018fb1022e3d140868149292a049a00bc001002a13bc0018fb10106005c89280f301d241b475d81bf02a9005e0178001010e00542778405090e04b475d4015815e000c7d881171e8a00040868015224602dc05f912d04ae097400b90c5222e449c19a9580817f005489180b7015e000c7d881171e8a043405f9127040257a205fc5d7002a448c0018fb1022e3d140008087005e36640c48509222e101420496130cde548c2e892090daa1b641259121218a165c19a8c8c816f000c7d8811d0002021c0178d99016e44b4211841d224e44841f1961309b502de01780031f62018405781171e8a4054000807f00c60434013825104ae097487890c5222e0cd409487ab0f2e1f5c0fd95e304fe0f5cb2c84e0802f000c298401580063ec408e811f1b32005420a8417016d00560018fb1022e3d14000807f24d2000c7d881171e8a000405f90f1049e445c12590c5066a01340578039202a0474041808700c600bc6cc828f0f4a1eac3d788330fae47fc41d912b04460fcc00a83c503fe44842ca812d07ce3aec00b852302aa449c28584da84470134000807f004e119423b8ebb002e03620a4c0031f62045c7a290150326052205fc0bf1d76000403f8027009a))))) (q (q (q (ReplayFast.packedGroup 6 0xdb489042cb849a07b4165822a8f3b211c23f40118f6a1f7400843e781f60f9c3ce80dcadc705540a786f92a454fe636987428227044c9fc53f584ee4fd2b44d6891b1d58ee90e877b254e181c2385295861a4a52b08c1992c21526e257949a8acf06dc2b353d981ce4f62413c413104d4d7e037935ea8a31ba4b71533f8c5e58ea990c63928a14a0636b92808ecf1d9c99043538d9e0d4a990c557269e1d0c99086b5267d4d3e30a8619269e1d62b9ec66b2c8d173e37d85cea4eb1d6493a875ca4930214b9e423383da08ca914d201245249229f2c6472d692ae6263844324522ae42b493e4ae8302e4224920eae7f0354926573d80fa12e2b9dc6510d015cd604a9734ae73487444b53158c624c52568caa911b22b42b9bc3c907c95646322866b2b215cd60d994bcae67194c34057318c622fe2b97c63b0c6a2bf2b96cd0b2452344aadac1612b695cae025804906d15a1e31d9686ae53162431b87478e621984134886e8dbf1b7c3a3572780a2052c9ba57258bae443a46cc64b11b15c7633b971cae4709b4335830705cd4916054863f24895c8637f912cae3f126c69c571d81aa0ba2b8dc559280d5c66321877325d555163219544a74f15142a386b9274d5c562578582ad971984b8a507986465b2a719ce3320f2063c80e571784da0ba234bc6190c3e1a5ab8ac65f18955c4e329865f173d5c462ae8ae6a8770ca4a1d570f84c20bd4b17570d8c8256063719580ae171afc3ac57098cd61a52b83c85d2aed5c16134933aa877163ca1d5321a6421d0a09ac02302695c0e08e8156ae03191434b533b86fa4cec39d50c58ca64312b7fc62f0e7504d60378134adfb096494354178b12505c9f65475a8ea22ea970d23729864b82a1dc4c728755bee1329126a52b09542d39294a7bb10f434093dd08f1544ea91815690b3544c42c5447a43a1deca23837cadf305cc0a951178ca6445ab7bc2692dd95bd639882652c4710f4b11556fa62e55ba1bfc65f030a158c1bf874cab5f56bc19e54b38cc209a4a5952efa462158497756f3830a0dfc96042eb8c4e0baab78c0bd05dd5bbe9238872addb198c21e8892add7188415956e98c8a0ac2b73d203248e5572b72c64505655b8e32c92e68fdf099431e87eeadc318b443756df87d210e294cc24d25315b7607c80d8adb756ecafa854aa63b480430f931cadb302e404e8548adaf57e43f156d58cbe5b22b67c63f2d9d5606b5a9580a85309841799428ada7480c3f156a7ad4e483a7aec18d1eb95b464149574ad9f197c21e94b6a9bb18f4a54416f82de5372a0dc2f3283522562c5865d043a2252b66caaf07d610b434a56cb90ba52a2b31c66125814cd699a96630a91205e329862f2aed183e40b88c92ab918263078608a62319ac98856c98c7a55daa51c66b29455b1e2158512ad8b093418856c38f0258e2b60c32526715afe17c94aca9df0204a7756bda5fe0ef2b51d6a307254ce61d493389b2f09a46cb92a6acc7133426796630c5151fe087815b28fd510e400881e8b9f19b42e746b78c961adca2155b185f256c2b5dc42f07d55ae624c8490ad6f0be432b8684ad6b011402185b4ab035604a6755c18cea5702ac9c18d2b255ace0f482b0ad6305e409a56518c7a4f7c17982612ca222f23ffc7ff11815abe33583b4ad5b0edc80e56ab84c20bccb175255813602e2300c72d06461bcc300925508e15aa6263854b2d4f0ca4b52c6230d915a8e13883a286530c9c19456a18a6a1b22b4fc1852825127e30786af06f90f6e24f83daad3b0ce41dd81f52d370bc415856998a5e525e37c9496871f0e4c1c7832507455a5e21083daaa6b1ae4a9a569588421e22706c1931c195a4e33b8492ad23168c326568f864a542ab46c04b008e0b1ab45c6bb0d821c9ab44d33b27bd5a1e21e886ead0b06cc77952dd8c76198c96e5297a52e0dcaa0ad4a102d25052b41c67f077d5a061b6833aa5b3099417f889925b25472b3fc05300aa1752b3ec62705611f7e10f87df0f6d524e17c86570702524c0d483beacf707d40f95679810e08b25aecb4b05e62d72b3bc21d1119213642684a2aceb07a41165673840e590ab38c2f92c7159be37e94f6aa9f4f7c97f954ea15f42bc2b9856f214942be8f0857b215d59b60888124a8ff51fc0a055938222058cac9566b9b062bb2a0ac421282922ae2c588aaacd301f4ad65667a51a04dab32c4430a8d598e13c827500650f7e24d83deacc3110c986565f817e58f21c0c2690701032e065810aacbb162c32d886eacb74da41de55cd8caa5732b2bc677088618a2b29c677091d59463f4828aab9b126c340541f841a58f401595cca567195c3fa886d111a507c96a48ab8dde22aa2dec2c3256616f2b27c7f510da0b0c341941f842e507a9cbc26905f24e5c1be54d1864e5342b26c66d0df61742b25c42f07c5534613794d0879b0f34b1e564784da575e2c686492426575cb1e564585fe0efab21c275045207cab20c043007e0ab2225c44b0d09533ea8394cf0b5d58fe1e694ceac7b484ca678d82ac7718c43168d28905b162c416563983a60efab17c0a90c7e0a2ab14c43d08c1589e7af8e4103324222b12d0751ff206d47cd56238c7e21bab0ac259062158460cf9088ac1f333c17c8c2a9d9b2f0417c8b5e9cfb3b347e481b11cf93b360d781ad1d99582610b939cac0f) (ReplayFast.packedGroup 6 0x14426385a4aa7b1bf4263953c8ce7110c339571b887a4d4a37dc66d0df659fa18bd30d062d535e2148433091d4d0605f94d68fff17ac2e2433d8ffe0cf271bc63d2e9d26b621489ad0a1200bc2024e259c4a38dc127822a93cb09849a0482d8dda4e72145c63d2cc60bcc13092ff1196231c3f4877b0516067439c4809901227944168d07286635b42ae8d492cf7493c6b054338aae1dc49d34d079af25c6c6b1482da81220b46b049e5901231d4683943313c954f602880550a3550ce90785630886502469b49e593ca50bea048baaa673085cb3d4d0793ca202468353018cde1022968d2d10ac215745cf52d19762158c6a04d0798ea50246a894090ac22eaa652c4c70df25a924f2c80913ca31d6a048d6293cb279463a92f9156e32945554c7593ca0e9463a88b52406341c947966525a2331497a8c58a5a31bac2ae96631891341e4f28c75116a480c1d285551a0e1bacbae92c09a0f341c96096630cbe4c02683c6ed197931d6683855d26724a3c2a6855518e9341e9688d0f0c761ce46838d36a673348c31d87391a0e3542980cc5924223122968d665244a15342608c749a0f1534a034ca58aaa28da63ac7370e7250cc31e95f3181527964f2855519e127964048d072cca339c2ae928f19f1221e3b890a0905b155c94748098ed655f441683a910124d8467c4809aafa20b41d483ab18764f8429c8ca525a2339c10e86f113ca2784956888710124e7463a86d906521bd4b5284c119e14b46abe882d075231fa6b3d5a30c92179c27094c8905b20b45c48c7f19ce157cba18cf898ff493c678482d905a300637a876b24d520b6abe8c01105a31fc2af8d67251e1d9c2aa8d609acf1d9c6b64c7f8ece2f02416c82d0dea1dac3ac861f2eb22eaa44ad2d10db21b2426684c12a7a00ca416d57d1802157ca0583a70dea1dac9f08759105a187c396920f18b2359c64795f31a464904608843d112920b637a87590c3e4f84396940b074e1b3c1b6831f0a96483c25d8c591ace50bc4164c01961a2e7ca0587671a92300463f81d3247620843bd94311a1d30063b38d49173e074c1d38c492be6343c600854f26011d863b09338aef713c427b8ff0aef302d405d864501355bc610e92ad110248747fb47498c961d22a71d33329c60b22455c2172de10b1e18f88aa85830b1c30682c0a56b197495a577784ca5dd63308782aee70bcc89c577183523b52339c673092d5dbe97492d30efd5db635092c0aebf109c20456e18d4e11c2956c6ef25595a8636c862308925a82b52d6a50a955a9e36c84c70dfa5a9aac0c4cd099e130430c9580aa1311140688496a5b71624b70522b81f60c62357c6332a111ab62c4863525b61cd2302c8b50e71118e35686a30d521abc915445b88c6181422d54b1aebe22d2a54c6cd29511e0e3c1976d0d4e52c2bb6d2c10d421e0aaaec62f08e154de190955ca93f17542e883cf293d4ad67fb821d256a0b0a83dc32b04f60e4a71ace35031e41ea994c0a91bc94bfe330932925fe207c3509536aed73f2c0d68ece912b09841798894a55b196c9565487a90e04dab61c2f92d862302bb4c1d329d950c62a7863b28615c1e90192c2991b2174b838c8d08e15d9e36c804300820d6aac0c4492b012cf617f8b3ca5ff4f7c97f9328adef1cc4b7b57658c2a123abb1d13f0b2e4342b62c0fb05a65b12bb0c4270b095d7e90192f4ae3f5c7c68d549b8886526aac5d58b11955d76329866118a55d4695b8752ae9f098490557459196513a86cc6450b4e1a6a78ecf1d21b15cee257966090b32164281566f8ca61d4ab18c5d90ead2bbe5779376a5bb153c96e5541a9de51b608484b8a87b1764b9d50798dda41e29a4d6610ade489a948c66f2521129e20c84a6a63b01340259450a59315cc732475d87521d72626c6550cae3132914d2c725810e161328384a3f322f44368358a15f14dc681c6d70e4933fe36a8cfe9a0317cc34e4cff8cce1bd42d64cf78ac21bac3a64cef8852102229cc53919dd339617c931499b71be439345ad8c8217ccb0f8ff50b5a1a549a487229947041418d4befa8da000a577d2c92d6d14e629c8aef2e9d2e1e329954095df340467f853917de2e1c9278ce515de074c65188b524064ffc68191f919b633dc2a7849b0abe42ba8fcc5550982150c92785292cde48a4896848101021394147857e9a0314e43b68d0317de2e1c1408d01249e33942b19305118e1dec5778ca399b630e631d97528a73155461c8d03263a30e468191f919462fbc5c38cf7287a04fc29c8ff129061602a1eccf717de2e1ca1e8ca2a71710d4b1851f997de2e1c9278ce50abe4c7467b4c398aaa493c6728bef170e158c66d91f91a025d148f84bef987233bc5f7938b19c92fbe61c8bef0ece340a5f7d75119ee30e4677828119fe4b3c465886d19b65d545f7864b0ee24a8abadc6312b615d5e221973eaeab0bfc98a4c399a025d5c57781d12eaa340c66d863b0a9e1ce446087810ed653e461c83bf05f24e6467f5757aeaa340c3b59756aeb313042aa8542aeaf494c6775755aeaa33ba926c0d5261a49342558408aeab5d549278ce4aeab5d4467b86eb0aba197c66d863b0e9a231c3bd8aef2ea7153c39c5751a51e1554677574f8ee23402ba6c2752cad5d2e31d9576ae930daca9a57478ef61ce2ba2c54f15dd5d0e3b593608fbb)) (q (ReplayFast.packedGroup 6 0x18d49d683951026275ab9bc2692ee95166a2c8a0713e23aac1c29737064a5d9c1b5898913fe0bccbc5573793ae18f41329775070a2622a6ec993130e261436694dca8b30e145039459131e269c33082f32bee26faa2cc9a51d560e14367945913264f7c0fc88bb0ff60ce44c254598d9e3aaca2c89feacf3269c75589aaabcf087441653f78c8a256a9f2c04526fe0ee4528531da63a177a9d6c041008659041aa82f106d65e2a9aac36b25054ceeb7d89c8a5070bfc9aa932aa4574d543a951e98ca61a0a8e4c6430b95400e89f84531c613f6632992d49397010c02289ca870b39e41c24e1f8dee17ac7d74a6b842e0ee2524c04514b64dfc5374385870a29240218045137e28b49bf86d5146e16cc2da85d70c92259c35ec65325aa4b1c99543859fb21af473c91c9070a400a47bc54f11ed0e163b889f111ee29249fc8643146e194c3258967008200fc02180a91cc6387c6e981f9032a0e1453551c99fb239e42a693ed0aae28f2802c6f70bd61c8235ec9bf0d7a15342ad93ed139d400e39a8a3c9fb339e445a9203149226fc37692c11492193c329865f0cb228dc5098a33077217ac3ba84af0d2a1a7430c82d309253ebe36b85370eea1c827b9c977077225ca535c9a713b63dcc53545b18c8216c27d5d5f7139d3dce4d3839713b513a60208045097e14a42744a578aba295c365865f0c7655b252bc5550082011452b4f5180924eb2796c03f008a399c8e4845323d13aae02180450dc219042da4a49949239e62aa86bc8ab318ecba344eb8082011436e84c10ab213aa705cf2b1c16064c8014e0d836e06cc7d24d879d5606d473c4a718082011436c97670d8e13aa52bc4c109d529265008a4094133cb47069004940319d4bbf49e38c96155c2d049cb8daa4fda4bcc39714d525be6e18f25031e3c32486c1691ea1224e4ee848d13d121364e1848d139d1f861ca8a6a8db718f499d468f8b12224c3f18f728b971dbc9fc45a18ee24fe226bc041008a14a4272448d8db64f92177c77128c90b26029804f0c4e187c17740a7814e11b4426409f813e1f841648641091a16847f1804b1f5e172c04f82c90c8244a47d584d71bc2114c4ae8a010506165c7db868d1fdd16860258faf0b96027c164864122523eac26b8de10fc2109c347868b2e6e3edc7f78fd90506165c4b742c9808e3a243f082c91fc6146607e97b4859314647f782c91219146628c85cb09ae3784bdd809f008e3a240258faf04a216842d18fd91f56114c4ae82831f6e03ec18a490d8b96135c6f08979141202a448645198b96135c6f0804b1f5e1f84894899b1f563fbc1648a571412165c28c97371fb1172e26b8de1013e012c7d787e10c8a19244cd8fef0b96109c28c8fe3059228222e5c09f0c9219140238e890fc25cdc7ec85cb1fc603f4af345cb8fc2012c7d7809f0c8a19244cd8fef09ae378416484531411135ebdd809f008e3a240258faf0fc248bc2438fe30b960aa432286491f56266c7f782c909ae295a4cdc251085617242fe45cb808e51e47444519884e10947f184531fb1135e2cb848d9fb208ce2129736813f011c744804b1f5e5ee40238e89013e03f47f180f71bc203ec7db807f00963ebc3f0822b046213840f685cb0b923eac1588fef0d320a0c1648978813f011c744804b1f5e1f846c397bb013e0b6c0f6823304550b26915867f1f6d08ce3f0804b1f5e08cc2e48fef008e3a24bdd809f080617346c382db04be123478f84871fc609347db86990cfe266c52489cb0de60b24538851909ae278a164c04700961984164929d0e9908ce3f0804b1f5e5eec0238e89013e361c11982da813f036c0158029013e02849419679080d5eee0238e8900963ebcbdcc2df1fa95ede196950aa45719ec0258faf008e3a24169824d24555ed621395e7890e12e294cc0fd084e121caf384068f1b0b4c16d92990b961e32ad9c037008e56ca94dd29b288a08aaa8fc6b90d6a1554a8f8758af671b5c57451b5af6646ec23691b4af6711dc23791b28fbf008c09843f380ba01841f9814282831f7c0a043f38f6e20dc1f94417882e47fabd8c78526ca063cb1a57af96262c5c1f88b06af5b0454ada57ab84ba4a1abd4c487225952f627d94bcaf4f03fc14757a581fe05fc0f1451780a2015428b575f833a05740ee45918b1e1644baf55c5a6ca571296fc24d05a64b7abd1c17d27655e8607c9270af3f03bc3c2579d81e60772989c10f26255e6e14f8312843f08ec1b0821e982f194c32c8c168d8b1b14a85579981f20a3abcbc3232677099499d547583220634a3a579584a208babc9c085010e0de2096c6350d9a04b49f6579189ee519abc7c2592a555bbe1a49598a6434c84b77942c862301e403a8310af1b05c40f1578b8fe61cd2a2cd3df28b25302bc4c6510caa351abc3c08100fe17f2b51c6512b1151962979464a8a3514480581971c2551460c8819d1bf543b60829614a1d743b48a982831cc9418699b92d328a11fc63f287f0894b478c8f9915121d647147318ef523e211bc33f828309490e36b51838c8eb718543ad4f3d808200fc0218f3d1c3e066483057858c92179ca64578385e60bfc4cc5475a8ea1ceabc0c52b0e415dfe37a957aaefb17e42fd8088aebb42c48f0c18f20ad3bce8f08ef308da475a8e9ceed08ee474aba7d1e723b611b477b45a580aa) (q (ReplayFast.packedGroup 6 0x26944a8826105e65944356844d227d16c60ec86130b620e144c1803513721da41ae86450622254417991548b6300d430989b9070a260c0ec8043008a175c2d889ab0ed20d74322831112a20bccbb145b1808601142d84613806a184c9cc8a408c27011402095df0dae4dfc01a838500ee01d400e801f00f201ec115837907721024424861313a643ec52f461380f207643b486f506ba27b432285d700f20e1400e822b008a4dfc33d8893102a4f9430989c2912701e41c2801d045625543098f72909301e41c2801d04560ee4022937f03b200d402189a1132626144cb876910920d74322894e909b0e144a789550c1625ca409c3852f060be44a747ef833206346f447e184565932253c38500ea00fc02180790c42199c253468f8e86192c1ce460b84d24ad2275c041007e3c8226bc6d1288107663b881d90c864992246c21d255907e68da8edb1dba11ac76c41d983b21dc4275848d006a01d400f807900f629044f88a370dea49ac9f08a13097228cc20385fd09361764a3291d107e228a20ecc48d006a01e403b807500f61d9c52f408d8cd212bcab34035870a01d403c808d06321f8424684d70cc207e417c87ef04d200d430594b9077e0eec0ec89ab11fe1dc440941d989ae1fbc1348661070a01d403c808d06321aac44d80430fc207e417c80450c5a1a3cad840358fde0dec26b81f905f20e1403a8079011a0c643f0848d0cc200d43a58043008a0ebc863913103b2226c449896d2df62132449c62d0b2e56c20ecc7ef09ae198490195f903b11fbe26b81f905f20e1403a8079011a0c643f08661006a1d2c02180450fde25e4305889312ae0ebc4dd90c722624bd42cb958a8fdf135c0fc82f9070a01d403c808d06321f84330804312b64b5c3f788e492b7256c26b81f905f219844a895f712a9256e26b81f905f20e1403a8079011a0c643f0848d008200fc472895b12ce23fa472c4d703f20be41c2807500f2023418c87e1008200fc47289678ee223867a588e11c61256e0fc84d705f20e1403a8079011a0c643f08043008a2054347c7712ec507e61c2807500f2023418c87e1091a135c330872f007e010c0228a5512b627844bc92d7136a25dc130863903f25e0c70a90c90d1e1134503495b811a135c020804512b626d409586eb148e577c51b495b8fc2023426b86610c164cec4bb48f78c5a198499792c725d123860c9901a91a3010c02296b50b6618aca6f47e1806a39e451e4285831e3c22095c3212965023601a84d711a21f84130866105e62384b3188cb0fea0b0c47b89e5119e1e0413f83850622010401f8043008a1dbc8688f4b227e38c46d088c5077e0a14071808d02ca0664906844d015a1e543d4812a91ef085c1dc8a67043a273a470c0350dda273c37486ed0fc209fc1c286430ede557c4e348d18fc2135c1798661006a234437488e10c86123413f83850622010c3b7955f21a207e452848e18cf6299c52483b92982085c3f18da72729234626b87e104fe0e1418882f30cf600d446296631196233c3f4878129820efc524848d0ede204c47f44e98c861b4c27447e189ae198401a85cb12fa19143f08269224e273a3f0c4d70cc200d401f804313d209c43f082b1136e0bc47d54813808207441db8f3d066a3d2a3f7d5f71375172e32185570b95182e1c2807500f20e6c18c964089d31dbc3a244d7870a00d44cf84eb131d07661c281d9129d129e18c82b0806b129c73c803509ae1f84192976706d626fc941896689af135c73c88f705fa1b3c73c8035222e26fa26bce7913e1129e73c8385131e39e44ed80350c5e5cda17ece79134d0bee3bd955c806b00d41c28999146e0bec52384e909ae1b842a68a5527da22d490192f513910bee01a8a3712b61bac9278a57143d01ae2a68738806b01149bf80351382256c1c2806b1306253c4c981f9070a253c399803f008623841d18e1680d72704035896d0e6a22d490181d9a5ea2552035c03500d659e491188b524064bd44e1406b84c219844ad872f00ee01d403c807b0e6a1ab445e938d00d602a422692172b4101ae39a88b524064bd445e87e912b6098431d828d03f2268a01ac9c1070a01ac01a81d929ba253a0ecc9c112b601ac01a863b0cc207644b689dd04c21e0a0ecc9c112b601ac01a863b0d9a0764409895683b31b343f78735116a480c97a89ba80d701ac00d8019003e3aacb864035864a5d9c1b5895b070a00d44b488d1129e263c4c988e1137a1cd44608781117a20fc2a780a90d9a18ecb64978b077a182c32f82fd05f6076422f84a708c125a6192976706d6256c4b4896d11fe231405486a12ca125a633083252ece0dac4ad863b0d9a249cbc5957705e61bac4b38973156625a24e0c0410086270436c93ad072a48e29d6c9c1008a484c4ad863b070a4eb44c389dd0cc21b34abb86ed13754eb6022921312b618ec1c29737132652a44c249c1a7ee4eb4330895b0c7655dc37586ed1382010402295df137d4fde36686cf2cf14eb64ad863b070a260c4c786cf1d56264c39a85bf116a265c90192470b1e26f4960865f131654dc97e8986937b0e1402080450dd6577c4c8495ba8b24eb450393f7134a256c4f88eab13fe18d41c289890cc200fc021943f13ae09c415882f12bee26f23ffc6650ffd4eb6a2c83850086011450393f72a0e26244ff895b0d9a) (ReplayFast.packedGroup 6 0x104021804503f21b642d985d72a0e190413082f3003e18f400c872d13c2275c32b88d12b122274351877b0fca38dc9d087388083010c02281f92a0e190400f804100f65a244e4407b808601140fc86d90b66175ca8386410d4e225c40c85e7268627244028a628083010c02281f90db216cc2eb82f3003e195c4689589113a1a9cb9c4035ad561fa445e93828033007c0fc86d90082010c91c8395006a00644c0863d122e0e144d08a0f0a9e5aac3f48077917a1ce200cc1f90db201040219239072a076400c83a91096006e1c29783102625da00cc1d903f21b64020804324720e541c2807700ea01e403d80192b3e0bcc46e401983f21b64020804324720e540ec82fd00ee006c0a7807503c600641c280d7007e074c188894f233a220c4c481b326510c460ec81f90db201040219239072a0bf40e9807500ee078c03c8385003a08ac01f82f905e63dcc4aa821d1bfd0bf61c2892105e624720ecc1d9180207e403a80770db20104021923903c60e141ca831105fa13ac0fc83850db201040219239072a0c4401f8285850a1fbc6df428583320a1217ec0770036053c0fc80750db20104021923903c600641c280d7072a0c4403c807b2b3e235c47880c11d4639ec0d38e9083b35b040fc401f83f21b640ec8035070a010401f804314ea267c5068337003e48e41ca897d122218fc13082f301525aac6be8d7f0fc65bb451182fd0dea563217ec1d9141a07e400f86d90082010c91c839512fa24440548385133e0bcc19b807700ea00fc4a381e303a6380200fc2fd03b227a44e78079070a0074115899f006a29d43058a672c9a179c1dc801f14dd0bf60ec8385133e00d453a82f905e629bc17e897c866f07e419b81d9006a29d40229213003e29bc17ec64505f90cde1c2831085fb07643b4835c803f07641c2899f05f219ec1c2807500f20c640ec803514ea1bd452d862d0cf60e1400e807900f60bf42fe866d278e175c0ec8385133e00d453a801f2b62227490e83370e364bea19bc1d9070a267c0fc8dfd2ecd007e0ec8041003e011403d84052bbe28f217ec1d9139e01e41c2801d0456267c01a8a752c9a299c2ec821d21ed07e617e85d703f2010c022833713fe20944f8433783f21134503838513120be417e807500f20c643b08043008a1dacbb142fd889a07e4503833703f20bf40ec8a0d0b9f47e4a754337870a07e44c4431593be17644ee42bb8d9e5c120fcc1f90ed61d820fcc44d070a01d401f804500f20aec0fc8319200507e630981f9089a287c15d8385131601d403d84b90ec201e417a867f12c63cb49f083148577184c0fc844d143e0e144c582f900ea11341c280790632184c226807500f612e48a541f985760e1422689990caa0bf40ec899f0d9e126c0fc83dd129d0c564e585fc83f31d840fc8385089a0aec4cc849b0caa07644cf863b05fa007403c8315117a21b434085d70fc10c5631d94e883f30e1422682bb1332126c32a81d9133e18ec17e86cf00ea01ec30984b90032036c01f801d003e011403c822d080e265c0fc83150b9e11dc72b911308ae0cda2e7c385089a0aec4cc849b0caa07644cf863b05fa1b3c03a807b0c2612e400c80db0b9e3ad419bc73b0b7255e218ac1d9070a267c31d86cf007e010c72890e708ae1cec45e886d13961a042cb899285770aec31f8261087a1d8417e844d03b20c5424d8a6f0e5a488c45e965d14c61dac9f0431580ea11341c2807910920c5403d86130972006406d82fd007e0cdc17a8893050623946d843378c7e098403a844d070a01e442483150cc610f403d861309720bf40ec8041008636747a390cb1b360cdc9059623113a22f4342847114dd0aee424844d03b225dc15d897c91cb0e14020803f003a010c6e48e1b1c5a0cd415f8e24894f1d6430a84a69093212422688e503b229bc31d876105fa00fc022943f13c223fc060846f12820ea47258453233523fe00c8075070a184c06d88ff089a1d841d48941003201d41c2861301b601dc020803f1216078c0e9888291ff00fc0228ed108a636ba472c44d10920bf403a807b0c2612e400c838501b601dc020807911262394738833506f23b12472c849089a03044a0844d03b229bc31d807500f6184c25c876105fa010401f943f13c20ea44858e47234a3d9c2a78199234215cc8484893889a0764537863b05fa1b3c03a807b0c2612e43b08019070a036c01f8043008a36348728eb11c36030422b894126ee22d4b7b89e10752437a424c07500f6113430984b90ec200641c280db03b20074021807909360aec4248eb10182251c86f95fb217a0c6415f90ca90931134424838500ea010403c831905f23d1a424c2fd089a0e1403a8079066a212418c82f922312126424844d03b20e1403a807906320be44e5914b14b61c6c2cb9148909311341c28075008a01e418c82f922750aee31882fd0e5a1b3c15d84708b9f00fc0228edb08ae36c215dc49b0c62198c21e807500f6113430984b90ec200641c280db003a01e445e88b5108e21b434286810bae212423d8d8107da5bb42e782bb045a3ad2424c49b0c620e1400e8079057a0afcb76822b1b251d8601a8e7914811ab636796fe8c27300401a924f148116c61d48760889b16c40ec8613136e1cb41c28983006a26e4022937f0ed217ac4d5835d13621b34322868d0cba)))) (q (q (ReplayFast.packedGroup 6 0x27261f8865b14764a045058a73087a15744c292cf133a232c41f884711a611e453684990eea1904b84497190e21be44b88a6d1f5e28ea4b8c871067a28842ec8a590daa4e4c3b58a731392232c41f8a0b11a700dc01e843d0c62126c22e45bb90e2288419e803b007a234c536897114b218b42dd859c92e30cf4510887111a625c24e4d32b1399234e46987751392296436a89bd272629cc4be8a4a939316ec4e94871939229642eb8a21067a275c2ddc87310e227343ab8a4b0cb61bc42dd83ed1329275e2eb89d3807600f42ce86371415272e0ef81e1011127262eb85f312e329b44b889cc92fb25f43ab49718daa288419e89c9128a25c4539876b0dea16c4a7c872513ce26741b58323268925c619e89711441272645c899d140229cc4b8c8a307da0fc44ca8a4a91730be445c44ff8ac204fc27f8970938b187cbac49af8bae16ea245c5f30915265637c94f692e3158492d4903807600f42ec859c867b0cf453285570ee24fe430c975914610cf619e89710c7a26bc23888bd107e272450e8903139e280a481c995120526be19e8971120618f401b803b135e14e4132828d0fd222f44e249af8d9e26bc518833d12e2240c31e89c9143a549c192869f148a23a437a8a69259e231c3bd89c58e7226562a78a0280ef01dc4e7433d94060cf429c95f3135e1b3c4e48a1d0c7611c445e883f1396273a19ec9c9143a0cf44ca866304d2271435186a706fa275c40c49c5867a26544e289af04d2272450e866313b6127c4e988bd13af245c50149d393ae293c106955d13a5276e4eb8a4f138a26bc6c185d7041a2064436835913a700fc53049c5807600e436788ad064256ba19ec03b0072271429c89db135e1b3c190833d13a5276e4eb8a4f13b65024b9e49db9392240c50e803d14c218bc501854f00ee0f7a4ebc6350e6a167e9c4859e938b2714af989ae938b00ec36789d311761fec19c89c493a71b3c238863b1405273e01b803d2c51272e2a7890280ef20fc03b49c9a49e28c22cfc03b007a1b342cf49c786c251fa03cc173038201e200cc0192ef9270e00c96a6912b006444a49c180325a824dfc019268126f600c8cfe8b5b00642d649bb80325c9a4dcc019287526de00c95dc936b0064ab749b180325aa24d5c0192669100600c8400934f0064555432980320ca24d2c01926e9136e00c84da8a6b006429a483d803220f24d1c0192c1902de00c80b69343006455e4575803215d24cfc019262d189600c8624933300646c54997803235ea4c9c01926c5228600c88a0932300646d4427d803209f24c7c01925d9262e00c91fc9313006493b4033803200ca044c0190111261e0b09790930b08744c046678cce5aba4c1c52f0df25a64a7b81c12ec222c24c0d2ad12fb4b4c96749798462503c128872891531624368831f115125de36186bf0d72544a49cc1df127125d6303860d2ea21cea4b9d7512ab925b631d8aee908b2114270478da5be1e324b4c63d2f2d259e0bd94f285770c8415d496381d65d7a4a0c6cd12810ad624d82b492b718d4a5449578c3e527a261c4c32be923960ad88e489d703f4275406b888a01aa4aac6531899254636c9400929f1b649f943578db20d5a04fc049013d251e0bc817b0e510d4e396835292831cb4a0b49218c92507a48ec6ff2521245e396968692231bac977490b8c66556a371c6e3299d23fe3ba944a89871ae426143df8c620f7a478c019086e096c9b148e5821e049200ec45300121e540568005001e007246ec77b243a0c84a74860706f91a7e37c869e91af52c49bb48d18dd63232449cfed03663bd2446c13f07e23f7a441c05500a2144a426c54f26ed21267ef846d1fc50b3e16783e6908b006433592610dee17acac8957322521b642d6482582f653d216dc2a705260b6a1adc6d906b5204e00c938a8fdf13ec9b447e1806e5ec23b0c5971909184e127888e8a3706c40ee44eb890e0362269c829016a0a8c04d44c994da192c4ba44a784c20bd444687f12c5d113625f86f9271d0e162dd884508f10d7600c86bf0e420bb412e93e6866f035433b83a527750c7600c86770dfe100c2ea973f2a1208a497684c9029a146a18ac039006e36ea188c17b09a653ca17ec65510da211c24d93dc856b10f432a847884f315f4083828e83f31be436b978083b33d940cc8e4481af05cc03cc88f0db25b8a03ac161028501ae13c80d3014501168a895d11cc5010e00c8089107a096c3914041803204242ba883d0e4500fe32085f32991007e00c8051270d007601e845308324ef200dc6150c420ad200cc01903f21b641c28043008a00744c38985003e264ca8385b32426190400d894f1332363c2f38819132e21b432888d0803f00641c2801d130e261400f8075007e010c03c86cd01ae0c644cc955d2d1222d44a79247254e097c1588619241e26442a584bb0c01007606b801d0ec21bd400c876b094e4f844ab801b109900760208385003e1d8400c801d00f201ac4ee86cd0456035c4f086572b12175cb26831481af4e643b0406b80820984179801f070a007403c806b01ae1cd452a822b1386182c9f240d783f222d446092470f020df41dd831d06d65d9a035c261003e18f40fc806b2a9e11c41b588b52ece491c03dc31d06f901ae020801f0c7a07e435386cd112e4e5c516934706d623040358a708083) (ReplayFast.packedGroup 6 0x59624e3c9c71e8d287e0278a1e9b4308ec831421f83ce087a6cec36106e5271e88c8fb5138e43ca6cdc1b52979364e36c83750e4d36366c680eb01e638b26c6ce0101de41c26becd7d1d46038c7004d8b9b16363407780e91b55363670480e31d51362e07580f301ca36c26c3d00b1d5e06cc7d44d8182d2057477e4d7fa4b2492c75f4d7d81d603946d64d7b8ca65ccc5149228886310c41e482330bce101a67fc7350d9a52925e5c2ff05f22f2a085c0cf0215330e338967e9943412c85381a71fc92af60b18abc98c3039c754442580aa10940444c4d822a06d4adb4c3783de49849334c09808e3a025f7c0e701da36aa5e6c10f02892bbeae080da930f01244c34abd82ce056c7d1416b82ba05ac77f4417809a105a559c1b7012a061a4b0c45512c12aae3248a958daa48da53ac8a728fa000a1e3c419078d29ce5398a75048e08e487f4a7594e643bc11e911a94e708ec124824521ed2936124969492df093411544ff8dd613fa15fca4d12dd003615f800c94e3063c0c68dd2946f20c451b81a703563a22418c831146e361a418ce8d1f1606e4803401383865202005d2190016004c4184a6f9b5a39b40c98e9094db38a47a18193202502ae5f780aa89ab1b2426a963e94d329a45368e6308a2393a536c45308aa4712534d1bf1cb2115c8f14a6783e6262a532d74f08de11ac7734a6188b22a845308aa3152e2a64b788a9494c7090412290d0803b106400e4a61a4d62a72308c21d0abe0fc43084a5f8dd62b6a52dd0b1032a3cca52cc52f0b090df6132863d2dc20df22d6c6d50b59295e17f8bcc915322a446349bd8ed226f243dc6f710f529562c0857d14a705f4083881294a309b42c6c58d0c9218a2527c6710d6d292e31e97768f3b509497a46118182198c99994e3100e18443ce421b82c2086a524c25305320c6a523c115083e56d22d4c16702d605b479145238b52148c4174a45820610b40bb94af105256f4044802b04165672520c1090d26575251fd5232b1d234619086cf11a128f69a9867f12f928ee33895a2946f06a47064a35a806487c67b4a338aae4e9a518cf0f1ffe06646f74a2da12a3da40c6903a83df07bc1174a2ba0463c5c19a900c94531bb437486eb1985289e81a903708a637ba511c193031e3c9a510c41f0a4d287e07d8088943b45b422a9168943328647308dcf032a37da50cca1920aa067c78b4a198326065c7c04a13956e073c0e480f9011128462ab858084a3014c12880888ffb1ff46d24a0f896212ac04447fd8df2144c503872108064ed226bc4d70ffa485a506c6f92615282e80d904b0cfe4172503c6f92d8e1c82502c03d007600dc70c4a03a4ba07ca4ffc0bd0ea927f67ca81ad1d3927c68cd91ad0b2e43824f4cca1043a30da4f3c597083a526216ec2dd220e18a24f0c6d9064a0e5c91a49df8cd255d24eed4091811276e367907893af111c224803284230c9c10849d3a9063f5a06ec0df01ba00a403f822a939f0c841be49c1888e27020fdc1fb2655273637a95c0939301f41bc444b8ca6099417f95f910e652dc44d844a8c0b1bb419194db10ba18123c1c2650f0526ce12b825d06b5263632c865318c10526137814892ff0f8c1f286e109cd25ee08195d892d700dc07691fe92cb18c4436844b10dd2586077965892a7481443f4831ac6e114c418443f822a10fa497c58d0daa1b220a0c67b2ac1004632494c8801b08e4008879f0186002c006814087170ea41c548d38392529c0e3487d827e35b243dc6d30bd64a84a2b967f26621c842198181008121d63768ccc90e7099432982ff2dae5472438c6a72ab9092e1259674896712ccad3486784b609348b345c78b8e49821c0c46304d21cb4317865705f21ce445e88b511821fd4436886f248e1e0410282c32d6e56c41c09493077e0eec0748469047a5052420c0b90176009ca2a47038e06259a3f5c6d70a6e1f9e3b585bb8dea1c922cfc5f31b0516761ba928680ef502403b44c9820612e2230c54f0345116e21684b8850309541bc41a3a582231c90e877b0e6e1a9c903412d893625b203bc28100ee23d42a789ee80ef23d4140833d034628d40968a1113de18ec03b412d8eea00ec01e848b025a28aa0d1c037007a00e43178739117a22d445f883f24061f140d181d3125e27bc23089cf08b610ec5088499241e30049868a27147e2634377966288bb18d42cf93ec851b0ea49814281867a16ec146877105022594325926485031dc42ad82812546428432584c912d62564438887310f6480c42088d312c230044bf932b12a50a362e589c90c7e21d43b886d3006e00ec4bd87e7146a294c2ad95ff0b3a21ec43e87ed051a1844420863f007a00dc4e9845c8b3b00ec01e92170b3a26cc2eb87210e520d24a7d47e7806e00ec17f82870fce1fac433884110e2234c515924f143127263b88037007627bc502855b05fe0a1c85087e713fa219c438499d8cd6587a43ac53710ea172c51a48758ee221d49d58a2a92f71dc49d545bb8b7614dc51d49718c8a1dd440d8019221d240e17f803700760a1a2ddc5bb249e28ea43ac87110ea5592438c62d120518e639496150d3916ee19e8a2110e216ec4b88a4b139a272452c85d914da28ec3ba89c914b200dc01e928114e62614967899d1196564441f897b141618e421e89cf08ba15344e9c4990af9)) (q (ReplayFast.packedGroup 6 0x50493a8621064a0e420a0c76b286e0ea407b86f527c24e940c082730f8215a470281408f831dac1e389c704e61c7c33d93a503020c4c0d283311b1a296a139c6f50ed64d9c30a861d0a6e0f1c4e38a1f0cf64e940c08313034a1c7c36c80f7286e39ec19893e125f639e42bb80131cce3b5c50581110326023c33d8313030e1f043e187a90f2e2394092805d2cb236c41398fc4943f1c7c21793e32d760d34a6441818ed61bd49b3861d078e1b6473d80f7274a271c1ba81810c2a188433d82b31dba53bc50f8105038d271e3b580f726ce0f1c93e861f248503de1e386d90ed64e94a1b86f50cf603dc1898395075a010c0f08d80841318bc3188b0281ef0f1c3b593670c42185437a93e10cf603dc29e82090ece0e82139ca651795082636c82b1068e082410685fd0e4503de1e383310a6e1dac9b3861d0c3e4f8497d8e79274a50dc37a894f072e0ea41ca94110a7a01dc9f18eb50a8e15a46c6827301ba383407b871f1942296a07bc0f70ba637d459e89c681ef03dc1aa42739b1a0cc46c38b3d04e61c7c52d42739dfe09cc4e3cdf1138d3ad63b58d7da6ce187c2b6854697df2fbc6be4dcd8a9e2e3a1e3c76b26ce187c1e387458d72152a23bc4771dd10f1e29b876b26ce187c310867b0a7a14fc76d854d0ada15a41e382bf0a96133c36393e302a60e4475a8d8125f650dc6d793670c420e4415f86150e8a4e9473e8dcc9b0314fc9d286f51b0203ec0214eb58ed64d9c30a87450c424e949f082b31d7e434c38f8ca1152a3ad275fc76b274a1bd49f08140878f3b6c2ab83c69bd73e640d7905a9b8337ac0c7818d1b8136069b3861d0dea54940e343c79db615a42b6876b27c214fc29e853726ce187c97d8e790a96133c9f1815327c201dc9b38615286e4e9437a867b073e0e8c1d48d81078e174c75f8df585f238926c0c53f27660a6402187230b6a5e1a1e3c3550c4218541e382b10e3e45ec70680f79b0237d407b8f32808714fc29e80429c13415c7c181931cc50d567048f1106aa4002704ce0906aa063c6e44e099c123ca276dc76b1db64d9a712ce252c493c86bb5908e9e3303940758db49e1700a4bca4e139e1206547fe4a5b94163c2cac98ed68337066c52d8f8303223c6a6dcc1ed045529be0c69032850b0a1479043c79e16282c79a818d1e7903de84e8e1320ee402c07b83c684e7363478c8a6f04e60a14236906e915f22bc5048191033a36e25f7c0f117dd066e52d818d0336415a52dca5b201537b60cf8dec9f17064c7224f89833237ea6bfcff31f7219fc7f24c618cfe46c2530cd7f18c105060a08a609ef30d848b24f75a4e60cbc0f882e88087010c03883189ee72c0c24d8b0e9127224c82b4daf85ae4b12650cf0b1416069c6508daf0cfe3fca7b4c25527a93d8e0c68f629ecf3d9c84d4e679c62399c33f8e589ecf4f2c81f47d382ea1f4a76bcf4b1f1219fc7bc41a983523b5a7add1e322a219fc8f94f43853e57426c3cd871e863a840d68f989eab5d8c8aa4f4da64e061a7a3c2f904093d0e0d481a71d1529b607d804284e73604139828514da581c8ce4f3d9e9619fc7c44daf9b5e406a6e6ca830c623cf2504cdcd14113cf653d8a8115220aec53e4f3ba14e3de40c6904a84e70a145378f9b04e63fe279aca0b1e1606347bc4f318be20222796c38f07413c6680b8f47031a41c278acf4b031a406a787cf751caa064c8234f0ba16e41da784c19b03223c3230bc6172ac62afa551c5d915453bfe1d183a1064a0e9c270835a801b057c00645938b26188c738c027131537e68488e71226537466e88f19033237e26f8ca8509362a0a1aac18d033237c2108d27d04220d52776cfa7216606d4804400d86c2003276ec67506323aa2604c04918113b6e30f854695df38dc5778e249db310bc9f14e259c4a06bc0d3901885230a841484dcd915e3c540c78dcc9bd737ac0cc8f0a9cfb39f44184eb59d6a29ea6e8c18d031e3742768cf45076e3d32762c25b143d3afe5488a7d0fba29fa75aca91151a29f454585d90b9d385e70b90849d630e341cf4eab9eb606348144ea98c2a5baa748c0bf080938167029627033606746e14e059c0a58447924dab855657626c0cd811b5539ee0ba95249c233cc47088193201139e6214840a9cef0a4c9fe4e0983263822738c3b722bd39b689b83b7212d35ce2c4858b1ae51b86329978885531b84a8b429585520a52728c6192cf9393e31786332e61371e01c803d006e371a6c6cd8d1c9d30260268c089b5736ac77d815f1e45002622b80089b1b03c46c64e4f9b1a03d40768e089c6f38dc0d381ab1fdd38de7cb81af20b138a60da8fa095df19fc71440f7848a08e4832409981ee026457794ba9c5338a40d381ab1fc538b60d88e769c2f385c8ac4b3d85f22cf2220c49108821022714d049035e3e42706c0491c1935fe0788d7e98c331846bf4e259f1a06ac7db4e1b834e06bc81e4d8182c63602630c0f518c1258e0d789628013002470d803d0f121e5422b961d001e4ef270dc7952a2938661208249219d385e1db91249c2b0f3c2024e0d809a012c7d64e018faa07fa6fec2410492417a6f4c053049a02226dfcdbf1eaa090c79a4dbf8482092479d4db19f66114c7da4dafa0ee069c7dc4dad81de038c776490d8b52243214ec29d2d2136ae0b2816302b63e726d4c7ab0f2e) (q (ReplayFast.packedGroup 6 0x48245554e038dee1b54aab4dc19b82380a818c46325b93d8e8188f6321194056335830729e129be7b28a6f211d3b46768818d2029388671090769ff70be4afb4ff38c5e5d4a703d4771b8b5b4cb554a319c8a3fcc8ca4a239462288c703818d1b89223e44781c69e470e7c1d0832704060d6a76bd0632115380e7918e0303263fea30ed033211e29bc0c88f6509b2465213dc27b065607ca04ec0b5013a5d622c8c03110710036073800c892f18742c884969d7f186430f86948b2754942c981529c331ae435f872294e7386453990d5047e446a630cc61227136ae6d580ba9ccf3b5c75f8e66a0cb186430f95d8a027404c84b5063a2b60edc8954de5a06a3ffa6eacdd5036a379282fd399274a540282ec16b157a3caa78ccf1901c63aba82ad53b175529ce1238a72841708cc105842484b754acbc7825b0e4d3f3e7e79090a017402c8495003885a4f8a3bcc42d2ad1110622090030ef11a6630c861f0d31110633484930ef217ac22040b181ea09140585047809a011c7724ed59daa40f40d98fd49dfb05840b3816d1df913ae275802b0d21410ebb8903ca027404c81dce1b1f1d125638a8494a06f55d491284910cde1334b2a9534824b059c0925035836a3e7a814c111002e59b280bc7050e2205cc4274fcfa06e069c7e75015ad5a4052809c1a71fa92ab621f8aad2c09402ea0c9038835b3b547ea81ad212d4026194927ca00710ac2485001821e56d27fed36b29413fe62f786f707fa4f5a7f9c19d211d35fe09f8d7e9fd701f4a924fd3a3da3fb427b91d89f8b1afc2714fb589825b62097c12f13ad3ece3758fad8dda2b6a7d5c67714a13ea638687010d913e9e260940492af1bdc4ab40938bae228a048c093012221ba7d1ca290ea1321636686cf19093e8669c8fa118a93b7631e8edc9f43354c65f89851ab93e7611482e89f372a7c56c8ac7299a2c627cbd4cd14fd1e0e31786530f053e4636b93da9f1b18f43c14f89a43a1dec1be4eff86ee3bfa7c2c6b90d7e1c824f3c0190e4116762ce93b08487090c4f34f83a8d64eca7bacf6b22c60cd487049b5874a26d27b8c6190c3e1a6a7add4792da13d3e82d8e6503263e1a797d05b23e2064485a4e0f9e9e3cbc7078193200d3d3e7a78f17031e373a7a7c199031a37da79ecfeb2d0a4152311c623241d3cee027805509213cd618683a29e671d8c6c24f2986120c2c044430f87420c36186830f01113c96179860a9e231dec44845598ab2231a784cce30c0a32c2782c63b2e6d3bfe1ba80889ddb16944da495386da254a774cb8516d22e3c5ad863b057521d69b98897268e233c99b887528ed3b7631a89dc94db013c5364ed98c5e4b2ca9d42cd859a0b643144ea785a60c621ebc62f07ae54ea328c6530ca22efa716c1b71d4d28de7b68e4d032640fa1fbc3c508220fda4fec18d1e9d263e4c79652906328dc41889fd035e38b275fc193141529ce121824914e60d7c8614ebd816a39ee04e920e9ce31f2c3e687b126ca586c0a14e2981fa071a67fc2f90c150cbe1978a090cfe38a228dc0e50a350076077801c92e7194c4b940a78826029a268c4d11db124360b1890c8d1b18d467f429d8d1a0a7210dc415043512ce33484b290f7190c43d444b8c62112a422c053108911de07f8476979b056c5e64e19848a38620b5c16302d5148e12b852296eb10b41f149958a5e2652245c77509150c4635f831085df1be417749c3aa7a270a2fbc5f716e939b632b964e808310cc0204e538d9e51d21c2c65b07091f8607587e0814f03bc05349b18db226c24dcc6d9137138de7e9903b036a46a2630cc612349384e7b890430326394a702cf75075d10fe04a843e9beb599488085469b5303bc6d44df1a3ce47d48a94d819b023944bb24dcd9b9a2eb24d5cdf11eb50bae17589aa9be33b5c0cf8e669bdb3e1c0cf8e649bd710842ef4dbb9cda458a6d8d2c3258e47a26c0ce51056218842474ca1846617a4a484b938c2a186c1734a09a16641d433f90a4865f3fe4804867f20010aa60b181268417082c15442af855e3c947848f5e855f384c844818d205907c67a48f850cfe3dda0f5c1eb065e07c415749d793ae4882457ca09115e2e4c6f2819f1e092e4e0cb81951b75111622280ae96eb082c0084b578ca628a4551d5330d0929c655189dc842b084410a4a65832a37b24e3c02901692096412900b1f5206d485a48259bd6069c0d58ff08f87514485891e11cc511dead6951881ef11dc8e6409996ea2d5c5c9860b1701010e021876b26ce187437a88251db5010e021817500a21dac9b381530c3e00b473840438ed6271c04c867b01ee4e940808313053e010a04cc7c30ad21dac97d80f70dea02645388d8727c239e49d289c714ca2a345448a8514f60fc417c8ebd228611bc8a04a658ed64bec07b86f5013229c49f08e79274a271c6c38a6516b20be45e5cf1520ed29965328f3a8f8703dc3b58a710f86160c33d853d25f612e2538c0f701fe05fc4e381e2872329948e9974e80871bd49d293670086188435d839124e9296e1d0839f054a0d6a50fc0e901ea3b0a4e3c0f72a423ad40e347c38206160a3e0c2dd1e3d1d7e71b8eec8ebb0e84869468f81da03bc8a541d983b2423a1e3d33d14e23e2478d4273805e0f920c0c68f073d05061d4875d0ebe1b04a2e40f78dea0f1c3b5936701ee) (ReplayFast.packedGroup 6 0x48743a396f50c564e7c7fb88751996167c5f344679a2232b4967921f1fed118e9f184fc88c31d5c6ae42cd859a502467a8ceb19aa338c2a78559259d0b3616694091aaa116e689854f0c0a32e2166c45b08c250243ba8d1d0a9e18eca93866b0e5a34ec660843d0de60c8c2318467093a357c32d83f10bba1b346ac86410be64dfcb0f86950ef20b322eec6db288e303c44089af2b211276521866b0bd61bdcac885ad181e356436686da88cf330469d952708ce42c46af8c0f0cb609949548d8e88cf290c33587ff077217ac37b9209108a56442d683a11e3a3562230c775281211842a784670dd6197c0d144678a9e3c22230c6eb1a16197c2ae89f5034648542a68195137e3cbc7c3802d2a31116e22d8461188631742a7860518511186a04845b1aaa3c14689445b88b6502462b940908b63114620865f0dd6118222dc45b08ce502424e860888cf50242338d3a88b71dd433294090dee59fc2d685dd093a116a2eec6650dee59fc2d687ff0bd60ee42c785dd0c8a5c04a2b82cb096a3854344460984d21cb46608d5f1a3a1bcc7fb821d0c761df222dcd1d1ab21b3422d45dd9a1632c45fe8d330a9e1b344b4449d8cc609a43759737149652cc09586ab0c7618d435388b50e6e50242a68d1517e6597c63b4467ae6e18eca048d0a88b7153c81842fd85fa119c24e876b08b633ca24ec76b139a4f8424e8d6d1ad2316c67f8cc6893b1dac22d93e1139a12746a48d7518ca5bc4667449d8ed64f844e68c5505f232fc3058d5c88cf0bf4233849d0ed6116c675449d8ed65dfc4e693e108b6187c32780771aa218bc2a3854d0e7222f43fa8c4f05f25a341c0446785fa119c3b5845b19e21dac9f085392efe187c4e686f50086151c2a68ce32a7622f49a18757255a58c42eb89e90daa1c82233c2fd0ed64f84a7c845b08ce34dc65e8c532de2356a233c76b26ce187c9f094f90dea010c23385470a9a54ec45e88b52686491c24e87570bae1d14390449d98a23fdc65d44679a6a311467f8cb085fb119c86484672186119c17e849d19f2327c66b932b0a9e156224ec49d0cb21ba42ee84611a451776a048cb929b622d4a9d84f98a9e344a24ed4091a9d119e24e8a3905fa127463a846709f1116e2aa853724a6116c7c844678bba1b84304940907e21bbc317872d1982394c6458ce71ab234a4410885511021d5c95685d71b06303cb4482ff08ce1a948464d298ef654ec2a78d1c88cf09943f282ff1b1e1a1440c84672cb9339e36696312c76220222dc57d03c2116a64ed187230a13d47e14609a812357a2eed4091a75127624e85dd281235822eec49d05fa1774674853907e2157499b88cb108e0ad466f45dd8bb6157496788cb118e233c3f48847268648743c085dd07e225f4b1882b50bae32743049187073e360c6944c9da5b22fe2304d491155634a22eed4091ab9176ea048d3889fb55a42a5449d85fa182429c849d19ce20241f88cf10aaa5d648fd90e519b9127617e86090a72196403b8c9d0aba0fc44be90610bba176c96788c910ae012c2ae862f0dd655b435284fd0a0605843c5849d06062d5a64ecc9d2656231c3bd953b0a9e334a304c2fd0c12502486a50e58a9e475a86fc54f0c0943563758d370cbe068c867c54f1a31182637586e10c5e5024304855d259e55b446386cf0d9a1deca9d854d0a9e151c2a28d1513ea560463b46099e12153c68542fd85fa1822831c5e720c650e2304c609219350246aa46098c12430ea048d528c13182463dd4091aa1255e37381a28c1350246758cb90dda255a17ec60905fa28e6a048d648d67491c24f96f685fb0bf427cd40919e90bf6a048d3b1ac6347432a86f70a9e4e0c24d88bd07ae0be427c82fd0ce2315a27cc54f270622f441f83df0caa18bc24d886d0d02175c1ea83d705fe0be445d936d116a491c3968c57181e19c4555959b1982356410b86f306460da424f86cd09f21aca304ca390dd61bdc3048ce91a0a197c2ae874d1196337c436863109360bf4b5b867118791826a048d610dee34e468d855d0dd64b0c46586090c620bf4102867118a9081643687f504d20be4b5b874708d2081251cca39281233c437592c3118e1deca9d854f19a928e663d90c30dd6432419194db20f2217445a86cd0e7215344ab8a391aae26fc661c2072a99255ea6d88b50646217439c854d0dee42dc66189bf0452255c2a350c98dd6432465a92cf2197231c3bd8c391a3143263178653258655dc46386a7243a1dec903854f1951430e63d86f72185431e1069784a1875d64260861f2cfe270263dd4090dd631ec96788c70ef62374646cc3918ed31ee85e8c8d064231ea85ec6cf18f5235e2a788d6a16f18bc9619737118e1decaa150b58ade0d52676c6cd19d942ce17f83d6a1630c1c9a89723294654849308e50913f227cad850a78cde566a362c6c10e490b2636297b7074a0b24988507b8d8a5edc1d294a3059341ec164509da9564bf2372c0e90dca528284ac3a5156d0b262248447059200ca55bcab7134d22968c88fcb09ea465a3f8d6ab0fe250a23f2c89d114a48743f2878125b1423628183610775293ea7286f7149e330c2a089c0a1171bdc33882fd8c620bf21c2c3f1070942262eb897ca0eb19c42e2420183020802838d6090771394e191862f0d9e0db4a768e53279941beb8388b4a0c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f41798261051104b6066812d28122adc1d284fd1aca57cc55b83a5281215646a98c550aba1bac6068e071a35156655b83a52be6182227ecd651aa634e4967855911924db43758cbf09fa16dc7d044fd991241c46ae412d825a033427e8593064a5024af9950b1a761b843558d1c8dc322f446087e90fea4d0c3c086e10e8e1dcc62e8d272d5630523b9cc0f18ae198c24696ab272a29ac695474797d230b4b558cae8dc32f4418983bf2036063c78a88411c611b6e1f88847268611fc45592ac8b27033409684fd2be60c94a8594090b26313c31c8d130d57153c2ee4639917a22d43f4920325ea32acb558be08b2757cc192950b28121bac2c992cf0aba231c82d877b0bba153c0c88c4125fe2fca2eec89127062fca2c9d5f30bb913f627e80cd28123554a048ab71a760e9464586cf0b26213468e4593917a22ec436936d0b263304379939d18ae358c10b821d0772357a2c9c59306da448462b4593995e339461644fd825a033427e94090b26197c64186cf19721bb4abb863b1a25176e69188d71989164e967855d118e416c3bd8c8d283a50c40c88953195113f6a048ab7217a0e9462286611a6213f4256412d825a03342ed8a39064a57cca04950b2d96164c304cc031a22312c65b8dc525e9176e066812d064a176c01ad5f32812542c68e8c0f18ae153c01a45db819a04b419285db0c12197c31c845faa16117c35086ed17c232ac61480a92ca1117eab8845e8c730c9496786eb118e1dec22fd4092a161dd4920873908be153caa1828b17e5182630494091a61182637585dd864a5024a858bfd051631122edc12d2be60332096c12d019904d61d19409261257c44db80b90ae604d415f45d5a81257c44db94870ae656f415f412d825a502455b8d65074a5b2c69c85938b261dd42ac4593a59e4b043768cc68ab3232c4368c551ac2339468d44fd8c76342a096cab7074a50241bd877509fa04b440490cb260a358a22fd0cf0e7104b6a048ab7074a1dd427e89550c5e04b468e854f087a126c9c188bd107e117c05285590af615ccadc8f0e8ab32adc1d2940909f2570c09b8139038e009ca9644f9a16a22ba096c55909f254ec45a9203189e4cac9618cab0d4204b22acc62f259e12b446386cf0ef63fcc63b44fda17a34ec27e8d0f1892235c65a44fd92aa18bcaae88b524064cac65984ad8dd655da24bc66105e64e5499c8288819b50cc06642cd8c861dcc3a142018da60802066c0cd18020b3214ed08f1c8a063c81940cd859a0a74066427584ea3e721fec6770dee59fc256429dacc2110c14e85710a8d0a76b30975700aa110c255867701aa0a742048d950062262a14ed661053a12c492783fd092d119e36c8466892f125c06a81c72b860f1a24bc0d5016a48940e380272df20bb214ed75700aa035422184970cee15bc9a480bf137e1b1c926974d04ea08a4b21959b053a5c72256c6771ff2089c4e5449f9c9a46ac0cf8f6c844b595424840cd859a033411285712cc90bf66568ccf2e1e2f9a066c2cd1e760bf40668443044a07840ef83af093e12b44bc85590032540427e92250d721afc17685932996073ca6880d1131515667c2922489fb2f3c1d0911e895b15b4b32449f8ae65992112c2cd249e0ebc0e581c92b86548451140cd8cde1bdcb3f924f019a12ac11289cb093d08961fe866f0dee59fc2f882252c1626fc127856f0e51127e92780cd096212ac1d784af088619bc37b967f0b1e0c640e584872a4250e42e293c50baa13846dc86290c9a0ab41cf8eff06b655fc0e443fd8cde1bdcb3f8569134608944df40cd888619bc37b967f2aea123c06883fd131608944e5866f2aea0334221848f07fa1bdcb3f80d1131608944cb83af0b0a1dd4a90849f0e360724abf8f23057d127e18c84430cde1bdcb3f858f2c1613846dc954d0c521934156839f0db23bfc39342258dee17c4112960a844f089c2f8959a8407080cb2142fd859a300417e446184d23d1a220c7750882127a17ec2cd05fa12bcb3083af08c1110625780d50eb63cec3ba8939088212b4794449f895e3cec49c853712e24c9400c863888c312bc79d8775127225c491e42fd859a0bf4230849da49e358a230c2fd08c233d492782cc88c30bf4166924f08c23552233ceff0e49118666083230de6118462b86771a3a153c9c188b5248e394c9538d8f1916097c60792252bae12ec4a08d5888c318bc1348ff7103233fc17c8d5f0cde1bdc736445b82e6549217ec2cd05fa31fc9278cbd21be346217ec2cd249e0bf467586eb08b6598424c84430cee194c40b8ced19aa29442a790b317d9116e96188cb118e21b43bd955d0d9e33b46398c3306b20a2c2eb8d8317d90bf6927845b0ca618bc37590b72aee5d5c02a84430d4e1b3c36696e7116a1ce42a6854f244e02fc4df8c771a2a1b1cb39924c859b0bf49cc82fd059a1184a048cf288c30b3451c8467059a50246a987752812346c2ed865f259e232c4639343243a127cb7a8c0d0c8a0c1cac892a10bae1182233c2cd075e119c6848cfb19d230f4653855d130a14e433289eb0eea1ffc1dc85eb0dee482427085ad13e233f2233c3af059a119c6348d711a9a334413486630eea5bc47fb8d2f1aee20643f487f52d564e7c3228c1e88cf1dd4a048d5318aa5b2c13484671a724b3c2ae843d1196231c6d197290fea) (ReplayFast.packedGroup 6 0x3cc243ac41f083245fa42aceab210921367ae902a8fe3063c71f477d9d963f0400691028ef33b4470b8ed708de3a923b9ce6f031a3a4a3b7c139026e522c9af47479f06565c1bc46e1883e1492361c573251d04d611981348d570ea4425467d8982139a31cd18f09ee3f22304c1931ebd177e0a080cc8bb705dc9d745d580fe2722160c1772c3104d616081348ab30be41df42c1858228ca27ec1931ef512b61d289a6894f1dbc332887a88bf165c2ef444184ee0e9483d838e87fb39e42ac4337842e429a17ec4f109f63f1a137c26f13150b063b882a1806a08ce2d880cc8463598c94e9394806b033409680350eea0b0201ac0cd025a04d401a95f3046608c417e8bcf0626263451482a1199e306c6ba8d2d0fe23192150d665244a393c9608db11196233c2eb886d0f021a1424c82a1077615acba442fdabe6163c37b866f2cfe493c22189a11eb63624314898b19861932118c0cd025a04d401a95f3046633446bc8c69183e195c1188d770fe234ba118c0cd025a00d43378c1f1af229dca938443134218a4697864d0462129a163c6691eb50a861df8337141500d616380cd026a04b401a82a1058318242578ab7244a526c04684cd19de39aa150c12d019a0a8409680cd2be60bf41bd82c1118e1decaa1924f18a50b06160874718b10bf61bd96652482153439c82fd07f90cde0e88f15031e55fc7189479038d0b1e09a8035019a0c9409687752be60b1c119c3a501aa4af41198336858f04b416380cc87fb0ff46088cc50dda0a2a1fec6392a750b1e3ba82c685fb4adc16042c786f65994920854d0e7222d490182c10c72117c3298c5885831bac9618778806b00d409a42a1874a035495e833727d608ce1268ca3039500d60668325006904d6150812d019a04d492782c71ac108c610b95a2826b033409682a1026a110432982311e7e08cc64b8c6f2656232c3fa934310da0b0484a8c2285830be410e82c105864b9c05e860707da5ae43424233819a4254066812d054204d422082311e7e493c91286b90d7e1b0c9619667119e1e0411982f918a908ce329867b2bee0efc4e881d11e2a26dcbcd83c684631104329858f0cde1bdc1fe967f046231bc611932b05f2232c959886d17b2359c64a933f0d06175c2e2959b046613847aa8443052226da118c3fd0882194c1188cc71ff6316a118c66f0dee59fc1fe858f0dd619ec9278443134226dc912862907461ae432496010556599c256960f11c104d6150812d026a1dd4b3d4135819a04b415084410ca604d46488cc72bee0bc417c92bd18b504d6066812d0542110409a82fd212a31bc99588cb0fea325c61184fd11ee2f641188c9485fb033484a80cd025a0a8422081350dd61dd42ea8c2b199a598c47b88cb19961fa411882fc8bab110409a86eb0ca61dd42ea8bcf2bed17562568231acca15cc2b7856b046104d6329866f0dee0ff409a8c6f18464cac17c88cb25661fd44368bd91ace4cfc34295b10932175cacd82172aea02f416041358dd604d41fe866f1ace12b49278cbe895b12b42c9c4bb244912b639784ad18be22a499544ad8ca63fea220d24f1ac90d4e1b682f9043a0eeca21939c858f12bc79d909d074626da150c353025a1104150812d019a12b416390950ba90b1e09680cd058e42542c9924f1905164e3758077109a04b2163c0cd29d622d490182c7212a4cac514966318510b1e36782c6895b0a8409680cd095a164c3be8c8e8b271b3c84a877d0bb63162256c0cd025a19bc37b967f0b1e0a84256924f088626844db86290746192433e8c6a895b1b3ca7588b524060b1c99586aa858f194c31784ac85430a841a9812d019a0b1c220c4af0cd2110479d893912e204e41d18f5b093b3d947c59032858f425424e85930dc253ac45d86cf0e5a489425d82c70b9e44842eb836b1c310a8609680cd07fa04b41a982a10c1312bca2b83b90bd619143ad96c50d390a860968353019a0a842c9d24f19150a86150924f18ad0a8633786f72cfe1274a9394eb11821e049278443244a26844db86b90c520e8c17c9667077e0a8478a42c798c60b1c6164353819a42543ba8593025a03341a986090bab0dec51487730ef2598c62c43538b2601dc09683530dc228a42ea8c6d0d9e205a1a9c59300ee04b41a986eb109b175440b86cf249e31aa2eac5d52a8622d4901932a8bab18bc23292f51196232446388cf218a21b49b6877b0f021a9ca9d972b0a9e0be4b5b95b107760efc210836f06e2076caa843538b2604b4066813506a6493c66043538de618bc92792251a3a599425d86bf0a9e15cc2b7856b046235cc2ea8353184908c679d92250d8e110c2fb82310292262c068888f206d164e066812d0b260ff43ba884d1ade316464786cf0bb521363ba86090efb0dec3b9877990124c623b9d24f219518263ba849c8b2704b4066859307fb0e9406a83fd0395164e066812d0b2604d43378d670c111d1e9958c288dc3324c62e87dd19911826304867d0d57493c65c467da18a493c6424609a49e35522c9c0cd025a164c09a45d58c5e1ce445e88c110da1e041ac82f90776175c1b5836d191614dc36b87268b2719bc2c782710dee18bc9278443244a1754b328291257249e435c85730ade3214155966706aa0a1433e84ad05f2315a096c0cd0b6204b22acd34d081913f632e94288513)) (q (ReplayFast.packedGroup 6 0x1daca90854b136e133c54388550ec2213443a80e9018617c433885c307664aac0ab862281875e1c33c80b50572022c061879f10be149a14ad52724aa026c14a949513150e4e2c2870d0a961b1c65285850a962f4431084cd2a4208941c98c03980620c25fecbfd18aa358469c8d532e3e0be42ae914697fb18ec64287372aee22f4375886d1aa256c462743938e362f44327876b0e1a15341c985e70b6a0a945c7849d18462eba24ec8cb118e20fc3bd938317822a445d092cd1699089624e8224872718842a6854b0d8e296c1c98baf17fa19c41da4bfd8c9e2ff4611ca292581307e6c38c0382aa59a40ab4bfd918e1dec5d393ed17592f665448a8d150a25f45494bd1aa4e0a5c92a4295aa4e0a5492a401f803e3642505c421141508c633082308417082ca61498f9e76263a5e7c1ab206902960528f1893fb057c5e749a98ee227f213ac67104e9089e338822685d726a41754895864a22523feca4b0ff9090e01d824290b31bbc42c4987882a261a5e7c23b1b392d7668a89271a2d2af60df935a8fbf01bc3ef4a7796461574586400b8832002a539c1032b7a204a532c347056128e61228da09457008c037813294230404bbc4a07967a2d724e3c2490476090485f49a3883e268a431c863215913f672d84fd209925168499039031e392249bc90506c2388c833818f201d24167cf8dd7031e3e3a3bece35203d1dce8868f791fad1d863b98ea48dbb420c7e081a7204d18967658fc10366409a2c7ca651b86065c7864525a0da4f447a245158dba42849e4445d926e11744a2449d8b1e110ca3d413580fe020cad44069938e4a6a003c13500d214940be800729960bba003c1350df201a4292817d000e145429781e106ba01440a681c1037e532c31293930d760e3424e4515826a117c292435d8df2144c525851500aa281c1ae401f941a07e4226842b003d1496292852f0269149609a80690a4a096451c94968a4b01a400381350b0a1d8402780fd0a4a0bbc12e8435102628e448284870a6612e497b92a08a4b1d84003813500d21df429282bf073e0e8c138969902960714a6583930d764e4a3b0c007142204d4034877d0a4a0afc44783a304aa39449074431abbe10c42264525800e04d42928584847b08f420b449d873e0b0424e4445a08228ac806876120b10346068844494b3036c0e3406980d2001c51949fd8df214bca2449eba10240940c78e3a80d329644f589fd00d229cc1d1829f000e27ac43083c694e727ac02889b714b3001c09a89eb14b201a4082839f10c23af424e4a59800e27ac430839f14dd27ae09a800713d501a6003813500d21be429789eb0e4a070435d838d14070e7c8be49fd83822ada4f4d1951c8a067c7b2476fa0663d940ca91948d8312bc2be4069826a001c3b7839f00d2296429283c680d321844f486c12a1621840348a03038d26ee2fd89ba8edf001c869406990c204e4034948b0ede554c4fe85128b5326a42d449f593ea382a528cdd11c21280e294930b0a2616144fec6ff253100367e88ed322c24424006913493e3389c89c49eb8a5e36924e8c61b2735254e7cc818f1bc5222620a841b236d218e829818f1cbd216e08095d890a707b4b5944e3897e5a9427197210a251df637c886113d11d1e1db911e800f1dd40034623a2ae1df488f45e1847e091411c90b88a4b39eca57416b82d6254a22fc0ff1d7901a643081c6800f04d494781352812131c27781a50ae6155c2b5856f11061be4b4c89950c461dbc0a6814b298627ac0348dc7241e0afc27c8e0f0c32189c2238449073e00cc1bd8ab7136a267c40481c50e8e3ea46c581651b82107422f8285053227442db85e1000e36fc124824103323872003cdc7157a149400389f11bd63dbc2cb8f388bc3382c6fe8a7688bf19fc1228abd13f901a609a862300d20404832920e80d304d4a9089eb28121dac4ca94c32d32053437c876f0ad6220c311856f0ae6131c27781a514c22944907861f088e112483280330102175445881650b6e380c13a83af06f626dc4cf82a51f523cdc539841d14062af429280070bc2117c8dc867f2279001e44488530f7a01a40238005000e062c74c445f8bc2117c874867f21991496292946710c6216c0238005000e1fdc3de818b1d1e117c74b4abd957a41440c68f7e957b1494a33885b008e001400387bd03163a7a501ca61140627f453b90a3215219fc4044a778a4a519c42d8047000a001c3de818b1d1927f675689fd21552946a908573039527ae09a94090aae1be43b7857307465d0415f42ab93d637fa14bc297055618a2525c6b50d721452521c46f294118267208609205916a613685a9056128e60a5837893933ffc0ca8f2681ef03dc235846f1dc5254e55e905d02c23bea20ec9c912a6477c20e91b8941719fc2544a039d4641cc4fec04728cd27d64f88dcb031e3c4a4f8c199031a37ca4f5c9eb1b7a063c78349eb833206346f349c9883e2722486d02113fa41f22d4d44522f6088a0b2c90d0b5205924f4d30b0edd213642690868fe3421c3f8902a82cb059483f49d194060ac20b2c16502d23caa4e4c4190842470a4d7c46f1dc1268e20a841b236525a643d959a92ab13848bd92ba92a7106c21191bc9273060c43d48d78efa455a455c36d063e2202454d083204e06347ac48818dda4dc4979487b8bde) (q (ReplayFast.packedGroup 6 0xa4cae196990bae15341948fa909da0ec405785e7001a0d5c03486dd08ba063a034c3b12b86548414a8841053601a4311400daa4e179c2c2876b07621c34380962102b201f4b3382932b865a642eb854d06a20034502818f05b7404c6f28e1b1209063e1d88baf0efa25145d58b8f0be2289c16d8e46801b549c1d885d70a9a54847a182951b5630245308baf0b8600345d589a3267e063c37681eb8dd62dea0c7c45d1b6217843c540af8762570ca15921307421b74057411daa4e1c3438096212cce1dacae196990a9a253c2a089b7134257cc1a8884103d604742f3867127a50476af985d72856541c31580af07a2047496885610ac606c435e8bfe823b28a408e818e87a334746b28d3b270622f443695cd1ac504767d188c70ef61ce408e887d281504766bd83d1027e04720c7cf951bc2063c7d243d1970e2f9a057cbaf171e28a4057849d25864b4216dc18f21210a4ea938709069d08961cf829c8397519c1db85f481a30afca9080d08363158c2b08cb283072d242ae8b44829b110c91284930eb613343108224823b349424d8d4281a3034408e8e2d1ffd04760d581b11d290346821909681870f1ca908c1e815f12743a8400b8a9a030c05785850e0203440c189b12a4e16143b596990e0253dc15f8b1d0e1a54c44db814d07da371c2eb800b2cc22ae40e5400b87da175c1e885e70b820a5c005811d038a381435086ed05e22b7ca568ae0830702bc06889b70b0a1dac06181832cc200d41d7800a84974b043758b12830702bc2c2876b006a2c74068854d052e26dc38d85d72012173c2f38b130dd60472068d527015e1614380870d018619e43b5871b0bae153401a8b1d019e0e841cf8f2324262c4c3758183088603444c541838a9a047614b92c1118e2c6c08e921d0ef61a9c9038cec819f269c1d285d30802032633092c125ea297a057c293242202ba058c90707022aea057c293018616143b58183163a02bc4db9225150e0ec44bb9013179e15845138afa815f549c06185850ed6060c14984430e36059406783a1073e3c8c13f921313160a9c057806b01920d6c4d983b3063239dc16d866f049650ac2fe8155081e383454390131f9e2f3c7128a271bde02c480f40cfaa4e16143b58b1d08861c0438d870d0bae15341bd9225133e2a1c27985d327ea19dc3ad848f12ee033c215893924bd13ce2798401918e10043bd8b030d8b54ec58044f38cc21d4c9608cf710121a84b5f8b248803232c463886d0ef64e0cbad8b368497123c6c0866f0495060e14980c3057e16143b5871b0306110c791898b00d60ecc5114183aa4e110c2c2871b0ed61c0438689a7244a267c26783b502ae4fd433b81830eb6123c067842b10f6497a195c58d17662e5476684f30c6236c2149d527018616143b587010e361c342eb854d05261b14a7b96992a62548c15f8b1d06560ec4005ce3d1eb245cc8bb800b22e90cae1f6930912a20cac20083d1852e228c41a83d1166120d696092e90dda2b72362c2930b0a1dac38d854d106a2c7480482970d8a1aea426ca9103462a02362c6c5023920d614980c3057d0a4ea9385850e021c341498679aa620a9e4cf8329073d0a4e06185850ed619e458e95270e36153415183a1073e3c8c194835b150e3ea41538293099a133c2a08629006602bc3b0897720261de62b1856116111d8617183b285470a5c35d88c7023a1dec36295f305462c6a362c3d1166e1b3c56646bb8ea64b043758a890ac62c2233cc0c30b0a1dac38d8dc70bae153433c86bb1a3a35945d7863b19ea1ce445a92472d3e330235dc0c30b0a175c6e3871b0ed619e41cf83a10a9a059470789f506aa370419492d1083e0d6c14c8d8d050a09142f885610ac62854a3346798a9a0dec70783550cf22024356cd1d093634ea33cc1651c1e27d41aa8dc125a217c4327c5610ac634c22f8c58d0b472e8424d8b948b1b194c20f862f2a7622f445a886d240647a496080f5048a1bac499946687a3231c3bd8b1b07271ab456342a3a4821ce214bc6530cbe2c32137c6bb0d89030ea9080c30c2a186430d826f054616143ad871b052e549c380871b0e1a5dfca90854b241e071c363803524fa2c741c9858d1fd602ea1c9ced71c2e29dc7b98c85102e431452f4297aa4e186430a82970c9a0e8c2d1832906b50a8e06185850e360a8ca90875b04de18642a584c718061d82151d5270e36186430a82970a9619341d186c70b460d6a137c2a32ba107ae1da8f2c823b231c3bd87371635030ea9395210186187c2a0906510b65dfc92a85851f5201fc38d899f06520e7ca7381eb29a604742f381c7106207bc1d886228187483c06141cb91462aec29c890716620e0459940c38b0a1dac0618035163a1c6ca90854d0396152c0e386c7099a133c1e8927d04de1884112864f0bae19e42f88e030ce24aac5fe8393156119e632785cf9846231c3bd85b516364ddc3678ac68b6b2bdc57d897d15fd09bea939255013609bc31443d18ed600d438d95210bae15347a18bd114b6188432783a50ba608940a9867900fa380c05d839507262ff458e439396062c042e78ac48187483c0618295aa42300a061c5850e1a0e4c14a86210e36548406185b5106a1de4248822507a2152a3bcd5210ec32a1c3bc8b98818716141c982950c4254842a580c3099a0892061c71b02ca) (ReplayFast.packedGroup 6 0x46741c383b501de012427a894d22e20b7c51c946682cb549c0d2800b0a9a137cae194c30b0a144c09b86d90c2e0d3c192894f1f521b9c0b285f18be2358a0b2c1a52a7641bc0b24623a44a152c2249569010202d43278e0e8c2f069426f95c32d320ec414a82da8be30b64a05434faa4e1afcb1f834f0e4d178635888588b9f4dfc5438b1515f22c4c583950f0b121b3432f88cb12ea245a2e1c63d0c762a6a2e0d3ed0e761b3c56540b9aa4202e405d8831004e01f40a8400b801610063ba8584871f549c1d1838f27e2100413782bf0baa5de22dad5272a42284405c869d1e160ba21c7c6210cce0e3a005c555001502c6058853884330864aa845a38c0a2bc22c6cae50c0a2b52279c13f03a63e92266d52702f24f0c24a440f83a6551a200d3f1291a04649d8826e86d34b8c2e94355ab9a2a12142c75f106254841aa82db0cfe07c412c828481a34bcc5bd400b80162c6400580d10b0a1dac58e40d181a2570cb4c800b06d10f4637581a2826f570c09c813700fa009c267922501b220c2005c00b07a216143b58d6287a3002c06895c32d3215343a5803528160b645e08d6d03a61584ac242d997560b6445a9203248e21fcb4f880885b34e0c68c400b80160344ae1969905b216143b58035175e13341d88165975e059426642d981a2570cb4c874b006a002c1e882d90762103c5d642d980160344ae1969909e60f443a5803508020b6466386ed170e1276af98c1285b3194c37585610e9a232c42382b58ac21d2c0e9909714123e9485483b505ae0b6409f84f72aea32b415a8cb68803570cb4c874b006a2df45ca932b0a9a0c949f895f306921274a9a922487a31d2c01a854d07a20ec4200811c87a3570c2a6858d2a7622d446092030f021d2c9958b7b02ca0f422c6c6eb0a9a1496837953a89e7570cb4c874b006a153409c8137010a01f44a3802f004e0464267922501b21014418854b0876187c86d811d17662e842d19353177911762638294888b0e8473e441d8aba2daa1c9c4432d2503460688b19001616143b580d1163a15341c9969902761be4329920f1362186420e8a95190a445c56c441d959e22ac57043938b0a1dac0688b1d06d315341af8b1a866f4cac463877b119621b43fa83a52be6185c553967719ca08c45998337161d0d7ea9d88b524060cbe96182d1a656297a0b2c16507690aae32982a7a58633dc7d642a39192231c9b6877b07262c94567946915c105963af8831133e45c40b2424bae222baa0f8c75f106256fc0b2ce2515de0cba068c00b0b0a1dac0f88d6304961be4263841d0a9a152c4e08007054605944db83b101a10596a9384c70df2152c4e0800728161bb4b4c813b0ed60e7c15383a306f6269c6528ac110120ed4365887f02ca2324463821726da1dec1b48737063e3262151c007175507c612586f9098e13cc2c2876b03e2359468e854d000e2ebc9c188c10f02074c660923b191507c6a93824b2d321be4005845d034a07c436c8cdb2a464ee20f8d52708ba069412584c7001616143b5841d0a9a48442a586190c3e2a54151839f054e0e8c4d38ca515821b2c1da852502ca0d7c16881f10ac634e20f8c445141206340f84165aa4e0594263854b0c3e48444ca84ef2b3622c403b808122024194b8b8dc113ea0aac6c58a49138e012ca33452592e6445c2b18cb088bb092c37c84c70016161422e84f39382152a22ed2112a4e001c263854b0c32187c15182a7194a2b04365845d16de168c5be836d121911768628b788547549c15f88551ec6216c33f8524849716143b5854d006a092c1518d6328160cac2b088090c0a35b2195c2951c1d0a8e3b580351755092e00585850ed600d4125832b08ba0a8a266c1d3198251c46aa4401aa761004460445da44a0a5435f897706aa29446c9883105b619fcadf828485470cac125800b0b0a1dac01a82a2881f103c215c653265633dc663440f919e10063c083d183a64244b4190988547549c2219225099a54d41519017073e1d7c41889a72a420d5433f8e2504b256fa195c5850ed600d45d78bad0a9a0472151c2bf10aa3d8ca90867f0926124429287bf2601092e2c2876b0a9a092a14dd53b116a480cb374291a6562dda125c03504960a5470783550c9e1ab2125c035175e063e5d6811da0aa22d49018653265607ac96040af8ac641aa034cd871b5e3d9a006d013179e15842b18a271a19002e00595c30bae1534b4c800d0b0a1dac01a8b1d019e234c14b824b0bae231c58d877b27da01a42f393830b6901a6a9d8b2a801b549c00595c32d32161438687010ed6599c0068b1d015e01a408e8a86815f02bc54395c3023b0ec4069d013179e40ec6f240af8a9a0a8a006d5270016161438687012c42056494696670ed60a4cae196990bae1534006844300d205341949521294e02bc1ab8e330fe2034c2f3866f091e4a1449b940b198245d408e901303a6379208ec45d0b1a2df2069c0852856497c9309213040e24dc8fb898f28161b7459e9554815f549c3b587010e1a599cb1084432b865a640a694a72a42056414985d706a20e845029213285619bc2478291250a53444c5806b0efa25144828937281633046fc8dbb065606bc6f2406988860c940a689b71342269c1a883b501a60b7c533400daa4e002c2c2811d0e1a1c04b10815900fa020c04296670ed6)))) (q (q (ReplayFast.packedGroup 6 0x26ec0a5872927661a5c90741658192002c0a484b5096e15bc0b283b1059e280a0b2c00b0ade052406484b7096a0b3c4ca89b7134e22c40b283a2835b0b3c0d641cb873e152c49e82be835b269c458838f02cb0ed42f59590819306b410981cb0aaa0524005856f095e12d42a681d9044a032458e858d02ca18ec32f803107c64dfc6428fb32aed032622089b70ba600c41d1840507c62aac3ff972f0b8222f445a9343240603245938ae31622123459a4225893215342fd85eb044a2c74514858d02ca10f432f888f017a1d540d1824a83b312bc39485d70be617ac10441ad8426072c2aa800b029212bc2b784990a9a07643949583163a3ecc16d83b10b1a059421e865f109a1de44ff87790359076610985550292002c2b784af0d1617cc34396cd0bd6175c0ec4213806a072c2aa800b029212d425b856f04261ca4acc82db073e0ec445442db934e26dc1da959107450a8e9ac82e305b9084e343868904265eac112839f057d089638a870913421efc2a0899f2d49084e343868b0d260bb42a58627220e08944d3838f076a5c5c42282b0839715540a4800b0ade12bc25a84b70a9a1b6477f90050e52175c2f981cb04132c7458382091642249c58f4209a59e232c46393430ef61d5c9f68b2883b3153458e85cf0ef22f620e5c00b029212dc2b784b51dfe1ca400c81590d0e1a242aa85f30d165b3434986d9200a01dc257840b08ce1afc01a854b220e2fbc1e3886313d6388402c95c3111209140e54149829215540ec800b0ade15340fc8995084e1be41518499242212e458e85d50e521c942eb86cb0e7622f44369733163107e637c89b083b305242aa800b0ade2654b4c84272b86484426483c6831f07640a8c6f90db21c9419f8678829f053c327802d057e152c36c86d5042639441d1401f803e12c410441498a9a05240a8855516323ecc837818e82a305242aa8b1c829300d40a481f90aaa153408e8baa829300d4005856f029249240a841f9806a07e400582db249200d42b78151904a4d6c0a842e18a96441c41842db806a05240fcc555175d052601a81490762489414a897705b50526005856f006a12c42558031133e26dc4d39225052a0ed435c86bf099e25dc176867700d6119c3908033106252741d1825d029213aca1a415182a20b841e3401f83f2364412e801e841328340fc8431041221823dfd5272a190b06a9382c08bb7549c2ed445baa4e116a24ad52709291df6a9390168ec3549cba6475faa4e3ea23a6d52725e11c36a938ac08e07549c42746ddaa4e1f02364d5272a491356a9384d485bb549c16e46c5aa4e28fa35dd52712f501e6a9380788d63549c38140d7aa4e035a269d52709a50c46a9383108d3f549c34f46adaa4e259a344d5272ef10fe6a9383f88cf3549ca98464faa4e5b8a1f3d52707cd18a6a9396568c47549ca514617aa4e253a04dd5270135180ea9395fc8bef549cb0c45f1aa4e58821a6d5270699149ea9394268a1f549cb0b450daa4e1a2227cd5270a191276a939522891f549ca94442baa4e531a200d5271e3d0f46a9388e886a7549c946434faa4e49e219bd5270c510cb699b8d44862b18bcb9942cf8df2119a15acbf726562f6a104d527089a364450681f906ea0ddc507850f086105ae9ad843082cb2b9c3028ad6819f57cc5634087ad8654ea005c16b00161554a6189950a9a002c0b28555019e2c74a6183d50b0a1dd4043820916062c945798b370dd64b0c465883f0fea0f7c587966109222afc05e8460850b3ecc3a640b181622cc2104cb1916262ba432983d0810f549c3ba854d163a530c1ea8209150e119422192250922123c9f1963f2a6a19bc33b87610102021ca77901700ee579471290131bca3f3c706900b0ebe091c57793ee84130a5c35d88cb107e2be458c83df160d033e200800b0aaa530c4ca816507aa153458e828516062c9459b86eb04120ad44d380cf2db60e9457094390bae174c19b8b3306a62b3a15ad5270ca61bac54885610ea2232c41f87f510da0f7c58784430922123c05e86150cde19dc59985d311ee56c417c89e5165a180c55385b90bee0b3c8a142858aaa002c0b28b1d298626542a68285134e5b6c1d29439131a063c95b8834850b0dec2a6828506be2022151c62f0c762c02142c54d15b22c6454386ed26560a14af982a2850b1d444638f11153d06f620f85272702000a0c7d3830d8905960b2816b8ed6161203ec15702aa009c03e80d882cb15542c281650016530c4ca82a1175e1dd42a6818f175505962008164806300ac018844713150596005816503a605ac30b8555298635944ca81bd1a0a35b40c28561200d06f6a618995034a188c26793e32c7e0214a9a8151050905ae0e9816500160dec2aa94c31aca26540b588091ada42a4852909f0dd613dc3a888cd0f9206f405e846d092235220b5c5550016530c4ca81a502d6133c9f1963f010a021c4d3815103e105ae00581650b0a15546b294c3132a188ca9381a52b8604dc36c8325069e1b247d486e708562e1c4658847056a12720b2c00b02ca05ac2aa94c3132a06941d88295144505ae0d2854d0aaa17c42aa800b02ca16142a6953b11821e044a6836b02d658fca9a416ba9862654a9381d3034a0cac14a84f902d6055c1968fa92d0629420b5c9f5083e074c18a82bf034a05ac4188de51baa) (ReplayFast.packedGroup 6 0x42745fa422b83ce34944598c790c86443c2eb88150916347a112c1e70ece34920f3c1e71a4e07f43998a01052907f60f38d2703fa4e6469141fd95f607f40f38d27044a2e44aae88c10f0259c49878c4283fb079c6938225172227ec3668d131a3e1bd43b58c01250226f49718d0d0bae179c6918c43195622e469041e795f632ac0f38cd706461bb41128b9106fe34349278d1283cf08ac691822517220b6c0f388b524064ffc9748d0d1a4212bc2f587750d39079e57d8225172232ac09e8c7905b608ac69186ed0e6a347caf98bf50516310c3ba899c827b1bb4367831f06da0b8417e93df0e6a11c42ff92c111022324467813d0ff64db43c08339067620b44a6923b047e079c0fe87ad05510bf637688bb116a23049b692030f02517c43f81af24750b861b686cf2bee0eec2ff956b10410b6e1158d2319560bc416d8c43060e2fd41708c7924460db43f942e185e208ac69182db18860b8432c8d2106160c244fd86d90eea265c80242e1844a2e4465586ed2a7e2bea16dc2f119561d2c11282b90cc20ed416d8bf527d657dc63c42db99561bb41458afa845732ac99588c70ef608aca758c78845708945c88cab0dda08ac66b8afb170e57cc5fa422b844a2e44655932b118e487411542258e66089401a8afa85b3007c2bf42cfa39259146914295852a3492161d21d0ef621c444b42bf8cc220649a387f5119e4ba41618a6b1a410a5666b8c4304d227e44fd89f719560c8c9538819268e491c3fa886d119e207c14a8d1f25ea349c4de8d2305f2195c317939719fe156423083590d0a0dbc0b480e507e90a566558c43296a335a112c5b10449092e3b1946284575a7c57d4225819a2bea109c6f90dae12fcb5242118ed60322104d4091569060e0c185610ac62ffa0ecc00713c203320e6c9d105d1072e21b8ebf29ad063eaba84910cde33ba0b2cebf0a950036006862f003e14bc02180b10e6615340b281a5054212b40c7835f0e72195c5718b05122a246446082f90f020eec1eb83bf06de05a425083da82cb007c297800d008614dc2b59411039605945d78b1d081e35520e5d4110a9a0594376852482cb20945bc411d8ca6042e37592c0801b02c4006801f0a6e14bc399810b05422c62085c37b101214dc297856b2822042c37a86ad16320cac5d5410ba8160dec404810b1ade2f0c2798b388217502c2a68bab02160b64591410ba8160dec404931e8163003400f85370a5e15ac399854d01624f8408e82a102150476006801f016205942b5852f0a6e4f84a08854d076204740698bae823b3d9c08e41658ad614bc29b93e102c902c6006801f0a6e14bc399854d03960a8408586f5180257040218b0d031e02c456f8af12de22c8a085c10b15be168c59c41cb803e15ac064800d003e14bc29b81650a9a072c51485248397007c1d8852f0a6e2ebca0880d282cb0ec4a0880d31755042e1af8b1c81971b346ab400d801a0ee43ff85eb0dee1dd400f85690a5e14f429f94570d3a19144338f292d8a08ac3ad859081334f8c497400d8132269c0064099803e14bc29f853d01323ca400693990ad21dd439983b5136e3cd436c810b1d7e152c35f8a6d0195042e3838ec501971b240e34099801a269c00f853f0ad21dd434e80191ee24e6404c8971058e12cc08583b48133007c29f85370eea15a434e87070a1e14bc38986c90bae34049cc87330a9a0264150820881331a742eb89d10cce0ed4a7885b5104a0f1c5ec400d803e14f4297800d011a00c4204400d803e14bc9cc853f0a7a14dc2b487750e661534065800d061e3ca418681651d7e57a4ae8873305e206b438b845b14da072422280310132592c91f41ad9c32152a0b2c7330be617ec389871f0e0e3b14364850f088a07341088ee8801b1dd400f85690a7a14fc9cc80cb0a6e14bc34e85fb0e261c1c364850f1426340434e8aaf0e3e17ec4e887330a9a06b480a800d073e4364b7294d308561174774400d8e3e4e64804871f0652296c5118165001a2c720d6c7330eb9032e1d883af0cd64054794869d13a200642da80ca829f19141a740c38daa179c32492e0815f0be452b401f8aae007c9cc80ae81630cf405840af801615bc00f93e1015e50dc4c1800b0ade007c05793670c3e030c37a8c01249206b40a7854b21a61ae4a81845b1c5212e20d6c6f50dae4a043f586c91c52204a0c7c555156905965488a8d15022a245428a8314fe29ec396858b0cb609a431d843d24f61232057c00b0ade007c057855502ca15bc0644165936e4e64924814fa7c21bd4bbf86150c3e152c35c82ed20061c84a8188772996541c9da4137993a0bf431c40c98dea49d2061c10920bd02be600801f803e0324057401f803e001c01a800b018615544dc80070db215bc37c93930a6617c43928a73031d030e00f8007006a002c2b784ab09620b3a00fc0c9003e02be2aa8b1a803f02bc005856f003e131c4ca9699084e570c0a784b7035a0b3c0e5401f801615bc00f40af801603240b285550ade030c5d680af0426076409b832a83b30ddc0ec421382aa0a5470782e10d7e143a0ecc0af0e5229047a040c3819215545d6800b096212ac2aa856f03b204dc06141d988ce1afc9124165819215546b2414f898e484492484b9099251b403f814e82931bbc1c240c9801605240648165096a12dc2b782cf2d32)) (q (ReplayFast.packedGroup 6 0x11bc0db94a10f3e1ea405d8143024d031601c800f1f72406c8a9914b02e21a3c0c980c5034a07840df80591d8611bca50962b0f3e44fc3c482350849031600794831f71017609d800f1f72014428e801f0ae2031471881d926b601740df8ec283b3406c8a5841f1e96062e08895ea818b406c0078fb900a2147400f85712296454ca908ec3143e11bc04a81b7018a1e7c42f818b1e96059c370418b801e3ee4028851d003e4d6c0e091388277003c7dc80510a3a007c2b8914b083e454c09d95211d86287c237901b012a06dc062879f10be10c428f816d2239050e7a5840f0072059c88e912f054a298c3c4413b801e3ee4028851d003e04ec0df935b11c104ee7188ec311c201760078fb900a2147400f91530ae2452c237841f26b6570c0d284df203644fc22986e4801f04ec02e9077001e11140a1914b0ad2454c8a684f5003e013c44181c71269050e0a1914d083e062c761805d20ee1114007801f00aa451427b88272b69050e0c58ec30286017483b800f09b2454c80d846f0e7e13ec8a294bf0d5a10a401796128317548402e8e311c42050c02e907701e60574222800f03ba1f349b2818b2c6e44fc26f94c3228a454c3f7901a8317023c80d41439e96043c02e907701e6111480d818d2525017602e856d229a406c08a915309ea062c8a5841f036a56d202ec20b1e9605dc8a8901b022a062c8a59153036a11f471880ff02860174277952120363b0c50f8567155a1d2c0ec81e28287452c237843680bb06d408a856510d221ac3da87a102860174b028436841745440c5857d02b6406c08a8195024e1ebc43287a50f7a062c8a5817f22a606d4a6a855108fa10fc27784fb08a238c4761914528f244fc07f84251942082a0c5c57722a645340c5913f0836313480d418ba2a615dc8a684f50ae245440c58f4b29aa406a0c5c3f3079215dc8a69153020e04ec0bb842503165ea4348901b0dfe31349858423145e17a48aa418b820e454c147817707e60f242bb914d09ea05842b8813b1d86406c08a809500ea5cd43d987bb03c6001c3c7881d225e1b640c58565068a2dd41bd846509c603321f9c10722a615dc8a6857122a2451420a83f31e960a3c27a97ad20350a3e0d2828e87e713d408790012bd606e40cf8460801f41dc22285810b06406c08a907708ba45448a9800f1c62258c0478f4c801f41dc22e901b0866454c00784af07e61fbc1a7914487e741dc0728436801f1324232800f0fde2ab48a284871d85003e08a815d01ca3b0c28c914509f6366c00783f288fb1a3c0cb808f08aa1e4405644619d865484718445da2a2064480d4445a2a606ac80d4437aa423b0a218c0ff24e2103c0038349225d103e0be80ff1e96406c088819522a2454c2b8856d03c6452c8a681a5000e059c20f8331025231343d28fb90f3606fc7618a1f14850fd64248e8887df19ac4d28f290d350f8e25b95a487b719043ba90c0871f14bc37c877507b64e4c35c8517071e0f8c34b801f24010f8e1c7852f0df21dd41ed93930d72145c39482ef04b25a640b989a500150e3e1ed8775071e1a5c34e857124010e3e1ed877527261b64297838e87b717ac2fc88b113290f5e6b293371ab90f1e5708b3b164a2c3c4c28b328017002c2c343af9dca3f7c0d99044871f5e8c3944385945255da1afc52f19b50d3e2768544867b177c0ec401d83260072195c65d043a16f2194ceb906c23a2a187c61f26cd0c26297804285fb007c2c042f594361c0a0b5c49d02d60b869dc968a85b724bc36a85b324a25a2c1a68f68859f12740ab42bf88fa211cba242b586f649d2154c44b040105462978150852b57dc1b6932b0606220446781fb0f02596a145c4431f5509061cb8006845718c4ae641f985fe07e45fd876b05fe0be45e481f9274a2fea0fcc2ff15360bfc1208beb0456079c4af81f9000e2d0c0c281fb17b5090617f8a9b17b619ec15a88cf0f020a2c36c822b0482079a145c00717a62d0c1b6894c84831be4192867884570a2c11541d983b200d2115c2ff09de2fac54d822b019a2d0a115c2ff04822fc496788c715364874115428b85fe257c17c8bc9095a2a6c17f8b4304822fc496788cf0f02231c3bd88c910ae4db42ae86eb0ca61d2c4ac895d06060c040e98bdb027e51a45e9832527e20e5c1de8bf906e2557435284ff0a060fbc3c5424185fe493c5f9422bad3e2f6a112c8d906250806329863304ca21cc17f889912160eec34283bf048210840b487e083cf079c692877103ce34942ab81e71a4a080463c88d917ea2bec36c82251a4e08ac686865f0dbe0b341cb8d2319ae033417f8265172252e4b1c42019956089469381e71a4a080466b946317ea53342e58d2284030dec100422b9956079c6928225051651cc63c822b1a3e518c5fa8d27299a21e414a8d22845708ac145827703ce34943238628852b190cb92428b99ae089469381e71a4a080463c88d915f62fd40668b9103a648c4923881f059e079c2ab8d248403079c69283310aae0802115c2251a4e310c330822b1a460a2c63c82f92bee32aa145cd231886079c69288d917ea0bd457d8225062644bcbb98397019a0eca115cc4303ce34941158c790db25512115c1e71a4a5c64178822b19ae0a2c5fa8643221e175c99093ab1a3d0a2e1128d2704d2079c69288d918f20afc4e7422b8456) (q (ReplayFast.packedGroup 6 0x252a1f9c0b3009e0144418842512520fcc218c0230a9e24aa1f9c6ed084a015402783f3123e224445a92032582197c9d4892c87e7109413f83f312464bd4463877b283a4fb449d89250b3e247a214c3a90199109621284310b96008c037806d00aa013c0f180cd27524edc2148a248863172c037806d00aa013c21281e327522894355842980da008c03781e300aa013c02880350a2615dc2bc8390884b172c0278051016a071c4a444179c32150a208c6531545103e02a8051080747bcbbd91da87f33f9c0d98eee87e709b4183866b21ad0e0e09f8fcc86d326bc8e5431b91964b3a0e6c66b03990836afc889b1fb104ee02a804f00a23f742378e8080d33adc23691128047008c4898771004628cc4894023804601a2060c06d00de078c05ac04f00a220c2011c8ed0046246c060890f009e014499588c7119e1dec3c094eb11ce02d4477968f0656071c0e883be816b0304487802312364cac463877b29d6239c90e88cb10da194c317806d00423e344ad88df254e240412f86491b0608342eb80b52d3647a2060c0231236015402793a911e6197c06081d111da4bcc46388cf243a1e0491d88e7027623bc6c7895b11be167c480413b80aa013c9d488f30046246c03480c111da197c97981d1119e1e0491d88e70e661104af9820925fe237a060c0690167013c02881c680d3013c02888db106201bc03681e280a7480c97a82088047008c9cc890e80471bd40378053009e01443b58c01004623bc05988df0182238c33a97172b8254e403488da818319ec036807105720be409d4023980223cc3b586f5009e0da42d888db0182008a059c37b0e5a1ccc036805500a60084027805100e209fc132863d01660e841f986fb1212162c1fc8403121e0c6c17f8e2b1f623aec87891230b723b6434196a30d5e2274353844f08e648749e7838288070fcc037806d0806078c3b6840f2605100e20188db2a5e103e1f986fb12120eac1048f2511d9100e399837b04fe0e8402780511cf90fe61f986fb12120154027865b0ce623ca1f9c05512363e3432c865312121ffc48743d98c7a5cdc1044199ab064ee40cc83b082d71bf429586d707a205ac50643cd8dea1d8ca24434f898e1be449740f781ee3bca1a2cec108da451a19ac2f315490cae17c820886530334104430f879a484a17dd39707761a9c17d8820857f1b6429a96a48553100ca1c42a58de20be4402832b2562181c44f42998ac6197c06082be851f39e4a7e872084a3110ca4d866907f24baa0d4d01d036a3eea04dd09b035240fa035c09b00d506ee0e981852d3e1f1c0dd42358626003a10dc9c10a91083e1cb948c83331bf424e41478a56010a08bc763061e1ada052c65305524b5202cc19126d1009635a8fc4804701b408b8db5004a3b24037807126ae0094764802300b239d49d883491d9d01660128ec900aa3b9c0288e8b00da056c02c88e50f4a1eac3d787b11076029493881a5046a229a052c037004a3b2402a8ee700a63ae40288e8b014a08f477c871f04363bc202cc0551dce0144745819f03323bd47578ef70ae212442b684fb0722144c50b402580a63ae40288e8b0652094401280591cea2f343dc881113f90166ade8058822f008405a405984a2014c02883291d7208ec74580551dce01bc03680591b6a00dc515820f022e0a3c6d6825100a601441948e8b02be01bc03681e30aee06947789385028d0a3e0af91ff0f6e14840a34117806e094402980511d723a2c0af80a5022e0454750420f8822105476f84dd1de1082e20f9510804b0094038833104163acc107828f054a3b3a147c071066200941058eb3041e0944029805106523ae411d8e8b02be015477380591b6a00dc1478e75179a1edc7678299001e03b44b5841708223be43a78ede84170cc4105428f86621f7a128c0511d160154773823589f63bda105c06f00464e4209dc319001d045e11d83611ea102ee27a8a4680cb59941a7405d8662001a007c00f1f7202ec0ac805d229a059c7a581170276054a02ec0bb001e3ee402e907702d2058c88e8f4b022e082c05d805d20ee003c7dc81631e96045c0ac815280bb406c05d806500ba45440078fb900a215dc8a59153046a06940f081bf1d8611bc372845108aa44fc71880b5005600a401389d72c9508d602e928f0176056400781551f71082e294850b0a0a149a0ecc0e51ffa146a0bac0fd1be902ee02e928f001e3ee402e80bb229a050e0ba805102a600b44df40bb801e3ee405d8f4b2afe04ee02e928e818b10d412840bb8a3a01742c080bb00ba454428e800f1f72014452a91550846031427795ed2035031602e9151001e3ee480d81950e1e04443d287bd2b0606940df8187012a3b0a05dc05d22a202ec387901a8177447405d8e3100ba45443d287bd2036065408891532a422acc76140bb8f5e20ec1ec87a70f9a21943d587d7001e3ee405d80c500c203ac071851f20ee3b0c27781bf09d6454c2789144818b455421a805d22a2067c0078fb9018a41dc0b8810709b6094412b90f921a215442a983352bc6115c34640c5888a077205dc51d0afa017602e914d0ada15a48a5800f1f7257247a58bcb20ee03cc222901b02224a4a02ec00f1f72014428e801f0ae2454c02e84ef09e24514abf901b2296107c8a98f4b02ce04440628e3101fe548402c8ec3143e) (ReplayFast.packedGroup 6 0x45c6208d1d1a2e197437492c111961fd4a148ca883fb31dcaf38ca88257346408b8c411a3a053c68b86e90cba13a40958c77072e0e6c66a8bf305e6182c654412b89d207f40f389a906d623140958bf3073233520fec33115f2001c5c78a3519ee3354465888b0fd21fd45f9941b2982342c2458d14822f08c468d820f1a3207f468e87650cd613a46c2811683fb083c63b81fd1a26053c68b8af9000e2e3c2b0933711924db4a348ca88463083c63b81fd1a26053c68b8d190d9e0b245f9863d0462347432c8384846319ac187823119a90b2668c866b03fa344c1078c7719520c3c66a814f1a2e1914136874d0c46342c21d865b05922e3ca34813d0abe201c68e83a70db50c3e468977f1a39083e1078cd5061e346c03d8d1d0db207f46898d19029e345c65486f50ed22734167926b171e342c147813f1fc10c3e1078d19061e2e3c18b876529f10c5e6548cd5029e345c68c8d1d0cb213a41cd96fb17e50c3e1078cd503fa32a418787671a390c3e689856103762be2107cd19064a542c118830f041e346a187cd19046234740fe8d13064a542c5c7814f1a2e196457c86ef0cd654fc5ae82f10eea587a118c3a7109507f61c78d18829f34640a793991a39053e1878cd5094e346c3ff94c326fe345436683b9042e17ac3328ca90dda0e3c3ba81fd029e2fcc9ef96d5046222d46858c412406443c25782272a1e186434e8b8f062e124a0a7c7750ffe17ac3328645029e443ca2b83cf096a1012187c4a71a3601ee1878d1900f60fcc68a430f861e231c102430fa43a1dec46e837d0e6a31dc5f98d15061e58f42cf921307963464952953a841b226c9018205a65632a2100c6530419030e4f985d70186345c3748659040a34642ec92c31a2a232c46388cf0fd221b490e878104022fcc6c184d4840b030c68b86590dd201ec5ae8d1b09d208145f9839b09ab138c57c42058186345c32c8265224e32a2061c0c31a2a081468c84a709a908160618d15040a135668d83f392b632a2102c0c31a2a18b42c486f70bae27cc1028c410ce2174465482170dda4cac46588c9118e233c3f4886d26da48743c0939d040231dc5278bf2840b1bdc13482f919524cac4658e6d040a19bc68540c38dee175c36a80c31a36191c97040c380f6346437b878301862fca03dc07b118e4ba468b86f711a901ee90e877b00f6346c46e837d18ee167c5f9407b80f631dc57c9403000e2e3a03dc4a71a2e4ba4463921d15f227cc1f98d190ca601ec5f982650fca3f64afc94b90fc6080203dc6d907361d24a2d8d832426248438084d504be01ea1f9c557086602fc014802d07e5138e63b8321000e5bcc5c744018d9e5d2a1cec6210c3603f4200435589d62a3c2718a9106aa22d4901816b073a2a4a275c4e315220d5445a920302d62a4c275816b152613c4542855d071e2a22278d24f150d13ae43f8a7e89c7155c4f18a7909c629f40b58a9323923e5c54744e389c6576c53c44e38db25514541816b15262a3c2258a8109bf1dc4a3944c98ade15cc2b582d8873b4cac53f435582d62a4c541863b150e0e7436c835514f2224439a854d151614dc9278f910cfa2a149ad937d2d322a3c544920905fe126c2ae943916ad0e76541863b29d229f21aac16b15262a0c543863b2be62a0439a847115161a843538d830be65b9c92785d7151e226c1aa416b8ed605aa13cc2f9001d05ae543827915124d2c0b5427984f24e64547427989de2a1c02185552a3e160413c867c822f045c1ce42bf86a65ac2010c021057d0bf601082fc80170084005421b8042086a16cc02105b10fbe01083ee896700844d840b1804202c200fc021003d0036010800c8063008401844678042119a258c02114a504be010812e895b00844b444ab8042272a250c0211369124601096fc891b00842ce44878042279a23ec0211dfd11ce0108f28861b008418642eb80420baa236c0210b5911860108a5488bb00845074453804225c218ec021063908de010823688a3008447840418042010200cc0210031113e0108894888b00844e044418042560221bc021134d10ce01089be886300844d04425804226f2207c02113710fce010970c86d300844db433d8042269213ec0210a6908ce010883c82770084a30412d8042513205bc021016d03060108574816700844cf408980422662039c021132d01c6010899280df0084450406d8042264202ac02104f90146010898a809f00849434033804200ca011c08900430144027805500421244059806d125a1dc4011406d80420154027806d0721008e011800700a21694a3980cc80db1dc4028c04f00aa008424885a50166008c0368035125a252402880f70aaa24c2036c0230b4a02cc037806d054224d2037c0230b4a02cc027805500421244150892c80db01b42d280430df602cc010805500de24fc1f88071239e126c495407180420154027813b09ea0da2037c0230b4a08ca036c04f00aa00842488071004602cc4a185a50259014605984308043008c037806d00aa014401085770ae215ec289833d03c50086059802300aa0084027805100e652bc2b78569038e144c49a8863081e17d427a895280e701c403680732cca12e205acde1036636ca059c1a5018101c60368071004601bc9cc84250e660e3c01a81e280e34e64037806d00e201cc05983f3016a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac2b0841104be0aa458d924f1ee50aa63298cf711961fa4100863305fe1bac2b084110842205c1df83bb12061a9435381d503ae092415488eb252d0aa667b88c926da1bac27f972b0f1509ae00685371635097e0d282210402175c17f827f0cf61d2c1df83bb03a20dac3b887290a6e50447cd8771034a137c1d88f6684430bfc10085d70442176497488cf0f02194c465886d257e126412f82ef165a1b541af836b078207440a7425f84424ba446787810402175c31982ff0b7e0eec365836b06bd088611082010bae0bfc329826b04be0a541df83bb03a20dac0a7835f09321b2c1ee42958ca6208440f877b24065db49ef426b8402175c177425f961e514c59942218442082413f867b062608042eb86530e5e0bbc12f88bd11964cacb3186a127be2b8212fc2610c660bfc3fa886d058a4afc234846f1b3e4aba110c25f06aa4ffc46587e910da231c90e88cf0f020884319877b0ac608042eb865304d61bb4a6682ef26aa0d7c36586d92ada2b3a135c2ef15c2488c5618ad9064a1a7a110c22104cb23ac0528ad284bf12841108ad308962b52110c6f90402175c32992f3118e48746c797b30a5e4d5439342018c660bfc8f482011136480c995822104be4ffc1aa826509422b4a132d2cf15b5097e110863305fe47a444d9203265622743bd867b1b624ba435086eb27be2b6c2978ae115ba2b5c15487711352089c18e80d70ff9088631982ff23d2097c44d92030412598c52e82171b4e194c13082c5289e1cbc35486af08ea4cac110883484bf226c901820905a2598a110d2e515ad086e84a835482d703ccb4b4003833e000a04bc22104be086c5758b2502d6025c56d425f84361d9c593422184362c9c9cc8b22843707dc59185cb164a079c10d8b1f15d6256c56d421b83ee2c8c575821b1f1a2a841108b210dd210042cf8ac88443179456d8d8313b62b2210dc1f71646197c2458b0883ef194c57581f705922a84b7d8ada83ef194c5758ac906420a5456d41a784ca5b3a084c01f0212161a0b5c62f113622d4a75873515922c4c58f81a71542360c2eb81e72b9a05aa0d3cb131136079cbaa816ba49e2c2204bc323164a2c9c40092471fee504c9538d8f0412025c12f860d04d619d437a8221043623040fb878116420eec1de86f105e20d941b38217034e0b9c1d5816a843718bca7587391592153458984c104350886021836b06da2b2436c87e683ef22f4436938d0dea2c94317804311f623f40fb836b06da0dbc1b88e0315922c7c36c86cd0e4e175c34186810d1a166c181841926b907de2db88c10f0222f443682b90dea2c9431788fb11fa0eec1de8301060607dc10b82212c9a28eca7087db0bae2c7c1d586810d1a0d5420c81d50f0d07de0fb8362859f4c1c22742c9abe60b24592862f15d61e0c55081e715b6256ca6d8b1f11362c4c6c1924f0bae573458442c995d6576c550844b03cd0ad69958ada850b194c142424b8ae2007a11ac30704da5ba2118c36d2d390896ae28784839f0b3ca08935b29f5036e0e781c901f2036a0fec67b03f9086627384c309c9084e2338085090d05be0b7941102ae05544bb84e709ca00bc042940c841f19ec17f82348127024c194820f187a1dc436980930df214bc17789a908c2156c00f8209091e0784003835d11b20704a428a36841f083c61f8213186a0e3c61d86530412550c45a920325e6309a109c09309de0ca2049cb55041e30fc1d980931862158c10c820f187e024c1d98c3d04261dd46178c330aaa46ac2a78208842730c45aa8563260a231c3bd82248127083c1d98c3f16aa024c61a8561042630f4a8791af118e1dec3ba82259876550c104421396aa083c61f8093186a15841d9821881271be41078c3f18661b5c25f852b04261134506891d07da127417080930a7108663b891ae841f5d0c194820d875a55f2102ca2d265a27220fec0af046904ae08b81fd18820be433d80c30626003c03d87711a35030e061820519a9030e0958d1d022e01ec68d80c30402092a0fec1fd022e04ac1068d1c83fb01ec68d81170256347465486ed03fa08145f994cd18ee0e5c9458b8f170e2be2102c07b1a361dc4a3141fd825634740fe88cf0f02231c90e88cb0fd201ec68d811713e63354052824a83fb045c09582051a3901ee08b812b1a3a194c03d8c7729d622d490192f31951053e29782d880f732a40958d1d00f6335408b86ed029e2e3c57c8b870461053e0a7812b1a3a01ecb478cd4829f04ac68e807b19aa0c9436c81fd194a053a0fec1170256347499588cb10da18bc62096b706b210843fa807b19aa194c4f789f3171e0ed49f58bf325fe4e54a0d81d503ae08620a7c73303f904ae08b814f008604ac68d83cd06d61d8c37a8d13041e33541128459171e32a4379813f06460d9c401921d1b1e092e4f18bf2844b045c33d8c4105f23664007822518ed083e3b1867b1e66092c0fc823482571bd408b814f008619ec600876b041e33549718c4105f2003caa09501020a04aa107c20f0ed61bd415a420f8e66053c0fec2a115f1053e0a78465022e19ec3b5852f26f6310417c800f2a82417c08282d8829f13bc685934b09925cb207ec0fd0db904ae0068586822f34649cc814f1a2e045c620865d1a3a1ba496088c926da07f468e812b1a3601ec66a820f046357cc5f9420f829e) (ReplayFast.packedGroup 6 0x141cad5805923121edc8ca88370ad249a48c6918308d60ada00ad19705fa423c0728015013a13642c184dd2306005c7e581af017e1a4441c8ecf08ca022c8ca8e45146217b204ec2fd09b213748c1908f01ca465c00b8fcb231213ec0459195002e3f2c84781af02ba3914518896308ae39c2045c5830206027200ac17b002e3f2c84781af02661ab40178027021a40cc04591890fde13ec0c8829d2b564654a5787b724d2463441b80152305022e37b8cee802f03a4075808b002e423c8cb818b03ba5044abf8f652066058c0ec8ecf038a45f20eec0170357423c0d591968317005c12f40eb802e423c0c58f6502c603ac2c28509231214a48c684ef232e08040ee81ab835640ca100c01701d6097c2c241dd8116005c847979d0f9620cc15b963323060f0cb25418b81d6005c2c285290a161ab2075c01705fa15a4947408b81d6005c537808b211e465c10090328117069400b908f01d63d940b18a6f031603940ee87cb0f7a3d948198111002e29bc0c3808b011e52bc722418b802e11948cb918d0b0a11ac13040ebab8603a426c940681cb03ac072825d1c8903a617e8017a32e08948c6818b002e11bc55e8ece802f062c9ad9033044a46348cb801709de06940df8ecf01d252843d1881d0ac9062e00b8f65031640cc22f8f8a8317099400b84ef232208948c6841f1eca062c81942258ae24a3c00b412586020bfc1124017a90609948cb81bf038255fc8c881a520663b3c04a80170ae2049200bd0331eca04448ca876f002e1c3a092d0331eca04448c881671d9e06948c680e908de52843cf87a9024a001c093412586625084066812484cb09940e0917c84cb50442b6928e84c326b48c4407980f201fc938420f84fe083a12fc61d2b8629ba12ed5211d9d06460c890328497105420d91890792460a124c1670072107cbcf42219b52531210dd3232a0a13dc1fb420183560d520f6c3c9090a49fc93685c903da120419b41d782b600e402484152f21047676a811d036e06d473f411d9d2a06e47c7410b83ea0a22009c01328122c74a0481690216047458d80a5119621b410d8b130aba08040eb421b8c621954465886d0d0a0bc418a85d7118e1dec423872f087a1be4263852f132a0fb4a61847b05b602f458a93ed25b650f42a682bd162e10cc13a820883ef5024085811d06aa07dc10d856304424cac56c4221887a1954465884708f20fb44ca421b8026502458e41f783ee0d52100d409021610f432a811d040107de085801303fa50240b4843d023a2c7414c8209043607dc592421b823a042c0099409163a10f432a82850403232c423886d08f20c541f685d720ea5eba0fec5630abe2c9a0fbc43d259e5c6c14c88cb1666422c104414786860f42067cfa706a64ec2009c0cf028e004c08541d799ca0822009c6d70dea1fac940876b08c2007c12e93a527c250dc009857100f20e44506828e83ab184409f855f07e21782067c1691db6132408e854d163623d447c93a5041225b41c081fd0d9e033c57441698aae16840b487410e7a04748c6816b8ad2092a0b4c6190cf61dc40b4816b0aee041c25c84351f0a150a0b5c7670c8e192c30a810b087a047431881d50a5e14dc0eb8aa902d6157455041d780aa2c720eac7710b0105ae32a8aa9014a232c423886d08f25ccc1f685d70b8a29c20b4c64b0c8e1dc42c194850afa1dc429b96bb14d1052e9d28208816302c4a75411d8936042ea048b06816322d43bd920301610296058921d2656015454b80a515a6042c10482c3115a2b84aed8ac28217194c99592c11f6620d4113816b0ca64cac9608fb3106a02c43bd93ff06aa5a640a5840f06f22b0c4d494eb15c10296995832f0ca620d4085832f09de4ffc1aa80a52d324a3c29781c1003d02c6995889d023a02c410496b70c622b52058d32b01620cbc96186e915ba12841aa93ff02172ae456b40b1a65605a4058835527fe2b5a058c653021605a408e889d10864cac41a8ad7132a2b541f683ff0c624c54672843d08f657341788209017a175c13a822705de10cc25580b115c105a60b4810b8ca6042c04b416b95ae05a63298ab910690476995865325823ecc9088ad709362b52052ceed0569015602a88c70239015605286eb0ca60154960411d8ca6042c052405580aa1deca75820103aa0294375811d05fe194c46588cf10da1e0495f83bb077e09240b4880d2f39047617f865325e64314941829511962324353824906e20efc3f4886d26da5cac481816b257d029602a81d50442080417f865311fa23ec05292bf15b64a0c14a824906e205ac1df40a58442226c90182b480ab088402a8b2503ee1dc4a398ac9299a2b6a02ac6eb0c6609fc052811d0412083c13096630992232c3f487f50166015424b8432823b02940ea821a814b075c0ea83550ca6047446588c70fd21fd4436921d257e126405282651b1e2b9424d825e814b075c17f827f0ca60824107968d014a1dc457941d78ca6207c901810b03ad097eb308ae683af207c901932b04422b6a0eac2210ca6075440f9203054d075617f822103aa0efc0e886530556232c589886d0a6e4afc24c82d883ab0754a6682a883ab097c1008ae10ca633dc463877b11964d0c3f4863305fe1bac2b08411084253ac39a83bf0776240c0ea81d704920dcc4078851263a47fa154c63305fe)) (q (ReplayFast.packedGroup 6 0x515c32296c529360224082830b02f6161a044c77501ce0ee412786f700e6022406097a281cf1ffc1dc838f096a12bc20282cb079e143205ec08d0a9a1dd42f587ff071e1a7407384af1d2102362a691c9021a02349cc8d64811b1534046854d239204346ae838f1aa634e4844854d23920e3c0868d530aba04ac21e872f030e02f46ae86ef0b161dd434e87290a7e14f4239830d18aa3034a3b863f255e232a0c3c54d23920e3c0868d531aba04ac24c84af1a7210f41f8865b273235942ae8479108e232c1eb40bd821a15348e493991aca023469c8d5d0cb20e3c6a983f1030e04ac21e855d0b161dd47d092cf202a26044658c0d042e211cb7a847f19e602f484a81cd061609649388088830f04ac21e854d23920e3c6a9855d093211e4423831a82030404534410d8a9a04ac046939902a20e3c58b8b1d16262c1c0c3843d0bae043424c9352821b15343ba8ebf0a8d02363ba838f095e19a4046810d017e072c204418782a20e3c5899399163a2c5c4be8b06830b4b3c196417ba4ba25bc2c887fe82d31dd434b841682cb15f425a858108c201bc34b41639b9a0d520aec69d0d2a1914876414d817214f429f814d2a720c34ae880bb115d053605c853f0eea053425b80190d2e151a0a8c54f025505363ba80b91ee2151a0a2c7750cd656441f180188173155c05c41358482033205cc0b90ada09aa05cc56d001a4e642b4853d0a7e1dd41c782a1026a0c3405c814521762f146b8855f1a9905164ef84431d8a03ec11981ac826b14dc1c782a10ada00349cc85690a7a1dd434e871f0bd635947a0800d071e42ec0468031081102e629b856d001a2c6c3ba85370ad204d42b6800d071e0a8470780b9175904d635683110e0e0592094c01f0b0d002e29b800a824f00342c1410fa9120292086c7750d81040ea048ac681fb0e7c00a40eb9b0a0822073c4270bf21a72062cb0300262cda020c041026204e401784c50a29010636c87430c861b7c1cb804101ce03140818cf08083010436c87430c321b7c1cb80eb01fa039c36c87430c864d3c0818d6281fb1b643a186192402039c02086d90e86190c36f839729ca033407e8103181503f636f83970082033408180410dbe0e5c06680e70db21d0c3218bab12223542073c0c500821b643a1864329ca1b7c07380fc820702fc36c90a10a6e130408693da81fb1b7c1cb80bf01fa031402094e52142040c29b84c11f22043628a959d277d040e5ef8bed168e06140fd40fd8db21d0c30c94e501fa4d3c9108c0e81fb031402086d90e86190c36f94e501cf0bfc07340c58dbe0e5c02080c5019903ae90080cc81cf003c8fb8f432a721f0a020d4e501d6010454d805501ce2c12020c0e701fa03ac36c81690e86190c30a94e5066242840818ad105fe02fc913800f07d23d6c35f91f714d2010412d410380aa2a7a07ec0eb249e05a2075c6df072e1b643a1864315e253945528b01269e2ce40d38b0d249e2c62074cd8f15c5032606483b081cf1b649a7874281cb0c4c00780e384120cac19a40c582a21b7a060c6d90425027617c82fa803b059c00e4095a4220532045c0f5141501e622880c10af9019e2b0840280c3163c304405f85a64b1202ec48905ba0e74301405b8f62082a01ec0f91be900ae07c81bf2f19008e0e08078802f17540f140158046005c452803d00b6008c8c880171f9600547b2810f2b6a005c7e5802b232d016e0119191002e3f2c00a8f65021e056c033841f0836108c20a824b231a460c8cc918914de12c48ae805b028a1ee4408882f110a0dca02dc0171f960d840f69104807b00f40119191002e3f2c00a8f65021e056caf5812714ea107c20d8423082a092c3d281a5231a460c8cc918924fe1ec42428bcd03da44141b0917d22ba03f42588f20807b008c00b88a48047005c7e580151eca043c011908f01ca00f49498015004629ba01ec1ab0047005c7e59197004600ae0da90328047008c0158355002e3f2c3d287bd206610fc76781c322f900ae00a856d0edd008e00b8fcb002a3d94087815b00460d542b6817f002a498c4f44023824e01740944015a066005c7e58015036a465a00ac0171f96045400a808b231a008c2bb80171f9602748c840238046464400a808b0aee4632011c0150116463401185712329008e3d980231d9e1e3c01595211c8900ae00b8fcb022a023c0cb81868047005c7e58115002a022c8c6810702ee025401e805f00c2016c07180e71c8a44bc06080c5230610b4a578023290a04d40158d8307c90316045918d002a05dc06091990f721fdc3ec87db0f66041c00b8fcb018a44140749189084e008c037825322ba437410f85970f9e0ae410785e281d316e410d40c5802a022c8c6810702ee005c7e580491bd209342139189078a086c3bb85b703ca08b416a84d2807b025400b8fcb02c21edc3d087b3022a0054045918d020e05dc02495cf0572031489780c1233251bc86e8253004610b42139183231200f41e2821b047a1ddc2db910503ca08b2062c0171f9605843d0801501164634083817700924f6488280c52332108c123946f2ba656cc86e9183148a3912045c015011615b404580bb8622151204ec8a500e9022e8c8841f002e3f2c8198c4d232d01660da80ba802b0bf40bd80171f96423c8cb81af01ca0054277852902661ab4017810d2066) (q (ReplayFast.packedGroup 6 0x4c4a004c41b001104c63ba8019215d04860be8144823300c401040758eea0064394405980ea05c42b98de302fe01d42b98e5f00ea15cc73280750ae215cc02c8e588107001c081407583be020c0bb817f024201d408c8e5502e2377c02c8e60823301d4041835502ee06546e4841f02e204646268a1880eb020c0bb807514320d5203ac08302ee05fc09080750af6398a03ac0830262045427a80750f661e9c0bb870f0af6374a098c08302e205dc08c83548243396c6e5819506a9020e09881b5010639942bd8e56810704840bf8177026206d408a81b3009206940be80831b9e286472e8e391b66392c08d8e2f048a03d4b014131824205c40bb817f02b236dc6ee8ddf0e1e1ebc41d8de30af628846ed412182e204842b98de2824306d4964411ba91e56fc16b864507cd04666ef81951b6d041e0cb81951ba503de0db81b51d15021e0d98ef680c3119420380f680833a6c0dc8f928003001c0f1814500021dac6be876b0b761ca436a939927c25e1a000c00703c603e463380c7028a54e40a6806110c204c409c811902364a24016800105821bdc11780411d62041c1da40418ee2156c0204001805a001c9f883b10002021c11786f72d49021e31288d680c3001c63380c70276021c03081018ae60052043c00718ce031c09d8087020215cc50c4107873e0e8c13880f902b904060a2814d05da1ca4003953918ce031c0f1813b01f2041c043810102421b549bc83a3020e03e480a978724de57bc728854a82431ca4176839f074609c439286f702425e1c32482b10b8e4de40aed3c105d1048680a937882031b4c3b887250e521bdc2ab86d3059a221cbc34087828a0534003815d0ae61ca413781e301f254e42ab839f0746021c172838f069e266cbc3838d24de0ed2043c00702ba15cca048557028a05342a681e3020e03e463380c7027654e40aa8121175e001c080839f06f60e8c0b18c930abe320440d83931012021c610416382c635542af8d3a82c7206c1c98809010e5da461641019ae204045e241218e52041c07c8095073e0e8c138800705da09bc07c8163056205941da81210062152c30f844905d2214c01941658b5225540b289f10ee62d4a0b2c7730361058e30c854a82bb053400381e3020e03e463380c7027654e42be8771073e0e8c1388547017e151426784370c3e112472881650769053600381e3020e03e463380c7027654e42b685790a6e04e40ae816307620ed41bd827713d20e8c0a6838714322024733842b0a8e02fc267861f089239440b2c2e903d200ca0b1c5790ada27a40ae8437073d05762bc856d274d026604c83ea828f15cc7a74145800e005a09ac22310160b9a099c17d0501043685d816302a21de2080c5611ac90386122823b21e902f60d4915a811b15849b7887e80ef4844062404fac261c9200dc40d2dbd0066027801b003203e4a4d40198cd212bc0be87750032078c75f930d02b9006e027808d02fa006c2b8877500323afc7c2854a80d30e3c033c2a1026a13a200dc04f011a04140f080f900360e3c3ba804f0ae21a747b885eb29fa5d641c88b988037019c02781050eea03e40468571017a073434e871503c20e3c38482f50bd601dca7e8d011ee203849cc801b020201a42af85632eb23552034cc090bae018c1fa88c302c204340998145068a075c11c8068828b450c8e791110472107ca3341338cb61d5c95888c919ed04362aa8063155e268c6aa8c570f160fc417b91428203013c0828775011a15c47b8939902025d6469d4101809e02342b88775020a3dc41c781010ac25d64698410180ce1ba402781050eea03e40468571017a073434e871503c20e3c38482f50bd653f42eb8d0113a203fc08081e71612311c69e8e070ea218dc5ff88cb0c8a0accb74938d03ea0d1c2cd86d118f904063ba840280cf013c082877501f202342b880bd039a1a7438a81e1071e1c2417a85eb29fa4e6408681011a8e019c69f41018202318c0c48d6a82030ed42b188b6817b013c04685710eea041434e871503c20e3c38482f50bd653f42eb80f900fe02049cc817d03a2006c1b58089042e07bc24a94cb12f230dc1f7862b0e82130405e8101021b0e445ce4101aede2eba05ec0bd1aaa34ec6af80e787e2157c1d740bd817a5af439c40bda17602f44659337030a35a205ed3430efe3572046c775011a12dc2be408d809e05f43ba80191f0a05942a1404f8eea0bf200dc77502f2006c09484b7096a0cf412a801f007e11f405e9598803705e43ba838f009e11dcacc8293251204ccb77837526fa0d2c802802f067a006c1f4869d1d7e01bc876953908724934206401b8eea051494a801b067a0572027c08d0dae013c7d784c10999013e3ba87090d3a12dc25a816b009d02360bc877504b2041419e80191d7e5d62044c7750a9a022429b857d01ce023404485370a9a1dd425b84b50d2612447c2940481cf023404485370dae15343ba810101ce17cc3848219028e176a073c08d011214dc2a6877501ce1a72080c08d011214dc2a687750b0e039e25b84b5009f02f436b86411fea578402794fa817b11f436b821902f217dc2468273004902360448775274642bc2f985370a9a009405f9558811315343ba812b011a0ee43ff85eb29860224394853f0a7a05a46f484b7020102262a6808d07721dd41c780bd01ce) (ReplayFast.packedGroup 6 0x19740ea41b98dea1dac0dc84bd19b906e633d8309274a0bf404982f9001e06b6082950082d31c9c0038720820f0c7cb4040e78d3a0d545808d7f15a902ee2b680ba810f416c0438ff081b7078c05bc035019a15e41c540619f3206e47504033820e3822014c5371f4d008639284b10e41006e19282ce800f001c1ba83770e3a006c00f80290afe1c44382802108ba01dc1328775035100a600380290e3a1c44382801b003e00843ba837506ee0b6422e85f10ed606a4af983b1040900a638e87110e0a001c00d801f00421dd41ba8377005211742f881a9105222ba014c71d00360b62010c3d1068619f200dc00706ea1c1438e871b0052110c2238449088a09f426384c1088205a43ba857b004201bc0828ca30632080c00d40218eea1dac0148705000e11140b484490042110cb6e81ad0c3e18641bb87110c9e00cc1b493e907620bac08e8a07223d00ce38280070052111426084412b76131c22384490042110cb6e81ad0c3e189c30c83770e22193c1a4834724c60ac40198c6709d900ce2bd87750ed61c7438d84390b8a018450c8033021a384c27e92571e1d01861aa80f301ce077a019c76b1a7608ec0a88060805315cc2a340218ae6151c3b5857b0042001c38285730866110c388837706ea546c33c83d10e361a6413281a88043001c3828573017e10cc01480210882110c388837706ea546c33c845b07a200b438e871b00de04142bd801b006643b418c80db2be65652003c00703f209bc36380b7071207940be81ef0ae610ca138c72d284507960fc81e504de175426384cf2df21b1ca8584c92cca151c2248a5884df07e4059870c801750cc005410da8660432135d43321750316a1980c484cf50cc1e34265a8660a8201ad43300690986a1983a084bf50cc5d0425da8662a9a12dd43315e5094ea198b1a849b50cc599424ba8662c3a123d43316050906a198b36847b50cc64c423ba866359211cd433175908cea198b3a845f50cc5e0422da86635b2112d433199d088ea198d48843f50cc632421ba866341210cd4331ae9084ea198d2c841750cc66f4201a8662d320ffd433183507f6a19864c83f750cc59641e9a86635820f2c7110e0a07e400381fb070e0f440ee81e503fa04842b9877503d107f641884c90a8e599422485d501b107ee21b81f9a8660e7c00341f3a8660e7a0f2d433000e07941cf41ef850258b40f941e58e2207740f2930f2866001c0f2979303de1c6c3ba84c9175e5a64b3292f92e260e1c38684ed20ea308c463877b17562da4a758bac83cb07bc0f28b5a83df1c1405983d083cb50cc1bd836b0ed61dd45d79699099259940f288092176448420e8b6683cb198491582f9175504dea19809316c22d4c5a889db16bd001e3b58006819f4884aa486190b5d001e38287110e3a13240678775099207943888705057e001c38d8137055e07a6b3281a8826f50cc2649665251e048404b8b1d0a8a151c37582970c3205a40ef80c50b5e52542ae8edd190a55b2003c4c90e0a1c6c94785450a8e501cb3281690c3e07a42e891fb0ed61dd40f2871d026e1df400381a8826f50cc09b8d551aa6320c67589db1971079626495f0833f1de40fe8b1082d30f4c2678168820f041c78d819f1bf506bea198be7035e2a5c2a78bda835f06bc03b8be0835f50cc0d78be909de07945f28be703de2d042b0829a83df50cc01a8a9683cb07945ee924f17bd07960f2807700ce2a5a0f2d43317ce06bc5f48b4103ca4ffa0d7ca9703da1dac9f08be300ee2f840d78b4125f600c45ee840d263506be3b5828d035d07b63b5814c83cb231c3bd889127062f6a0d7c007064a542c5f281af178d077e57b801316190536a19814c81fb50cc07e4193a09e3df40c98e5c83bb05cc32741db90461d4202ec05d0545072e841874722ad06b62a0844481e72c8c0e58b26815b18cc17f86ed1b62194c99588cb10da4afc21088cf0f0223249b687e9299a4314048890325060efc353826704c60dc41b780f32e561e149b287d5015a06b20ced4330745024617f86330ca61cbc35e928326561bb41b888cb1192231c46795770fd221b49b6877b0f021a8c35389032a3a4afca9d83bf2e5603bc4b28091033a2934a7f41d985fe194c35e928326560dbc1b888cb118e233c3f4886d0ef61e0495f953b077e10840ed819d0f0a380414341d79b1e487c43f40e781ce2c5a0d4c1a9163107360fc8bf68397015455040798b0615f47b88ebf02fe01e20e0c07703cd06c603b8096835f0c4c13c41ad83fe0a1a0d5c0b9003d053e264800e827b0e5400a41198232059203bc07702d64a3a03bc07709924a3a03bc13d2aa6046437c9699071e053c25981c126c228cc0008103086e01dc59c8adf13b62bc209ec119098e1be4b4c838f029e502c947817127f61b0c2ab803126c2009c010800102060d5459b813d16710466b4c84c7251e155491281a9035605c4263854b08921be408c800083574a3c0b5814e8353004c09541a7868e503c0f9419198a60bcc605418b836a06dc74341899d8e06cc7de4187883e1f420c2c24d1d4d0206310861514ca0aca019c5ef010a02043389075095a0fec114803282f71e54b1a417980262ce20b4c449006501ae33b806a82cb010c17e413982b604e20b1c70b2d49057600f9200829b0e8400a414580262c1209cc0490072)))) (q (q (ReplayFast.packedGroup 6 0x493c60285550dae14dc9ed816907aa48242eb868d02922774a1c8c1881471b3439a8973116a3044901950e813b3fb48f881b520ad025e46088cf243500862bd8020809f098430b819c806706bc1aa8091169e00cc3ba8b4b012e4caa019cb4f013a0054027834906ee00cc2aa8b4680670d540cd92630065013e5a7809d0db201dc5a48355009e59940c1809710fd013e03b800d0ada00c4633948305da013c91281830805027659f819d0d9e005486287751695025e463877b18722d0a048c09100a3025c10680970dea1dac3ac861f08624f8493583690166152c2a3819d0d7200342b69481290a028c02881a70b75025e3b5930f0299024e3888198812301dc2d8806d819a00fa020cf3d0316010202acaa51536493c009403f813a015401f8233180201b4062403f80aa091c04e80910e9601dc04b8093018a092c01f86f704ce0934104858b032102763ba8055018a024e02a924f04a5015605280930162029402a8091013a02b459c80890b3e2c149c18b2f15c622f4a5a938d017e0822056c09d014a02b42328144813b0054058809d0dea1fac19f83d0813b01b437a80b10db2024458c83090e4a0dac04e814a816307cc052801501271dac04940a58122030405281030162276c56f40c1815a197c0488775007e02244ab40a5815a015404880a501822cac8638d831662175c4be81b08183256c56f40a5815a11940d480a5118e1dec39a80ad08ca004c02a8afd218e484c6c18aff225a175c4be844d012d02b607480ad03be030456f862f021e1534b3240c18122015405680e903be0c8c376895b29660824136924f01822c52074c12901d21bcc0d840e981d215340968c01249e2c72096c0ad161a2c44184876b0dea00540f986d90b76118439040e9815a077c0948091064602b402a8c01122a03a2094cae318022b5a074c91916720e04104828b165e164c4a040c18c9218a2056c05501221dd401f808900da1b9c37b80c116222b8c24580ad165e52d410440c18c0a068c32c8adc815b12bc80a405583da02440608f89118e053405680e9012601549748b3081d3053405684c90182024421980931f1a0f6414b82290ec228ec0fe40c184c205343ba8aa909922a9405280b1118e040c21980070ef60c9c1ab8735040e2772056c775029901b637a803f807e01b429b825280db00646818252807f01b401f838f012e02440568afd0182040c4689399165d030636c817d025102b6074803f2e5e01b41c7809701124fb445e9343025a040c36c817d02521c943918af70aee175c2f580c1273202b20bec0190e3e0dd429e857700e21a72096c08901224fb445a9247117a4e3401f972f071e025c46882bb285a082405f9399155104a6857803f245a1c94391856d0aee17ec0968a6881d312bc600803f2e5e022404880c1165e4fb445a9247025203a45544129980201b4229817d0a762c72060c0912e6e053480a820880db01b425781290a7e114c0a6406d807e0e3c04b808900da2bf41238af70c6a1b3439d88b5240612f49678b0480db00fc1c78097012201b4125843d03f6162431b80c1041206449cc8232832310f432f855d259e232cb7a825d202a564424c85d70bd6052412640c18e6209a4331939910de0c6c119403f8daa00fa036c089012218ec03680c104125cdc9cc8b10818319ac2368b0b27da22f49c6814d017f02fca6c959080db18ec0448091002a053439c81f3116a1acc104866b202a02fcac883e304ae01b4060403fa6fe00fc2f98ff5085e3ebc39183db27c60d32048c09115ea4e640c881e48123077403b809701221bdc29c81d903222b9c4be85d727462ba2048c077012e064457397b304b64b3c463877b03ba024457880890eea4fb439185f315d902460c8809083bb06440ee81e581222bc20eec0190a6e2ba20ecc76b15ea1dd457880a511964d0c02a8a9904b602c4081819115ce25f4b1885d72cd50706277813f13a506469278ae88123004c04840af815e06420dcc22d281608bc10f822303aa086206cc3a52772077406b82272b06132c013802f0df21754bc987170c26572c0dc921101b106e613b82e90cee101c2884179833a005205fc66b0c8a405435d8234815b1d5c59a4093963a493c582877502f1024664d8ae50372338410580930122336436680bf249e054488b409399ba06e4670820b0122336431a86cd017e1bb439a89272aee22d429c866124063d5c049887f03ce1584b9d8b80812306e4670820b012231c436790c519ba00fc0fa83390ff21fec90188bb0381024610580ad218e2fac05f83310b2a06e467089d513b202442458cdc815b02fc0dc8ce10dda082c29c80ad1b06167c2eb8cdd0c5e1e74bb78db10126085c178867704da5c5ca5382e6815b06e467083310b2a27544ec820b17d6079466e8091815a024413181d883cb122c05f41c188e217fc97940bf95ca06e46708cd300ee079c2ae92cf1192215c0dc8ce10dda334c05f85390382337403b81e7019a0fc44be8b810bae04fc280851d00e9070666981e5116a480c0e041e58372334c105862f017e14e4a9d847102561534365807707fa079c066816f07e22e041d88382817f334c05f8cdd04160704463877b29d631c409586d90e6a33642f386f70a6e05a20e0c1b919c24b3c0e040bf8bd61ffc1c78075017202fc41c41d5843a) (q (ReplayFast.packedGroup 6 0x8c7ea84c900da01dca05804d12ee55fc0aa81572e0650442a48085005e1d7ca02897f0c3233c46b18a9500dd01f609f81c11fae026c006966500f901b603b806c80df032c83c405f8ed627143ac40578cda356a02ac31301490096012804d80ee0894026822f04ca0902026c1a5009a341c3b58054809b07a402b86d9045a04fc0d284c1009a185c12086f7043257cc0ff82130a6e155492780a91f22073c7da822324120fc46ec404d845a15840264057845a08f4046946880ab300437a875927c219d40dc404d843606ec120404b8a5e0572013c3c90a6100160258027013e013401380050096037401380050096017c04f82df00aa36ea026c24f01ad012e013809f037e071402582d3013e36ec8d786130e0a1b6404f8173009a467c8bc833f00dd012e01384e101020014917809f038a069402b804d233e40f472590e1009644dc14187928103027c0df804d213e00140e280270096028c6dd8613281e05cc36c833f0b9a01be27c86c8809748cc07d96c5030a19143c64027800a027c0408027037e5202013c04b013e02240259069000a020496280df21ea009c025809f277201ba040c04b013e0204044c1c522150206025910b0096027c16b90f5011241a404083b721fa03641ba80d68103012c04482d721ea012c04090688113001404f805580aa5b72040c04b013e0edc87e8093222901be1db90fc80ab009c9fd4005a42201bc04f800500ae012cabf8055034a06fc06a92250d721afc22d8f6b207a442c84b84e1031a3dd4814406f813e0714908805592ee489201dc15f02b63d4a00cd2270045005e0a8810d047500062bc856d02fe000400b803b0032031c09d80bb13d200fa00cc001002e00ec00c85790ada05fc0f080fd13125344219403b8a5a319c05b803e802f0da4000c0010a7a005c0f084ab0ada05fc4c4825504f610ca00bc01900020e540bf8016800314bc05d8717000215e42b68181007e0dd401d8089093d00eebd282370a5a00d2000c03b003215e4000825904aa169c9b3400180ee00642bc817f00aa0da401f800101b61b6407f82ad1d520d043ac86bf02c501560828072807700ecabe805500de00fc1d480c680df00640bf803f072a0de202ad57d00ee00642bc817f000210a436c833f24c6058c040970a803315e400c8133068e0052011d2d100a9006603b85790aee1c7c29e806f0d3a1c2c00c80bb0ada05fc01180891d6a0264079817901ca0dd430b83a50276134453480e681330dec037869d00020dd409d89ab10122862044c03f019a032200cc0190077041412c8072803315e42bb803b00321a7201dc089057202ec2bc85770132438c7b6800f047e00ec8d280f506d61c5c385871f08b631848d88fd7084201240ad81392932090c182833309ad0266abe80bb0af215b42bb817f006a000463380c72f42053409d837b064a1c2c38f8537135602644048ded09490226abe80bb0af215b40bf8089006a319c063813b093d022687685790ada003c8d5808901c50296057800e8147005400381ca80a30144a0480c300a219143ba825100d24e64a048355187222d49018baf071e0292028d40906aa02241c7867b00a2224445e88b5117e20fc90187c52732045c5d28baf01464b3c034805101521dd4044949b058e049c0e880f903c601640d040a58cbe4b3c06840a3893212bc922806880331c7c00c40918eae01a203dc07704d5014e967805280d3097c5bb8069170601ec5d1860506aa153c5c6407b842201a60348b9f04be01ec5b3809117461dac987813d041e00ca048c069173e0d5412f8291118e1dec61c8b8c80f72ddc0348b9f04be1f74a758b59116a4c3c901932b174501a61c7877517362e6429b86d7003202b43924055978635bc2af8d4a80a74cac5bd405180a20094048804f155101460128069011200fc2e18739212a22d402981ae809f01dc01a40258066014403b80a5249e013c463877b0049013e9ff950f17fd00960198025014a493c0e98055009e2a7202ac4710e6e0224920404f8066009403b81d315421b3c019805100f600940e980770146486c46787810776029439a89dd0aaa493c0278bd30a6e10f49c18f91011248245eb8a3d28722f52027c033004a029426081d300ee0154027407b806600940e98077154201ec0528033004a074c03b8055815a015203dc025076e00cc02881d300ee028c03d84c1153d0296019802503a62a7a051c561154101ee0278033004a074c54f81790066014403b87750a6e1b5c051816913ba175c2f39241182e1d4c46588c710da1dec8f484710d9e2f5a027c033004a074c30b803e804b00cc0288077004a130454f8c072a1e231c3bd8c3900f50096012804f002a13242a24025804a005426486bf0a89009637386bf00a201dc91281830ea2076c463877b004a2a7c0a885dc804b1bdc02886e700ee1afc91281830ea2231c3bd873513ba232c9a1819d04c21ad42aa8537004a53ec1f08351025e4df4067827b248207342eb82170e72153c3bf81f7166101460288c0f014a30740588537026102c602880a5183a303c03b8c15015b1ad42aa924f0a6e02243ba8e1f27b644b40b78fd2814b00cc0288c0f00ee30549278c050abe155405286b50a6e1bdc9ed8c19225a06bc0b7888c814b00cc0288c0f249e30145fd8077182a157c24d843d182a) (ReplayFast.packedGroup 6 0xbc38387130d8a021a017cdf10111008e0028015005e008c01a935b0325008e8f784c9251e0054002802f1cba00e48ee80ef23de13248f584552c6a1e6441587950102319c01180650dee0054002802f1cba03bcb1a87991056031c63391d50826029c2518eef08ca5e84a4091a71c060b7c171808327ad008e00a8005005e39748ee80ef006e031c633804709461194205802300c600acbcc97a12902469c7f3803b22d60b7c08d80e10f11011e209841923aa4a7c8e04039802a15ec8f74035800a0054003802f1fce064c0d997991ddd00be0638c67000e04eca90817107f1001600a802f0072001401a85790af602048279049083e014480c80f50cfe416438d902302da09143c54039807200dc78b97a71bed001602380051d3901460178015006a15ec8248579209e0204264809b2a7205640b881771f2a3c5c0de8a19053e40ba01ad05b005f00bc01a800700c2013600a804980ee520a017c035002a031ca9080f900565e64bd081e302b205fc021816b00da00ba022d40908c500be81f8045023600ba022cf99207e40941b083b505be404201ac015099200f401a4043807a005201ac0070052132402080770ed61324005c007004a50240054029899200a2017d053001e3e646fd902520963c6c27a8049179a091402d4025acca067a005c1511db6599403d800a802b009400a8007003e20c4014c545251e25da012c015000e20c403b9410802b01dc0128029002a001c01785830afe020438c809700fe37d2017c4c9104900a6012941105b100960b581748037059c11040198142120c2cc401581a607240034011812a05a2005cb1d02a208ea003c0510032001c0288015006a006c5b886cf29d622ec3fd8b7f020e048c00584c900520132005c015006a006c5d78051002a00d400d800716e22dfc3ee8b6104ee53ac45d87fb0d9e041c091833903ea22f4436938d004a002c5dc802f00222efa017c01b002a00d40038b7100a253ac45d88bd10da2dfc3ee8b610d9e1fec19c81f5020e048c13b802500162ee42c486d7116a1cb437b822713da175c34683d52bbe2ed4ac384bb0e55004602886cf04e2047c25d83d50e55002e028862f00225e1432485d70ca22e5c11586830d0201a4178849900d60ac4b24800a804b001c0bc401b80ee006c02886cf102e43140f5401b800e023200ac051000e00945b294eb116a480c5b9932b01222e2a003c007004a50245c240078126001c35f922700d2017c03b835500a20064a0481512a7622f445a883f2406014c0268b97002a4b341ca802e800f024c1aa83250db2014430b84c1099e054400d802f0bba22f43f4886d00320bfc021804d000e3f642eb81690d620d6c0fa8287015204aa021c2ff00865d74022409380a213242aa8015001a024c1ca802f00860062049c0251709010e17f809b001d00960498051004a02c4b1d8821100641e402180b3005e0dec1d88b71247601dc5da86f30c024e7410b80b7017253a431d8b9681730db41dd80f1064622ec3fd8113067502de028963b104241e45b8836d07760bc41bd87371b2e22ec09b87fb04da2e4c09a82308163010c0288b6301262dfc468807716f5024e021837b01231dac07e406da74a01b2021d40916f20094a04812b00a241e45d780910bae1b644e186f502d2010c042409180a258ec44e9079175e02141158c0100d1009602886cf004a0236a048b68804b0144059802f004a024c35386a110ba183c9589737281201443668ba700ee2d6c3248d83218e2e9413686290bae02445d4402580a21b3c36680b3005e00945bc8ba716d202348638ba919fe2d6c33a96468127014436786cd16fe2ee45b886492426360c8638093172e0d541ea85d7177e30e42a782a5117a2d8441f826d07be02c2059d40900a202dc3c1804d016502de00c8050816709fc1bd814c816318a40344051a81208e201ac67b006900660288018815f06ac00c40adae2a006203cc0790031019e033801880eb01d400c40a581720062051c67b0189026e33d954a813319ec92440978cf607c2049c59f003102362128018811323fc00c4085a7320062041c67b286902063ba801880fb17ec00c406f8bf20062036d57d075a017e37a84bd0069015610485b1009d00d602a86f500321dac0a0936101d600d402f957b06d2010c9f08031018e319c30a861f0e8a05a439285fd02420d1c37140579f6e40640d98ec080ab1dac15c801906120be400781ad02125402026c76b175d00862bb802080370e5400d40358ed60462019c5df006900be019820080470014823401980ee502c00c802f2812354458c804d06f620240118d632632231c3bd8c39022d008e600930f2efe34dc0118c52805f01dc63d804d00320dec404940b285e16c4a048d6310fe025c46387ed0ef61cd46ab805718a600bcb3284c90a9a0154a0e95f30105015e02683a52d1e4be4643854d283900be69b804d00ee502c4c28d5b20c655340858c0a80330064036802f05720832017c019005e2804629402f8032009637a805e8047075402b401980da01dca05804d00462eac5d88bc3171213042aa924f0a6e3e44468806912b6006490481d716da2edca1c80251b0642245dd402380ee502c0118d5119f235bc92783230dda35041bf803e804701b4a0583b100ee013409f807d099201b41d880772cca))) (q (ReplayFast.packedGroup 5 0x260e380058002000c00284c90066003405180ae800b00140a182d8800b05ac21987d30b0210cc016800302a60264040400388863004001804b000a14fc29e8009000259949128031009e05ac26486b90d7e063c01f966114da09e402a4009800a000c04080a501590016001801f2cc9000e6008003007e013c000400380022adc912966503861ae435f816b0ada0042000c007002a001400081b50006002c0158fd7000a001c00081b5002a031c001800902d6002ca90802b2f3203e40f180592f4215b4633811b029e3fa47818fe51f7e091400e80451fb5002e0018007000a00040da81b7009a3a2a004c003002a031c6338007000a0004021800901ee136c297857c8013010c0018001002a001ca048edb0a8a599401286b90d7e005c362889280070054264803d002a15ec2648579000e001400081b5036e00a40208e831d0a107c00184ef14961be450695ed091e39a2001c76b0992002c000c0150092002401191371faa001c08e95211c96027c00080152f325e840078f6b22c638dc00182450f4e092400d4023800e0014004811d2a42392c00080152a7205dc7b5800f1c6e1c3c3d5879712c2006e8d7857b2345003e00480150ae646ba004c015000e002400d800f0ae6021a007c09f0002001400a80070082021c2bd8023016a009c07784552c6a1e543cc882b0f521c3c00781772a72015c045802f02da05840c4871b1fdd00be22a841f01de58d43cc882b095200dc09240279dd606cc7f140238002001400a800701fe5e9c9388efd001e1c3c3d7883b0af6008c0d98a211dd5008e38787af107628847f1401b8012001400a8007010e13240208197032a02d4bd3800f9ce606cc7804009802a5484bcc8009028e2862004c0152a42001407c81e300b2031c08d97a12f320004011802f00123bf404f857b004e006c0768245001e3f8c780841f0222571a00dcf49229e451c22a801a801f091400740279ea645a450e801a801f03b401b800f1f023ddc22a818702f5003e076808f001e09fc055400f84c206741c3833106b604e4211841b083e479429191ba8013001400a952101f2078c02c808f006e0004bd097991dfa031c08d851d000e15f48b7800f1f0e3fc404e805d048a03b40558009130e43ac8e3802723b500be00280152a4203e40f1805900025e84bcc809f0ae605ac0a78f87022245bc12280ed23ce580c7c34023802a0014a9080f903c6016404780012f425e6477e80c70236027c003912b017a3f2412281150202046c89580ed1ec2464c05580092c0609fc7219181231608542d5805c800300540638c67000e008c2bb80010af201cc297807101f2) (q (ReplayFast.packedGroup 2 0xc003856d00ea01bc03e84ab0001001e00180050a8a151c35c86bf0102008403c4003800201dc0018265000d001603b800500160212002c00500120004033803f212a00340b580190a8d003600482d9014a02042c140098002000c027800780265024095400580120014003400b8ed60592002c0051061) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35751 : (runProg 6 (evenMask 217) (s35751,get4 s35751 0) p35751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h42 h64 h77 h78 h91 h96 h102 h109 h111 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s35751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R Z7301 u77 77),(R u1 Z4 1)⟩,⟨Z890,(R Z4491 u102 102),Z890,Z890⟩,⟨Z1805,Z5144,Z1805,Z1805⟩,⟨(R u53 Z2722 53),Z6781,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3786,(R Z7443 u64 64),(R u68 Z170 68)⟩,⟨Z1082,(R Z4737 u78 78),Z1082,Z1082⟩,⟨Z2004,Z5372,Z2004,Z2004⟩,⟨(R Z2880 u64 64),Z6910,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4028 u78 78),(R Z7587 u64 64),(R u68 Z372 68)⟩,⟨(R u32 Z1200 32),(R (R Z4845 u78 78) u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2214,Z5579,Z2214,Z2214⟩,⟨(R u124 Z3083 124),(R Z7050 u111 111),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4186,(R (R Z7745 u30 30) u111 111),(R u68 Z592 68)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z4967 u102 102),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6077,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3339,(R Z7167 u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7347 u77 77),(R u65 Z24 65)⟩,⟨Z940,Z4545,Z940,Z940⟩,⟨(R u4 Z1837 4),(R Z5198 u42 42),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z6806,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R Z7473 u64 64),(R u65 Z214 65)⟩,⟨Z1117,(R Z4759 u78 78),Z1117,Z1117⟩,⟨Z2046,(R Z5425 u91 91),Z2046,Z2046⟩,⟨(R u57 Z2914 57),(R (R Z6931 u64 64) u77 77),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z436 u77 77),Z4054,(R Z7644 u30 30),(R Z436 u77 77)⟩,⟨(R u57 Z1242 57),(R Z4871 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2265 u42 42) u48 48) u60 60),(R Z5675 u102 102),(R (R (R Z2265 u42 42) u48 48) u60 60),(R (R (R Z2265 u42 42) u48 48) u60 60)⟩,⟨(R u124 Z3099 124),Z7070,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z676 u30 30),Z4250,(R Z7783 u31 31),(R Z676 u30 30)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5010,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2598,(R Z6489 u64 64),Z2598,Z2598⟩,⟨Z3386,Z7196,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3677,(R (R Z7374 u77 77) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4586 u42 42),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),(R (R Z5248 u42 42) u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2780 117),(R Z6844 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z301,Z3879,(R Z7500 u64 64),Z301⟩,⟨(R Z1150 u31 31),(R Z4783 u78 78),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5472 u42 42) u91 91),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2938 121),(R Z6979 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z514,Z4106,Z7667,Z514⟩,⟨Z1316,(R Z4906 u91 91),Z1316,Z1316⟩,⟨(R u109 Z2326 109),Z5721,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3204,(R Z7106 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z737,(R Z4334 u91 91),(R Z7809 u111 111),Z737⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5052,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2645,Z6737,Z2645,Z2645⟩,⟨Z3445,(R (R Z7248 u30 30) u31 31),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,(R Z7410 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z4693,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1949,Z5303,Z1949,Z1949⟩,⟨(R u53 Z2821 53),(R Z6878 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,(R Z3982 u78 78),(R (R Z7536 u31 31) u111 111),Z334⟩,⟨Z1174,(R (R Z4811 u78 78) u91 91),Z1174,Z1174⟩,⟨Z2181,(R Z5531 u102 102),Z2181,Z2181⟩,⟨(R u121 Z2980 121),Z7017,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4145,(R Z7700 u31 31),(R u4 Z555 4)⟩,⟨Z1349,Z4936,Z1349,Z1349⟩,⟨Z2420,(R Z5784 u42 42),Z2420,Z2420⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7134 u30 30) u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u112 Z793 112),Z4406,(R Z7837 u111 111),(R u112 Z793 112)⟩,⟨Z1752,(R Z5093 u91 91),Z1752,Z1752⟩,⟨(R Z2691 u60 60),(R Z6761 u111 111),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3505,(R Z7277 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R Z7305 u77 77),(R u1 Z11 1)⟩,⟨Z901,(R Z4499 u102 102),Z901,Z901⟩,⟨Z1815,(R Z5151 u42 42),Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z6787,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3793,(R Z7449 u30 30),(R u68 Z174 68)⟩,⟨(R Z1098 u30 30),(R Z4742 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2013,(R Z5380 u42 42),Z2013,Z2013⟩,⟨Z2895,(R Z6914 u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z379 68),(R Z4032 u78 78),(R Z7600 u31 31),(R u68 Z379 68)⟩,⟨Z1215,(R Z4850 u78 78),Z1215,Z1215⟩,⟨Z2224,Z5586,Z2224,Z2224⟩,⟨(R u124 Z3087 124),(R Z7056 u77 77),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z624 u45 45),(R Z4206 u102 102),(R (R Z7753 u30 30) u64 64),(R Z624 u45 45)⟩,⟨Z1475,Z4975,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6234 u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R Z7172 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R (R Z7356 u30 30) u77 77),(R u65 Z29 65)⟩,⟨Z956,(R Z4554 u42 42),Z956,Z956⟩,⟨(R u68 Z1853 68),(R Z5213 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6818,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z248,Z3835,(R Z7480 u111 111),Z248⟩,⟨Z1121,(R Z4767 u78 78),Z1121,Z1121⟩,⟨(R Z2056 u48 48),(R (R (R Z5444 u42 42) u91 91) u102 102),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2920 57),Z6940,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4064 u91 91),(R Z7648 u30 30),(R Z464 u42 42)⟩,⟨(R u121 Z1271 121),(R Z4889 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2269 112),(R Z5696 u102 102),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u124 Z3103 124),Z7076,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z707,(R Z4275 u42 42),(R (R Z7791 u31 31) u111 111),Z707⟩,⟨Z1595,(R Z5016 u42 42),Z1595,Z1595⟩,⟨Z2602,(R Z6710 u64 64),Z2602,Z2602⟩,⟨Z3415,(R Z7201 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3686,(R (R Z7385 u77 77) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z4607,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5264,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2786 117),(R Z6851 u31 31),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z311,Z3883,Z7504,Z311⟩,⟨(R Z1155 u31 31),(R Z4790 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 Z2123 121),(R Z5480 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z6991 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z523,Z4116,Z7676,Z523⟩,⟨Z1326,Z4912,Z1326,Z1326⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),Z5748,(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨(R Z3209 u125 125),(R Z7115 u111 111),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R Z4354 u91 91),(R Z7817 u64 64),(R (R Z754 u77 77) u111 111)⟩,⟨(R u65 Z1689 65),(R Z5061 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6742,Z2649,Z2649⟩,⟨Z3465,(R (R Z7254 u30 30) u111 111),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3753,(R Z7420 u111 111),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),Z4705,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1981,Z5312,Z1981,Z1981⟩,⟨(R u117 Z2835 117),Z6884,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3990 u78 78) u91 91),Z7552,(R u4 Z341 4)⟩,⟨Z1178,(R (R Z4816 u42 42) u78 78),Z1178,Z1178⟩,⟨Z2186,Z5540,Z2186,Z2186⟩,⟨(R u57 Z3010 57),Z7023,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4154,(R Z7720 u111 111),(R u4 Z563 4)⟩,⟨(R Z1367 u31 31),(R Z4942 u42 42),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u112 Z2491 112),Z5809,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R u124 Z3295 124),(R Z7141 u31 31),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4414,(R Z7842 u64 64),(R u65 Z840 65)⟩,⟨(R Z1763 u102 102),(R Z5101 u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2696,(R Z6767 u77 77),Z2696,Z2696⟩,⟨Z3531,(R Z7286 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,(R (R Z7331 u64 64) u77 77),(R u1 Z15 1)⟩,⟨Z913,(R Z4513 u42 42),Z913,Z913⟩,⟨(R u4 Z1822 4),Z5161,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6791,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3800,(R Z7455 u31 31),(R u1 Z181 1)⟩,⟨Z1104,(R Z4749 u78 78),Z1104,Z1104⟩,⟨(R Z2025 u111 111),Z5388,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2902,(R Z6920 u77 77),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z392 1),(R Z4042 u78 78),(R Z7615 u111 111),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),(R Z4858 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2236 u111 111),(R Z5661 u102 102),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3091 124),(R Z7062 u77 77),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z656,Z4218,(R (R Z7762 u30 30) u64 64),Z656⟩,⟨(R (R Z1498 u77 77) u125 125),(R Z4993 u102 102),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6410 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,(R Z7182 u77 77),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R (R Z7360 u30 30) u77 77),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R Z4569 u42 42),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),Z5224,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),(R Z6828 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z254,Z3866,(R Z7485 u64 64),Z254⟩,⟨Z1125,(R (R Z4772 u78 78) u102 102),Z1125,Z1125⟩,⟨(R u112 Z2065 112),(R (R Z5454 u42 42) u91 91),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2928 57),Z6953,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4084 u42 42),(R Z7652 u31 31),(R Z487 u78 78)⟩,⟨Z1288,(R Z4894 u78 78),Z1288,Z1288⟩,⟨(R u112 Z2275 112),(R Z5708 u42 42),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7080,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z714,Z4294,(R (R Z7796 u31 31) u64 64),Z714⟩,⟨(R (R Z1602 u91 91) u96 96),Z5025,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2609,Z6725,Z2609,Z2609⟩,⟨Z3422,(R Z7228 u30 30),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,(R Z7390 u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z4674,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,(R Z5272 u42 42),Z1935,Z1935⟩,⟨(R u53 Z2807 53),Z6863,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z322,Z3907,(R Z7511 u64 64),Z322⟩,⟨Z1160,(R Z4798 u78 78),Z1160,Z1160⟩,⟨Z2164,(R Z5508 u91 91),Z2164,Z2164⟩,⟨(R u57 Z2955 57),(R Z7001 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z541,Z4126,(R Z7684 u64 64),Z541⟩,⟨Z1331,Z4921,Z1331,Z1331⟩,⟨(R (R (R Z2370 u42 42) u45 45) u48 48),(R Z5757 u42 42),(R (R (R Z2370 u42 42) u45 45) u48 48),(R (R (R Z2370 u42 42) u45 45) u48 48)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7123,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z758,(R Z4364 u91 91),Z7821,Z758⟩,⟨(R u65 Z1700 65),Z5072,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z6746,Z2661,Z2661⟩,⟨Z3472,(R Z7260 u31 31),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,Z7428,(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z4719,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1988,(R Z5328 u102 102),Z1988,Z1988⟩,⟨(R u117 Z2845 117),Z6895,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4006 u78 78),(R Z7568 u30 30),(R u4 Z351 4)⟩,⟨Z1182,(R Z4822 u78 78),Z1182,Z1182⟩,⟨Z2194,(R Z5547 u42 42),Z2194,Z2194⟩,⟨(R u57 Z3014 57),(R Z7030 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4169,(R Z7732 u64 64),(R u68 Z577 68)⟩,⟨(R u32 Z1400 32),Z4951,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 Z2495 112),Z5816,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u124 (R u112 Z3302 112) 124),Z7154,(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4474 u42 42) u102 102),(R (R Z7850 u64 64) u111 111),(R u65 Z854 65)⟩,⟨Z1782,(R Z5127 u102 102),Z1782,Z1782⟩,⟨(R u124 Z2701 124),(R Z6773 u77 77),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3538,(R (R Z7291 u64 64) u111 111),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R (R Z7340 u77 77) u111 111),(R u65 Z20 65)⟩,⟨Z922,Z4529,Z922,Z922⟩,⟨(R u4 Z1831 4),Z5186,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z6798,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R Z7459 u31 31),(R u65 Z202 65)⟩,⟨Z1113,(R Z4754 u78 78),Z1113,Z1113⟩,⟨Z2030,Z5413,Z2030,Z2030⟩,⟨Z2908,(R Z6927 u77 77),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),(R Z4047 u78 78),Z7637,(R u65 Z421 65)⟩,⟨(R Z1233 u96 96),(R (R Z4864 u42 42) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2240 u111 111),(R (R Z5668 u42 42) u102 102),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3095 124),(R Z7066 u77 77),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z663,Z4238,(R (R Z7768 u30 30) u64 64),Z663⟩,⟨Z1535,(R Z5002 u42 42),Z1535,Z1535⟩,⟨Z2581,(R Z6454 u30 30),Z2581,Z2581⟩,⟨Z3380,(R (R Z7187 u64 64) u77 77),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,(R (R Z7365 u31 31) u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4576 u42 42),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1865,Z5230,Z1865,Z1865⟩,⟨(R u53 Z2760 53),(R Z6836 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3875,Z7490,(R (R Z279 u78 78) u102 102)⟩,⟨Z1129,(R Z4778 u78 78),Z1129,Z1129⟩,⟨(R Z2079 u102 102),(R (R Z5464 u42 42) u91 91),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2933 121),(R Z6970 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4098,(R (R Z7659 u31 31) u64 64),(R Z492 u78 78)⟩,⟨(R Z1310 u30 30),(R Z4900 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 Z2281 112),(R Z5715 u42 42),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7090,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z723,Z4310,Z7803,Z723⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),Z5046,(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2623,(R Z6732 u77 77),Z2623,Z2623⟩,⟨Z3428,(R Z7237 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3721,(R (R Z7395 u77 77) u111 111),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),Z4685,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,Z5281,Z1945,Z1945⟩,⟨(R u53 Z2817 53),(R Z6873 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z329,(R Z3975 u78 78),(R (R Z7522 u30 30) u31 31),Z329⟩,⟨Z1164,(R (R (R Z4803 u42 42) u78 78) u91 91),Z1164,Z1164⟩,⟨Z2175,(R Z5526 u102 102),Z2175,Z2175⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7009,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z546,(R Z4141 u102 102),(R Z7691 u30 30),Z546⟩,⟨Z1337,Z4926,Z1337,Z1337⟩,⟨(R u109 Z2380 109),(R Z5778 u42 42),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7128 u30 30) u31 31),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4375 u102 102),(R Z7829 u64 64),(R u32 Z770 32)⟩,⟨(R Z1734 u42 42),Z5086,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2667,Z6757,Z2667,Z2667⟩,⟨Z3495,(R Z7269 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3780,(R Z7434 u30 30),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R Z4733 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1998,(R Z5354 u102 102),Z1998,Z1998⟩,⟨Z2857,Z6902,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4011 u42 42) u78 78),(R Z7577 u64 64),(R u68 Z365 68)⟩,⟨(R u32 Z1191 32),(R (R (R Z4839 u42 42) u78 78) u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2202,Z5555,Z2202,Z2202⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7036 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4175,(R (R (R Z7738 u30 30) u31 31) u111 111),(R u68 Z586 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z4956 u42 42) u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2499 112),Z5871,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3323,(R Z7162 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z882,(R Z4479 u102 102),Z882,Z882⟩,⟨Z1790,(R Z5136 u102 102),Z1790,Z1790⟩,⟨(R u124 Z2709 124),(R Z6777 u77 77),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3563,(R Z7295 u77 77),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R Z7302 u77 77),(R u1 Z7 1)⟩,⟨Z895,(R Z4493 u102 102),Z895,Z895⟩,⟨Z1808,Z5146,Z1808,Z1808⟩,⟨(R u53 Z2723 53),Z6782,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3787,(R (R Z7444 u30 30) u31 31),(R u68 Z171 68)⟩,⟨Z1088,(R (R Z4739 u78 78) u102 102),Z1088,Z1088⟩,⟨Z2007,(R Z5373 u42 42),Z2007,Z2007⟩,⟨(R Z2881 u64 64),Z6911,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4029 u78 78),(R (R Z7588 u30 30) u31 31),(R u68 Z373 68)⟩,⟨(R u32 Z1202 32),(R (R Z4847 u78 78) u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2215,Z5580,Z2215,Z2215⟩,⟨(R u124 Z3084 124),(R Z7052 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z595,Z4190,(R (R Z7747 u30 30) u64 64),Z595⟩,⟨(R Z1472 u30 30),Z4968,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6098 u64 64),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3341,(R Z7169 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,(R (R Z7350 u77 77) u111 111),(R u65 Z25 65)⟩,⟨Z942,Z4546,Z942,Z942⟩,⟨(R u4 Z1838 4),Z5206,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z6809 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z225 u77 77),Z3830,Z7474,(R Z225 u77 77)⟩,⟨Z1118,(R Z4763 u78 78),Z1118,Z1118⟩,⟨(R Z2052 u48 48),(R Z5426 u91 91),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2916 57),Z6934,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z440,Z4056,(R Z7645 u30 30),Z440⟩,⟨(R u57 Z1248 57),(R Z4872 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z5676 u102 102),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3100 124),Z7071,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4254 u91 91),(R (R Z7784 u31 31) u111 111),(R Z678 u30 30)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5011,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2599,(R (R Z6589 u31 31) u111 111),Z2599,Z2599⟩,⟨Z3390,Z7197,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3682,(R Z7379 u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4588 u42 42),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5249 u102 102),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2781 117),(R (R Z6845 u30 30) u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z302,Z3880,Z7501,Z302⟩,⟨(R Z1151 u31 31),(R (R Z4784 u78 78) u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 Z2117 121),(R Z5476 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2942 121),(R Z6981 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z515,Z4108,(R Z7670 u111 111),Z515⟩,⟨Z1317,(R Z4909 u102 102),Z1317,Z1317⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5723,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3205 u125 125),Z7107,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z739,(R Z4346 u91 91),Z7810,Z739⟩,⟨Z1659,Z5053,Z1659,Z1659⟩,⟨Z2646,(R Z6738 u30 30),Z2646,Z2646⟩,⟨Z3446,(R Z7250 u30 30),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3730,Z7411,(R u4 Z155 4)⟩,⟨(R u53 Z1030 53),Z4694,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1950,Z5306,Z1950,Z1950⟩,⟨(R u53 Z2822 53),(R Z6880 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3984 u78 78),(R (R Z7538 u31 31) u64 64),(R u4 Z335 4)⟩,⟨Z1175,(R (R Z4812 u78 78) u91 91),Z1175,Z1175⟩,⟨Z2183,(R Z5532 u42 42),Z2183,Z2183⟩,⟨(R u121 Z2981 121),Z7018,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4146,(R (R Z7702 u31 31) u111 111),(R u4 Z557 4)⟩,⟨(R Z1362 u31 31),(R Z4937 u91 91),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2421,(R Z5785 u42 42),Z2421,Z2421⟩,⟨(R u124 Z3291 124),(R Z7135 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4407,(R Z7839 u64 64),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1760 u102 102),(R Z5097 u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2692 u60 60),(R Z6763 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3527,(R Z7280 u111 111),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R (R Z7306 u64 64) u77 77),(R u1 Z12 1)⟩,⟨Z903,(R Z4505 u102 102),Z903,Z903⟩,⟨Z1816,(R Z5153 u42 42),Z1816,Z1816⟩,⟨(R u53 Z2728 53),Z6788,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z175,Z3794,(R (R Z7450 u30 30) u111 111),Z175⟩,⟨(R Z1100 u30 30),(R Z4745 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2016,(R Z5381 u42 42),Z2016,Z2016⟩,⟨Z2897,(R Z6916 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z384,(R Z4034 u78 78),(R (R Z7602 u31 31) u111 111),Z384⟩,⟨Z1218,(R Z4853 u78 78),Z1218,Z1218⟩,⟨Z2225,(R (R Z5653 u42 42) u102 102),Z2225,Z2225⟩,⟨(R u124 Z3088 124),(R Z7057 u77 77),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z625 u45 45),Z4210,(R (R Z7756 u30 30) u111 111),(R Z625 u45 45)⟩,⟨(R Z1495 u125 125),Z4978,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6302,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R Z7173 u77 77),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R (R Z7357 u30 30) u77 77),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z4565 u42 42),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5220 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R Z6819 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z249,Z3837,Z7481,Z249⟩,⟨Z1122,(R Z4768 u78 78),Z1122,Z1122⟩,⟨(R u112 Z2061 112),(R (R Z5445 u91 91) u102 102),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2922 57),(R Z6943 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4076 u102 102),(R (R Z7649 u30 30) u111 111),(R Z466 u42 42)⟩,⟨(R u121 Z1279 121),(R Z4890 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2271 124),(R Z5701 u102 102),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3104 124),Z7077,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z709,Z4290,(R (R Z7793 u31 31) u64 64),Z709⟩,⟨Z1599,(R Z5017 u42 42),Z1599,Z1599⟩,⟨Z2605,Z6716,Z2605,Z2605⟩,⟨Z3417,(R Z7212 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,(R (R Z7387 u64 64) u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z4613,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,Z5266,Z1928,Z1928⟩,⟨(R u117 Z2788 117),(R (R Z6853 u31 31) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z315,Z3884,Z7506,Z315⟩,⟨Z1156,(R Z4793 u78 78),Z1156,Z1156⟩,⟨(R u121 Z2125 121),(R Z5497 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R (R Z6992 u30 30) u31 31),Z2946,Z2946⟩⟩,⟨⟨Z526,Z4118,(R Z7677 u64 64),Z526⟩,⟨Z1328,Z4917,Z1328,Z1328⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),Z5749,(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨Z3211,(R Z7117 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z4355 u91 91),Z7818,(R (R Z755 u77 77) u111 111)⟩,⟨(R u65 Z1692 65),Z5062,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6743,Z2658,Z2658⟩,⟨Z3469,(R (R Z7256 u30 30) u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3754,(R Z7422 u64 64),(R u68 Z159 68)⟩,⟨(R u53 Z1041 53),Z4706,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1982,(R (R Z5317 u42 42) u91 91),Z1982,Z1982⟩,⟨(R u117 Z2836 117),Z6886,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3991 u78 78) u91 91),(R Z7563 u64 64),(R u4 Z345 4)⟩,⟨Z1179,(R Z4817 u78 78),Z1179,Z1179⟩,⟨Z2187,(R Z5542 u42 42),Z2187,Z2187⟩,⟨(R u57 Z3011 57),(R Z7024 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4165,(R Z7724 u111 111),(R u4 Z564 4)⟩,⟨Z1394,Z4943,Z1394,Z1394⟩,⟨(R u112 Z2492 112),Z5810,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u124 (R u112 Z3296 112) 124),(R (R Z7142 u31 31) u111 111),(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4416,(R Z7843 u111 111),(R u65 Z845 65)⟩,⟨(R Z1764 u102 102),(R Z5103 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u124 Z2697 124),(R Z6768 u77 77),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3533,(R Z7287 u111 111),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R Z7332 u77 77),(R u1 Z16 1)⟩,⟨Z914,(R Z4514 u42 42),Z914,Z914⟩,⟨(R u4 Z1825 4),Z5163,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z6792 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3801,(R Z7456 u31 31),(R u1 Z182 1)⟩,⟨Z1107,(R Z4750 u78 78),Z1107,Z1107⟩,⟨(R Z2027 u111 111),Z5389,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2904,(R (R Z6922 u30 30) u77 77),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z396 1),(R Z4044 u78 78),(R Z7620 u111 111),(R u1 Z396 1)⟩,⟨(R Z1230 u96 96),(R (R Z4859 u42 42) u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2237 u111 111),(R (R Z5663 u42 42) u102 102),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3092 124),(R Z7063 u77 77),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z657,Z4230,(R (R Z7763 u30 30) u111 111),Z657⟩,⟨(R (R Z1499 u77 77) u125 125),(R Z4997 u102 102),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6425,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,(R Z7184 u77 77),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R (R (R Z7361 u30 30) u64 64) u77 77),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z4570 u42 42),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1862 68),(R Z5225 u42 42),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),(R Z6829 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3868,(R Z7486 u111 111),(R Z275 u78 78)⟩,⟨Z1126,(R Z4773 u78 78),Z1126,Z1126⟩,⟨Z2066,(R Z5455 u91 91),Z2066,Z2066⟩,⟨(R u57 Z2929 57),(R Z6958 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4087,(R Z7654 u31 31),(R Z488 u78 78)⟩,⟨Z1296,(R Z4896 u78 78),Z1296,Z1296⟩,⟨(R u124 Z2278 124),(R Z5711 u42 42),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3158,(R Z7081 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z716,Z4297,Z7797,Z716⟩,⟨(R Z1603 u96 96),Z5027,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2610,(R Z6728 u111 111),Z2610,Z2610⟩,⟨Z3424,Z7230,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,(R (R Z7391 u64 64) u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),Z4677,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R Z5273 u42 42),Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6865,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z323,Z3966,Z7515,Z323⟩,⟨Z1161,(R (R Z4799 u78 78) u91 91),Z1161,Z1161⟩,⟨Z2166,(R Z5521 u102 102),Z2166,Z2166⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7004 u31 31),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4129 u91 91),(R (R Z7686 u64 64) u111 111),(R Z543 u91 91)⟩,⟨Z1334,(R Z4922 u91 91),Z1334,Z1334⟩,⟨(R (R (R Z2371 u42 42) u45 45) u48 48),(R Z5759 u42 42),(R (R (R Z2371 u42 42) u45 45) u48 48),(R (R (R Z2371 u42 42) u45 45) u48 48)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7125 u111 111),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u32 Z761 32),(R Z4366 u91 91),(R Z7822 u64 64),(R u32 Z761 32)⟩,⟨(R u65 Z1703 65),(R Z5076 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,(R Z6747 u64 64),Z2663,Z2663⟩,⟨Z3475,(R Z7261 u31 31),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,Z7429,(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z4729,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1990,(R Z5330 u42 42),Z1990,Z1990⟩,⟨(R u117 Z2846 117),(R Z6898 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4008 u78 78),Z7572,(R u4 Z352 4)⟩,⟨(R u32 Z1184 32),(R Z4824 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2195,(R Z5549 u42 42),Z2195,Z2195⟩,⟨(R u57 Z3015 57),(R Z7031 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4170,(R (R Z7733 u30 30) u31 31),(R u68 Z580 68)⟩,⟨(R Z1418 u60 60),(R Z4952 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u112 Z2496 112),Z5856,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u112 Z3304 112),(R Z7155 u111 111),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z859,(R (R Z4475 u42 42) u102 102),(R Z7851 u64 64),Z859⟩,⟨Z1787,(R (R Z5128 u42 42) u102 102),Z1787,Z1787⟩,⟨(R u124 Z2703 124),(R Z6774 u77 77),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3539,(R Z7292 u64 64),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R (R Z7342 u64 64) u77 77),(R u65 Z21 65)⟩,⟨Z926,Z4530,Z926,Z926⟩,⟨(R u4 Z1833 4),Z5188,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z6800,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R (R Z7460 u31 31) u64 64),(R u65 Z207 65)⟩,⟨Z1114,(R (R Z4756 u78 78) u102 102),Z1114,Z1114⟩,⟨Z2033,(R (R Z5419 u91 91) u102 102),Z2033,Z2033⟩,⟨Z2909,(R Z6928 u77 77),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z422 65),(R Z4048 u78 78),Z7641,(R u65 Z422 65)⟩,⟨(R Z1234 u96 96),(R (R Z4866 u42 42) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2241 u111 111),(R (R Z5670 u42 42) u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3096 124),(R (R Z7067 u64 64) u77 77),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z665,Z4239,(R (R Z7773 u31 31) u111 111),Z665⟩,⟨Z1544,Z5003,Z1544,Z1544⟩,⟨Z2582,Z6469,Z2582,Z2582⟩,⟨Z3382,Z7190,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,(R (R Z7366 u31 31) u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4581 u42 42),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z5231,Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z6838 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3876,(R Z7492 u31 31),(R (R Z280 u78 78) u102 102)⟩,⟨Z1130,(R Z4779 u78 78),Z1130,Z1130⟩,⟨Z2083,(R (R Z5468 u42 42) u91 91),Z2083,Z2083⟩,⟨(R u121 Z2934 121),(R Z6972 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z493,Z4100,Z7661,Z493⟩,⟨(R Z1311 u30 30),(R Z4903 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2284 124),(R Z5716 u42 42),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z3183 u30 30),Z7093,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z728 u31 31),(R Z4314 u91 91),(R Z7805 u111 111),(R Z728 u31 31)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5047,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2634,Z6733,Z2634,Z2634⟩,⟨Z3430,(R Z7238 u30 30),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3725,(R (R (R Z7396 u64 64) u77 77) u111 111),(R u4 Z148 4)⟩,⟨(R u68 Z1015 68),Z4686,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1946,Z5283,Z1946,Z1946⟩,⟨(R u53 Z2818 53),Z6874,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z330,(R Z3976 u78 78),(R (R Z7528 u30 30) u111 111),Z330⟩,⟨Z1165,(R (R Z4804 u78 78) u91 91),Z1165,Z1165⟩,⟨Z2176,(R Z5527 u102 102),Z2176,Z2176⟩,⟨(R u121 Z2977 121),Z7010,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4142 u102 102),(R (R Z7694 u30 30) u111 111),(R u4 Z548 4)⟩,⟨Z1338,(R Z4927 u42 42),Z1338,Z1338⟩,⟨(R u112 Z2386 112),(R Z5779 u42 42),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3259 u125 125),(R Z7131 u30 30),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4382 u42 42),(R (R Z7831 u64 64) u111 111),(R u32 Z772 32)⟩,⟨Z1735,(R (R Z5090 u91 91) u102 102),Z1735,Z1735⟩,⟨Z2672,Z6758,Z2672,Z2672⟩,⟨Z3498,(R Z7271 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3782,(R Z7435 u31 31),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R Z4734 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2000,(R Z5363 u42 42),Z2000,Z2000⟩,⟨Z2859,Z6905,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z366 68),(R Z4013 u78 78),Z7580,(R u68 Z366 68)⟩,⟨(R u32 Z1193 32),(R (R Z4840 u78 78) u102 102),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2207,Z5557,Z2207,Z2207⟩,⟨(R u121 Z3036 121),Z7038,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4181,(R (R Z7739 u30 30) u31 31),(R u68 Z587 68)⟩,⟨Z1447,(R Z4957 u91 91),Z1447,Z1447⟩,⟨(R u112 Z2500 112),Z5970,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3331,Z7163,Z3331,Z3331⟩⟩,⟨⟨Z885,(R Z4480 u102 102),Z885,Z885⟩,⟨Z1794,(R Z5137 u102 102),Z1794,Z1794⟩,⟨(R u124 Z2710 124),(R (R Z6778 u64 64) u77 77),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3566,(R Z7296 u77 77),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7303 u77 77),(R u1 Z8 1)⟩,⟨Z897,(R Z4497 u102 102),Z897,Z897⟩,⟨Z1813,Z5147,Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R Z6783 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3789,(R Z7447 u30 30),(R u68 Z172 68)⟩,⟨Z1095,(R Z4740 u78 78),Z1095,Z1095⟩,⟨Z2009,(R Z5376 u42 42),Z2009,Z2009⟩,⟨(R Z2883 u64 64),Z6912,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4030 u78 78),(R (R Z7596 u30 30) u64 64),(R u68 Z377 68)⟩,⟨Z1205,(R (R Z4848 u78 78) u102 102),Z1205,Z1205⟩,⟨Z2219,Z5582,Z2219,Z2219⟩,⟨(R u124 Z3085 124),(R Z7053 u77 77),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z602,(R Z4194 u91 91),(R Z7749 u30 30),Z602⟩,⟨(R Z1473 u31 31),(R Z4969 u42 42),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 (R Z2505 u111 111) 112),Z6110,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3351,(R Z7170 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R (R Z7352 u64 64) u77 77),(R u65 Z26 65)⟩,⟨Z947,Z4548,Z947,Z947⟩,⟨(R u68 Z1848 68),Z5207,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6812,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,Z3832,(R Z7476 u111 111),Z228⟩,⟨Z1119,(R Z4764 u78 78),Z1119,Z1119⟩,⟨Z2053,(R Z5427 u91 91),Z2053,Z2053⟩,⟨(R u57 Z2917 57),(R Z6936 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z461,Z4060,(R Z7646 u30 30),Z461⟩,⟨(R u121 Z1268 121),(R Z4874 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z5678 u102 102),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 Z3101 124),(R Z7072 u30 30),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z705,(R Z4266 u102 102),(R (R Z7786 u31 31) u64 64),Z705⟩,⟨Z1593,(R Z5012 u42 42),Z1593,Z1593⟩,⟨Z2600,(R (R Z6598 u31 31) u64 64),Z2600,Z2600⟩,⟨Z3412,(R Z7199 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3683,(R (R Z7380 u77 77) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z4601,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R Z5258 u42 42),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2783 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z303,Z3881,(R Z7502 u30 30),Z303⟩,⟨(R Z1153 u31 31),(R (R Z4787 u78 78) u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 Z2119 121),(R Z5477 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2943 121),Z6986,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,Z4113,(R Z7672 u64 64),Z517⟩,⟨Z1320,Z4910,Z1320,Z1320⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),Z5745,(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨(R Z3206 u125 125),(R Z7108 u30 30),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z748,(R Z4349 u91 91),(R Z7814 u64 64),Z748⟩,⟨(R u1 Z1663 1),Z5056,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,(R Z6739 u31 31),Z2647,Z2647⟩,⟨Z3456,(R Z7251 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3732,Z7412,(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),Z4701,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,Z5308,Z1977,Z1977⟩,⟨(R u117 Z2833 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3986 u78 78),Z7540,(R u4 Z339 4)⟩,⟨Z1176,(R (R Z4814 u78 78) u102 102),Z1176,Z1176⟩,⟨Z2184,Z5537,Z2184,Z2184⟩,⟨(R u121 Z2982 121),(R Z7019 u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4149 u42 42),(R (R Z7704 u31 31) u64 64),(R u4 Z560 4)⟩,⟨(R Z1363 u31 31),Z4938,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z5788 u42 42),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3292,(R (R Z7136 u30 30) u64 64),Z3292,Z3292⟩⟩,⟨⟨Z811,Z4408,(R Z7840 u111 111),Z811⟩,⟨(R Z1761 u102 102),(R Z5098 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2693,(R Z6764 u77 77),Z2693,Z2693⟩,⟨Z3528,(R Z7282 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3583,(R (R Z7317 u77 77) u111 111),(R u1 Z13 1)⟩,⟨Z908,(R Z4506 u102 102),Z908,Z908⟩,⟨Z1817,(R Z5155 u42 42),Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z6789,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3797,(R Z7451 u30 30),(R u1 Z176 1)⟩,⟨(R Z1101 u30 30),(R Z4746 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2022,Z5384,Z2022,Z2022⟩,⟨Z2898,(R Z6917 u77 77),Z2898,Z2898⟩⟩,⟨⟨Z387,(R Z4035 u78 78),(R (R Z7604 u31 31) u64 64),Z387⟩,⟨Z1221,(R Z4855 u78 78),Z1221,Z1221⟩,⟨Z2230,(R Z5654 u102 102),Z2230,Z2230⟩,⟨(R u124 Z3089 124),(R (R Z7058 u30 30) u77 77),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z653,(R Z4213 u42 42),(R (R Z7758 u30 30) u64 64),Z653⟩,⟨(R (R Z1496 u77 77) u125 125),(R Z4991 u102 102),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6377,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R Z7176 u77 77),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R (R Z7358 u30 30) u77 77),(R u65 Z31 65)⟩,⟨Z966,(R Z4566 u42 42),Z966,Z966⟩,⟨(R u68 Z1857 68),(R Z5221 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),Z6823,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z250,Z3854,(R Z7482 u64 64),Z250⟩,⟨Z1123,(R (R Z4769 u78 78) u91 91),Z1123,Z1123⟩,⟨Z2062,(R (R Z5452 u91 91) u102 102),Z2062,Z2062⟩,⟨(R u57 Z2926 57),Z6944,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z470,Z4080,(R Z7650 u30 30),Z470⟩,⟨(R u121 Z1280 121),(R Z4892 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2273 112),(R Z5703 u102 102),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7078,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z710,Z4291,(R (R Z7794 u31 31) u111 111),Z710⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5019 u42 42),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2607,Z6719,Z2607,Z2607⟩,⟨Z3418,Z7220,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,(R Z7388 u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z4614,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,Z5267,Z1931,Z1931⟩,⟨(R Z2805 u102 102),(R (R Z6855 u31 31) u64 64),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z316,Z3885,Z7507,Z316⟩,⟨Z1157,(R Z4795 u78 78),Z1157,Z1157⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5501 u91 91),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2951 57),(R (R Z6998 u30 30) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z532,Z4120,(R Z7681 u64 64),Z532⟩,⟨Z1329,Z4919,Z1329,Z1329⟩,⟨Z2348,Z5752,Z2348,Z2348⟩,⟨(R Z3232 u64 64),(R Z7118 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4361 u91 91),Z7819,(R Z756 u111 111)⟩,⟨(R u65 Z1694 65),(R Z5063 u42 42),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6744,Z2659,Z2659⟩,⟨Z3470,(R Z7258 u31 31),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3756,(R Z7424 u30 30),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),Z4713,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1984,(R Z5318 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2843 117),Z6889,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3992 u78 78) u91 91),(R (R Z7565 u64 64) u111 111),(R u4 Z346 4)⟩,⟨Z1180,(R Z4820 u78 78),Z1180,Z1180⟩,⟨Z2188,(R Z5545 u42 42),Z2188,Z2188⟩,⟨(R u57 Z3012 57),(R Z7026 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4166,(R Z7727 u111 111),(R u4 Z566 4)⟩,⟨(R u32 Z1395 32),Z4948,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2493 112),Z5812,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u112 Z3298 112),(R (R Z7144 u31 31) u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u65 Z849 65),Z4418,(R Z7845 u64 64),(R u65 Z849 65)⟩,⟨Z1765,(R Z5105 u42 42),Z1765,Z1765⟩,⟨Z2699,(R (R Z6769 u30 30) u77 77),Z2699,Z2699⟩,⟨Z3534,(R Z7289 u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R (R Z7333 u30 30) u77 77),(R u1 Z17 1)⟩,⟨Z916,Z4519,Z916,Z916⟩,⟨(R u4 Z1827 4),Z5164,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6794,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3803,(R Z7457 u31 31),(R u1 Z186 1)⟩,⟨Z1108,(R Z4751 u78 78),Z1108,Z1108⟩,⟨(R Z2028 u111 111),Z5406,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2906,(R (R Z6923 u31 31) u77 77),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z398 1),(R Z4045 u78 78),(R (R Z7631 u64 64) u111 111),(R u1 Z398 1)⟩,⟨Z1231,(R (R Z4862 u42 42) u78 78),Z1231,Z1231⟩,⟨(R Z2238 u111 111),(R (R Z5666 u42 42) u102 102),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3093 124),(R Z7064 u77 77),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z659,Z4233,(R (R Z7765 u30 30) u64 64),Z659⟩,⟨Z1531,(R Z5000 u102 102),Z1531,Z1531⟩,⟨Z2560,(R Z6446 u64 64),Z2560,Z2560⟩,⟨Z3375,(R (R Z7185 u77 77) u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R (R Z7362 u31 31) u77 77),Z35⟩,⟨Z970,(R Z4573 u42 42),Z970,Z970⟩,⟨(R u68 Z1863 68),Z5226,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),(R Z6830 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3873,(R (R Z7487 u64 64) u111 111),(R (R Z276 u78 78) u102 102)⟩,⟨Z1127,(R (R Z4774 u42 42) u78 78),Z1127,Z1127⟩,⟨(R u112 Z2073 112),(R Z5460 u91 91),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2930 121),Z6965,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z490,Z4088,(R Z7655 u31 31),Z490⟩,⟨Z1302,(R Z4897 u78 78),Z1302,Z1302⟩,⟨(R u112 Z2279 112),(R Z5712 u42 42),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7084,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z718,Z4298,(R Z7800 u111 111),Z718⟩,⟨(R (R Z1604 u91 91) u96 96),Z5028,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2611,(R Z6730 u64 64),Z2611,Z2611⟩,⟨Z3425,Z7232,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3718,(R (R Z7392 u77 77) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),Z4678,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,(R Z5275 u42 42),Z1939,Z1939⟩,⟨(R u53 Z2809 53),Z6870,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z327,(R Z3973 u78 78),Z7520,Z327⟩,⟨Z1162,(R (R (R Z4801 u78 78) u91 91) u102 102),Z1162,Z1162⟩,⟨Z2167,(R (R Z5522 u42 42) u102 102),Z2167,Z2167⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7006 u31 31) u111 111),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4130 u91 91),(R Z7687 u64 64),(R Z544 u91 91)⟩,⟨Z1335,Z4923,Z1335,Z1335⟩,⟨(R u112 (R u109 Z2375 109) 112),(R Z5760 u42 42),(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,⟨(R Z3237 u31 31),Z7126,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4373 u102 102),(R Z7824 u111 111),(R u32 Z764 32)⟩,⟨Z1712,Z5083,Z1712,Z1712⟩,⟨Z2665,Z6749,Z2665,Z2665⟩,⟨Z3489,(R (R Z7262 u31 31) u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3776,(R Z7431 u111 111),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z4730,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1992,Z5336,Z1992,Z1992⟩,⟨(R u117 Z2847 117),(R Z6900 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4009 u42 42) u78 78),(R Z7575 u111 111),(R u4 Z353 4)⟩,⟨Z1186,(R Z4825 u78 78),Z1186,Z1186⟩,⟨Z2196,(R Z5550 u42 42),Z2196,Z2196⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7033 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4173,(R (R Z7735 u30 30) u31 31),(R u68 Z581 68)⟩,⟨(R u124 Z1435 124),(R (R Z4954 u91 91) u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 Z2497 112),Z5864,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R u124 (R u112 Z3307 112) 124),Z7159,(R u124 (R u112 Z3307 112) 124),(R u124 (R u112 Z3307 112) 124)⟩⟩,⟨⟨Z864,(R (R Z4476 u42 42) u102 102),(R (R Z7852 u64 64) u111 111),Z864⟩,⟨Z1788,(R Z5129 u102 102),Z1788,Z1788⟩,⟨(R u124 Z2706 124),(R Z6775 u77 77),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3540,(R Z7293 u77 77),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7343 u30 30) u77 77),(R u65 Z22 65)⟩,⟨Z935,Z4533,Z935,Z935⟩,⟨(R u4 Z1834 4),Z5189,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z6804,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R Z7467 u64 64),(R u65 Z208 65)⟩,⟨Z1115,(R Z4757 u78 78),Z1115,Z1115⟩,⟨Z2040,(R Z5420 u91 91),Z2040,Z2040⟩,⟨Z2910,(R (R Z6929 u77 77) u111 111),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z427 65),Z4050,(R Z7642 u64 64),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z4867 u42 42) u78 78),Z1235,Z1235⟩,⟨Z2242,(R (R Z5671 u42 42) u102 102),Z2242,Z2242⟩,⟨(R u124 Z3097 124),Z7068,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z667,Z4245,(R (R Z7775 u31 31) u64 64),Z667⟩,⟨(R (R Z1547 u78 78) u96 96),Z5007,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2583,Z6471,Z2583,Z2583⟩,⟨Z3384,Z7191,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3674,(R (R (R Z7367 u31 31) u77 77) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4582 u42 42),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),Z5233,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),(R (R Z6839 u30 30) u31 31),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,Z3877,Z7495,Z281⟩,⟨Z1132,(R Z4780 u78 78),Z1132,Z1132⟩,⟨(R u57 Z2097 57),(R (R Z5469 u42 42) u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2936 121),Z6975,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z505,Z4102,Z7662,Z505⟩,⟨(R Z1313 u30 30),Z4904,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z5719,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3198,(R Z7094 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z730 u31 31),(R (R Z4322 u91 91) u102 102),Z7806,(R Z730 u31 31)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5049,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2635,Z6735,Z2635,Z2635⟩,⟨Z3441,(R Z7245 u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3726,(R (R Z7397 u64 64) u77 77),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),Z4690,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1947,Z5284,Z1947,Z1947⟩,⟨(R u53 Z2819 53),(R Z6875 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z332,(R Z3978 u78 78),(R (R Z7530 u30 30) u64 64),Z332⟩,⟨Z1169,(R (R Z4808 u78 78) u91 91),Z1169,Z1169⟩,⟨Z2177,(R Z5528 u102 102),Z2177,Z2177⟩,⟨(R u121 Z2978 121),(R Z7013 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4143 u102 102),(R (R Z7696 u30 30) u64 64),(R u4 Z551 4)⟩,⟨Z1339,Z4933,Z1339,Z1339⟩,⟨Z2418,(R Z5781 u42 42),Z2418,Z2418⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7132 u30 30),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R Z780 u48 48),Z4398,(R Z7834 u111 111),(R Z780 u48 48)⟩,⟨(R Z1736 u42 42),(R Z5091 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2673,Z6759,Z2673,Z2673⟩,⟨Z3501,Z7272,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3783,Z7438,(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R Z4735 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,Z5364,Z2001,Z2001⟩,⟨Z2869,(R Z6907 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z367 68),(R Z4015 u78 78),(R Z7585 u111 111),(R u68 Z367 68)⟩,⟨(R u32 Z1196 32),(R (R Z4843 u78 78) u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2210,Z5575,Z2210,Z2210⟩,⟨(R u121 Z3037 121),Z7042,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4182,(R (R (R Z7740 u30 30) u31 31) u64 64),(R u68 Z589 68)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z4964 u91 91),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u112 (R Z2501 u111 111) 112),Z5981,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3335,(R Z7164 u111 111),Z3335,Z3335⟩⟩,⟨⟨Z887,(R Z4489 u102 102),Z887,Z887⟩,⟨Z1797,(R Z5138 u42 42),Z1797,Z1797⟩,⟨Z2715,Z6779,Z2715,Z2715⟩,⟨Z3568,(R (R Z7297 u30 30) u77 77),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R (R Z7304 u77 77) u111 111),(R u1 Z9 1)⟩,⟨Z899,(R Z4498 u102 102),Z899,Z899⟩,⟨Z1814,(R Z5148 u42 42),Z1814,Z1814⟩,⟨(R u53 Z2725 53),(R Z6784 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3792,(R Z7448 u30 30),(R u68 Z173 68)⟩,⟨(R Z1097 u30 30),(R (R Z4741 u42 42) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2010,(R Z5378 u42 42),Z2010,Z2010⟩,⟨Z2891,Z6913,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),(R Z4031 u78 78),(R Z7597 u31 31),(R u68 Z378 68)⟩,⟨Z1212,(R (R Z4849 u42 42) u78 78),Z1212,Z1212⟩,⟨Z2223,Z5583,Z2223,Z2223⟩,⟨(R u124 Z3086 124),(R Z7055 u77 77),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z621 u45 45),Z4198,(R (R Z7751 u30 30) u111 111),(R Z621 u45 45)⟩,⟨Z1474,Z4974,Z1474,Z1474⟩,⟨(R u112 Z2506 112),(R Z6222 u111 111),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3352,(R (R Z7171 u64 64) u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3625,(R (R (R Z7353 u30 30) u31 31) u77 77),(R u65 Z28 65)⟩,⟨Z950,(R Z4553 u42 42),Z950,Z950⟩,⟨(R u68 Z1851 68),(R Z5208 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z6817 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z243,Z3833,(R Z7478 u64 64),Z243⟩,⟨Z1120,(R Z4766 u78 78),Z1120,Z1120⟩,⟨(R Z2055 u48 48),(R Z5429 u91 91),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2918 57),(R Z6937 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4062 u91 91),(R Z7647 u30 30),(R Z462 u42 42)⟩,⟨(R u121 Z1270 121),(R Z4875 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R Z5679 u102 102),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,⟨(R u124 Z3102 124),(R Z7073 u31 31),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z706,(R Z4274 u42 42),(R (R Z7788 u31 31) u111 111),Z706⟩,⟨Z1594,(R Z5015 u42 42),Z1594,Z1594⟩,⟨Z2601,(R Z6626 u64 64),Z2601,Z2601⟩,⟨Z3413,Z7200,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,(R Z7384 u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),Z4606,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5259,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2784 117),(R Z6850 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z306,Z3882,(R Z7503 u31 31),Z306⟩,⟨(R Z1154 u31 31),(R (R Z4789 u42 42) u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5479 u91 91),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2944 121),(R Z6989 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z518,Z4114,(R Z7675 u111 111),Z518⟩,⟨Z1325,(R Z4911 u42 42),Z1325,Z1325⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),Z5746,(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨(R Z3207 u125 125),Z7112,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R Z4350 u91 91),(R (R Z7816 u64 64) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1680,(R Z5058 u91 91),Z1680,Z1680⟩,⟨Z2648,Z6740,Z2648,Z2648⟩,⟨Z3462,(R Z7252 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3749,(R Z7414 u31 31),(R u4 Z157 4)⟩,⟨(R u53 Z1033 53),Z4702,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1979,Z5309,Z1979,Z1979⟩,⟨(R u117 Z2834 117),(R Z6883 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3988 u78 78),Z7546,(R u4 Z340 4)⟩,⟨Z1177,(R Z4815 u78 78),Z1177,Z1177⟩,⟨Z2185,Z5538,Z2185,Z2185⟩,⟨Z2999,(R Z7021 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),(R Z4150 u42 42),(R Z7711 u64 64),(R u4 Z561 4)⟩,⟨(R Z1364 u31 31),Z4941,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2425 u45 45) u48 48),Z5807,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨(R u112 Z3293 112),(R Z7139 u31 31),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u1 Z814 1),Z4413,(R (R Z7841 u64 64) u111 111),(R u1 Z814 1)⟩,⟨Z1762,(R Z5100 u91 91),Z1762,Z1762⟩,⟨(R u124 Z2694 124),(R Z6766 u77 77),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3530,(R Z7284 u111 111),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,(R (R Z7323 u31 31) u77 77),(R u1 Z14 1)⟩,⟨Z911,(R Z4510 u102 102),Z911,Z911⟩,⟨Z1818,(R Z5156 u42 42),Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z6790 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3799,(R (R Z7452 u30 30) u64 64),(R u1 Z180 1)⟩,⟨(R Z1102 u30 30),(R Z4747 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2024 u111 111),Z5386,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2901,(R Z6918 u77 77),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z389 1),(R Z4036 u78 78),(R Z7611 u64 64),(R u1 Z389 1)⟩,⟨Z1224,(R Z4857 u78 78),Z1224,Z1224⟩,⟨Z2235,(R Z5659 u102 102),Z2235,Z2235⟩,⟨(R u124 Z3090 124),(R (R Z7059 u31 31) u77 77),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z654,(R Z4214 u42 42),(R (R Z7760 u30 30) u111 111),Z654⟩,⟨(R (R Z1497 u77 77) u125 125),(R (R Z4992 u42 42) u102 102),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R (R Z7179 u31 31) u77 77),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R (R (R Z7359 u30 30) u77 77) u111 111),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z4567 u42 42),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5223 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),(R Z6826 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z251,Z3861,(R Z7483 u111 111),Z251⟩,⟨Z1124,(R Z4770 u78 78),Z1124,Z1124⟩,⟨(R u112 Z2064 112),(R (R Z5453 u91 91) u102 102),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2927 57),(R Z6945 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z476,(R Z4081 u42 42),(R (R Z7651 u30 30) u64 64),Z476⟩,⟨(R Z1282 u91 91),(R Z4893 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z5707 u102 102),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7079 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z712,Z4293,(R (R (R Z7795 u31 31) u64 64) u111 111),Z712⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5020 u42 42),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2608,(R Z6722 u31 31),Z2608,Z2608⟩,⟨Z3420,(R Z7224 u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R (R Z7389 u77 77) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),Z4673,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1933,(R Z5268 u42 42),Z1933,Z1933⟩,⟨Z2806,(R Z6862 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z317,Z3886,Z7510,Z317⟩,⟨Z1158,(R Z4797 u78 78),Z1158,Z1158⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5504 u91 91),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2953 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4122,(R Z7682 u111 111),(R Z540 u91 91)⟩,⟨Z1330,Z4920,Z1330,Z1330⟩,⟨Z2368,(R Z5756 u42 42),Z2368,Z2368⟩,⟨(R (R Z3233 u31 31) u64 64),Z7122,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R Z4362 u91 91),(R Z7820 u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R u65 Z1698 65),Z5071,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z6745 u111 111),Z2660,Z2660⟩,⟨Z3471,(R Z7259 u31 31),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3757,Z7427,(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z4714,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1986,(R Z5325 u91 91),Z1986,Z1986⟩,⟨(R u117 Z2844 117),(R Z6891 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3996 u78 78),Z7567,(R u4 Z347 4)⟩,⟨Z1181,(R Z4821 u78 78),Z1181,Z1181⟩,⟨Z2189,(R Z5546 u42 42),Z2189,Z2189⟩,⟨(R u57 Z3013 57),(R Z7028 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4167,(R (R Z7731 u64 64) u111 111),(R u68 Z574 68)⟩,⟨(R u32 Z1399 32),Z4950,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u112 Z2494 112),Z5813,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u124 Z3301 124),Z7147,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4473 u42 42) u102 102),(R (R Z7847 u64 64) u111 111),(R u65 Z851 65)⟩,⟨Z1770,Z5110,Z1770,Z1770⟩,⟨(R u124 Z2700 124),(R (R Z6770 u31 31) u77 77),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3536,(R Z7290 u111 111),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7337 u77 77),(R u1 Z18 1)⟩,⟨Z917,Z4520,Z917,Z917⟩,⟨(R u4 Z1828 4),Z5183,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R Z6796 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3806,(R (R Z7458 u31 31) u111 111),(R u1 Z192 1)⟩,⟨Z1110,(R (R Z4753 u78 78) u91 91),Z1110,Z1110⟩,⟨(R Z2029 u111 111),Z5410,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2907,(R Z6924 u77 77),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z415 65),(R Z4046 u78 78),(R Z7633 u30 30),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R (R Z4863 u42 42) u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2239,(R (R Z5667 u42 42) u102 102),Z2239,Z2239⟩,⟨(R u124 Z3094 124),(R (R Z7065 u77 77) u111 111),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z661,Z4234,(R (R (R Z7767 u30 30) u64 64) u111 111),Z661⟩,⟨Z1533,(R Z5001 u102 102),Z1533,Z1533⟩,⟨Z2576,(R Z6453 u30 30),Z2576,Z2576⟩,⟨Z3376,(R Z7186 u77 77),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,(R (R Z7364 u31 31) u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4574 u42 42),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z5229,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z6833,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z277 u102 102),Z3874,(R Z7488 u64 64),(R Z277 u102 102)⟩,⟨Z1128,(R Z4775 u78 78),Z1128,Z1128⟩,⟨(R u112 Z2076 112),(R Z5462 u91 91),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2932 121),(R Z6968 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4097,(R (R Z7657 u31 31) u111 111),(R Z491 u78 78)⟩,⟨Z1308,(R Z4899 u78 78),Z1308,Z1308⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z5713 u42 42),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7087,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z720,Z4306,(R Z7802 u64 64),Z720⟩,⟨(R u32 Z1623 32),Z5043,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2613,Z6731,Z2613,Z2613⟩,⟨Z3427,(R Z7235 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3719,(R (R Z7394 u64 64) u77 77),(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),Z4679,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,(R Z5276 u42 42),Z1942,Z1942⟩,⟨(R u53 Z2810 53),(R Z6871 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z328,(R Z3974 u78 78),(R Z7521 u64 64),Z328⟩,⟨Z1163,(R (R Z4802 u78 78) u91 91),Z1163,Z1163⟩,⟨Z2173,(R Z5523 u102 102),Z2173,Z2173⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7008 u31 31) u64 64),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R Z545 u91 91),Z4134,(R (R Z7688 u30 30) u31 31),(R Z545 u91 91)⟩,⟨Z1336,(R Z4925 u102 102),Z1336,Z1336⟩,⟨(R u112 (R u109 Z2377 109) 112),(R Z5775 u42 42),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3246,(R Z7127 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u32 Z766 32),(R Z4374 u102 102),(R Z7827 u111 111),(R u32 Z766 32)⟩,⟨Z1724,Z5084,Z1724,Z1724⟩,⟨Z2666,(R Z6755 u31 31),Z2666,Z2666⟩,⟨Z3493,(R (R Z7264 u31 31) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3778,(R Z7433 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),Z4732,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1995,(R (R Z5353 u42 42) u102 102),Z1995,Z1995⟩,⟨(R u117 Z2848 117),(R Z6901 u77 77),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4010 u42 42) u78 78),Z7576,(R u68 Z361 68)⟩,⟨(R u32 Z1187 32),(R (R Z4838 u78 78) u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2198,Z5554,Z2198,Z2198⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7035 u64 64) u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4174,(R (R Z7736 u30 30) u31 31),(R u68 Z583 68)⟩,⟨(R u124 Z1436 124),(R Z4955 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 Z2498 112),Z5868,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3319,(R Z7160 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z879,(R Z4477 u102 102),Z879,Z879⟩,⟨Z1789,(R Z5134 u102 102),Z1789,Z1789⟩,⟨(R u124 Z2707 124),(R (R Z6776 u77 77) u111 111),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3550,(R Z7294 u77 77),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R Z7344 u31 31) u77 77),(R u65 Z23 65)⟩,⟨Z938,Z4538,Z938,Z938⟩,⟨(R u4 Z1836 4),Z5192,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z6805 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3828,(R Z7471 u111 111),(R u65 Z213 65)⟩,⟨Z1116,(R (R Z4758 u42 42) u78 78),Z1116,Z1116⟩,⟨Z2042,(R Z5422 u91 91),Z2042,Z2042⟩,⟨Z2911,(R Z6930 u77 77),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z428 65),Z4052,(R (R Z7643 u30 30) u31 31),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z4870 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5674 u102 102),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u124 Z3098 124),Z7069,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z670,Z4246,(R (R Z7779 u31 31) u111 111),Z670⟩,⟨(R (R Z1549 u78 78) u96 96),Z5008,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2585,(R Z6481 u111 111),Z2585,Z2585⟩,⟨Z3385,(R Z7193 u31 31),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,(R (R (R Z7369 u31 31) u64 64) u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4585 u42 42),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1877 53),Z5234,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2763 53),(R Z6843 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z290,Z3878,Z7499,Z290⟩,⟨Z1135,(R Z4782 u78 78),Z1135,Z1135⟩,⟨(R u121 Z2112 121),(R (R Z5471 u42 42) u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2937 121),Z6976,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z512,Z4104,(R Z7666 u64 64),Z512⟩,⟨Z1315,Z4905,Z1315,Z1315⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5720,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3200,Z7095,Z3200,Z3200⟩⟩,⟨⟨Z736,(R (R Z4330 u42 42) u91 91),(R Z7807 u64 64),Z736⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5050,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2639,Z6736,Z2639,Z2639⟩,⟨Z3443,(R Z7247 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3727,Z7409,(R u4 Z153 4)⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨Z1948,Z5301,Z1948,Z1948⟩,⟨(R u53 Z2820 53),(R Z6877 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z333,(R Z3980 u78 78),(R Z7533 u31 31),Z333⟩,⟨Z1172,(R (R Z4809 u78 78) u91 91),Z1172,Z1172⟩,⟨Z2180,(R Z5530 u102 102),Z2180,Z2180⟩,⟨(R u121 Z2979 121),(R Z7015 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4144 u102 102),(R Z7699 u31 31),(R u4 Z554 4)⟩,⟨Z1340,Z4935,Z1340,Z1340⟩,⟨Z2419,(R Z5782 u42 42),Z2419,Z2419⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7133 u30 30),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u112 Z791 112),Z4402,Z7835,(R u112 Z791 112)⟩,⟨(R Z1738 u42 42),(R (R Z5092 u42 42) u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2690 u60 60),Z6760,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3503,(R Z7275 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3784,Z7439,(R u68 Z169 68)⟩,⟨Z1076,(R (R Z4736 u78 78) u91 91),Z1076,Z1076⟩,⟨Z2003,Z5369,Z2003,Z2003⟩,⟨Z2878,(R Z6908 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z371 68),(R Z4026 u78 78),Z7586,(R u68 Z371 68)⟩,⟨(R u32 Z1197 32),(R (R Z4844 u78 78) u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2212,Z5577,Z2212,Z2212⟩,⟨(R u121 Z3039 121),Z7048,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4185,(R Z7743 u30 30),(R u68 Z590 68)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z4965 u91 91),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z5983,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3337,Z7165,Z3337,Z3337⟩⟩,⟨⟨Z888,(R Z4490 u102 102),Z888,Z888⟩,⟨Z1799,Z5139,Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z6780,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3570,(R (R Z7298 u31 31) u77 77),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35751 ok35751)
