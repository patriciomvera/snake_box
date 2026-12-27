import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s26343 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 88521290481808) (lf 1035940072535146572) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 7674737324360576057356) (lf 1613893) (lf 1613893)) (lf 16175194343)) (node (node (lf 1646745) (lf 17046683655) (lf 1646745) (lf 1646745)) (node (lf 11745452195) (lf 1022405085873045518) (lf 11745452195) (lf 11745452195)) (node (lf 15906513101) (lf 7231817313704694988822) (lf 15906513101) (lf 15906513101)) (lf 8121131061)) (node (node (lf 1543675923) (lf 8855473077860397006892) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 1022420480512458788) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108003719927611542) (lf 8560081973902582349860) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3383707)) (node (node (lf 14698111115) (lf 8855401027962940342330) (lf 14698111115) (lf 14698111115)) (node (lf 12416622761) (lf 6493893502061884063756) (lf 12416622761) (lf 12416622761)) (lf 66527500755045) (lf 3244349))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 131949449314388) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503794375) (lf 6125039686479826386958) (lf 15503794375) (lf 15503794375)) (lf 132507192074417)) (node (node (lf 7453250302387237781643) (lf 1144046255204073479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1022408384810631188) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966939791) (lf 7674701301061115166742) (lf 14966939791) (lf 14966939791)) (lf 2089207)) (node (node (lf 10182981044251920580612) (lf 918829989548884014) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550824099) (lf 1044959919260631078) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449651839000) (lf 8560118009296671146032) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3260687)) (node (node (lf 1319053) (lf 786516) (lf 1319053) (lf 1319053)) (node (lf 9224227824150620029098) (lf 8559955859918876213260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 131957033337000) (lf 3457357))) (node (node (node (lf 122887) (lf 11677319175) (lf 122887) (lf 122887)) (node (lf 15503581351) (lf 139646433427552) (lf 15503581351) (lf 15503581351)) (node (lf 860233) (lf 1153025967741452302) (lf 860233) (lf 860233)) (lf 9445818464107209818288)) (node (node (lf 9961376916589078724614) (lf 126454441230366) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1433647) (lf 1022425977131155478) (lf 1433647) (lf 1433647)) (node (lf 12396716465226405969936) (lf 999903581216161818) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 14020088513050675347516)) (node (node (lf 7895918115861830975622) (lf 117659824472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 140752723574840) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610245099679) (lf 999913478834225208) (lf 122610245099679) (lf 122610245099679)) (lf 3244315)) (node (node (lf 34636696838159) (lf 126458467762266) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100906021045) (lf 6789140486433576091660) (lf 139100906021045) (lf 139100906021045)) (lf 1941675) (lf 3539291))) (node (node (node (lf 335897) (lf 688135) (lf 335897) (lf 335897)) (node (lf 15637749927) (lf 1022413881831981068) (lf 15637749927) (lf 15637749927)) (node (lf 1794251) (lf 8560009907512451268628) (lf 1794251) (lf 1794251)) (lf 2007267)) (node (node (lf 5435957261) (lf 7527082324569524437036) (lf 5435957261) (lf 5435957261)) (node (lf 105015105872015) (lf 140754333941786) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569875) (lf 7231970441589584003104) (lf 14698569875) (lf 14698569875)) (lf 141304358887615)) (node (node (lf 12416393365) (lf 98964100382772) (lf 12416393365) (lf 12416393365)) (node (lf 12819161239) (lf 1022431477910601798) (lf 12819161239) (lf 12819161239)) (node (lf 107598678076773038304280644) (lf 1153049060707205182) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457327)) (node (node (lf 122606218043535) (lf 15436021862) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 7010591487311040937996) (lf 17114325179) (lf 17114325179)) (lf 7315693613) (lf 3359083)))) (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 117654187327572) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1153002877996924942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17114718439)) (node (node (lf 1006739467) (lf 8053751815) (lf 1006739467) (lf 1006739467)) (node (lf 12550758539) (lf 1022418280012775438) (lf 12550758539) (lf 12550758539)) (node (lf 15906480269) (lf 7231844335302459260950) (lf 15906480269) (lf 15906480269)) (lf 7852564565)) (node (node (lf 10134659219) (lf 102266258800686) (lf 10134659219) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 1022431475628900388) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120885333) (lf 7010609514903689986084) (lf 8120885333) (lf 8120885333)) (lf 3260681)) (node (node (lf 8043618172539877081226) (lf 13690896460) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638710399003) (lf 7674485122781442850828) (lf 34638710399003) (lf 34638710399003)) (lf 62129454243881) (lf 3547567))) (node (node (node (lf 1597587) (lf 8926461959) (lf 1597587) (lf 1597587)) (node (lf 810740302977712260) (lf 1035945568885309526) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15503909063) (lf 7674566188674247294990) (lf 15503909063) (lf 15503909063)) (lf 132507057856721)) (node (node (lf 9887797105876965343236) (lf 6862999530218191224862) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915728511117) (lf 1022421578950361108) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978771065159878) (lf 999907978994302998) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 8121032761)) (node (node (lf 12147957909) (lf 95665565368366) (lf 12147957909) (lf 12147957909)) (node (lf 33538930286613) (lf 1022424879364341808) (lf 33538930286613) (lf 33538930286613)) (node (lf 1558312547386998810) (lf 1153025970023153712) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3227925)) (node (node (lf 1548429) (lf 983124) (lf 1548429) (lf 1548429)) (node (lf 9224227823600260169882) (lf 6789077436038792790028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 909411) (lf 3342673))) (node (node (node (lf 1171591) (lf 95665565057031) (lf 1171591) (lf 1171591)) (node (lf 3288670247) (lf 138546787582052) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 1044957168870948878) (lf 14027399365) (lf 14027399365)) (lf 958547)) (node (node (lf 96217938911371) (lf 963857187447930910) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637770711055) (lf 1044959918186889238) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948497) (lf 1153035864151556122) (lf 16174948497) (lf 16174948497)) (lf 17249050869)) (node (node (lf 3825410071) (lf 126455917625396) (lf 3825410071) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 1044959920737026108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038111) (lf 1153029269363392572) (lf 14967038111) (lf 14967038111)) (lf 3277089)) (node (node (lf 88521357582479) (lf 139652607492186) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685058221) (lf 6789149493632830849036) (lf 12685058221) (lf 12685058221)) (lf 1958059) (lf 3473761))) (node (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (node (lf 12416589993) (lf 1022421578413490188) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 1153018271562596372) (lf 1679437) (lf 1679437)) (lf 2023635)) (node (node (lf 9731956877) (lf 119858310889516) (lf 9731956877) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 1022418281220735008) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308434414017740820) (lf 1153024869437767712) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9445881521099733975230)) (node (node (lf 50031738740763) (lf 112162668904506) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096216887446) (lf 124809469624400) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 108203214782563847118798886) (lf 140753059430504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260721)) (node (node (lf 8191210140627843104918) (lf 139654083887216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 8560117989505461846028) (lf 17114325167) (lf 17114325167)) (lf 16980517101) (lf 3375473)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1080983764853276756) (lf 1351717) (lf 1351717)) (node (lf 109964384813188) (lf 7010438366023221690382) (lf 109964384813188) (lf 109964384813188)) (lf 17114718383)) (node (node (lf 10403029131) (lf 6711672839) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 1022425976594284558) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415695) (lf 999889287296352278) (lf 14027415695) (lf 14027415695)) (lf 16913440948)) (node (node (lf 10403111059) (lf 11677630510) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1022413883576811558) (lf 3959857203) (lf 3959857203)) (node (lf 6510256201) (lf 8560081975002093977638) (lf 6510256201) (lf 6510256201)) (lf 3195149)) (node (node (lf 10403094669) (lf 13691027532) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550600218) (lf 6493920523659648335884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 108807751488355205353373736) (lf 3342661))) (node (node (node (lf 172037) (lf 11543830572) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 1135024762164019286) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436416071) (lf 1153012773601722382) (lf 5436416071) (lf 5436416071)) (lf 132507057660081)) (node (node (lf 11610988683) (lf 837756397747126302) (lf 11610988683) (lf 11610988683)) (node (lf 130303739076749) (lf 140752723279892) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065127054) (lf 6936696432321592819738) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1007707)) (node (node (lf 84023517438318590189256710) (lf 1035923579860729902) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025196665124454420) (lf 140752723509296) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569883) (lf 1153035865627951152) (lf 14698569883) (lf 14698569883)) (lf 3162391)) (node (node (lf 18144022454287) (lf 14362083414) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860077) (lf 999881590043754508) (lf 68723570860077) (lf 68723570860077)) (lf 811083) (lf 3211609))) (node (node (node (lf 57349) (lf 98962757812231) (lf 57349) (lf 57349)) (node (lf 3825541157) (lf 1022398488668962828) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 999881590580625428) (lf 1663051) (lf 1663051)) (lf 974899)) (node (node (lf 6420178585566483398790) (lf 963857188387471390) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 1022413882771505178) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1153011675298037792) (lf 1728595) (lf 1728595)) (lf 9445872513900345131196)) (node (node (lf 204821) (lf 98962489638964) (lf 204821) (lf 204821)) (node (lf 12416606359) (lf 1022431477373730878) (lf 12416606359) (lf 12416606359)) (node (lf 6510223393) (lf 1153035866433257532) (lf 6510223393) (lf 6510223393)) (lf 3260709)) (node (node (lf 122606352326799) (lf 983136) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135011022429913260) (lf 6789194529629104635916) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1663147) (lf 3424613))) (node (node (node (lf 1187973) (lf 15435874311) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 1022431474018287628) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 999903580813508628) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1859795)) (node (node (lf 10805715085) (lf 11543707692) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1022425977802244128) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 999906880153747488) (lf 122609976631447) (lf 122609976631447)) (lf 17249059068)) (node (node (lf 10404369013426299748362) (lf 12483035194) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1107989974287171734) (lf 17181728990) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 128108608413863) (lf 3227961)) (node (node (lf 53328528793617) (lf 963882476215369804) (lf 53328528793617) (lf 53328528793617)) (node (lf 1597507) (lf 7305757406889440149516) (lf 1597507) (lf 1597507)) (lf 16980484269) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 131948912345172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664485213765386246) (lf 5903651735997144842254) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 13577312605488510992464)) (node (node (lf 11476787339) (lf 131948912345095) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 140754333843470) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966988943) (lf 999900282412793878) (lf 14966988943) (lf 14966988943)) (lf 8523800679)) (node (node (lf 14161240211) (lf 131953073193006) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1022424878693253158) (lf 12148170899) (lf 12148170899)) (node (lf 8120967193) (lf 1153024869840420902) (lf 8120967193) (lf 8120967193)) (lf 3326221)) (node (node (lf 1548443) (lf 138552156323916) (lf 1548443) (lf 1548443)) (node (lf 103916399648939) (lf 7231790286609372577804) (lf 103916399648939) (lf 103916399648939)) (lf 131957033582760) (lf 3260743))) (node (node (node (lf 1220741) (lf 1080958476085460999) (lf 1220741) (lf 1220741)) (node (lf 11745435815) (lf 1135026961187274842) (lf 11745435815) (lf 11745435815)) (node (lf 598085) (lf 999902480899211278) (lf 598085) (lf 598085)) (lf 141303419117745)) (node (node (lf 13758734477) (lf 117658348077086) (lf 13758734477) (lf 13758734477)) (node (lf 8707655931444491223180) (lf 1022408384944848918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 1153009475872096282) (lf 53331750395921) (lf 53331750395921)) (lf 2056411)) (node (node (lf 14429659287) (lf 102266661453876) (lf 14429659287) (lf 14429659287)) (node (lf 134702859493557) (lf 1022425979412856888) (lf 134702859493557) (lf 134702859493557)) (node (lf 2072781) (lf 7010609525898806263864) (lf 2072781) (lf 2072781)) (lf 3293463)) (node (node (lf 34636831121423) (lf 138552827412566) (lf 34636831121423) (lf 34636831121423)) (node (lf 11658900734477227950124) (lf 1153006176397639692) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 1958125) (lf 3391835))) (node (node (node (lf 598023) (lf 1080966172666970119) (lf 598023) (lf 598023)) (node (lf 7046897705) (lf 1022401787203895308) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 6051252713483388846100) (lf 1679563) (lf 1679563)) (lf 679987)) (node (node (lf 3288473615) (lf 1035914783767707678) (lf 3288473615) (lf 3288473615)) (node (lf 131404458762415) (lf 1022431474957811738) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 1153018272367902752) (lf 14698602707) (lf 14698602707)) (lf 1720444884832141374)) (node (node (lf 10268893333) (lf 963869284357554228) (lf 10268893333) (lf 10268893333)) (node (lf 12416508055) (lf 1022431477776384068) (lf 12416508055) (lf 12416508055)) (node (lf 1892579) (lf 999913479236878398) (lf 1892579) (lf 1892579)) (lf 3227943)) (node (node (lf 105014032031887) (lf 16107044964) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 7674638245168773726220) (lf 69823216705567) (lf 69823216705567)) (lf 7584194637) (lf 3359079))) (node (node (node (lf 1253521) (lf 1089656) (lf 1253521) (lf 1253521)) (node (lf 11745468587) (lf 140752723214348) (lf 11745468587) (lf 11745468587)) (node (lf 13758980237) (lf 1153035863748902932) (lf 13758980237) (lf 13758980237)) (lf 2007157)) (node (node (lf 14027071633) (lf 94566053740588) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 140752723378208) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804116066455) (lf 1044957170078908448) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 14698143899) (lf 139650460008506) (lf 14698143899) (lf 14698143899)) (node (lf 66524279119897) (lf 5534662810227242549260) (lf 66524279119897) (lf 66524279119897)) (lf 9076870068535266394278) (lf 3391803)) (node (node (lf 10625756950164884619280) (lf 1035940071327170636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 7674701295563557027852) (lf 14161584323) (lf 14161584323)) (lf 8523751535) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1080976068808933452) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1153035863212032012) (lf 55531042054213) (lf 55531042054213)) (lf 17114734831)) (node (node (lf 1646761) (lf 112156897542151) (lf 1646761) (lf 1646761)) (node (lf 12550791339) (lf 1022407284896333838) (lf 12550791339) (lf 12550791339)) (node (lf 14027432077) (lf 999883789738131478) (lf 14027432077) (lf 14027432077)) (lf 8389566565)) (node (node (lf 1812111379) (lf 1035922480349102124) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1022421580024102948) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553853078) (lf 1153018272636338212) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178761)) (node (node (lf 14698373275) (lf 963872582892437562) (lf 14698373275) (lf 14698373275)) (node (lf 12416622745) (lf 6789041407241773760524) (lf 12416622745) (lf 12416622745)) (lf 57731273498697) (lf 3277117))) (node (node (node (lf 1335435) (lf 8926167047) (lf 1335435) (lf 1335435)) (node (lf 99517413531813) (lf 139646433427540) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 6936696425724523053070) (lf 127008023060679) (lf 127008023060679)) (lf 141303419363537)) (node (node (lf 1155085) (lf 94568603549726) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 1022413882368851988) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966907023) (lf 999903580947726358) (lf 14966907023) (lf 14966907023)) (lf 16577781975)) (node (node (lf 83418980840614172431630340) (lf 963865983540953134) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 140752723427366) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 1153022671488221232) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 1548449) (lf 819284) (lf 1548449) (lf 1548449)) (node (lf 9224227824150620029082) (lf 1153002877862707212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 909421) (lf 3490125))) (node (node (node (lf 188423) (lf 11678048302) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 126451891093604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 1153029266276384782) (lf 13490512069) (lf 13490512069)) (lf 9445818464106941382832)) (node (node (lf 9961448974183116652550) (lf 10604183582) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637904994343) (lf 1022431474689376278) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716473473078722576) (lf 1153025968546758682) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1711436586065756220)) (node (node (lf 1253401) (lf 119858847760436) (lf 1253401) (lf 1253401)) (node (lf 6936804533563976614036) (lf 1022424880169648188) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17114587355) (lf 1153035866164822072) (lf 17114587355) (lf 17114587355)) (lf 3178785)) (node (node (lf 88521357615247) (lf 131956025983066) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107373) (lf 6936714439023520940044) (lf 12685107373) (lf 12685107373)) (lf 1958115) (lf 3318163))) (node (node (node (lf 598041) (lf 1106004) (lf 598041) (lf 598041)) (node (lf 11879653541) (lf 1022418279878557708) (lf 11879653541) (lf 11879653541)) (node (lf 1663115) (lf 1153009475469443092) (lf 1663115) (lf 1663115)) (lf 2007251)) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (node (lf 131404458745999) (lf 1022407286104293408) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380672499858) (lf 7305757417884556427296) (lf 981902380672499858) (lf 981902380672499858)) (lf 141304358756543)) (node (node (lf 12416458905) (lf 8855473082258443518004) (lf 12416458905) (lf 12416458905)) (node (lf 16577454247) (lf 124809469542470) (lf 16577454247) (lf 16577454247)) (node (lf 107598678076773038304280612) (lf 140752388128836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178801)) (node (node (lf 122608365592727) (lf 139653412798566) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200551866543) (lf 7231952416195958210572) (lf 140200551866543) (lf 140200551866543)) (lf 8389501005) (lf 3391851)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 117655797940308) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 5682272792713718054926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1958119)) (node (node (lf 1812045835) (lf 117654187327495) (lf 1812045835) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 1022420479036063758) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 7674566193072293806102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852564533)) (node (node (lf 10403094675) (lf 8855274920576303972398) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 124809469263908) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510272585) (lf 1153024869706203172) (lf 6510272585) (lf 6510272585)) (lf 3293449)) (node (node (lf 10805797013) (lf 117661435084876) (lf 10805797013) (lf 10805797013)) (node (lf 33539064487963) (lf 999877191997177868) (lf 33539064487963) (lf 33539064487963)) (lf 66528037642341) (lf 3195205))) (node (node (node (lf 1597603) (lf 10603446277) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 117655798054998) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486466154191170060422) (lf 1153009475066789902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507057856689)) (node (node (lf 81000834017446539126980612) (lf 98966650126366) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 1022424877485293588) (lf 130304812916909) (lf 130304812916909)) (node (lf 999913480043151502) (lf 999913476552523798) (lf 999913480043151502) (lf 999913480043151502)) (lf 13872496543863466164280)) (node (node (lf 810731505810817156) (lf 963865985822670894) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 1022425978875985968) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388194831515674) (lf 1153029268558086192) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277077)) (node (node (lf 846764701211852940) (lf 16912449620) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548349) (lf 6936651388628737638412) (lf 1548349) (lf 1548349)) (lf 1007727) (lf 3375445))) (node (node (node (lf 1237127) (lf 12080021511) (lf 1237127) (lf 1237127)) (node (lf 3825541159) (lf 1135033558257041510) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 140752387686414) (lf 15638012101) (lf 15638012101)) (lf 958515)) (node (node (lf 10671480971) (lf 86867861733406) (lf 10671480971) (lf 10671480971)) (node (lf 91277957943850287122169870) (lf 1022405086678351898) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579145) (lf 140752387784730) (lf 132505178579145) (lf 132505178579145)) (lf 17249050861)) (node (node (lf 204823) (lf 12080578612) (lf 204823) (lf 204823)) (node (lf 9002857884217955877012) (lf 140752723607612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202699579551) (lf 1153030368875036732) (lf 140202699579551) (lf 140202699579551)) (lf 3293473)) (node (node (lf 105014166282391) (lf 819296) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100905971885) (lf 6936723446222775697420) (lf 139100905971885) (lf 139100905971885)) (lf 1859787) (lf 3490145))) (node (node (node (lf 1253511) (lf 14630469639) (lf 1253511) (lf 1253511)) (node (lf 15637815465) (lf 1130507969470382092) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 7010591491709087449108) (lf 44535388872717) (lf 44535388872717)) (lf 2023603)) (node (node (lf 10805715087) (lf 11543511084) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 1022420480244023328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 999903581618815008) (lf 1761367) (lf 1761367)) (lf 9408965512754617893054)) (node (node (lf 50031738707979) (lf 12482936890) (lf 50031738707979) (lf 50031738707979)) (node (lf 1107989974287270054) (lf 1044959922079203408) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 108202919607636519910162470) (lf 3309873)) (node (node (lf 8191210140627843072142) (lf 16912449656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 1153022669072302092) (lf 17114325151) (lf 17114325151)) (lf 16175177933) (lf 3408241)))) (node (node (node (node (lf 548875) (lf 3539325) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 6711672916) (lf 55528894308389) (lf 55528894308389)) (node (lf 112163408068740) (lf 7231799294908138962958) (lf 112163408068740) (lf 112163408068740)) (lf 1958063)) (node (node (lf 11476770955) (lf 126450683084807) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350157) (lf 1022431474152505358) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966988999) (lf 999890386807996438) (lf 14966988999) (lf 14966988999)) (lf 2023543)) (node (node (lf 12013723795) (lf 117659421818926) (lf 12013723795) (lf 12013723795)) (node (lf 1482931) (lf 1022418281623388198) (lf 1482931) (lf 1482931)) (node (lf 8120967253) (lf 1153018272770555942) (lf 8120967253) (lf 8120967253)) (lf 3244301)) (node (node (lf 1269909) (lf 126457528238156) (lf 1269909) (lf 1269909)) (node (lf 94905178115550791936065562) (lf 6789068428839538032652) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132506789404873) (lf 3162439))) (node (node (node (lf 303109) (lf 918828887084204039) (lf 303109) (lf 303109)) (node (lf 10846892702916925472774) (lf 1144031961552978006) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 598087) (lf 999895883829346318) (lf 598087) (lf 598087)) (lf 141303419314385)) (node (node (lf 13758472331) (lf 837756398820868126) (lf 13758472331) (lf 13758472331)) (node (lf 130304812884109) (lf 1022401787874983958) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978770662473870) (lf 7010483408616565243930) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1007675)) (node (node (lf 10256777027746147745798) (lf 9298194936729743179822) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 140754334122032) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 1044957171152650288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211543)) (node (node (lf 34636831121435) (lf 126458199326806) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 8559964867118130970636) (lf 68723570810925) (lf 68723570810925)) (lf 811051) (lf 3227993))) (node (node (node (lf 139271) (lf 1035926877187244039) (lf 139271) (lf 139271)) (node (lf 7046766629) (lf 1130484879725854732) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1153003977911222292) (lf 6107537483) (lf 6107537483)) (lf 1007667)) (node (node (lf 1187857) (lf 963857189729648670) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 1022420479841370138) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 6789149504627947126816) (lf 5839167571) (lf 5839167571)) (lf 2089087)) (node (node (lf 3825475609) (lf 98962758074420) (lf 3825475609) (lf 3825475609)) (node (lf 12819308711) (lf 124809469476926) (lf 12819308711) (lf 12819308711)) (node (lf 193520556703776) (lf 140752388063292) (lf 193520556703776) (lf 193520556703776)) (lf 3309861)) (node (node (lf 122608365609119) (lf 16912449632) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 6936768482219049484300) (lf 1564735) (lf 1564735)) (lf 9224444023323630321834) (lf 3457381))) (node (node (node (lf 1253509) (lf 15436144742) (lf 1253509) (lf 1253509)) (node (lf 3154485291) (lf 124809469067276) (lf 3154485291) (lf 3154485291)) (node (lf 12249124496039062568972) (lf 1153025968144105492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1859763)) (node (node (lf 11879456909) (lf 138550008840236) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688749) (lf 1022431475360464928) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 1153029267484344352) (lf 118211661586583) (lf 118211661586583)) (lf 141304291885296)) (node (node (lf 10671579283) (lf 126456320278586) (lf 10671579283) (lf 10671579283)) (node (lf 1107989973884518550) (lf 17181925598) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 131407143297191) (lf 3277113)) (node (node (lf 1297054836638023696) (lf 112158239785036) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4765294659) (lf 7674692288364302270476) (lf 4765294659) (lf 4765294659)) (lf 15906480301) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 8053882964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 7010456380421731205134) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13577312605488510992432)) (node (node (lf 13624270987) (lf 8053882887) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 1022401787740766228) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730767) (lf 1153022669743390742) (lf 16040730767) (lf 16040730767)) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 11677925422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 1022425978204897318) (lf 1532083) (lf 1532083)) (node (lf 12691792315561036808216) (lf 1153029267886997542) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3162383)) (node (node (lf 10805747853) (lf 139651667968076) (lf 10805747853) (lf 10805747853)) (node (lf 105015911276699) (lf 7305577262904345001996) (lf 105015911276699) (lf 105015911276699)) (lf 1080992019110232232) (lf 3293511))) (node (node (node (lf 1351813) (lf 94566053412871) (lf 1351813) (lf 1351813)) (node (lf 15503532199) (lf 126450683117664) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 1153024868229808142) (lf 7047028805) (lf 7047028805)) (lf 9445818464107210014928)) (node (node (lf 7527046280383705464964) (lf 119857371365406) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 1022413882503069718) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 1153018271965249562) (lf 62127843418129) (lf 62127843418129)) (lf 2056379)) (node (node (lf 10671546515) (lf 7896044232040197341236) (lf 10671546515) (lf 10671546515)) (node (lf 101716973625493) (lf 1022431476971077688) (lf 101716973625493) (lf 101716973625493)) (node (lf 16913219788) (lf 1153024871048380472) (lf 16913219788) (lf 16913219788)) (lf 3326231)) (node (node (lf 17044242358287) (lf 139652339056726) (lf 17044242358287) (lf 17044242358287)) (node (lf 1423205656064065580) (lf 7674566187574735667212) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 1941731) (lf 3440987))) (node (node (node (lf 204817) (lf 13691314252) (lf 204817) (lf 204817)) (node (lf 11342766245) (lf 1022405085738827788) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 6789122476433113088020) (lf 13758980291) (lf 13758980291)) (lf 111830139851395718072385586)) (node (node (lf 5435957263) (lf 1080950780041494558) (lf 5435957263) (lf 5435957263)) (node (lf 131403519221903) (lf 124809469181978) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 999900283083882528) (lf 14430134467) (lf 14430134467)) (lf 1720444884832075838)) (node (node (lf 10805780631) (lf 9371909858729212428340) (lf 10805780631) (lf 10805780631)) (node (lf 16577405079) (lf 124809469526084) (lf 16577405079) (lf 16577405079)) (node (lf 1859779) (lf 1153035866567475262) (lf 1859779) (lf 1859779)) (lf 3309863)) (node (node (lf 122606218076303) (lf 983140) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216607263) (lf 999895883695128588) (lf 69823216607263) (lf 69823216607263)) (lf 7584194605) (lf 3408231))) (node (node (node (lf 1384593) (lf 983047) (lf 1384593) (lf 1384593)) (node (lf 11611234467) (lf 1022398488803180558) (lf 11611234467) (lf 11611234467)) (node (lf 14027432133) (lf 140752387735572) (lf 14027432133) (lf 14027432133)) (lf 8389599349)) (node (node (lf 14027202705) (lf 963864886311043116) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 1022408385884373028) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568553951430) (lf 140752387833888) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227907)) (node (node (lf 12550627475) (lf 918836586618650682) (lf 12550627475) (lf 12550627475)) (node (lf 1405154423310975000) (lf 5903597691702104670220) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 9076870067985174806694) (lf 3473723)) (node (node (lf 1297089471455625232) (lf 1080976068271964236) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161600707) (lf 999903580276637708) (lf 14161600707) (lf 14161600707)) (lf 7584210991) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1135019264605880396) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 140752387670028) (lf 55531042086981) (lf 55531042086981)) (lf 1974511)) (node (node (lf 7379454317793767374980) (lf 1080976068271767559) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 1022408384407977998) (lf 11745452171) (lf 11745452171)) (node (lf 15906480325) (lf 1153006177068728342) (lf 15906480325) (lf 15906480325)) (lf 8389566549)) (node (node (lf 5570207763) (lf 98967723868206) (lf 5570207763) (lf 5570207763)) (node (lf 797232803100295312) (lf 1022424878559035428) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798001593970114710) (lf 7010591500505180471332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529)) (node (node (lf 102815008776339) (lf 981886981401952314) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716906541208) (lf 6936615359831718608908) (lf 101716906541208) (lf 101716906541208)) (lf 57731273498665) (lf 3309885))) (node (node (node (lf 1597579) (lf 117656670355463) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 981902374564741206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430036163) (lf 7010483402019495477262) (lf 14430036163) (lf 14430036163)) (lf 141303419363505)) (node (node (lf 42334217707533) (lf 95668115193886) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 1022418280415428628) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040648847) (lf 1153025968278323222) (lf 16040648847) (lf 16040648847)) (lf 2023655)) (node (node (lf 10182981059645284720644) (lf 981880382318870574) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1482805) (lf 1022418282294476848) (lf 1482805) (lf 1482805)) (node (lf 1558312547387064394) (lf 1153024870511509552) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3178773)) (node (node (lf 1220749) (lf 15435874388) (lf 1220749) (lf 1220749)) (node (lf 9224227824150619963546) (lf 6124994649384040972300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 893003) (lf 3211601))) (node (node (node (lf 319495) (lf 963865986829303854) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 1135033558256894052) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1153030365788028942) (lf 14027399367) (lf 14027399367)) (lf 9445818463007429755056)) (node (node (lf 9961448981879765196806) (lf 138549069316126) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 26941189316623) (lf 124809469149206) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948557) (lf 999913476820959258) (lf 16174948557) (lf 16174948557)) (lf 1711436586065690684)) (node (node (lf 1677910037) (lf 12080382004) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 1022431477239513148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070879) (lf 140752388030520) (lf 14967070879) (lf 14967070879)) (lf 3211553)) (node (node (lf 105014166282395) (lf 14630715482) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021037) (lf 7010501415318493364236) (lf 139100906021037) (lf 139100906021037)) (lf 2056431) (lf 3375457))) (node (node (node (lf 598057) (lf 14362001413) (lf 598057) (lf 598057)) (node (lf 12416524453) (lf 1130504670935449612) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 7010501419716539875348) (lf 14698504387) (lf 14698504387)) (lf 2007219)) (node (node (lf 5436088337) (lf 112161729380396) (lf 5436088337) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 1022408385615937568) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 46734814781461) (lf 7674692299359418548256) (lf 46734814781461) (lf 46734814781461)) (lf 9445881521099734106334)) (node (node (lf 828750302635278484) (lf 1035926878395613236) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16577454231) (lf 1044959921408114758) (lf 16577454231) (lf 16577454231)) (node (lf 107598678076771388835266596) (lf 1044957173300133968) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211569)) (node (node (lf 7010483411371519295630) (lf 16107110512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200551866527) (lf 7674674273965792755724) (lf 140200551866527) (lf 140200551866527)) (lf 8389500973) (lf 3457387)))) (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 1144031961552699476) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 5903633721598635327502) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16040911023)) (node (node (lf 1812062219) (lf 117656804687958) (lf 1812062219) (lf 1812062219)) (node (lf 1417261) (lf 1022421578547707918) (lf 1417261) (lf 1417261)) (node (lf 14027415751) (lf 999887088273063958) (lf 14027415751) (lf 14027415751)) (lf 7852433461)) (node (node (lf 12013707411) (lf 837765196256067630) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026295952) (lf 1044959919126413348) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8120967255) (lf 1153049058962374692) (lf 8120967255) (lf 8120967255)) (lf 3326217)) (node (node (lf 10805797005) (lf 119860458373196) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550665770) (lf 1152999579327774732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66527500738601) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 10603446279) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502202318980) (lf 1035945570093285462) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 1153011674090078222) (lf 1646665) (lf 1646665)) (lf 141303419347153)) (node (node (lf 9887797121270128132100) (lf 102265185058846) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304007577741) (lf 1022431474555158548) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074081079438) (lf 1044957169407819798) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1024123)) (node (node (lf 1237015) (lf 95665565499438) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 1022431476434206768) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070931) (lf 1153030368069730352) (lf 14967070931) (lf 14967070931)) (lf 3293461)) (node (node (lf 1302559) (lf 17046683732) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 7010438364923710062604) (lf 33539064504365) (lf 33539064504365)) (lf 909387) (lf 3424597))) (node (node (node (lf 1368199) (lf 12080701492) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 1144052852273938552) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 1153049057485979662) (lf 15638077641) (lf 15638077641)) (lf 974947)) (node (node (lf 11745222795) (lf 86869472346142) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943849737030778894) (lf 1022407285701640218) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579089) (lf 7231862355198526914592) (lf 132505178579089) (lf 132505178579089)) (lf 17249050813)) (node (node (lf 2214797333) (lf 138550545711156) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 140754334220348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114587295) (lf 999913479102660668) (lf 17114587295) (lf 17114587295)) (lf 3195173)) (node (node (lf 122606352326807) (lf 15435874400) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980091061) (lf 7010510422517748121612) (lf 16980091061) (lf 16980091061)) (lf 1859755) (lf 3514795))) (node (node (node (lf 1384583) (lf 1106016) (lf 1384583) (lf 1384583)) (node (lf 15637881001) (lf 1022424876948422668) (lf 15637881001) (lf 15637881001)) (node (lf 59928551661581) (lf 7010609506107596963860) (lf 59928551661581) (lf 59928551661581)) (lf 2056419)) (node (node (lf 11879456911) (lf 11543543852) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 1022421579755667488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839052823) (lf 1153025968949411872) (lf 5839052823) (lf 5839052823)) (lf 141304359002353)) (node (node (lf 10404224882845061103626) (lf 117660227125306) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1107989974287270038) (lf 140752723771472) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 108203214782563297027211302) (lf 3473717)) (node (node (lf 8191210140077751713934) (lf 17046683768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551768223) (lf 7010609501709550452748) (lf 140200551768223) (lf 140200551768223)) (lf 16175177901) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 126450683084884) (lf 55528894341157) (lf 55528894341157)) (node (lf 112163609419908) (lf 999881590177972238) (lf 112163609419908) (lf 112163609419908)) (lf 1974385)) (node (node (lf 13624254603) (lf 131948912312327) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 1044959917650018318) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027382927) (lf 999895884366217238) (lf 14027382927) (lf 14027382927)) (lf 8523817079)) (node (node (lf 14161207443) (lf 119858445107246) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 1022420480646676518) (lf 12550840499) (lf 12550840499)) (node (lf 6510256153) (lf 8560118003799113007142) (lf 6510256153) (lf 6510256153)) (lf 3260685)) (node (node (lf 12684845197) (lf 131955086458956) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124557991190806554) (lf 6936642381429482881036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 132506789404841) (lf 3211591))) (node (node (node (lf 565253) (lf 94564711235591) (lf 565253) (lf 565253)) (node (lf 10847144904496058220550) (lf 1035947767908565082) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028807) (lf 1153018271159943182) (lf 7047028807) (lf 7047028807)) (lf 141303419314353)) (node (node (lf 11611021453) (lf 112160789856286) (lf 11611021453) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 1022405086409916438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 7231844337501482516506) (lf 1712209) (lf 1712209)) (lf 2072827)) (node (node (lf 10256777031044749778950) (lf 1080959576134516782) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 103916265447589) (lf 1022420481854636088) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794253) (lf 140752387964976) (lf 1794253) (lf 1794253)) (lf 3227927)) (node (node (lf 18144022421519) (lf 131955757547606) (lf 18144022421519) (lf 18144022421519)) (node (lf 1423171021246464044) (lf 1153003977374351372) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 614443) (lf 3277145))) (node (node (node (lf 204807) (lf 98964099989511) (lf 204807) (lf 204807)) (node (lf 3825606697) (lf 1022399588180606988) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 5903651739295679725588) (lf 6107521091) (lf 6107521091)) (lf 811091)) (node (node (lf 1140973581) (lf 981871588239163422) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221927) (lf 1022421579353014298) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 8560036935707285307424) (lf 6107603027) (lf 6107603027)) (lf 1720444884832141422)) (node (node (lf 270361) (lf 1080962874132299828) (lf 270361) (lf 270361)) (node (lf 12819308695) (lf 1044959920871243838) (lf 12819308695) (lf 12819308695)) (node (lf 827491) (lf 1153049060572987452) (lf 827491) (lf 827491)) (lf 3162407)) (node (node (lf 87421577519247) (lf 17046683744) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576082975) (lf 7010555458514021908492) (lf 34638576082975) (lf 34638576082975)) (lf 7584194661) (lf 3506533))) (node (node (node (lf 1384581) (lf 16107044871) (lf 1384581) (lf 1384581)) (node (lf 3959791659) (lf 138003608600588) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531337228) (lf 999913476418306068) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1728691)) (node (node (lf 14026940557) (lf 139649520484396) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 124809469231136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068487) (lf 8560226086891635212320) (lf 135804653068487) (lf 135804653068487)) (lf 17249059056)) (node (node (lf 10671579275) (lf 12483231802) (lf 10671579275) (lf 10671579275)) (node (lf 1515577) (lf 140753059471464) (lf 1515577) (lf 1515577)) (lf 135805189808295) (lf 3309881)) (node (node (lf 10625756950164884619280) (lf 963882478497087564) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13356277955) (lf 999902480764993548) (lf 13356277955) (lf 13356277955)) (lf 1957999) (lf 3424627)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 95119098552483) (lf 1080990361923141716) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821732469624815622) (lf 7231817309306648477710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13577312605488510795824)) (node (node (lf 11476885643) (lf 1080990361923141639) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511147) (lf 1022405086275698708) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966939847) (lf 999902481436082198) (lf 14966939847) (lf 14966939847)) (lf 17114783975)) (node (node (lf 1220629) (lf 138550143057966) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 1022431475763118118) (lf 1466531) (lf 1466531)) (node (lf 12691900401952093700120) (lf 999913477626265638) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3211535)) (node (node (lf 1319061) (lf 14362001492) (lf 1319061) (lf 1319061)) (node (lf 105015911211163) (lf 7674512144379207122956) (lf 105015911211163) (lf 105015911211163)) (lf 128108541313192) (lf 3342663))) (node (node (node (lf 1613957) (lf 1135001672419213319) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 131948912345184) (lf 11745419427) (lf 11745419427)) (node (lf 663625) (lf 7674701296663068655630) (lf 663625) (lf 663625)) (lf 9445818464107210014896)) (node (node (lf 1171471) (lf 10603986974) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 1022420479572934678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 1153024869035114522) (lf 62128917192721) (lf 62128917192721)) (lf 2072701)) (node (node (lf 14429642899) (lf 112162266251316) (lf 14429642899) (lf 14429642899)) (node (lf 134702591025301) (lf 124809469427768) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967070935) (lf 1153025970560024632) (lf 14967070935) (lf 14967070935)) (lf 3162395)) (node (node (lf 34636696870935) (lf 14630518874) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399665325) (lf 999887087601975308) (lf 103916399665325) (lf 103916399665325)) (lf 2056429) (lf 3473755))) (node (node (node (lf 335889) (lf 688133) (lf 335889) (lf 335889)) (node (lf 11879653543) (lf 1022407284762116108) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 7674566191972782178324) (lf 13758980235) (lf 13758980235)) (lf 2023669)) (node (node (lf 2214731789) (lf 95669054717996) (lf 2214731789) (lf 2214731789)) (node (lf 96218744414351) (lf 1044959918455324698) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 8560118000500578123808) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902529086)) (node (node (lf 12416393367) (lf 1035926877187637300) (lf 12416393367) (lf 12416393367)) (node (lf 12819259543) (lf 1044959921273897028) (lf 12819259543) (lf 12819259543)) (node (lf 1859747) (lf 1044957172092174398) (lf 1859747) (lf 1859747)) (lf 3440941)) (node (node (lf 122608365592731) (lf 17046683748) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 1153018271025725452) (lf 12819325103) (lf 12819325103)) (lf 8389501029) (lf 3424615))) (node (node (node (lf 1646737) (lf 1106040) (lf 1646737) (lf 1646737)) (node (lf 12550774955) (lf 1022399588314824718) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 5903651740395191353366) (lf 130306155323589) (lf 130306155323589)) (lf 8121131109)) (node (node (lf 7674638256168252850316) (lf 1080958476085887020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11216124826914660876304) (lf 1022413883442593828) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 999917328870719638) (lf 1153049058693939232) (lf 999917328870719638) (lf 999917328870719638)) (lf 3416479)) (node (node (lf 14698111123) (lf 963872580610719802) (lf 14698111123) (lf 14698111123)) (node (lf 1405189058262794264) (lf 6051171644292049518604) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1908841) (lf 3506491)) (node (node (lf 10805829785) (lf 112158239916108) (lf 10805829785) (lf 10805829785)) (node (lf 14161633475) (lf 1153025967607234572) (lf 14161633475) (lf 14161633475)) (lf 8523735143) (lf 3408249))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 11476967587) (lf 981902372551442516) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 5903624714399380570126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175194287)) (node (node (lf 1138699) (lf 6443139079) (lf 1138699) (lf 1138699)) (node (lf 12550758563) (lf 1022413881966198798) (lf 12550758563) (lf 12550758563)) (node (lf 13758931085) (lf 7010483406417541988374) (lf 13758931085) (lf 13758931085)) (lf 8389566517)) (node (node (lf 1812127763) (lf 7896017207143898185774) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328744) (lf 1022425978070679588) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510272597) (lf 8560118002699601379364) (lf 6510272597) (lf 6510272597)) (lf 3227913)) (node (node (lf 120409073901723) (lf 1035930175722520634) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 7010402336126691033100) (lf 1531963) (lf 1531963)) (lf 66528037642343) (lf 3350935))) (node (node (node (lf 1335443) (lf 131950321729543) (lf 1335443) (lf 1335443)) (node (lf 774711505958748292) (lf 117654455844950) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503777987) (lf 7231844330904412749838) (lf 15503777987) (lf 15503777987)) (lf 132507191877809)) (node (node (lf 9887652990688889487364) (lf 783713202218582046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 1022420479438716948) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845455) (lf 999906879482658838) (lf 16040845455) (lf 16040845455)) (lf 2023639)) (node (node (lf 12147925139) (lf 1035923578652622894) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286629) (lf 1022420481317765168) (lf 33538930286629) (lf 33538930286629)) (node (lf 1558312547387064346) (lf 999903582692556848) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3195157)) (node (node (lf 1548437) (lf 16107044948) (lf 1548437) (lf 1548437)) (node (lf 9224218816401005428890) (lf 6493929530858903093260) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 892971) (lf 3244369))) (node (node (node (lf 581639) (lf 1080959575597105159) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 131949449314404) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 1153035863346249742) (lf 15638012103) (lf 15638012103)) (lf 974965)) (node (node (lf 11745239183) (lf 139648580960286) (lf 11745239183) (lf 11745239183)) (node (lf 34637904994319) (lf 138003608682518) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948553) (lf 8560226083593100328986) (lf 16174948553) (lf 16174948553)) (lf 14020088513050675347516)) (node (node (lf 2214797335) (lf 12080414772) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 124809469460540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17114587351) (lf 1153025970828460092) (lf 17114587351) (lf 17114587351)) (lf 3244321)) (node (node (lf 122606352326811) (lf 138553095848026) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980091067) (lf 1153011673955860492) (lf 16980091067) (lf 16980091067)) (lf 1958091) (lf 3408225))) (node (node (node (lf 79791760605869320014184452) (lf 14362001415) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 1022420478901846028) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 7674638249566820237332) (lf 14698504331) (lf 14698504331)) (lf 2023651)) (node (node (lf 5436219409) (lf 11543412780) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 1022413883174158368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704818709) (lf 999902482107170848) (lf 5704818709) (lf 5704818709)) (lf 9445881521099734106302)) (node (node (lf 1269787) (lf 1080962874669400116) (lf 1269787) (lf 1269787)) (node (lf 16577257623) (lf 140752723689542) (lf 16577257623) (lf 16577257623)) (node (lf 57731273252903) (lf 140752388227152) (lf 57731273252903) (lf 57731273252903)) (lf 3244337)) (node (node (lf 8191075032088930599054) (lf 138554572243056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 999900281741705228) (lf 12819226783) (lf 12819226783)) (lf 7315497005) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 119853210615892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 6124994650483552600078) (lf 918844288368394372) (lf 918844288368394372)) (lf 2089199)) (node (node (lf 9597722763) (lf 1080981565829988359) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 1022424877082640398) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966989003) (lf 1153009475603660822) (lf 14966989003) (lf 14966989003)) (lf 16980549813)) (node (node (lf 14161191059) (lf 112161863598126) (lf 14161191059) (lf 14161191059)) (node (lf 1080961228892078224) (lf 140752723410980) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510272537) (lf 6789194543922755797030) (lf 6510272537) (lf 6510272537)) (lf 3178765)) (node (node (lf 1319067) (lf 13690994764) (lf 1319067) (lf 1319067)) (node (lf 94905178124558541550665754) (lf 5534689831825006821388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 108807751488355205487591464) (lf 3260741))) (node (node (node (lf 106501) (lf 810742494416699399) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 1080981566367072342) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 7674593210272011567118) (lf 4899528773) (lf 4899528773)) (lf 141303419347121)) (node (node (lf 9887797121270329483268) (lf 7527109338470707314718) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915460010125) (lf 1044959918052671508) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065159822) (lf 140752387751958) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1040507)) (node (node (lf 10256524826167014998022) (lf 8855473078959908634670) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 93091568025198314593337380) (lf 1044959919931719728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 999913478297354288) (lf 14967070875) (lf 14967070875)) (lf 3326229)) (node (node (lf 18144022454295) (lf 119861129461846) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860085) (lf 7674521151578461880332) (lf 68723570860085) (lf 68723570860085)) (lf 909355) (lf 3178841))) (node (node (node (lf 1630343) (lf 98961684070407) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 1022395190134030348) (lf 3288670245) (lf 3288670245)) (node (lf 1044949476249747652) (lf 5903633724897170210836) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 974931)) (node (node (lf 11745353871) (lf 8043744273325080887326) (lf 11745353871) (lf 11745353871)) (node (lf 97318524510351) (lf 1022408385213284378) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823225868432) (lf 7674584212968361459744) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16980549821)) (node (node (lf 3825410069) (lf 963869282075836468) (lf 3825410069) (lf 3825410069)) (node (lf 12819308723) (lf 1022424880303865918) (lf 12819308723) (lf 12819308723)) (node (lf 1144036915530088606) (lf 8560226102284798001212) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3227941)) (node (node (lf 105014166282383) (lf 16107044960) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091053) (lf 1153012773467504652) (lf 16980091053) (lf 16980091053)) (lf 2056363) (lf 3375461))) (node (node (node (lf 1646727) (lf 1106020) (lf 1646727) (lf 1646727)) (node (lf 8560118009301034123428) (lf 1022425976460066828) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124497688531386436) (lf 1153024868632461332) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056403)) (node (node (lf 14026940559) (lf 126455380754476) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959233624260750) (lf 1022424878290599968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976631495) (lf 7674728328156437577760) (lf 122609976631495) (lf 122609976631495)) (lf 141304291885296)) (node (node (lf 10404368998033136959498) (lf 119859250413626) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107986675349635222) (lf 127558584352872) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 131407277777063) (lf 3178809)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (node (lf 1144019321196232862) (lf 7231970430594467725324) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 16980484301) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 126450683117652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 1153003977508569102) (lf 56630687899719) (lf 56630687899719)) (lf 62129454063665)) (node (node (lf 10403045515) (lf 8053850119) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 140752723230734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845521) (lf 1153018271696814102) (lf 16040845521) (lf 16040845521)) (lf 8121147495)) (node (node (lf 12013756563) (lf 11677728814) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 1022421580158320678) (lf 12148170915) (lf 12148170915)) (node (lf 8120967241) (lf 1153022670817132582) (lf 8120967241) (lf 8120967241)) (lf 3293453)) (node (node (lf 1269901) (lf 13691191372) (lf 1269901) (lf 1269901)) (node (lf 105016045559979) (lf 7010429357724455305228) (lf 105016045559979) (lf 105016045559979)) (lf 131957033582792) (lf 3227975))) (node (node (node (lf 1155205) (lf 1035922479140667399) (lf 1155205) (lf 1155205)) (node (lf 10847144907794660253702) (lf 119854821310554) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436416069) (lf 1153022669206519822) (lf 5436416069) (lf 5436416069)) (lf 132506789224625)) (node (node (lf 13758505101) (lf 10603888670) (lf 13758505101) (lf 13758505101)) (node (lf 8707709976289488486564) (lf 1022407285433204758) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 999887088541499418) (lf 62128917192781) (lf 62128917192781)) (lf 2089211)) (node (node (lf 10268893331) (lf 1135002771931463726) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447573) (lf 1022424879901212728) (lf 103916265447573) (lf 103916265447573)) (node (lf 2072795) (lf 1153049059767681072) (lf 2072795) (lf 2072795)) (lf 3277079)) (node (node (lf 34636831121431) (lf 14362280022) (lf 34636831121431) (lf 34636831121431)) (node (lf 1423205656064114732) (lf 6493947545257412608012) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 109412288176133264657432618) (lf 3359067))) (node (node (node (lf 335879) (lf 12482723847) (lf 335879) (lf 335879)) (node (lf 7046832169) (lf 1130485979237498892) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 1153006176934510612) (lf 6107521035) (lf 6107521035)) (lf 811059)) (node (node (lf 2214731791) (lf 1035914782559731742) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155279) (lf 1022424877887946778) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 999895885037305888) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902529086)) (node (node (lf 466969) (lf 98964100251700) (lf 466969) (lf 466969)) (node (lf 16577454265) (lf 1022425980218163268) (lf 16577454265) (lf 16577454265)) (node (lf 843875) (lf 1153029269497610302) (lf 843875) (lf 843875)) (lf 3211559)) (node (node (lf 122606218076311) (lf 15435874404) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216705583) (lf 7305703363693911605260) (lf 69823216705583) (lf 69823216705583)) (lf 8389533805) (lf 3539301))) (node (node (node (lf 1646725) (lf 16107233392) (lf 1646725) (lf 1646725)) (node (lf 3959808043) (lf 1044959917515800588) (lf 3959808043) (lf 3959808043)) (node (lf 14027432139) (lf 8560226080294565445652) (lf 14027432139) (lf 14027432139)) (lf 9224480056518695862450)) (node (node (lf 11879587985) (lf 963864884029325356) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 1044959918857977888) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976533143) (lf 1153035864554209312) (lf 122609976533143) (lf 122609976533143)) (lf 17249042672)) (node (node (lf 12550660251) (lf 138550948364346) (lf 12550660251) (lf 12550660251)) (node (lf 66524279119913) (lf 5460875833932270125068) (lf 66524279119913) (lf 66524279119913)) (lf 9076870068535266394310) (lf 3359035)) (node (node (lf 1297089471455674392) (lf 981896877006602316) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 13624713411) (lf 1153024868095590412) (lf 13624713411) (lf 13624713411)) (lf 7584211047) (lf 3473779)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 126451891093588) (lf 99517145063587) (lf 99517145063587)) (node (lf 14430052551) (lf 1153006176531857422) (lf 14430052551) (lf 14430052551)) (lf 13577312604388730732592)) (node (node (lf 13624369291) (lf 126452897874022) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292621) (lf 1022407285298987028) (lf 97318390292621) (lf 97318390292621)) (node (lf 13624729743) (lf 1153024868766679062) (lf 13624729743) (lf 13624729743)) (lf 17114783959)) (node (node (lf 10182836929063844724740) (lf 139649654702126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466515) (lf 124809469280294) (lf 1466515) (lf 1466515)) (node (lf 12691900407449786056728) (lf 1153035864956862502) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3244303)) (node (node (lf 12684894349) (lf 14630469716) (lf 12684894349) (lf 12684894349)) (node (lf 102816351084699) (lf 999880490532110348) (lf 102816351084699) (lf 102816351084699)) (lf 1080992019110232232) (lf 3375437))) (node (node (node (lf 1105927) (lf 1144008871808172039) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 1080990361923141728) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 999903580410855438) (lf 7047094345) (lf 7047094345)) (lf 8892402629997261095088)) (node (node (lf 81604190059559036492267526) (lf 10604019742) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 1022424877619511318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632368042000) (lf 7674701303260138422298) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1711436586065756268)) (node (node (lf 14429708439) (lf 12080283700) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 1044959920468590648) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202699612375) (lf 999907981276004408) (lf 140202699612375) (lf 140202699612375)) (lf 3195163)) (node (node (lf 34636696870927) (lf 14630551642) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 1153009474932572172) (lf 12685107381) (lf 12685107381)) (lf 1941707) (lf 3490139))) (node (node (node (lf 598033) (lf 1089620) (lf 598033) (lf 598033)) (node (lf 12416524455) (lf 1022408384273760268) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 999887088138846228) (lf 1663171) (lf 1663171)) (lf 2056437)) (node (node (lf 3288473613) (lf 98967589650476) (lf 3288473613) (lf 3288473613)) (node (lf 105015105904783) (lf 140752723329050) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569923) (lf 1153022670414479392) (lf 14698569923) (lf 14698569923)) (lf 141304358953151)) (node (node (lf 10805780629) (lf 1080962874132430900) (lf 10805780629) (lf 10805780629)) (node (lf 12013854871) (lf 140752723673156) (lf 12013854871) (lf 12013854871)) (node (lf 57731139018789) (lf 140752388079678) (lf 57731139018789) (lf 57731139018789)) (lf 3522861)) (node (node (lf 105014031999119) (lf 131956831289446) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 6936804511016068513804) (lf 12819325087) (lf 12819325087)) (lf 7315693645) (lf 3309929))) (node (node (node (lf 1384601) (lf 17046683653) (lf 1384601) (lf 1384601)) (node (lf 11611234443) (lf 1022401787338113038) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 7010456384819777716246) (lf 114912724033677) (lf 114912724033677)) (lf 8121131093)) (node (node (lf 1204243) (lf 1080958476085919788) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 1022418281489170468) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 6789194542823244169252) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3514795)) (node (node (lf 12550627467) (lf 102262635135034) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 6124958620587021942796) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 62129454243941) (lf 3522875)) (node (node (lf 10805829777) (lf 8855473095452583051340) (lf 10805829777) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 999906878811570188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8523735087) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p26343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0c3e949338bfe17f44994e6d804a118c7364e9788c6032c0504cb58c0a1164257401f80da007c1144c27984e32240dd8cb49ccf181426286408fa71814733477f8efe1e243e94e9589c21f3a71bc27707ae3a52404ce3710113a562ff87618d5a1d82749c6830bba1b0635686c09b031cf40b646c38d5a1b0a410c2771b011dde1f08e888ec31b043b087768fa72084702432f865e1db63e987ef0ed91d763e888010eb93a462e486409d1f091c5904e719ce2019a746c0671ce202ba745c07100ea0c12744c6030dcd3a1e30085788f3f1e7c2374e8586360daa741c7ef0fa51c6e02088030e3603023d3c6b70d760b5c1f747078ff21c1c03344c389861e9c0334e81914a0f5c4564e5580ce395410b4e7f9b960dba73ec7d11002203273dc71b10061d0c6e24e7982ba021272cc2d104851ebe3d7873190061cc2405c1631cb11fce40587f30cb539de73b88e3075e237a73bc3b1076624e273ac4e70e131c240334e7383ea397672e87348e4f20143934e719cb61c12737c74703f5371e08081308e23371c3884e6d885612ca735c9ef07ae2472734c04b009a0dca733c4c90c81399634587f590021fd432d47b38ff21eca731c7431cc3200c38d4e5f83ea1ecc72ec7f90e8d1e963d28e5b900a1c4272cc0f70109395e03382191cab1d3438247098e1204843f3872a9b9b019c6e687b48f4f1e9c3834e538f661e9e3fc87a69ca30c0c042474f8ff21d3a727c27507620e42726c2ff1c97181c1754e499ae21a142d286be9c8f0dcc1b5811102ba0502722c1771af70f0c6bd4e4386460c8422d4e218efe1e243e04de981ee08023f0ce210dcd16de2db86191bd21f8240ac7890efd1dde40a87770daf1abc36b8651071939066cd88069c7f135c2924e3d8d6605a42944e3b81f6133c041830e9c731aec3688665074138de40587c69c6b1a642fe86d49be71ee46f94e338b3238c613483849c5f13142564e2d8896021239ec8030e7938ae3a48e299b9a019a3b8c7f90ee11dd63e187749c4f15c42ce4e258bd618ea711c5f90e01388633583a09c3f17e436a47e58fca16da70ec6030dc9386e2f68e0d88c2383270cc69f0dc9117635d867506420c8c22e85328dfb1bf44044e178506174a70ac0cf095d1c0635887b90e0237ca707c1771c1d1ede2f987b69c2709f41e187b781720aea380c7b70daa1c0432388070d7d384640b87b69be71ac429485270b5a37ca36dc6af0db51f2e2148d6c8f731ab440a88190e021bf440387b91c211bfe37f87ca9b9f019c6e7837e9c2314a429385a50c921afa707c6bb06360f7c1d1430b84d60c12183c30b00f60c1a3f4c6a7027e0dca281c7b70e021fa430e44fd8a0619a427e4e0d8c0a174a705c46308be00b2704c6af0d7e377c7024e0788521a8c2bd84b309520b8407780d09c0b1abc34c85fd0dad15b62ab856c9c07156430584290d4615ea6f3c4591bcd380637686e69bff0fa43734dfd8ab215741214dfb8bda36d415b82ff04851efe37f87be88cb202c3dc445d88ca00b222dc45d08b600b26fcc6d51b3336643dc4df78cee37d604f83fd023200b23eec7dd103537ce32786d49be3156c2ae802c9bdf13642a085328f431fbc3d04ded8c36202440587ea9bd713843f44de9902e1fa26f3c5f31b65379622986af10321bf43dc88150e02201c35f86490a49378e35786d69bc31a9c09f836c9bbf1d8440a4ddd8cea14123eec8010fb935ce6b985b69bb703cc1864dd98b6e1ef43f787e49baf02e415e46d58d5e1b526eac52508e21e7e3db88170f3d374e3db8761902e201a36ec7ef0ec10b36357827707ae0b3436e87610fde20726e8c1090255373e3b98dcd8fce1c222b7c31f0cee04541b642d5809a15bc16a82429b9700ec12d820504510d3601a815109ce04921a1c3430cca0d320fbc14d0206047c0fb8dc98e4e371e40287449b8b03740f9410d821e043433b4dc3862a0e826e0c6a7028136fe189836c9adb1a946b64dbd807205840424dbb840a089a6dcc04d04f209ec1214db79b66174c35c81889b6b097412d82b69b671aec13e85d29b63182c22c85d29b5f013412f80849b5b09541bd44f589ea13bc33b4dab809e111c0424da985520c3a6d3cc630dc6317a3f1c5590d6e1a7433b459f889a18cc2cf46538cae194c32885b70ad21f8c40587da8e9b20143a64da582c608023c9c013000e000403384190e061b1e4018792871f1ab46d18529071e1edc3258701100e1b1a6d1c6ad0eee1df438086ff100e1efc29385290c9216943634da184fa0af40cb83a69b3f11340424d9d8c2612ca6cdc8170eed366637e881883db04fc0f644df89be14ca6bfc5550d1617846bf4d97827e13fa6cac3150695364e05182110579364639a87f90e3d363e35386769b1b05a41ca4d8b8d8a169c1c64d898d72136429e84610a65361e34385e507661b026c2c6af0db21b6c32385a30d81360e40c877990161de26c0c311071935fe10a85649afb1abc3db87b90e021bf440388190d7e168c36a4d7b84fa0e926bcc16904ee149c32c83949aef1abc36c88190dfa1ee422985e71aee19542924d778d5e17fc13986d71aeb16dc40c8d7390161f8a6b8c6b109aa14926b7c6b102d20e42270c8171029137e26f84e1005935b62ac860d048215ea6b5c6a10dd5166603c807f061d165e2cb80830b31) (q (ReplayFast.packedGroup 6 0x3d7634a8f1c9eb73b9c40b869910323d664ef84291ada24667a389189eaf1f043df8815103e3d2a7aac2110ac53d4e30586a3085215da7a8c2150d16158a7a7c1691e5d3d361ed86d89e970f6436d8f498db216bc32883949e8f0f6c7a2c5ff0db53d0e34286c28fc31a3c36846e18dc21f843684f418a7226523ffc6a10c221ffa79fc31d04853cf61ea82770f8220544014f3b84f20aea79cc27905d53cde13c85d29e6b183c3734f3382d20e4a798c9a7139e144c4f249b5939e269c2a3850713693c661f0831b0d423c6437348ff8bba179447f4f2f89aa149a796c61107c61baa795c4050ac93ca62f185dd13f53c9e1df8dc29e4b0efc7884f2383320ea2790c4531c7936666cc85289e3f382c2e94f1d8d7e377c36c4f1b88b23bae3058eea8b6316c42924f198b920ea40cc83a09e2f023c01649558d0e1a144aa492f8bfe24ba6becd7d1be53c5635185789e27064c1d34f11862a0e8a787c7b90db13c3614483a49e171e04394811e9e1319ec3428a209c5738ac0f94f078cf639b26fbc5d105751f862dc85c10fc11b8632e86650dce17241d046df8dc21b7c6fb8db29e0b374c2944f03884e00b2780c079099d3bfe18a83469d870f0c7614efd8e4e1c0a77dc6851cda374c6eb4ef98c26174a77bc7bf103e1b6277ac6950cf63ba2779c8190dfa1afa778c5dd0d061afa777c27d1b853bb611082b69dcf13547734eeb885212a2774cd7d0a4a16942d686bf1bbe1b52773c685102e35f429288191dcd1f163e387c50dfa138435f85a30da93b9e2d686d49dcb1efc2934ee39bbe1b02770c6090d3a15ec2bb82610b413b7e0d78ca49dbb30dc3548c4c9db7204435f4ed989ce31ea76bc4650a493b563428e6c9da7101c3c380669da3026c2564ecf8fe62062766c37506893b2e04b80d09d931bf43fe4ec784da166a762c67d0b021aaa761c27d074d3b061df83a69d7f1c143ad82329d7b09343834ebb85060e8267eccfd0d52337a75cc7050ed60bea75bc5811bff177c6ff4d69903211946eb4d459a8a35a275acdd30d813ace2f286c0902f119437e88169d3f04cc746c7310df539b62f186be9c9f178c7278e599ba61afa70cc60f1c31393e26b8e4988a61492723cc2b036e305a71fc26b0b35381e22985289c031c143b582fc9bff10142b04dfb8c1e1b92255c5c7095535163548d449bcb0fd42154dd788a635c26eac60b1c0d371e0178e8c9b531ac46ea4da18d7636826bcc3d51af1362e3568d8a8137012404d4d8d803a39b2410ce691c8d205e3568e48901701346fd44df8d72137a3f0c6b70fc120162eb8de4859b17fc16648038d663632400c5571d3d1dde35b87768fff1adc6ff47f98d6620823fbc0431b8d1fc60268e588fdf09a440547ed8d66393a3f3c6b11c7d1f962f98dd68fb31adc70047cd81e636a22b5c5570ad50e4635983908ac315542b0411f8062047a10cc0330431086e019821a842f00cc10b4409806a1022203c035080d102e01a840a815700bc05540ad805e02b2053c02f014d02a601780a8815f00bc0574133808604ca098c043026104d60218134825f010c09741238062048a05fc041017d030e02080c28183010406040c58082031211ac045046908ce0228232824b00c4092440d806a103211bc045046d048601881208837011c20d441d808e107220cc04708311b6635786d88ad3155c2b4470b902e1c2a3ccc8170fb11e3e3f3878e8ea31f9c3a847158fce1c523b4c7e70ed11c863f387208f2f1f9c3cc40198ff200623c6c7f90f191d663fc87588e6b1fe439a47298ff21ca23c4c7f90f2d1d7e3c4875e8f471f343d147df8fde1f923e8c7ef0fd91f0e40087fe8f5b20043d6479190021f423c3c7870f211ea63c387a88f3b1e1c3ce478b8f861f7a3c2c7c30f091dae3e1876a8eb71f0c3ad47538f861d4a37cc8050df11d56402878a8e7f201439f470d90061d5232dc7f70cb51c2e3f8865a80cf1c3403347058e16019a381c70500cd1bee381806680331bec00c46f98df200621c6c6b307190e56359839487271acc1c946bf8d5a1afa362c6ad0d8914a635885288a4b1ac429245278d62149a295c6b10a55158e2aa85628acb15542b24e998bda3a62744c6b71d113a1e2ac8e86996b131465a4e678bd6399a709c5f31c2535ee35d8d7a9c8b1aec7224e4d84f2393270ec6b71c39386635b8e189b83012c6e042d584ba0b526e8c0391ba137be35c8dee9b871aec6e14dbb84b636ea2cfc26d0b3d090e02682428857013c21546e98d6e1ba2373c6b70dcd1b9635b86e48dd71adc3754d6b8d6e35aa113c03b044d0ea635d83a88a671ae4299420f8aba083a1ffc55b07fd15ee2ac857a8283012c0a040d18092034205dc037017504ae01c812a8af315642bc45778ab215da112c03b044908b601d822c845300ec114422b807608aa207c03d081d104e01e8412882300f42084415807a10521d0c6bb07410e8e35d83a2874b1aec1d243a78d760e9a6c3c6ad1b0d1b4635a86d0803f00ec00f4dfd809a37f2758c293051e2f1a04dc0d10132026c2e94eaf80ce047c39387049d5b279c48e82f311e53aae215855b07f619da754c67702363a82753c5cd05120a1c33b8ea589b613740164ea399d215446a84ea18b9a172c0508df09d3f17f42b44e9d8bc2085414b4e9b8aba173411482b89d33) (ReplayFast.packedGroup 6 0x133a3bfc3d70efe1fe2449caff0abe2cda448c5591122224c2bf8894953303d47f248978e0e225a44dcdcb05cd222e132822891132ba4571832b153921ee17f863c9053097412148258dda3872411c18102fa00b22b9c60f0a9a35aa27cc5f90d2a378a279c44709f10d060218341182d0d7e6e6851a868301146188047188a0d7c1ac8c370ae613cc2238443189a0d0462144f3808a30c40238c4506ce310c27c8c4d06831aa42798889185a139c1a08c088ae73744604804518620d6461b8047188a208c2738c43088615ca411c0451862213c1958dcb185915ce0238367188913e61308e2689e71aa42af889a86cf0fd4208435f808a30c41af825f04c213e461b435f808a30c41b0835f06b230da1afc375111630ac0228c31008e311454c8a97104601f407c815b00960d9c1af856f09e619dc0a08eab07f6138c0e6857308c212ba411c88b1856056c0228c31008e31140258a99152e0d7c279887b010a20944148509104521ee0238c45088e13e643d8c4c89e713cc27c8676911701146188047188a2a6454b888b09e613e47e6487b8d5221ea828c7450e4e047a445d0511115225e3a381f89117222c4438509112d41460238c450aa2311c2498c4a9b8337047e64dd182b23742827c2050449413618d86a506d9412e1908287074141262f982bc8ac319f42b0504781e603ec24550458c62189c2e94187830e11740c390430751117633a845ca0871744143828909bd41061f08d6aa07f09b40b18384a01711642628eea8ff7402c3fd503d84ca08b281dc02704510f062f483c10fc140e634d903789ae3ba2322cee30da9190e32285b90c851e663cc880688bb14cc233845ca06b136427d503388521a8c27d50318d361b52817c6fd0d8139be3838e6e9b6315646d84ed99db2358a7afc6bb1ebd40b62708e34a0571bb4368502984c60c12813c549027e13f2812c0df05ea029c72d8764a0470c64086834aa0430c6c1d0465b8fbe196a80fce830f791e8e3d187d4a03b099c116501b8896105280cc6b70d423f4280bc5f90bb212dc30c501584ea0e32766c81d10363a0c3e185630d560844766500da01a20722b0c58b0ac13d567418f54a02703e410050118632049c1a3500f857e0aec110827f005940363e8861aa017138436a50098d0e0ebc3604deb9bd61b52803c6850d7d401626780ef0965400e1648232a0030cac10b4113822a044c33b4fff88b2184c7f147238f3a1c8a7fec60d05cd3fee7f786fa9ff3139c08081228b8f16e42e3848a88f3122423c85d29fef0c8414383a69feb047c1bd8ff38eea1cb27f8c42f07e6048439784069fdf1cc4386812f046606b416080d09fdb00bc07086fa9fd70cec095473b8f3a1cea258c11d0656139c1a48952895712ac2584ca9808e010c6544fe98c121baa17bc7050ed60bda3c3c4070e331e1c38c4fe781f6133a7f2c483099d3dce03f8f7291f709346e348f991f2144c28688f691f323e428388fa9fc717cc79b472f8f0e1cba7f0c08d0e353f7e0d282bc9bdb175c6f64fdd886a1c1a7edc08306193776353813f1bba1fa27ecc6a50c1a09042bc4fd78b7e174415b437184a200cc02181491c510da61b8866b06d13f560a8810109da04ca7cfc0e91f3d045e08b86769fa704040904fd1862619da104c2090451018e031805f00ca085c3a9872d0e2e3f3e08f800f014d3f1e031805f002200547e3435186b60d4433b4fcd86be19da7e5c7530e2d3f2638980a69f8f029c7ba81209f8b040c0904fc38e4e04827e0c7530e593efe39881329f6302247d84fbd9cb61c727ddc11f1f0e04c27dcc3f5081d3ede18f802c818702240614fb59f221c7a7d8c0c11f621c727d9c7350e813ec672d80a89f5f19cc333836e8daf1acc7d787df0ef6207436b4faf8c9a195c7d6cde31b060e327d5c4610a8a14ca7d4c263045137b66f686be9f0b382c7c24fa784ca089a7d2c0f71b4938b601e8e2c9f4738a403387370f3a04cc00b8418898710f42a880e509853e8635d86b51cef39dc4a688f3075a25da7cfc08f01753e76344868b0cfa255a7cdc8f1076225d2328c65107193e661ab83531d0d3e5e083812e9f2b058419b83849f2702340604f918e6a04ba11bc249046d3e3e352857a8ec317fc13b87609f0310f45b545918e0a1e2c2c84f2980f601e41c24f099d4a13fa6f2c4431bc93bce101821693cf03040468ab2936b0a941134995955e0cb4586495585ae03b41824919936a14d429b852f1f023bcc4f38955132a201c2708f651231265673689949de70c541df83a70506279c7948f091de624627c0cf8113d13e3635d831b1b1d1b166ef86c49ee30c6c7b84f8b8c1608fc2bd4f89823e3e1e39387329f0b182c2e94f838bfe378a612c1bb18493e062a189b49eff0a0c7934f7d84a638a24dac9b513853dee33d86c29ef31a147594f7786360f841d14f2b8bbe3caa7bac7150e553dce03c830c9ee30f7414183a89edf0fec2714f6d88a611ca7b4ce291ed13dae34a86d89ed31ed428e4f679d4e0e827b2c31b07ba3c8a7b1c69b0db13d6e12083728f4b1e940554f59822205027a0c64f0b5a1492791c2831e463aea4dacf5b1e821efc40f89b513d2148c0d68f590a9d3d067a089a69eb338d47ac4f618be21b427afc31b0ced3d066eb8f409eb7279c4da89e90a4606b42a78f5b134d))) (q (q (ReplayFast.packedGroup 6 0x10ec06e90a502a609643898707008a00fc58a8ea105a6090a272c5f1079e17343a982bd157a428435e86610da214e429b8263002e064c192855b08260a342728ad714da037404583bb014e1c543c144e58d7a0a341e78abd0ab217c433086d11cea17343a982bd04c6428429c8537002e064c19d84e5064a156c209895f0c720eec3c087830ee21c542818a5915b2037423580ae8a07140c0a9825906f5140e531905b01ba022c05544e5a14e2b7200bc3250ab239d40f7855b08260a340d5816709ca005c37a85030b0a29b44afc84d0ab2257a2c2c55b082615642c28aab109a257e4ed89d91127161c4eb45858b0a224a4aecb4f11f70d5455f4893829a0374053800f1e15140e33385c314ee2d7406e8585015e029c235808916d62a5407d830d09320b5c37540178ab239d42ae828d0c720bfc4298243002e29dc5ae8b6b01ba11ac4494017a10a42340728503002e2c648478aaa802f0394281846b002d140e5288a5f029a140a00bc0e5002e2944449c0af0b0b42c438b40178ab2053400b8a5f0a07011412690b6802f02bc38987290f1a047c00480171b8e10242c68585140113962ac8e750ab6104c2ae828d16922a9c5a18a670876053406e84e50c720bfc5a2824308d623ec58a44e58ab6104c5a182f10ab2213423684e51476144c50b44e58ab6104c5a1884d0b0e28f42898a1888db21342ac9071148628dc4fe8a4709ca17dc229852b08d611b4281484d8ab221348388405140621462bf8a00909b162c2c089ff080a28723a9c5590be219841e786d1157a39d429c855b082617348568673051a1af40cb80b1034a0a941a5875310a201ac449909d109a2d245a188550abe2c0242ac55910a9213684e86610ce60d2c85580ff109a37c2449c559166a2cfc57f8893065a21564ae89610b0e257a428c55b08262aac3308673069601ac552909d20cd01ae338867304d20e14035815d023637c23a9c6610ce60f3c55e82a50be206941a581970ab21b4473a85390b9a157414683010c72202c3a9814302a605341c28aa48ea7156c20988531d1e42143a98a9f155e2aac5508e5715591d4e2ad841310a63a3c83e86610ce60d2c85a8753008a21441968afa90a7424c5ae843716d521462ac804510aa2144429858116413a3e84b8e8f161942d62ad841301ca2c245ac832d20cd1d4e84287051c521d4c39590b5065a047c00a8216a16b2b347e284e71609426e1968ef2a0fb42145a48b01154e2d0c58a8b45212e424c0a68e578abe011410180e51cad39d631a8596957b17c433083cf0a72156c20985cd215a170c33886730ab20a3435e82bb056e065c05a80b1034a421484f8abd0b2e3a6c1338615064a0d1c2ce806f085a37c407f811b06aa04ec17380d120fa055473a8b27154e2c5407182491d5d39d685a8aa11546092482a4abda1362af458881551cea2cfc5578265216939d68428e75154a2aac5508aa320be10ec02280e3064a42de3838781077539d684290b500da09946f88b25166e2c4c07f8e74a16b15741148325216a3c2c0818101156542d60258df101fe3c2a859c72d21631e141dd509f8b9a42b433886730cc201346e58df1068e0d6408d4abda10a2d245938b3515a62a9c5a1825701c6417c0a6810308760c9408f872b1c5201140218b1506b22af284dd0850ce61574330837502a60d1c114801f1b96020c1228df101fe426c5a48b27154e2d0c58a8e7581c610ec0228e74a137054c84290b121660ca484d8aa3008a11040718e010c2a2a6484f50b387761e043b886a906fd42c60a99085165e2d745578b2101c60ca408f804508723bf2857c0e9011e0342856c03b006e0af2855c14d213a3c2e78583baa15338a4354877306fd429e5a486730aba19841928345077626d43c18a770e2a429606e90a38116029a850c55d1f51427e84285590b2e055c84d8045213e2ab45578aa3087e039c30b8e00a13f15642cb832916922d0c35484e720e1259e0e882ee92cb259c4b2509da13a2a9c1938a9ea13b0ca41958b00a1372c541948aa0a13315445a2509784a6093457d5095806a00cc5825093887e10ec5ac4e5584063952844d0890e05424606e80e514e123ee02288faa11b42145568b5914e22c740a6843b01ba4232847c14d211b0114126908b8e0e1c0c3898fcf8e4e3f3a844c7270249421e2438412a10b00c401a8aaaa10703b416b830c9d5f00c475750818676417a83fc55116d541f6022804115090bde30b82f696232c44597824916412c4612b824d162122460228891164141ee57a8b698aa22da283cc551155941de31b8ec6a0eb02040418384a0e72aa42738b4ea0e31564510906f943615fc50f506d82621ebc28d506b8afe2782834c5591352268c2c089a492cf15fc4b35067927e251c202893ca0cb398405f506381ba022c0d780a70e2207d2830c55904da16740408384a0bf15744454a3f947a28ec2c58a3e947b16042c38a3ca0bb11ac53c505b96762cdc2358a62a0b3157c5775057828e04c2560c04700862b0282ac0e31c01414e33386710a02124c27f4fe596ea1aa45a04fcd8dc61bd274dc55d1c4f099c1144e1d89ce2d7a6e6c4e715dd31362ad8410988b01c403d80f501f63a6a3c5c78b0e090bde16282f698872db42a88af8986f11ec616c449081d3026180826d0c79225622480f508fe) (ReplayFast.packedGroup 6 0x18dc88ac26b0b41436e276810702653e8e0ea86131d950df6354837c800b3e8c002800321b5444e021814b0e0d0866126855f0406086238cc08300fa184c204c60506190196032805d015e1c64204511184b2443e0ab8706a21b00d43c68707001a101a885c0ed1d9544262e485d109651c463888dc49f8f3f1c03151079cb6438a882c1b115e92bee1358afa813f027c04e85d2a20703e42675101862e00b287fc02b044d43f61fa8c36a1f7181422c85eb0ba543e60bf817b1be143de2f58459196a43d616790f381da026a7dad085020e3ed2176ce610e620304007812e85cb0bb42e482e4859717ec16550f187be3c92877c31b1d7543b633d8644a1d718042bb495f8202257a7e9c1451fa543a627b81408f6b38a43da851ea1cf396c86050e580fe01ec10041198e6e04ba08bc119022d438e04480d50151438618f811aa1bf0a842e950dd87e642f286dc737026543661018232a1af00d421b8e28a1ab00bc072909f828e427a7dfc1211f7e1c92869c79d00cd434623480a8a19f022c86150cd8e2602a4234840e9b6b18a42d042bf865636d215ac2b50b820afa39dc1330e761072865c029211d07e62a881f8a193065c08d4fc38a3a3f0c3d850c783f63f3c3a250518aa241440fd50aba156047a1adc65d06b60d1a862c3f50886103a861c0e108d602a2860c08b015142fe34f854720e142f621884189ce7051c0d78e73026142ee1368084a17303ac10050b78292096485ac12f06fa42c63ba873892bf051409087250e62257a500c089140142b60898140a1571c9c1b2c74503e50d761ae83650ced0d5e3a281fa869f0d5c1a78676a14f09b41c24fdd808e3f727f9c01b003a02127e7ce5b1f9d36b60a783291b5a3fcc092509f808606bc715509d87ee103a84bc04707e63b4a19ec26d0b390cce0958333067a19da849c60b0af102560a68fc48127024c04a85d2a11f112c208508d859202fa827c25b209d42160dd8f928e1300c438447a58062054421e870888370fcc2b3841a83b3076476544c1886e036c23580890f4a130283ec4910936174a838c60f0dd53cb62a38f2c9c33151c70c506987f2104a16dc49f094a174a167c2cf05b6174a7acc1d71eb13f2e2768130815b02b47e58ef2a0b7040c195811e81570a4405547058e0a1dd41bd475b8eb608d2785c02b04513abe019814b008611047be4e57828e041c0d78e73025d37262788115028136d6128837a8437091c101821a800b1e5c71480050831367e0fa8dc902412bee07d8d9e95eb023405f4abd89da2b2254dcdb50fe20db2523c55114e1290e2a88b50947b025c6f84a3b932a2d22501c55115b10eee2e683ba93ff154459d495da13a2bfc59a832d1549216e06b8a92909b10b454c885288db040c78543bb857a428415d434d8c2e2bca035c1511539005e2ad828d0a72104c00b806b069a2bbc1dd8193034a2b2c52d808b09ca029c57980d51502126457a43bb802e0f3c1a68aeb00d617c433085370a721b4454e846d07760c94196832915c6417c574446d8ab6104c57785cd0ab20a340b381970576296c1788e7515ee13945798639109a11b46e68a190a07161c50b44e588d6038405743bb802e0d3454e85f10cc20f3c29c855b08262bbc36885cd0ab22b2c0d5810301620eec57b85970c6639d457982b715ce10dc84f80e715ca011412481511d5d0eee1a680170a72156c2098a9d1b9a41a21a6c5f10cc20f3c29c85cd215a1b4433385c30ce219cc2ac855d051a1af435a818f0342067415e82bb04c639d485080f7064a0d1c6d281ad13fe090c18685850c721d4c1aa8ea907761e043948735069a2a6c4eb8ab2869b156c209834d12ba41a442d840510dd0eee2ad841309ca140c39987370e4e0d341dd8a6d16b22a3c04580e10e4203021a6cb5d069a2aba281c55b082625741dd8aaf0a062b224aecaab157e140e0818145025d13962ad841315ba0eec56b406b802e17c433083cf0a72173485686d10cce170c33886730ab20a3435e86b50e2e1e140358a03057a0aec1318e7521420c94272818f033a03dc56e850312ba3692272c32509c9280e0cb81a1159501ae3898729002e17c41e786bd1406068405881a515d62a74081806b15d20ee6194814f023d01ae0b385cd215a0ee482f806b056d0ee654e810315d61c5c3c287130e520a3419283b9023e0e240a28aed06aa2ad2501ca0302ce1c5c3c280170be219841e785390b9a42b436886670b8619c43398559051a1ad415e82bb14b6140c13190a11cea06740b180f7064a29dc100895d93fe2572501c1670e1e398438b87850be219841e785390b9a42b436886670b8619c433985590aba0a3435a80a301160af415d8263214239d41928503067606ac0b180f7040206b44ff824312ba161454a8a0181aa03024ffc2ff07ce1bd473486eb039a0744754495d81ee058c10081ad0e2e1e1438987350ab6104c2ac855d0d7a090c2c2875307a60eec4ae8aab13af05144afc101025d0eee1dd906909ce2a9a3a9c6670ce60dcc734813b1d4116163338673039e07241b945038be217341e782bb057a428419286610ce6005c14686bd068e0674272c3bb15d5005e2f88661079e14e42ad84130a6e173485686d10ab2157414686bd157a39d43a982bd04c6428400b81930676049c2728b4915a62d0c5338b35006a)) (q (ReplayFast.packedGroup 6 0x119c4ea869510da206437e867f1cda27541e9897107de263c8eb88eb0792468413c85f313963b8c4e7486d87a6378c70285ff10da26c2704c5ff21d9119e8e78dd520e238220c0c18108ce14ca3fbc5810fed38266ea91c923561a7c33f89710de222f41ec8535131e272c2f184051c12355c4e6901b1ea546ae34f89d49d8b17b415d456d8bfa15b23f0c3d9075e0c4488e87e12011375634f89bd23562752436c9170f96273234fd1cf0d3e1e461f090be8d3f475434f89d3239e0fac436853f13963bc440687c308c2362429a8181131e37543c88ec513991a7e8ea869f239d47667368535131d475e1d88f78a3ab47441f5897113a626f445e81691396474c77847f9875e1fe28e9cdd31e5d474685f91cf8a1226c28e6cd9b1e650c2612e83089003200435f51cb83063b0a8e4c6a709b204fc2a084fe9f6f0c747db513b84f244ea8e3cd550d5234ea8e2d01b082a112431f51c39c821fb2372c6f70dc944f60cc8532a24f136429f8532a0e3060c6c44df98a8641c234fc69f0a7e1bdc3018d6a8f2319fc3c886a91bfd35a60ac913c8daf35a436c465b9bf2375a1c5c6af04ee17fc89386d70716196a0f6c3e703d947060b48f570a4d46fe1f382ff0c0e033c79c51bda0361054224863aa3771efc6eb45b18fea11942d851b98c0a131431f51b7878e383a8dac6a51d0d46ce0c18f70a363096c12151af87ce36fa409c3bf21dd1fe640987f89c2f181c70b51ad9a92139c63750f182ee43c28d5c6951dcd44a63039128a353097418250f7a1ee399a374c1831e491a7e34f853f0dd13f6e03e8fdaa34f150c6fd4e898d420fac74451a1879246828d2c4c52347116424551a185fe467e13c87b6a33b0fac6b5519b889210528ccc3c52255079e0f286e303cd465e30790409f1304040a28f889d1b3a3409843ed87da46562a69070a3270f1c8775191878e09f4891518f85e2084415a518d862604a41c18346a31318242bb4f378be2005c79b454b8d3e18442a5918887cb0f948bf44fb8d3e13ea8c5c61123130fb43755187856a06941a15185827a137408d51838d4e3a9a8c0c15d1c6145fe0bb8f24a2fb374c778517b8b9619da760c3151d8145e6026804f0af5410e2fb9042a2ef114c2385175830644c234bc205048515a62fb85870d2e15a281ac69f206912ee25d80dd0c3a16b42384475806a00bc23a4e639cc607d27c4cf89025d45ce081811ea2e300c401a84e8a2df1c4c852516d88c238527b6c3e71eb51e8e3d18f6ca2b7136433b51458b6a0e4289ac24106d537667ec91451ad920560728e728f83097c17245b3862e44d21cac4d50bf609dc35985d922b637643268657072915e6304869d0af10e5635987bb0f821fd440a85b3072945ae35981691bb3114c6ec513584f644d28b4c5bf0ba20af205bc61107d235aa059c0b701660342014c0290311459e08b8188a2cb0574853516380fe01e4182516181e602ea6eccdd922b5457e1348304987332740da8c389ddf0ef477750438b0e186a1d2c28307491176821845d074d45762c58a4a8acb1a24202856522b71354229852a8acb407c2b243f787ee104a877c3dd21dd456603387a9097d455e12f8242a2ab36ec17382ef04c64522768c5c90b9a17447684ffd84823ff27adc6a51eb5454e26a852aa2a303ec187514f87fa138a8a6c07d01a1452e177914981da0c3a7aac1771ea9451e0bb8f709eab0c6c1ef83a89c2b184c70a4ed7a062135c76b88189dc7162c33e85d51dc613e4178881d1eaa0ada8a2c26d088e16828a1c5ed0c813bb613d8eeca28305740a0513f84821a947ec836b0afa0dd4355513d8212050289dc60705fe17b431e82b70afa084489cc5dd0d06158a89bc23f041d3c162298f051de144d6110820e936b1a9409f84291dd614144da84dd1c1544ce0bb9131862a3b0a897c5ed04fa0ada896c5e90f9a1974368500d84da1682771c5f90baa13e42c5900c8fc33b8c40385af0fc144ae13e9020a25309e42f685d2a0930c6c1d34fa98be641247d482baa24f1abc2ff827707ae1f7c3bd87bd072a19642954e398be209f471c4ee39dc6378a80ac311075a4052281c58b0a053e162ac8f84800b010c0024f678d763d9a6eac5591ba93f0e0a88fc2a12f10bc84b40ad848e02b2199c1610665367e0a68d9e9feb053c7fa44c382aa130a753c6bb1d4d3aae0278eaa9b53114c6d44d798d6635e21bec15706f9444622091109f6b06ec7da4e73820e39ca876c69521d907de01881f6a1b7052c86d505b829e416a88dc0db1f2502ae06f80aa883710ec20d4fcb82963f2a84dc2472135418e0a39062981317b46045065829a04827d8c0d51f613fe60a58ff8a00309448004ec58d2e3b127f5c0f32235103e225840e9e5b1a7c7964ef3848e3bca622c5bb188915862ea8560877716ec1dd4f8b82c23faa4dac6a51f15030e06a80c291ff098c4da48018bae23fa3fbc69910011fc60a287f68fb309743f847cd8c061f623b1c2690f990bee06c82fb20ca1d8a3bbc6a10eed0d06020834086cf110c1b3457387d615ca7f4c69d1fd136ee01d8dbaa24b184c06782eea2470f84810510186324402721c45b1c8605ec1d3512185fe3cea409c81510261b0a88fc1ff03fa02123f0cd9b07190f2e1e587e0a23b168c2d38faca237098c152830ea233098c1125117889a) (ReplayFast.packedGroup 6 0x1a3c1d886f1227623c246dc9a9075643c489a91e90bba1b9c803880709c243bc8f746e789f627b2328c3d70db514fe36d86d90b5e194227dc53f138a1b9c2a08603226a198c330865f0cba274443e8879135237e42a1846107a614cc0b38dd511e217b42e9827b1046141c4db842509f51b9e29f866312ea27142a18461030614ca29fc573118644d48f4853f22fa3d3c4d4453f935214fc0d691350a82198432f90bf07c2151c77d897b21f602cc16f8cb48b1f3c944ba453f9352274428389b689d3109429f447381020802059c4c508b2181465a84a901660d9c8d2446f88a613542ef84050d5e155480f8dd70f7a1eec74187a10fbe1eb46ff847308de17f42748253087e03840a8858e8a8326a434789eb23d227942ea90070dce27942fc880709c21b5434d89b70dce27942fc880709c21b6c46d89350a821fd249ac8c307a61b9c71a8f47123637644f048db938a1b9c331913523da28848f58ee7145e1a6440b89df10321f2c49a8f471f5a236a8f6d13523d247c477891ed101d47c6373913523d219e4331903914163bc440384e11c6a287c3e589291e8e3eb446651ed8fa247b425a91350dce47a477888071c2235c4228881710323b9c34c91eb136e278477587cb0a9247be48d8f47118547b637391350bf23b9c34c91e90bba47ac30c857d136e3d4c4f0479f8baa10142298dd7096e1e7a8f5c69b1dcd37ee2fc86da859709cc17982ca8dcf37ec8f491350bba27b4347865d0c1e1bdc4d491a70dce401c4e288071c223cbc0b483e112e937ee6fd88c2a26b1a3c4f54dfb9bf627b26eccdd9226937ee347865d0dee15346fd50ab820605348554f038c1608fc25784a901963c0a8f4d13f13b5479e2a191e69af338446cd8d78a27f36044d14ec99d9244fa8f3c4610a650ce619c91348b43111c13385a0a3cb175c80351358cca197489a51e38c56174a8e9d1d3200d3606289838a8f33360439246bf8bd6385a2b4c5d70ad21e6435f506fa2c637a250ec9c50b1626fa50cca191442160450e45038a0641ba524c9a71346162c4d4478b8b0e15fc524458f8f16163a80fcdd7203e1a228c7c60f0951459e11e828105cd187e2eb858b2272463c30f4eb99d72095412b86aa9cb3178c32786471cb23922404c8090aa53b6e04f91669be71ee46f98f0f0db61efc32385a31db542ee04b8188a04f113485d5005989606d46574ddd8bf23b5a3f7c4611b391fa60bc8faa883f112480241ed8db6205c40c41eb827e1a9c2a48613019e0f9c0f681eb0fd208f4784902709fe027420f867505d61fbc1b647e987ce15246ee87e9224a10941428fb6a3c3107c25551df8c7e190c2f486f09cab091c72a51dd811202fa204c0ed081243ca72ec1f51cba275a8edcc6909ce34aa091c1510206048a3d1cdff080a1e8a712c4c50c0a389277cc2831df139f689c8e7d1de1476673890a48ef71f443bd51d782021c22795c4530fbd385e35d8e1686fb09641be46898d123caa2b6c6990ad946962f591a49e6f1ad479b4dff8d1237fa8b6c54522d944de18e91369ea317847a8512d8dda44b271cc3c51c713fee0228ffa89630dd425846df8d761b7a766c67d1d990cbe2f08f51042a0cba8c4c69d2311475626284a8a3a30f4c3e651cf85a246a225dc0e3097536760678d9c9f7704047dd51c99fa631ba4b3c1d312cd21ee2f6860710f5470e30284aca35712dc2ec861ca1a717e430c4f1f8c0a3c7a836c14b20d940d61028e26a06315542ef86b30bfe09dc3ef4fad8a9240ca7a6c6b51e993d6e33e85df0ac50f2e2f883ca9e73184c79c41239dfa048a295c6550a55180613c82e88aef0a6c15385d28847164c3518601084615da7a6c6131e6d3cd62f6863c9dc709ec7134eb78bae1afa74ec42507fd1fde86990bc8a7f14fc81a467f8cfe3ada3fac13f0fe71a9c33184fe8edb1a5470f47618bf240c22d8c6b10daa206c2d888188ebb156436bc59716e9196e3ae8e9c866308547a8876d0661195e376877688cf0f5c2ff82771f590e5626c8f8c8717195c1c583950d2a119c4b883c721de46dc48b88bd1e9a20642328dd71dc5195e79a846687170e2c29b84668ca71fd43dd8524871726f41c5846707a60e5434a85390dae263a1c5c9bd072a1a54233838b0bf214e432d898e871726f41c589450622119c29c898f09aa0e5434a86af0cfe272c2aa87f50f76375a1c5d1cf062619fc1ca8695137a1d8445e84d50d5e37843f48375045e0e2c4e585550fe61f6c3fe87f70d5627342be8f528717119c4e7867f072a1a544de8539131e1d8445e845309aa195c4e585df0ca6245c1eb838a8ca7263c2ef83130fd208bc09f89bd08a646fc7ad88eb139a09d42fe85810ca544766cd87ce872b27542b98395239d21b634783cd0da10e568e883e9122e21b42338f3507a622f433f81691ef20e544e74f798dda386279ac53713790e561ca8ee38a72263a6eac3b123863de2436c3e112e11f863508f3488cf119c4e941359cba04d23b0c4d523811a7e0c78d8888cf1a7c33f8dd508ce0f4c3b083dd13aa245c34a8ee28ec3119c34f886d0cfe275434a87e107a625c445e894507ce0ebc1888917223a1d823f0c6950cfe25c43f08944a343172415d486d88ce375434f867f13aa1a5443683d3117a0f9c48b8ee38bfe378c40c86fd23b121b628481ad0d3e)))) (q (q (ReplayFast.packedGroup 6 0x8ca905c1751be108564df821511d1160e476857f0b063802543c0d701c62a1a80fc039203d48261308e14a40f16042bf89e4a40b48140d781b114f9290e5218aeca40b2ad40dd8a80a40700e42ae855b012e042c0164e9581ae480405f46798ce615743308679068a0d1c47f8e94a40339844f4c74303e523d647a89e8a3fb47f45b051fba3f62bc27c0c4411f0147fe2ad8c36a3fb2dac2b38b1ca3f72b942b38af696cf2d9c5ba47b589da1ed28fcc293052a2bf28fbca6d09ce29425b3cb230ace2d9a8fac26922a137366e68a9ca3e72dd45af855f161d40b68168af6a0b317343399058a0ef15642269076a3e3073c6d2511d9ea2447480a51ef84da38528f6c26b124547a62dd866103521b428ecc55d1ca94756573828f15d546a64f689d522fb144c4d6517b81e60aa40ca83d11ee2457a8b4ca67168611ac5a24e1d9c3a2ac28adca5b15ce0a445715145844e0cd415d4ab3956629fc0da8acaa27709841214ad1959a2b441488a58a2732b8c574832715d544d61d483d0a2432c04593829114cd43e6128825515f93dfe7bf836a9ca3157401d82631ca2089a878d0f90751416687c83a6a06f199c33985590aba0db43ec8faea05b4164571501f8336062c7504fada1322baa7bfce9306dd3d3e2e685bb05720bfc1808dfc9e670cac7fa4f0d9546139c5944ef7961e2cc41488a789dcf2c3c5a0832b1561071633386710ce619b433081cb038a3aa247ac91f05e623d2764c61716613aee333867305ae0b4c1b54e9582123a82749c1cb04010a8e2ae82a31cab098c113434d95ee0d345734e3795de29b456b80dd029a4762717cb0716ca157c5ab4a3d822228f270ac44d12451f760a681f28adb38d43ee856c9bdf0e2c4e84ded922a0bcc4744a3382ee0f7c18d813f0746068c5194d8f9f6e363a6f1ce3512e53766302804f009211647174dd58c0a16fc247863a9b3b385449a8d9c9b6f1a9c18e8676948305e46f7485f90be218c0424a338a9207a2517c15d1eb128468a2838e8a431ecc2904a07a05a201a4bdc0d11d963c3249ac445085514ce35c917b0a65249e23180cb09652496076830c924715642ce48db84ce089a401cc9f036a30ea3face1109c214a429385ad0c9e378a322c69b0c891fb6048802c8fd33bdc29446e78d72456a372c6150de91a3e6c08a410a0e28ca33cc17d007600e41a4465f82ee3b0232cc7290032015408f461f88b2475227dc58b0b02277a274c24f05ea1d9c3a7870707db002c10b42998a6a25ba0c0c0451ca905f627d817d07161b9c0bec2990ae622dc3fa91e902fa3bc44038d9b1c22375414c896b02d238f429385b50cb2135c401899d07a642fa0bec9a107da0a64347865d02fa37b4508417d9bb2267c3fa91e90532198c32e8df90a8611841e9853302ce1fb4473866308c20a642a1853302fa060427d87e90c1e19842f68db704f6217c431882309d214344ce43ed87da268427d86151baa0a6434786e487db268430f87f509f647a430a82990d1e198432f865d11b6143477888071c22366c1f68679119205a471e8f050b6a27c445380b71ffe0ec449a48db934213ec286868f0532185433c8e37140d229e0b48f330cb2149a30fc9a10d1e13ec6ea86150532187c372c50d12fa19e637b8e188c3f47a427d87f51c6e162c2ee86630c3e3bc440788070fa2384428688a70c3212dc4bd461f8cf247a427d861f0fe919e633c868f23d213ec3fa86150532197428688db145e183c37248a78b5a17dc2fd8927124a248c7d68e3d114d187e2c585f3079202e4778880f1d061f442b091390c3e100410884b522d2122a71bc61505321a3c32e8ded8dee469a6eccdd512d51fb61d887ed1c823a4a46dc8db11cd37566ea829909f61a3c37b89a10a1a38644ce4dd58532180c27d89a10a1a26742a39040945f151c49149358a8e23e214cc299126a26b2510c5ed2241283e0d4848a941303b416991a892f713ec4bd8985871626224bdc6e71311236e2c585fb05e637b233fc67f1c090ce630284a8853325ec8f48ef109f61a544bd880709c224d419c86790cc60a64275850d0fd2236a14cc4fb0d2a1b542ff89350672244442f886303d6267214bc29901be0a5a4bdc68f135624d66c084fa8cff3a5433f48db941e40dc504458f884a12a219cc4fb0b1e0e2c33c91e909f61fd419c85dd0d2a22dc1ec8f1c867325ac34789ab067222da328c3d307b63dfc488458f8b1e194437387f5067313ec34a91e90cf217747788f1d100e0f4c1ed84e11c6a24443328ebb06722692328c58f23d2194440c86fd1de21b9c3fac68f13551b9e28984fa8ca313ec34a86d907b2144c4b5458fa3d21a3c2c788190dfa23142ee9007116d163e27d86951c6a1b5436c85a30bfe0f4c27d868f0cf2199446088c5116e2294764900689f7163c40989750ca244d48f486e709f63a4c4038d9b09c214fc1ec88c28ca344d437386790ca240e44db85490fe9194633187e91389163e27d858f226a47a43738e93100e13848f7458fa26a47a437384fb1d26201c27085dd0cf2198c71a88db0ca2163c81c89311f5a24aa46dce371235163e2ff86db07a6163c0bb89748ca31fa4878898489f744d437391e90bba236c4d49007100e138427d891b12ea15062ff865089f7236c4ba913523d217744d49007101e3a0c1d584fb0a82) (q (ReplayFast.packedGroup 6 0xa3458c8fdd05ea2d5c1628495151d0b0e00d8b37023a0aa4582921f165209543a382bf8ee24872154c7470ee2053c15f40c5837202fe5ad8499151d006e5af801b05862bbc0a680c5017e00c42ac859f16ba2ca412b80e3212a17342dd8559032e066453682bb0552160c477475783322d0a20bc2b907a10b0e0c780c48037031400d87270aba0b0c5368037012223fc0ca8b0516860cb40c68aef029a047c07f81011be2012c55f42c3817e006c72d88fb082e2a3c04482c3014d105e47d8417017e41dc5ae80c500361c9c0248ff3012e2c14129875715de05347e7811f051a03fc6f88e8b088228241608ebf163123ee06280dd01aa2bbc547875782c6070c6f444c385ae076220bc32520be2c141968b4303320312161c28d05850316062801b15ae040c3938236818b0314577832520be2c1419681a31685031656b80c514da02fc00d8e5b214a0a341548b29058709a407d830f0c722d7a062cad70206425405f801b0e4e0b0c577814d023e0c9482f8b05082e03141278253165241dc5ae42c382a24864081801b0e4e047c192832d20be2c1211bc151023d031605f8ad70206006c3938aef029a047c192905f160a0cb45a180c516521d8c31c91e922f50316577814d15ae00c407187070e3e03145479105058a0b1c58c8353169d031605f849916b502fe05f8b29018a2c64018804504920b0c5778b59046e130a161c0bf1652006c39c8e5b242e0aa485187568553157414682911f4e2c1205fc01b0e9a031458c87391cb638dc54780bf14da02241548aef014e0a348ec8ec716090aa671b8a8f017e29b4044801b018a2c6439c80450586396c018814d241e2c1412387070e3e03040dc8b4f245223ea05fce37151e09a40628b190e72011416180310aba23fc0798b05048e3dfc1548195060a2b5c160808d033e2bbc0a681b10e0e1c7c05f4f7f8aba23fc582801b0e4e2d0c196819703422b5c5778103242138de00d87390e4e01247f98b051efe2bbc0a68e37006e023c6f880ff03522d0c728c32d023d38de01880c51632006c3a687391fe62c1412382c3008a3dfc577814d14da39445a1901f051a066471b501f960a091c0768269060a0b0475f4ff3809209a400d8e5b0aba00ec82f822711fe0c941468a6d1f9e428c0a28ad7147a2afa7bfc01b0e9a031458c8b05034229b4763c1a31686394614a909a8e732d6407080e514da068457740c585862d6412f8dfd018a039c06d8b2905a62a3a161c42d058503160628359157e051412f8dfd06a62d3c84a80310b86173471487372442275c91582eb035a06dc85c8aee818b097c6fe82c106a62d3c1ac8abf1ca21ce439b876b0e423b1c59482d3151e07040624ec784be37f416085590aba093c12b8b0516ba089c2cb828d0c2a0be200dc733003639461ac8353157e2d3c4eb81b7037a2bbc3abc18f15ad105e21682c323de489c5ae42c38ab20cf442942378ab2185430b859716b908ce0e4820080372c643ab87450cce170c2ae823706aa006c3758b5f082e2d7412682c30466080c5828265044e005c37842c3969e199c2e186eb23522d7c2e6867305820b2416183db07ae2a3c594826901da0c3431c8e51075207547654e5196b222b40e48aef20f6053407281f4882f170c5af85cb0ab2167c19e8235888e12a200dc15106aa2d3c3ab80310aba394400d8b5d0882484c11a8203160a00ec82f8265044e0cd47778b43082e2a3c06c80d51d8d105e0258559147a2b5c1c4841712e508d68018235151e105e2b384a316ad006e20b8355169e057402580450eae09b47bf8b050406400c1198a8f05820b0c0f080d11652006c0478ff314da10b480f87029eff09b42ae803b010a38542168b590e0603840738ec794da23fc5944e51849209345948f7f16b9105e0ae804b0ab201f420b8247049209345828b2916ba3944763441781a601f402285590e06110419e8b5c846f2c6402287570e6600c433386730cda15643308abf06e6051408089d7026613ac9148b2904922d6c915922300fa034c9128eab0e062a3c5ab82c5082e08da911c1ad2446080454781b515dd48ae0a28101026613ac33386730cda156433080811d563f545ab52258cce19cc33685590cc201f406980ef1d5648943815223835a080457780e30e0612645ac84a3244548a60d69229151e03b416b81d915ae06bc6d28aeea45306b40da8fa515dd488613483531bfa0d641698b4f157e2a3c0e089d6a42701141268702a12b01140218b1906b22afa7bfc5591cea2d7a117c22f212a03dc1ba86670ce63dfa84ac37502b63eba80fc0e101aa2d64547804915f51dbe3b790950286054c0a48aef157e012c084901f039237a284ac375045e42547d74ebf808a3afa84ad2130ede00e41258045009604246f88087244248a475fcb05212a080c75f52298aba23fc536802f1ce2483a910c22f0ce6199c1ba836b0ede056406992211d262bba909c559085a2d7c9098b5d10a6489e21a8b5709262d6a3b7c375243e1dba912cb59244710c45ab522181ae03745478a6d03be0b5c04780d301a1487e339866105460d1c850476f9556053c1258b0504060cac119870d0ede0dea90ec14f06f5486e21691ed10a548660cf8b42a42f0684536521586ea08bc0968faea42709ac31a859aa423053408f520fa3b20a34053520d8496) (ReplayFast.packedGroup 6 0xcc024803d15e610fc1a680ad15ce29a407380ab0e9e444c55a81091be2023c8ad835915ca3bcc1928dd08157047456587130ab6421c2098a5b08d2022c05540ad95e6156c05680e1210e296a056c0c515c60aa4572820301da0d3408e8af715e610fc1298033009200f42ae855b015a296c047802d01fe042455a814b1ff502b6572804515962bdc579843f15c6094c019855b011602b43818e5b066f434420940ad9596022c572815702962ba455a8aab08d237441928337015a0a545754aab8ab6104a1a6caf715e610fc54e8a6d14b603841a68151018a2b8c1548ae50406011457b8253006600f42ad87031cb62aac5658abf21812aae1548ae501da01242ae855b012e28f40168ab501fe3fea1a6caf314da296c0708a9d15ee10fc0628ae304a600cc024803d0b8617342dd834d0c7e456c15c8839155628f455a81450ab6371c55fc46908252aae41c8a5b153a2b2c851871302a21c1a547cae305522b9410180ff011e03a454e86710ce62ad408d81951fde2bac3928e5094db156c8434a6995d22bdc3548a68818b2bdc0628ae904b247fc579843f0aba156c0ab86a914d223fc8ec8a5b051a104c1b380e108d22bc40238dc694d3170c2dd834d0c7e2792062caf723fe2bcc2ae855b04ca417c8408227064a0cd454e8151210e00c4146843f0b9a16ec52d82bb01c23f3c90980c515c928fe1368dbc91f701243388673040223ec0e4811a92cb15644b2885493d3170c2dd85590b2e47b43204935828a3eea47dc17304011fb600891ff0fd905ce0b9920a8fdb00441b385cb0fd923be1b38b608fdb170c05e84ac8ee7156c2098469090e438c538476f828a475a3b4c0f9037e06ec5348a550ecf056c749459f8ab2167a3abc433221d167e31b8e3e85ef156c84741dd87621b020bacb751d922db2031c04b02220bda00fcfbd014d00460088aab0ab22d6c0ba84eb03ba13dc5ab80470866064c0d3819d034a2b5c5a18aef14da055401780dd003e429438987b30e0e006c2a88b5916be018c59b908106b2167c74747498cce19c41b2c04b009e1402161c10702610abe15789d082eb004455581751ad2077655f80111556064c0ce8ad715de0b0c1b2417596b6004455580390b9617340ba804b02b204247ac81e11be206940504175957e05d43a48ad682eb2d6c0088aab0072199c339810b02ea07747348df08e930044555819d035a0d94577473980923c5a2c1c73113d10d960a380111556069c0d28b4314da037400f90a51cb60d9217dc2c705f50b0e0088aab035e06d456b811d151d0abe2ac8a3e845f04246f841338c66165a08ec049240500ee2ac855b1269007e146829505262c148ec8b288037146c6c0851e8023004400d8b37023a09541288b29243e2c12008c01100362cdc0a7801f157e04040998a6d045e047c39c803a845f006c59b855d064a0cac1948b0516860abc1154133803e2afc080801116b2006c59b814f01c200ec08f832506562c146e58fae807704040218b5900362cdc0a780310ab2156c392872b0e6238a4216843116ae10ac2758132803f00445ac801b166e053c018804b087a007c395822f00762a3c02087030e9a0b0c582832b20b6047c56b80ff002a085c17b8a6d052a1d5a17bc55d0ab600dc3f642c380222d64117843d00362cdc0a7803b151e007c395811d0ce619841618325068e047c081819915ad0b0e00d811d243e2ca40208b37029e00c42ae8dcb1d3608ac58c8b5d051a0bda01dc01116b208bc00f872b087a012c00d8b37029e00c42ae82c31652160c582803b147a2b5c081811f064a0ca46e58e9b04562d0c58c8b5d051a0abc9098a6d1cb602fa2c1c01f0e560b0c594801116b208bc21e804b00362cdc0a780310656416c08f8ad70012005451e8703006e1d345368291042d0b0e00d8b37023a487c582905b15ae075475d910a845f006c59b80d301ce036c07080e516522a3c5368aef045e023c0e48b19057f0b4c068401f80221ce400f42a984ba03161698dfc803f00c40088b59087a006c59b814f1c52011458c800900362cdc00f8dcb160a0cac425401f864a3fd2008c01115ae040c00d8b37003e0c94062401f8036004456b8103166e007c062c0631fe902fe04580df014d007e0088ad700362cdc031814f023a00c42ae832b06522c145a1921f1d3608ac6e582af16522d741468b1914da037c02290a30e26110438340118022063c57740118022035c05f401180362cdc031855d00220c941958329160a2d0c01d801f0456372c157828d163229b406280a7010e37c40889215157d031638987170ed6160a031c559048a096412a8b5d165218dc226859a8023006c59b814f055207cc0628b4f035a00c42ac855d057e1c4c3b382c3160a00443ec8b190ede0b045ad849316ae10cc5af81810c720a34183401180360474339866106922c1459b814f16521d24008819714d900460188291014e3f3c417801100c61c0a3a4c5cd0b760ae40ca82b68587006c08e855d243e2ca4161822b1b960a346228b1905ea0b041628ecb151d0b0e00d811d166e053c01886730aba19841a3837b1fea1dcc004800f1c5206542208a6d16ba029c14688da857f006c15f8b368553006c59b87470e921da41548b050b060c94161458380362cdc08e921f165209540a780310aba3a6c1158dcb16ba))) (q (q (ReplayFast.packedGroup 6 0x4cc0c78a58826706ec2518a4e825b018c52d8a73025a293c0e8813314e2039c530816b02c640da0b5c06314b6034c100413394e604b424c8a4e825b04b452a84ed00c6296c06d8a7101b22984528805b031e068c52c8a670ed23eec192832d21422972096c063033a296a031c06301ba035c5279091093229ca031c13301ca034c2e686730aba198401b88ff00c6216c0d48b09011e2d140cb8ad9074e04b4117833706962ab45a8832d071206cc0fb88a903c22da2096c06310b6012401b808f055e37c2031c037025a157409988ff01ae2a0c2cf817300962a440078357152a157c02f80d30ce61984031816b150a09741ac8085151205642588a7a82d7003c1f9855f08361e543a687550436102c19284e71ba229ea031c037025a157409988ff01ae2a0c2cf817300c62a440078357152a157c2e686730ab2131c0b583590ec62a1454583a70836159c3ca89730e9a086c1d6821882d7035c096800f02660d5c54a855d11fe2a0c2af86730cc22a24258816a82e7035c548800f02660d5c54a855f03de199c33885590aba29f433c806f0a0213b45148a270ace07c454288d10fb205cc0f2467981ae29f400783f302660d5c54a855f00be034c2ac905309da1064514888d0f2a159c3aa8a85081609742739037010a058453d459f8266035c0968445153218e454b416b834a29ea096c197025a012401b808f1be203fc09983570aba23fc24c849502d50cde0ef82d701a10abe3388673055d05ae33986610cce19c429981330552014c069800f006a17342ac8b1f16162b6c5628b6316de080c19b83f30abe159c20d88d7146a1e540ef86f9075205ac4c34357889a167a19bc1ad0366034416b8b52825b023c02480371be219c4339812d055d0bde1f984188267038c07286710ce62a1c5558b2d0092023c01b8df1026604b40cb82af834a046a099cabb0932018c33986610cce19c429984831f3e005c29d40ab848a095c12c82530cf22c92033c559026501867ba90c0807b040c0d88d9e802304943938356801f004417b80110ab6421c0078067049a00f419b801123fe02ac1578b1d0aa20182157c0ab007a003c0338253066e091412b867900ba00448ff81ef0ab215741218359055e310c2a88b09044e0a8c00b8a210ded19e62e685bb0aba2bf48a2905e855f15642ae824305820d4c05582a9055e2a7c52e8b03156e2a0c0db91dd1b22275a157c55d044e0a8c51082ae80c319e4030805d048a15745508b1114be3a3c55c905f044e0c941468fcf20c61d1456781f5036a06dc54284c3162d19e6030805d048a15741ac8aa114be3a3c82f8227064a0a348634067807a003c030805d048a0cdc00891ff0156157483f8aaf00ce417c1138325051a19e48638a76898703b4261406780c201740558e8f06a60d645aa8ac9036e397201ec00f066e00448ff80ab21020d9c747819306b200f483f8814807b4204747835900ba094c5778b07156e2b342a88e72801f00448ff80ab0ab6003c8439090801f02ac01e8337002247fc7c088ef0ee605542ad87a900621c0c0338e5b0e4e1e74209801123fe23bc055855116c211a42438a710152003c00990650a0e10623d4c0ab007a154419b801123fe3e04477877302aa0dd42ad9087082623ec5368a7108d21e4e8738702807b00442ad8abf002247fc7c0833711de1dcc055815506ea00448ff803d0ab63134209806f090e4244536870300ce396c3d484bf16c229c48608ad90152438c3c98a9309da28f45614a6d806200cc0178b0514a11dce5348359158119e65368010866f00442ad8679066e1dcc8438a7694c7040c3844773802219e419b80ab23fe156c209848714e2298c354855113a119e633385cd0ce616ec2ac855d048a1dcc12b825904a609345928aff162608a411382a3243e0134154867915351dce122855d167e09541258251165e2c84586804d055208a4151921f206e19e60c98678866f0cdc0558155002247fc7c0877301560374017801106ce2c6c5b24773802247fc3b983370156037401781551f020d9c59c8b1b808e39ba47dcaad03262b623b9c3370d52274219bc0ab002247fc83f8b1b20f20374017866702aa3e0401e86710ab2154459d86a904b20cdc4778b61008e3f7438187130e4e2ca42838773189a2a4c0378083147a23ec28091fd14592ca62e185cb1fa62b0c0258a3d095923be1b38010866f02ac00891ff01ba280c477808b005e156c7ee8713066d2c6e05580dd005e055400891ff0ab6104c1b384690326280c04580a90e262c6c7ee855116c12c6e2a88aee9633095c1278255161a420459f4b07a1023a3c58384ed06b22ada582ca5d2102298a577c25904a62cec8408b08845f012c11743318d160cc228dc43d097e394c28d4ad78362446a55ec047086639ba555c0e301ba2982534c047008a2c6a50acdef1341284e1228dfd1d1d25960d88e632209216e072885a92c728542c08a1292a327441c58950902b2b745b58ac910aa205247dc6670ce615642ae824305c20db242acabd16c90d3631c86f6823b09547fa40ab8156004408e818f03420674626808106991fb62ac885512ca481c2c58962869b03ac024803d0b9a15742ad88fb04023a5c016411d8022170c2e591ff018b0d9c25640ad820e41b2055c0110fda2a042ad908f23fe2bdc0628ae304a6) (ReplayFast.packedGroup 6 0x3e2a23ec437006a03940a9870288f300bc06a86fa8887123482244218fc2153a20ec0470a2a141c3fb441b86d23cfc1b6435f80a62bec31b8598867f0374860433782ae039c1af431980663df2184c15101ca414217ac17d06320d2a16ecd811bde141c4c142db829604c2050c285019a0282166c5f1056a0aec103822885670db43ec836e855f014c0258e7885571a1475a9152845f00bc06e909e843300d423584371da5085e1e182b483ef1a841f08e8483b334945ee82951a0506562f486030c790636196832b17bd06160be8d9482e70c44233416b825a13e2099ce1f025b377c75b40e99b3613841ec853e81a7317c2a88c74818f17e430d408f85060f747fe407780861dba03ac0431d3d01ce1418f7106361f2c12086a5224a2082038c64f1c3d01662aa8e6480af38f42da88a680ab32cc6128c8680a721e4029838b0a26014e03b807300ea01c442f401f8112035400f91dc80a33d441d6865a807f1a9c0be83130dcd00e62028d7e801301140208ca91926305401c800900a22ec402b803f0bd636ec02a8c91195a014c64a8291107220d4099855f195611f4653405381da0c2201fcca9007e016465580451926015c01c80531b7632440288bb108d620cc44182910abe32543158cac80b3011464980570072014c6dd8c9100a22ec465484450c6218a47dc8c95195a329c148855f1069014e0208c151952016402b8051176201146498ca91b7601546488cad02662264442855f00a63ee4653405780a22ec401c8045192632a42f985ed00aa32b402b844500a632ac099888480af00e42f98041182a32a47dc8ca700ae016624a8caa80af32a40228c93007217b402a8cad0be601445d8813308d62212028c039008230540228c931952125465580510be60ac42f68c9100aa32b409980c71131015613084470ae2166a028c041182a00e42e085b9158e2b1423c8f9e8013002402c8bb0801301541468051008230540228c9305a632540048057052232448278325066a0cfc64c8ff518a101660d4805080ab014401c8041182a034c5d880e9011e0acc0b980ba80a711142218cab08d6329a028c0451926010460a82d3192a0b040038057193a05ac0289025176101460968c8d008a324c0208c1505a632540b582c100720144029805500b205cc7cf82b103363244628832d09d105ce0228c93048202dc01c80470be620fc2b68836825b01146498041182a0b4c64a812d02d70114649828d051e36ec648412d808230540228c9305c2328c1698c950582001c029805500ae0bd43b5874b204a07cc5d881b3032e320a069c041182a011464982d3192a0b0400380572049031e2af803fa18a329a01cc041182a00e40638041182a32a45638ac505b6010460a803901da03bc655807b008a324c65485c90416090c2b88195195900e60208c15008a324c654803f158e2b140b58495094a127c16d8cab0136082c0b9818d0ae210a465681f70266085c01c8847104e223c78180850d360b3442c83df209a06140b181e8807301146498ca9158e010460a8ac502d60b6c10581f7031a109c2b88173094a026c24a80570c7e00e4651835303b2073c5048c9919063234146829f01a62ec43a7916e807301146498ca90aea010460a8099007e2b1c56283d300723144504828d025a0a7c14e8c911762002c64e4039807236f47db836c80170144006800b0012001c029832d0cb23f2210bcca900823054563816b158a129404d8573110104ce0998617192907de6548045192606342b88cad008230542528495195609740cacc950c7e185c43a418d99520114649816b158e010460a8ac505b6082c252809b092a32ac023824304ba09842b98c950c7e32b430b889d0ada22820b9c0830842090a0b5c041182a01146498ca9158e2b1416e82da826718540228c9300823054169825d124904b614d82a705b5034e654800b158e2b14146812d05b60a7414d80d2825b0a3415582a701a732746488327042d02968008fc120b501760df8af480b7247c01bc3d9121100560318015006e068455a403b801e100470e4037802a069400a80a5006e01740d0806300b6003c54e8a811596139c08080db240a0484579872520a600ec3988fcb15e101762ae88ff001e100433080630ce606340ca8a9d15c62a04575834b09ce0cb406d895315e60d5c81640378aba005447f806300b601743388673006e046c0c68a8e814b19c400a80630ce6029457380d91502432401b40a58342005201bc0370aba156c39c401580c6016c00784010b9a16ec09680df0266414c01d801516562b9c55d84ed033a068c5518f0d057604047f880a511ed005681b812d01aa018c069800f002a0aa45408a7d1b4a06b402f819d14f5017e273895e802b40dc099835720a600ec09680d500c6016c02f805d01a6003c0b5817315ca47ec57883f309da107439d879b002a1d6a0b9cda502e6161454b41739b4a09a433385c30b9a18e48fa830d002e259c8c586f282d740dc09680d500c6034c3338673156a05ac53e4133825a038406f8b2d01aa2a4c154806315e6034c3338673026605ae8f88372826704b407080df206e2cb2096c06314b606740968a6f14e604cc01d816a8267003c200812d14de29cc8fb8a51026629520b5c4a314e2036c527413389d604040318a5b00b63f4c39287310262)) (q (ReplayFast.packedGroup 6 0x76437cceb1107d163e30785470b1d15de22986f8815b041c21e80ad1b021a4a271c15102aa055c62d445b8a76138c8a781a507f2122a225c0312115103e87f840e8003010c17680c100021bea16ac20505aa01342258dbb0aee116c84e47ef88c21fbc7d583fb1b3924be2a88cc8925b154463c492b81da0212494c927173a037c633492781c2039c5c8492199be15446a1490d98f215446314261809a0984042490b827e106a46cc5511acd0a5614a855f11d9232e16f84910ba5227e46d8344911f342469c832b18d921261ec81691be51fd618b82268aff111475541878a8a061a295c57f1ea109ce2ed86b104e617ec179861d0fd611942958d728fab020478047bb977e33cc2358cf6825b04b43b040598622016209dc24102751a367ce89610d1a286a3d7c5fd0bf224ba3d6c08b02d91eae134826505691e1e2f486030dda18ea3bec1031e651b6608083b88d9f035485146938296147c3d782da8ca70384860460b8d2a1b522fac3a71fee19cc19188f6803f06fc00f438d875e0e322f7c50d122516be6c089108b5316b42d4865289eb42fc8ca814088df430c235878683db3b940f64399a37607b21cbc1ed0db21b6c3df8f4085df0c4c1a24285839a35a2140c0d51cc61e7209dc60b1f1e109c06783e705de0a1414088ef005a04ec7b641ed872e07b440f8f6b1c0a282c50f86db0bfe1f2c4944397903e3d8a0f6c81f1ed6381440881ed0db21b6c34d85ff09ea135440f86d90c8e1b6c2d685250f761eb48b885ff0d360e641cb8dfb1ed61f542d7853908de3f643e5857d145637fc4fa45af9ed638144938931113e28b40b481eb11b113d649b8a4a83db07b42d19006873320441d58f43072e059c40f8f6b1c0a1df429f86d90db61a4c34d85af073217bc4b943999ed6148c7b888490bd60e6449986cf0d9a13d21ccc8491bb217ac35d85ff146236c43678399111e24aa2d7c5ff1bf638144ef87f50bea242a1cbc8110a46232c2d783ab1e861eac4248f65121a0f0c0cc81a903460e5c36983071d5a1bcc65d43978d7613148d28401001e43ec1cb8cb30aa232fa486c5af11960f1c3d544f5878a1aec3028459098a3894733826b060a01f40769047144e32d42568c4d21f60e6427a4849878e14ea3facf6b0db21b6c34d83c714611eae40f8f6b1c0a25cc36c86db0d3617be42485ff121916be465881f1ed617bc514446f8b5e17fc23745ef8fea1eac26a8f6b1bf61b6436d86470d261a6c2d185ff22e2474c2f7890d10931f2c4c145f58f9626022f7c5f50bfe16bc51890ef0d7645e423785ef1b622794262892b063628cc46b865b0d921902237c849124211bc4964a318bfe24de51887cb126d28a6465881f1e8a249e702897321de24c2465c81f0efa3d2440f86da8d2f37bc465459584b61a5a049c093017508ee11d8595236919be22684ce8a0b1a9430591791c0610a47a9823f04c21414819866f1132118c77584b3089a03bc6da809a8a0b04fc49388990a09289e22c904701da37942564a098d623caa362c5d70d8a1d82361c6c30c96362a4dac969075e24f24c3c107037a05b24b3c2c70fc102fe06f82491ce202fa0e2d09b065a1d44395821880a7014c0e2496580a64162492c053223d23ee0298d8e91ef014c78f418780a6061a22ec05308b923be0298fb691af014c8c148d380a626d2468c0531c85233602991009047014c41148c980a62bea3a9c0530ea522a6029900e914f014c7c248a180a63c2244ec0531ecd22660298ea48dbf014c36f488f80a63a9a446c0531d5122160298ea090f3014c6fa487580a6382a22dc05308b5217e0298df089bf014c26f485b80a636ba42cc0531b5500b6029802c810b014c042484780a617b4807483f97ee0a4468541eb80a607aa41ac6110c12090a419ce47038206e46474827829204ba25dc5d9097519660b186588eaf011c3ab418180660602198c5e106611a2e2e7868a8633011c18c48158d763be201bc3db006d014613a805083bb17940ee47f981d647c23d1c55d1b6d177e2ef87a28ad319ec2b445658bbe159210cc14504310f7608183b885ef10bc17b40a188c60282039c3dd00e5002e14a800a8fef091c86c47ef8a8a1fba0cac6ed03291f8606b91048f53136c74e479d81aa477218fc31f23091e6e0be918c8f2b05f477f479382fa40423b7c17d20310d160be8344869705f41a5434782fa0d1a348c17d0d21002602180088ed305f4766468b8b823b42197c68b065d1d8e34387f88eb700d484b475582fa408a10cc101023d004e235910d0e2602a4003801304311d3e6e48dc08e9705f46e5473b99f6357c0dc8c4a871b1bf43bc83112012169c1c6411586e60dac08a91408e73014c2e690f08df305a47ab8e3c8dcf197433185008cf347946ef8760859f0b3c20444a99c4a399c13584c50c0a116425490f7088e248a32dc6bb08b213142f586050ab2402c2148e170b3212b2052c2030149129e25384a10ba50d260be83488cb33ca4100464f9cbe006a314c6291b02274428388d28c53232c464850d1199186e0be8dd08c2f03ac6d2459f82ba37241a8459b887a10cc6004599894e43ca2bac293017d15b60299026863310d418c4567805e1e4a274c1af026100f606b803c8963035c4b244a58e421e5c06080130831102e1f9842f0815127e132833b2076) (ReplayFast.packedGroup 6 0x19ba60ec5c10b9218fa50fca1f054a008c88c49f38a1a141c4f94c1b997230ac0df8cec835f06cc0d78ca2977b06c4316409381e62bbc04948c5915623141d788ac94ab2ef452a8b8a8ed330fc65181b519d5104e2c587688007105420980831e15000617680010df61c7c0018f9098330cb47c44c17996e06f4646495382fa3f423d7c6850d061a1c4a946db8f5e1b6a1ffc449088a0ffa511c67b1eb90ba62e082e88ff71a543fd86aa939719f4355440593962684202898e941b239c476840511c901663598058916730544ce88b18a2626da457c8b111661014457468f8d1e283428685071445305628685071351304e47383b112d524c62028930982313342658084981f3ecc0974c0d84f600b242fc6b91c3518b606b885e8767250c1d988e88c47188c316421b801e10045878b231dce47cc10d48e18c7a1f4c130432b86560a4447049e98b8616ec4f4863a98170f6480a8d831ed5301e6c0896a8c5b18b42e94abf831200a40888abe980318142594b65801e10ec2178b6497771a9c8d74bb7a34a14ea5ccc875095d2e2618083030109264e71a8992940f281c7a146af8d5e1a647678e3488ef11dc3204b818bd646e25b5c3d907312b26007840110a62bdc5b58a7715ba43545644b7b8366357a5b4c5d71c452d8e507853a94f706bc53d4b618656340a4c0cd23192e26046344985930a07060e081bd037e305a0e0cc1f038232124c2cc41194a06ec66148c1930a2742098c7f10262041c62a477f915a22ac46388c10efe22925afcdbb0792372a252c7f1094a1cda53dc147020e29ea274c10709d12d7622c918e9607401467d4afd97722ed40de8bfc956f31cc62b81bd18a5004e0708012822b19d408a4053839e014a469cc3919cd23460ad8afc906b097458144e9828e13a223cc04108f1163e22f858e881f099c207461f8c0a187a39cc6730e711ea612d88348dbf117c3d4439b87361b7a091c0310245159e06e856687ab1524469405b8ba2234201bc05b006e0f544bc49df93be2ada5adcc2b1f622efa030c0e100c121462e8820f10e9161e2c3885096b3038c06b8c3296af098c5a9420d809e424c213820c96ab37ac30e4b53868608b24fec0ef1d95214642889fc96a33e7c6c680ba969f036c0738c3494db29b467c48cb9196026a5a2c0df01c234c25a1c3290895200e4018ce89677325c0db8d289673035c06e8b8c966f1984339867111192ace9028ab282df1cfc0b74b2d91d60ecc4a24b2b965632e464781bd19d92cae5958cc3036e3212595c1b31dbd2ca60d88c40963f09547154931984e24c40d881af18250c6618c8b1f183e06d46424b1f836206bc60b4a97952e32ea58ec0311cdd29b65368c488123024405d4b1b8a5e14ea3fac1a5144d0d0e1a387f50685046e339867102352c5e4668346960f003c582c95d20cd2c0e168830c95fb07346f44835840a20d2560c5430a752ade55b8ac119fe094c6904afb82a6373a578c5bb0b9a0af2577c29f055a174a572c5bf1bed27e62dc91a08b0f162c2c389f895b709ac8a44843908623c2567c3b311c912b643a84ac85630ac486f4a45829a38aa3c5c78b22ba2912531c14d14c52b1e13283848313008c0c44abb806200d40178b98841308a41048aba91272b1c44989da9207162c4814ab795822ada566c2d7206e43ca014c02500512986816915b11d9293e00782b514c22c9c597829515f924ce2a690ae80ab24cc02a428b85160626013818890bf0234527411b8236217a563c58b20d5087615882a1043a21d42e94aad80862ab2498cc1d036a3202106c20d0059015602a89311832070463e4ac5835e06dc6604a7b8b06415a09ac147026a07ca206c43b0abe103453d4ac184ae093c12a89df1a0d2ade4ef8ab6957f027c0164abb8aba19da4efcdcb13bd2ade12882591a01030e23c8e6101852ab60228041181d2aae06d80e5180d2a8e61a8cbb0376325a550cb81174e06ec5db440d881a1c4a54dccd9186a06d464b4a9799b206bc64b4a959cf62802419c833188233b40da8ca4881b1e342064a8f8c1e465476d495b8062422249dc95b12752a26189834a925701244954a8784064832499c931126606e40db8c0a950b2a1454380e101b62dea543cbbb01aa30a2542c0dd01ca035c5c44319997230ac0dd8c8e824b049418c872a90870bcc48d483190860bcc418460d8c1a45e2541c293015d29f60ed90ba94bf013452f4a7b852202ba538c2571c5529b60da8cac94bf23340168205069529560da8bb0949f48040604a4b8abe0a444764a3d81b2037c5c14a3591d60bcc48b4011829a00423c7c4412151001e72d8007014d11f6393847c8467056c0758232801b053404a8a630e5600343c78406946300d47694a2d8086039c74f4a2b8d6e1ae42a7446f886e0fcc2374a298dc61bc2513c5bb0b96122a391d11b0e460bda50fc2a522c1282e02280411841277e4ef8a0b04ae092468a4a0b93be343c1268d2093bf092c12c82551a21260e68b82491a45256e126825919a524ee66a824b19b91cbe194832d1a09102e397840a920f24ec4ad83d7120d1e168b983890e5a1e141da4981828a275c858837a91af0c6c46b49618d46140249bcd990c1524ce63f8cb3036a306a498c931037e06cc0de8c0c926301540d881af182120fe12882551a05004e21b801283b3))))) (q (q (q (ReplayFast.packedGroup 6 0xf60078aeb154e2b4c54584e7007929e61a58ad10ce6157447f834b001e02c408d91811609004e00784011c3a004a4f4d15f060e01f44f449fb93b2003c200855922d22c845a4858713f5286601b8a8c848f156450c4013801e2db453c824700252c061348f9494e7170c2dd85590c82165c0ba8fe513c9299e14a8b46865719cc1a383bb13b2003c2008b27154e2c04533916906562cd214ac00f16de29cc14a8b0a9697199c33681d1039a2cda590c00f1602157c5a44b13964209641268b1296432cfc1258b20964b374481b4b15801e2d245338ad30876159a546caed151a06c456a4b0f84a2256a584c9651ced2bfe84081a515c72bc456fc00f16962dd453c8295161d2ac65a58ab1065a2c3a568ce7716952836506800e95870d1c1158b04954b293c73b83e294df0a3c1498a5c904715742ad853b104606aa525c14d02a62a9223ec00f15f22db45878ab115be2d04128847d20b527fe2e685bb0572003c2008c7e91bf2be45588a6315bd1d462e685bb056e2bfc89088de87db2a441548a68845f323c501822f1ba21544561411f991e003c01a806320f2280c19a8103023e1cac393875107da09444ff43ed87da1c0a091ca9d15963214427812290ef2b8c81691d511d90a46134863922a102fe007803515a632445338b01164e2c5421c8291008a02fa418d07f052a0cd2206caf1164a003a19ac5511611082633386710cda1984132833504110f8e0078a671602292c5a4406980d22e042e5855d0ab614ec58d8c39104501a60cb8a4f0b9a16ec15d80630ce61bcc0348469081a2bfc4b283a107c620c443b40698aba156c29d8069104510360078aa714ce2c045a484e708192966031800f006a2acc7154a5180c6003c01a84010ee6323c3818dc70e4e47dc528809514b1049600780350ee6323c3818e5b024a02bc2b38ad0824b003c2008a5d23ee2944537812514ed320e0318ae701be296a56cc6670cda126459b4a479636065c4ec49e7801e10042e585bb1905139600790a309ca2b62020ca4714b50006020800f006a1bec730800113cd2a4e5408551152532662ae8fa6992b10140074af380c62bcc0738ae6882f17342dd905f082d324e00780350e0639bc72d8af31596433c52d4247961e091c5914c9182aa2baa0c0cb0f03022c8a57fc673069617342dd82b71ced2ae655c90f9049e2bfa55ac15515692a4602380411521323e21c800e9917199c336804d05520d6459b406b82aa01aa642c00f08023732641c6cd16c5227e339855d002e1b3444f4b2595c62bac52d829515ed2ba60ab815515d12ae687c8b24956b052c55a406f808a010c55c406980de01a426742a5854a40a24b1c9d10716258a439c5e9205521be437887d0b0221ca07ed1df01fa21648e14c819b7e0bbc1b486a5236131fe8f98ef711d931e627d8b749247170c2dd8c790c7901b6037806d124531e68f7864098e7078c6b44c6da35231ac1eb8c1298d7301c4ba4c679b0227b2632c8c31b0222da617c4a10c0a126487a8640983f15446ad4a0b808a01045058551185d28ae31091e293e728ac63244778bd611dc2e9498393e6260a60dcc1b037206cc60f46a38d46153a632ce0d0a9d2c5e58b836c98bb0da482682428047123c311401d80460074010827f11ed2e1e0dd8b8698b71a9c1b74c57856a3b8c15d49618852258262ac25104b23432629c0e521ad2ce63ae8ee70fd927c659c89f1177d31462e08e9096c326045b08c68989f15c489d4c4d8d5242da611c1551899210e42189e4914313f402788a08e5f1cbc6114c4d82a2052c627451f820201d225fc43d097e394c28f45058ab21412397cc5d065a333a391c5510e450c9e3978c65064e31aa611cc5d191633bc3f887330e4e3fe2391ccb1184633843918ce29893005c6244c278aa202b228fc43d0a3d12ae6008c270955312613e85f113f22b942e94c459a9a15446734c418bba26fa3b1c763122904ce34a867b026530fe6f689c2900b201472c8e1e96c32d846914c398092013c6004c3385e62442215c02b085530b633d8eb6982f178c4724c138b5e246a357c5570d5d18367b988c882771a94306813a9787377c7bd4b17a2ae0dca0f4c1e5093207a251ac60705fe450a4e7ca35139d030e02080c2922f25c44ea83d7122d06be60b81af19d51c5e04482c50e2d289e06a8fb493eb00c477e83dc93e7092c12a8d1293e32ce406a8c2a93b3003c2008a2689f7224c4ec84fb13c920063d7880092ff19cc8ec834a92b327cc4ac428b972a06345e1409d813a0a2a4bec97f0a1a25f24acc9f10a2627d24abcacb037e2a024a7c94f0a26141c4ac494f929e14344ab4941937225b41d7894092f7304c4d543a5874a25ea014c79500522c5a601c7ab056a0cec1c24adb8d6a2b944fc80171e6e026a315c62b15b524be4978cb891372efc2a88c028ed709e444d471784aa4092309c8d919f515d601b861285f3037c2ba82930e2e1dac17c417182060f741c487250e7a05c2103c2071ca930a6430850710cd2dee5bd8cfa984f112484e4c25811602345c64c21892218c431390f485f702340df82fa823b040c08e40f981f2369260bc1af182d184e61f8cc10376328a187cf730c260c3a3eac4c518590c3e03f80fb061e3dcc7f187d4958b0c4c1a3411d865204720d7c1af158a320a337c0fb0c6e) (q (ReplayFast.packedGroup 6 0x1bc34b86fb02ea3f84549414f96922bdc59f8b0d155e2b740318a4b04a227d2064c0c90026000400784012436053c10486f1045e1fd45604291801e1004339834515e239dc5909169132108be00784010ce6156490f834712ba212c4a2894b129a25244a38513205a160473e806314962cfc5878aae829f003c20085591cea310c0a781a50fea230482e8b6c829f19cc90f834712ba2542064c001002625940a7800f080208bc0d281930fea0322117c55d045e23fc52381aa845f053c1048a290dee199c2e686730ab215741a5918106e6291c40582a91cee00f2104c5c30b76156431d8c78829f156473a8c431429004e00784010b9616ec50780130d9a310c64a40138002004c0d382a30352066409186730692199c0a78b0b0dee28a47a7836a829f19cc1a485c30b76140a091c5591cea310c6f7888708f9004e0cc81a90002069c6458123079222240098b27029d05d65018aca829f09a42e185cd0b7618ec8a589e88027322c15185591cea01ac0094123991609a433385c30ce619b42dd906123022cdc1b98a290c76420a065c01705221b42020cfad10620102010c3bb15bd00060008021002e06940d381930a72067406581230926323c0a78ae90932320c00780350aba22145488127021208ac4ef8ab31c5604920a7c0172102293c1f18a6f1419048e2dd86610da2005c09140fd8b76170c31f8673149e27ec1a28ab914de374405f8ac8819b42043ae40cb8002069c4b280210b761984368819d034a14e40c98017001e15642ae859711b6019c43980cb113e2ae48338405227208bc02040cb8aba156c83080fd024e00b406580cd07de32546368a42824716ec2e1863f0b9a15647e6812322aa13ec5978af720fe273a091c5bb0b8618fc2ac812509f62cbc5a4907f161a0a3c47540fd8ab2165c2e185cb02c209b407e40218002067401040bf8ab223b490389031201008600081a51906048c2e685bb0576064c4b2855d017e053c2498c8f02ea2ba401086f70c2a0824115812709322212104c5cd0b760aec00780350802293c55c83e314de23b470080471c5d05d60008123034a25940c980bf029e124c6478c830b9a16ec15d800f006a42043b98125149e2c641f18a6f13fe1bdc30a81551c01053e2e185bb0c7e053c37b8a72829f16ec2e1863f0b9a0aec333908102c2293c4fd8b1914de053c37786e302ea082455a810909e905d62ac8045107220f441b85691075053e2dd85c30c7e310c0ba88fc817f17342dd81a50576064c339855d11b6053c8f79209068a39dc05f414f8b8615642cb85bb0c82003c20087f5029d08266478c83001e00d43818c931cb63eb402091f909c9053e0c9800f0b961bc429d8405224e22ca092c5cd0b760adc007840110ed048e0d38000812b053c4fa40698ce61574545822a8043170c2dd85590c7a1b5a000c00f0b9a19cc2dd855d024a0ea44b28001031e068415d8b4b004214e456186730cb232641a540218b9a16ec15d86730aba00841a3822b154a15742e685bb057619cc1a3822b00ce2a32010c5c30b761bdc44680f90c7d0006092800f0ce6157403480170a722b0c034812512ca047c01084930ce6005c64c834b0a72003c7949075099e12640008197149e0f8c8338a0d075a31aa000c773191e01ac0d5809506aa0d4c00a8ab31622000452c8a80804304943398069002e0ea408f8c99069614e42dd85c30c7e326433385cd0ce615642ae8f290eba1bd47e68f9f01760bac0108b1702ba13d208fc017111901a609289650b9a19cc2dd855d00d20d1c0918197057608ac4ae875080d3047c1d481250b9a16ec0918197148e0aec64c80690819048e08f81250752048c0d540958c2a17342dd82b71f3e392c509809515ce2b2c57682fb15010256035800f006a10040318e2b0e0608243938aa915aa41cc04a41238cce170c2dd8a290de21bdc31f8483082d047e03583a9024a003c200867300ce323c5798a4709960d1c74d895d1572048c4a8811f21320cd454e8a03051e040c786884f0e11132e1d481250cce173451486f1111a1edc20bcdf90a7500f6575909900790ea62e185bb154e049415cc9650ab2165c49185c30b76190470a826712ba19cc1a386610da2003c3a8848320cd04964958b31166a124c0d481a303321b3433385cd0ce628a437b83a915a614ec23484cb099a049458a8b5f06d508264ab81b3037229fa092cc8300d6003c20085cd0b76082420b82b914c20c9409282450706021258ac5cd0ce616ec15c8b14966b1b342e185bb0c7e1bda598c92b0d9a019c593cad313cd2c561a48b0b8b9a19cc514913495a7199c5148df90de12a7683c8a9c9257170c2dd892b154f18f4123492b8b8616ec2ac85970c82124c0d481a3190615642cb806b0b8616ec3208e1504ce09149048615001e00d46478a6916623bdc70048838ce60d2459c46d789f61b5a064c00f0802199c339855d0ab642040b082691c622bc4093802d110a0aa4076895512563a3c1b9915f089e03248748295081a003c200916919222c844418b148ebb16ec2e1863f0b9a0aec2ac8a4f13f6283427d829314ed091e00784011c3a091c3ae4a8d9cee0caa446c6730aba236c1a59060911309a433386710ce619b4330835512aa2232281c63b1671048e33983491112048a123c5590a06091a545cc99068d) (ReplayFast.packedGroup 6 0xf6c48d40138bda09f400940ab86c218041f7406f8d2a1aaa036c00106b901ae1ec896a80d30f4c60d40678faa190a031c6370c19014e09f8bba809f19a408a40418536081a01ec7a7159900ee218841c8043055c3c74017821e116a00ac1550c9d003e00785b080271aec2fa400f8b5616a2005c66b0419001e128877c800300043a4806d009e012c2ac886910de2152000c5bb0ab219840008007001e06940d3800b002e1b448ec8e75002e299a007c007033a002c00b8007000215740098539034a069c0c98c83001e00848408227045636ec5748245064a049c442849514d20052007cc83001e10042e185bb0aba18fc42980cd01fa089c6dd824520f62ba44488c928027002c00380010b7619840d386d100ce41ec50a400b8026001c00586730cc219c40008667032614cc0078401176e1bda010c5cd0b760aec5334015801e00d45b7878f1679002e0d28007800216ec2ac8661000e002c00a801723b206840d186d11cea299a00ac00b000e005401081a3031e259401e921f00c600ea01ecfa51916014c2c287528043005400580070002199c33886730cc20d5c4ec818f023d002e0038001001600f400b81a1004201a4527829507c500f600585cd0ce616ec00a82bb007a01a4527834b16120f8a01ec00b0b9a16ec00a82bb000e19cc2ae88db069600f4033903f16120caa01ec00b057100560d080068017068c003c001000e00f400a800b002e47644bf8041002e25fc8ec8559019241ec4b18a3b12a1018e1a689d90521002e0008007001600545b8834d13b2208a01dd21f15c5005600080150d9a2dc200ac001000e0a8c339803b0692005401e85c30ab215741e887390fb2018c82086f080c7003c01a8af916ea2c8c10d8063149610ec3a692128077005400382a30002002c01e86670ce606644448c8b1d1e00ec1e6918106e500ee33385c30dd6003c3788af916ea2c8c031843b008a00ec46f403d8b86172c1ab823523d9005600382a30016003c1468015033200f403580cb11063d3c57c8b751dce018c525843b030101ae00b85cb000219c489e800f080216ec5b1403d86ae048a00ac017051a001c151800b0002199c2e586710ce619b42ac8661007a44f40cc83c91916460483a8e8f00d6005427f806f0a763aac2348b651b8e294452d403d87924182005c0070002199c33886730b7619840d481970a6600f4055800b0c72120c368853a8017000400381a90aba23fc005855920f6258c5b740ab8aba23fc0058673069602ac4ae87ed16dd02ae2ae88ff0ce60d2c719403d8ce6198433880010cce065c29980070aba23fc0d485cd002e1f9429d400b8ce60d2c2ac8e7506ae41ec5588950800f003c01a85cd0b76008401e811b0576320c0348125149e0f8c53788ed001610ec05580bf0abe185452e8a9f05fa05343b2800720a9002e537800f161a2abc53b8995049e002c0a6844b08063f1a08dc03d0002199c33885cd0ce6198408d8069002e065c3db811f8a6614ea08dc021023619cc01e83470b8616ec4ae8197023e18fc2419067001d047e4ae85cd0b760adc3398347001e100442687ed165e2d24586814f051e20ba08dc03d0002199c33885cd0ce619840cb8533023605d4034411b8b9a16ec01e82b70b86008408d863f09063e7c07a86730696065c4b280010ab241d45a886730cc219c400086670a66170c2e685590a7613fc412835906aa04fc1738a1918d622ac45183ad0efd046e2e685bb007a0adc00085c30b96046c54c8483088a3e7c259411b8026000437b853920f6325201ec5cb000219c489e802100261b3437b8b810a7500860098001001e173433985bb0aba019c010896502360aec4ec88db0696047c339855d0b9a16ec15d88db069600f208dc0210002199c33885cd0ce6157433081970a66046c46d8175802e1edc29d411b8042003c339834b023614e408fc11f1609046e0108673069617342dd82b70002259401ece77168d008600980670002172c338913d13cd004e5b880018002004c010819d0346063c0d08b4b01963e9490f8af106ae2b7a010c0210002004c1ab86730b761984065803d034a069c0c98fe512ca1b4408d91d9068a2b4208dc35709262d941f683bb064a1e4c44282a91626003c01a8af91682018c57d40cb8c720d3400b85391c7500f6010800100260d5c2498b6507da487c44186151fca2ba4007803508022be45a08b7523e6018c62a8590804300040098357007a03241a68aff004103262dd8661019500860008013007a09a41ab834d0192208c010824707063042010d0a1004103260008013069a00f44b286730aba23fc0cb848314f100f60098001034e06a40cc80c9079a00f2064cc8b05460d5c249800f080215641a691f31c3a2d9c50b403da3022b62009c013034606840ce8001031e2d2c7d2921f15e203dc4688201023602848b140138002032400b91d90ce6004c01e8345164a0004064801723b219cc009803d068a010629c8b06807b032400b80010aba156c134803d034a064c0b08e31024e00b444280ed01420c1201ec0130b76198406486d10002005c8ec82690ab239d429c8965001e25fc7948e3123020c140a1803d081a010464a403da3b2003c0cb8f9f007a2acc10481e50d2e22bc0ba8389148508265598015001e100490d80350ab215743ec83e71d1e))) (q (q (ReplayFast.packedGroup 6 0x24469880e5048a05540d68551112d02466918203010606b40e28cd901222a620c8c19119750246132826d00ce340c019807b010601fc42d8d13008a09147338605181202441168f9f197630d47c9871f02aa1c1a033cd37087e10ec21a8d311a5634b444a83f500cd080e691826d1a6e080c21f843b086a34c469590fd1a59080e0d682451a4601ec041807f10b6344c02282651a0600cc0e28cd917ba03741018e2b19b2051c1aa8c968407071466c8bdd04ca340c03d808300fe216c6898203048a06b46948309186a156464b855d83c234d22adc4951a5915660d6824500f6020c03f885b04da09946818d130406071466c8bdd1a520c2461a80dd1a6e051c75787371f2e14ce65d837783b634d2184c0dd1a260224846871f0eb2400a0e2c1a301e2325c1328d0300f6020c03f885b1a2634940ce8c69038a06840ec402b81e2325c0838101005632ea078c0f1031e32ea078c15b04660ddc0e5876700fa404c6988c3501e22f7404483090e26194c8618469082a34aa184c19d18d20ddc394830900910dde1198c35031e0dda290c2b513f21daa1bbcd29197606fc29083770636068c1d14521997634a41c4804886ef22b40e68d3486e31d1c1bb852086130f74126c3551a4508b606e80d717ba3e7c61a4189832632ea025c1a117b901260d18d248057062c634402583de009454b804b004a325c0f78a97153634d40c98c6916760664692852f009206b42ac84991a6213e4299804302aa00ac69b8643049a39bc714872b04320c941968d0304ca08b40c4888a845b0c9448c84b71b8e0a34116402b804a325c0f78a97153634d40c98c690202066469284991a620dc48ed8309064a0cb4681908f0056389a1b8c1ef004a2a6c64b8d35093234c429981551fa61c9c3a2855103f5093612683531a25012669181ad03de009454b8a9b0ab2325c69a84991a6213e404b85330092010c0aa81930a5e066463480291a4a1b6439583711c52340c4c18259040a389c69b4559806200bc634819117b913e62188141894634b2012c0251a69012e0cb8bdc804b156401284f71a5a10cc0238155009632ec0c98c6909f215446988499186a06e469483550332348c6928329028200c44ad851315f513e601284f71a5a012c65d819318d200c42ac8433008e055427c8e6e8ab3039406b8d31093230d227cc1ad004a13c42ac8b3309f2348c4c1883f0e9604e410444f9835a2ccc0ae830506b205f4689824d214e34da025c02509ee34b42788b33036634a41aa8141009631a430d806c809706c461a804b0aa213e2025c155009613e20a0c3611305012e0728031157900960128d3109320094698804b035a35a42ac814102ba348c634803102aa0d0461a80d7036206e465d8d2906c2260c382832903323492025c433092634b2012c1ad1ad215640a0815d02aa154421e804b004a15741a08c35037234a41b089830ab5157621e855102ba348c6b4807900fe02040aa80d1094634b46b680470ab609642ce8d36809706b42ac814100f2012c2ae8d29036606e465d8c35012e3e8c76591670059157621e8551035a15640a0815d1ad205541b08d13130601142adc0e5163a31a22acc111197606c461a84991a62154450a453381ca13e624c8d3088ff11fc8cd44c1a15e12441178f9e803b17b400e4411979e30c468f84c11a3500862a88d1d1aca31d4125832900410b6658188bc849f093c1e184f91c26412c01580b905b2171c38c841085b3384c16c83c304fa1f9413180fb0c4e0c32281c3291f1113fe191817b1d8513e605c83c304fa3ea227ac5e90dda21b21aec9ad080a2722152c62106b903ce07982a489cb0e244c344cf83720b1c74a44cd9fce11342229188878b180c8204125878a17c413e817d062a3c9c89883cb024a08846d044cb86363b0a259c5b3040a3f7c52f44a7931611f64c48509132d104e34a841309f10f9e2aa858b0b6d0c5e18b83e688ef189408d445b84fe3032225c4ed1a7d110e4b783b111d110762f28c16882f2dec665440d9e8e244a204c27d07863b0c0cb8ec4880b266c2b289dc88070ebc4a1440191aa27dc4988a36823f17b408f43ed845e124472643e784420d121f1c3d712290f3601688a102120c7a155c1690d0a0c441d786c10556201c2da91cc84c30dbc0b28260871f05a41c74001800230ba00ec0010039008e00080228777000451543a9800211da1cdc00113e5024e0008092861f00041874395800230821aec00115dd0d5e000862286a3000442f434f8002254a1a6c001157d0d2600090ac866b000446542b180020ac210ec00104390cce0008a8e85ab000416a432b80021d3a182c0010b3d0bf6000859885f7000422142cf80020b3a175c001094d0b9e00088148573000435f42a980020d4201fc001007d0a8e00090f48537000447d429580021022148c0011db50a3e00088f6849f00046f3424780020e5204fc001013d08d60008ffe845f0004894422b800243ea08bc001022d089e000907c843700041a7420d80020cca089c001022508260008dc0840f00047af418180021d520bac0011fc5053e000876e824f00047c6412580020e6a04dc00101350436000810c824700042b7411f800236ca08dc0010ba504560008676821f175c86940fd9bbe37ea066c6471d6d032e2e085c90c7503263078b98817f) (ReplayFast.packedGroup 6 0x74c016408583a602120c2c777078a1b8c0c28f2683cb15446a041df8aa235620c2c1d3050e0a2477783e50dd23c941df819300523e9c0c241db925a369a0a4c5f916a901160a4804483ab132c1f741d390fa28542898862839f114c49b41c79c06153a0e2c30711ea003205dc0f50175070e16e897c833f05f44668114833717cc13d811a832306444d58d8113d506460a383af18d506266c0897482df144c4ba414b8bda0bfc3008205056d051e49f8d81129501c63de881d00e214920a0c6a706ca0a6a09acc1f19d904666768b29198503c62ab85fd1c6a114c2f38d748183210c006409181320baa03ac6b50bd20a3a033c7cb0a09012e756800c8093102c0904045849601d2015c0451d79009630d81aa801b0124006802519b2012c078802b154603ac0af82008097009466c81a318d2009466c80f1005601245518c97197606f469487f91a46349436c87250e62009466c80f1192e00ac0248cbb1a6a2a8c86d8140809300940c78cd88057009466c80f1192e00ac2768d2d1a6a063c65d804900961c72024c4a30091012e0128cd90056012c63480f1192e00343938fd30a0e22f2015c04b18d2009466c802b01e2325c3f889350e66063c72d87270e7e068c0d08cbb1a4a2f7404583dd09ca1eb46918d29075a1fe43678c34809700940ce8cd8804b012c012800d1185012e6c0800d004a22da006c067186a14cc0338c35012234c40068cd900962f7406e80c1192e051c0d68107092a34b42c18fca8123030464b8067186a003466c81ad012232ec61384ed028234d2048c0670121012e0068cd9009634c42a881188097019c61a804b0182325c276855a8097003466c80c1192e051c0d6814b0e621d0c09a8067186a052c39b879708fe1254025414b8182325c0068cd9035a1fc4274819118d104d669880e503f104660068cd901ca030464b8067186a34d40ed8e5719750306033855d1869019e0338cbb0326019c65d81ad18d204643a18e61032e28045ee4067801a33640338c97028e035c7da406780ce003466c80c102a60932060c135034a2f740068cd9035a2a52033c1ad001a336406b808d02ce02f40f280671a520b2468980c10e361d0a060c00d0182336209acc69001a33640a68bbc8233003466c80d7035a1f72033c1ad001a33643f08067192e051c730874301ae07ca033c067001a33643f08e610e86035c060c1ad06b2348c0a981f280cf344c0068cd90fc239843a180d7035a07cc0d6800d19b21f8438f873500ce325c3ac87f71a0605340a98c691a460cec6e84067828e3e5a026c71d0a4605ba006cd35038e32ec0788c97020e06b40a58119001a03c464b84ed1a5a34d40e38cbb03a206b43908049986a124c7c98b4f1a6100ce2238c4f0ae210aa006cd35038e32ec0d680f1192e041c16d800d1a62074461a87370e4202345a780c0801b34d40e98d2903a230d4024800d009a00ca006c067001a2492033c1ad01e2325c69a81c71976041c16d87370f2e1124222804b9a560bdc69640498a9234d2019cd1305ca0b24422400d809231a40068cbb00660dd412281ad1a6a075c64b8b610202099c6268d3680930624006c04b08d200cc12281570092325c0788cd900ce00345ee406781e233640d68711067d00362348483090e06946988d2b23b631a4072843d001901260198157009611a412280430092336409a8e5b067e2f740cd80670e6d066e0198107038504d60198107035a04d2024c107035a012409ac733104d012672d873f03422f748718c35039e0122033c483090e34c46298d2a809734d40cd813517ba019c66c804b048a12540f08d31192e13e486a419b80ce33640198153186a2ef466c413580ce33640198375048a06b40d281c5035231a469283291301019e01981ad01e200ac64b8067186a073c41387330e4e1cfc0248bdd033e066c69283dd18d1012669480f1192e022c0244067806603c464b81490342289c5ee404b80ce336402581351976022c01780331a5a019c66c80f1192e041c0ea87370e661cfc0a481df01aa30d40e78d290093139402441df808e09142198e2883ab03c464b81c3835a209a033c1ad048a00cc696806717ba011c21980dd005e054c71540678386325c01981351976019c0e2c153035a06a40d28d2518d20ca485580d7045a30d414681df0f0a34a20e1cd2d006606b40d481a51a4a31a419484ed126904d60e28d2d032e2f7409a8cd90866070a09acbdd192e03742768c97035a04d20e2c033035a03c40ea8cd9186a054c0cb8a9517b9019e6968047006609140d6806717ba00bc1018cd901e2325c0a481c51a622d142188e2903861cdc65d8107104d0716019820319b203c464b814900ce2f740178d2d035a11ec695842f038632ec08382ed01aa071461a42ed885e011c1228e290e6e3f2a0e1c03301e2325c0a48245035a070c61a80d505da11e2101c06717ba00bc2348d2d008e00cc12281ad02a603741018d3108f634ac21785671976064c5228c68840734b402381ad0862159c7f68cbb1cc22804048c3771869019e2348d2d0066120c2438d311a56019c0488cd880cf34b401980f1192e05240338b4f038b074469a409182a60394033c047086e00d412286fb0d8e1d6c86e850722b100ce691826d0406019c1328d03006601ec041807f10b6344c02281c519b2)) (q (ReplayFast.packedGroup 6 0x2294463847f1175048e09385390dda18e409b827b0d6a0fb401b81ef0282090c09141419ea618a2091d19b0d6a0fb401b91b50162048c58b83770dbe18a2091c537024504de35a83ed006e0f3c2f882b7026e0c74102820106e504de1e785f1056e02d4114879b098e0212093c5390dda0f3c2f886b507de09e417f82b723be13040a5860104520d4c09b40098a6e07bc05885390dda17c435a81550aa2048c004854f004618fc17f8295032e049c06b8c3c8047124c011850104f60932093cca1197e3ed461e400982aa077c0048d5d034a065c31c84c107da110463885751a4e2d640188a7082471a9c2a78629032e06ba005c00b0d4e22ca07ccceb006e18a2005cf3108ba0094376800b00420f3c36485370a7217c435a80f90356059c14891990636368410383d31f3208442688123133e27144e489bf138219fc4c6412383da10144d640f982c2127c601810d041a10c415e863920d210ec1fd844e80433e9407c91de80171bb41e78a210d9217c435a802107de0da404f86a521d608fc1b68123026e17c41e7809f1b960af413f800a813f36e42ca82bc80431bb41e78a210d9214dc29c85f1051a1ad48cc831b0996047c6248da1031e064c1818639052a0594042842d013e1a9c1b1854f188a008486284aa8043076c5568a8518462aec136802112762d0c62f409f8636081c1b782050459020e35386b5035614dc364809f0522093409340259e62009431a845d079e17c435a80830f363bb40a081c309d204f411dc4db049a02c420541c3862605f46b4835b0691050631a85f1062610241e78eed04461e6c29b853902fa1bb435a813702820d2c0e18a2107de08ec148818f0d4a1a9c19e854f00fa2b6c152423b94420fbc31a8ec50626088c0d58da50c2e01f42ce86a504760dcc2a784f32211070e20480b50162065c0d082b1010a21642c9823d04c20f4c10d84d1049a18a44ac868f0386137c8e0899e84c3393425084fd035e18a211ec3ef215e2c5c02a82018d4e18a20a0c1a5180504de56281a514420fbc64040839e62117401286ed0c6a05041008083026e18d437683cf0be21ad429b86c9032e0a445108ec5056a1a941f782671b720da2041c8b309960f3c35382610106111c1668501016219d4126836f06da08f41f742618a720f3c2f88c57034a02c405a84150d4e068413086df06ed080631a86ed079e196483a8f2907aa14dc10081ab0a720acc45984fd09e6380c19e42b381620f542a7831f0a9e105419e86df038e08fc01642a58c5200dc3b4426d97fe2e7c52a805f1761080613683cf032e0b320a0d1650a6e3cc401286350c661bb422e83cf028208cc0ad8201016a2b9425781e58a9e13dc8e1414188ba1ad42f880251ba204dc1a68f310c6a18cc37683cf035614e436480b1028231140ed81e518be0ca44a58cd71b0236b20f2c551198a34bc08e8c748283153c2788141238a1b7a0edc1e519b504de798863506361022012c45d1e620f3c2f8828d0d7a1ad41e58f610a7246f433282a5004a0204041842d20ea11342c984470402190451a89211d460a5409b861b09c6076c1c391991b420d8407982b30f020eda159cabb150a282c383824b0821076e1e78f610c361ad42f88a35054a02041008ea3079641d429b828d069a24bc0ed83ef026a00dc1c488ac83b724bc75189210d7a44b40ed832921660f7209bc6131d46248451a86650cba0acc20d86e7004e09ec1cd812b03b60ca44a74025804a0f3c13682a5067a0abc7b0866312c222ca012c2a5026e0092152c3cb079e01ec18180b5059904de1e78f610cca14dc1e585f10cae368426584091b96099c0c791170b3a071c30940258be21ad4152811b079e3d8433185370a720f2c16e8431004a06940cb813685bb450c15b848d1b96099c7c7859c826f0c042188a1f0b3a44dc16e813721c1108e45a88bf1176177c45b40258cca197415e80251cfd0a961e78f610cca197429b85f10d6a174413e82790846445c1528431004a0dbc279868a804b056c1a68024884709fc13c80d1079e3d8413e85d10cca197429b85f10846137670c88b288470fbc1b5836d11c213cc09c854f1801088e1c0822305dd08ee11d84230f3613a4218808509ba136c05a82ec89670f3c2f886b509d21374259824c89d31a9c1a744df9b020e642838a2488bb117429b84de88bb3cc427491b708ba46fc29c8c6709f20e646eb87bf103e14146c0891a8a0b17fc1eb860b12e913e66c0899689d346dc22e896b135a46fc48884e508ff0b041eb847e89cb14e44c444df933e12b66c089c488ff114c1cc89a312d624444d49031103a3daa23cc3d7122111763768e88866b056c80940ef81de0cd222dc5b3049911161ef8e44887f0c1c00641d38b921704077809a833f074c0cf412583a6049203ac1d300e910ee0e9845a879b074c1e6401383a6004a064c1d3019110de0e984ac80c7074c031402983a600a221ac1d318210d360e9834c8863074c5c4442b83a6214210ec1d30439061e0e981868817074c423435f83a60d7a1f2c1d30ad90f560e98a3e83d7074c0f5428f83a60a3a1e2c1d308b90dde0e988ee86cb074c46b430983a60f5202dc1d300b50bde0e988c885db074c45442e583a638b216ec1d3114d0a6e0e9889c849b074c44c422d83a621e2101c1d310e907e60e984de805b) (ReplayFast.packedGroup 6 0x45e22480fb055d044e13582e4821b0514018804308661ed207ccb8717590336407881d019a387a064cbb5171a06d45df409f8de6071202cc5490a0e26ea012c3c721de244401289ad236e00244cf89a911ce22dc34a83db00ab14e46bb8988804b009432b89a6804b00244d180251341013e61988e6804b00944d688e70c2a26a4524850d133a3cb42a38307182602d417985971a65009601289a0807b116417340258bf226a4305858b0049009e283896a801f230c1ec89748013002430a85f1001e009c37a886c804f1a8401e800f079e17c402783130446009c30887a9013e06941a54027879e00f400486150d6a003c2f8804f044636e41a7853702360ff405884b3229e009c3c98181048601641a98feb1e720bac05b404f801e16cc02a803d079e17c443685390012185435a860f016203e402c8f4d0c1e046c0be8313069e15cc086804f01de3f342bf910880b3183c0be8ae508be080c064879300b21bac0b183eb1bd10436307817d06260d3c2b9804f1f9a463c257914d1d5503e63078547049a067c2c7845f0dbe109420f40b184fe118c08d4055801e16cc50a8539001202c402a84b7094e09340a74055801e015415081a5032e068405185b3079e00f400486150b2e003c2f88537064a0a3435e86b51126043407c860f0235043663b8cf51a9e331c0a6846c81f321b429c817d0d6a089c101848f022629b40f3842280ab003c0d283cf151100f61e7800f0012185434e8609007a15e42bd8447201a44542d09186807b003c2f883cf0d6a002430a85390a6e00f47f48241021a3bb434e8a15069e134402a81ef03420aec15a827f0422093425384b70aa61f243e38e8308ca39244cf8689137d0156004803d1fd2003c35a869d069e0f3c2f886150a6e05f4120810d024a015415a811703560cec07c41178d3a0cca02ac00f0a721ad434e834f20d213442f883cf0012185429b803d1fd209040868eed142a21b405180b1032e0694499824d158a129c1ac85d9096e36a402a81e7133e233c2848400821b1a740be8fdb1ee609740428ddb01ee01641a78ee109de3dba064c17d005a1e4c02c854d1f4900f6304869d079e003c0048615007a024c2bc857b088e403488a918681270d4c177403d8be2003c43680090c2a0f3c7e686090d3a14e435a8221069e4674049836106a62b143c980f9007a133406440f9801e0f3c3c985f1034a285417684db1165024e30485790b423e3a007c00f2322024c091800e81a73cbc29484531311024e00784ff0012185407c83cf0d6a31247b9812b1fb609f42f882bd04c6021407b81ab02ee0bc406985f9049e285437a8dcb1c72024c1e986db103a1f448d585871322175406340f9a326003a069c00f079e17c418d80d304223682069c00f0996059c127853706b9024e007824f0a6e002430a8a150dea071c006818f1fb63f9c309400f8126003c4d68093001e319a049c09313520f3c0048a15012614dc4cf8539131225ac25b85d908a61ac430a85f10a1a26744d18a4901f2034c60940f988a609e42a588b71e421ef474187a11eb6364c23840d38bf609dc1f340939b02024a05ac54700cd024e29c89970a6e024c4e2409b8ae6230a049ca1500121e7c4ed408384a6298a02cc10d022e06aa007c05912ea01644a58537001217e41e785f1062228544e2808308a6176425b80710f421f4423891ab0d1a028c17882bb04e2282432a864d001d020e29c899680b314dc0048d81133e44fc041896b10c2217449f876d0cfa162c2ea8695103a206c74187d10f8601642b0856321a6031c4e584d70872084c19b40838012162c2fc860b004b20743e8901709c9008e178919e8013285479886051e62117401280091166008c09e83cf0be21ad404980831dda08ec27440839e6a1b2409c81950a720cd409e86a7079e17c435a8dd1010602c42608197099602ac05a824d0552082403a82a104de026a05ac27b063a0adc6e5821d070a0daa041c3cf0be23b1413d808281370ad415b8fd7016a02c413d843b010a09341ff409388ba002479880251166008c09c84c70861008e09c813d0be21ad431f863b05fe0c0414a8431004613dc27886c90f4610da011c6b50be20a548f04021806e3a04463400b82b637a2004c02508ba3cc41e785f10d6a00247b085390c763cd443d85370cba19941ca800b0f9a44ac1b6802100461084581813680471fcc24986e68017137479a86b50be218ec1ca83cf1ec2198c32e887b07de09f4265811f031e0bec6ea8501160618a2004c02508ba3cc41e785f10d6a1bb4004830123be002c077809307de008c624409384721802011c30109fe0874897400b8dda0c048ef83cf21ca01ec2f886b507da026c0058023032e0152011c6ed0d6a14e41e7853707da44ac09b400b8f560ad412d836880133cc422e80250dda1ad40058009032e132c093802305fe0fb48ef40238dda065c26581a5034214dc0588539079e17c435a90af00aa034c2a784eb0d4e008c31f80f301260fdc24e80f90e46339207cc05518461cbc0a0813101f21cdc62c8c6115563aba0a0cc89190e31f41c488ae81f3017c60c8ccc81a71bb429c84cb01f217c435a84fd063e1094862843b023612340698c8d00be33c2004c0090247065c26540098a721bb42f881270012048c31f82ff006e14dc09bc8ad116a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c6378003193e012408081450062010c0458709008e0fc401d4049848a01240b18084808f00c488990cc806703ac239401b8006327c00f8c6f028a35248d6846b00c100560018c9f003e31bc00a8d4b00361cd47ea401b802a352c219801f18de01740018c9f028a00c43a3801b19d239cc0fa8cbd100606dc6a384c3001a011c28f401b802a352c219801f18de01740418003193e040400d8d511b02063c34980331979006e09580151a96007c637805d010646b40018c9f1b0202b408681bb037a012461d87f91a8d005602e8003193e007c6378015010646b4862847b1aa210f42438bf708d2051400d818f0f62439c65e4015803e020c8d690c508f63544234801519d1020e0018c9f003e31bc08081451f7d01760018c9f003e31bc04184ed1a96354c02e8ce912be025e0018c9f094630ec044c1bb025501760418003193e007c637810100ba367a041c50913a101760f78003193e13b46a58d530946200a023c24904aa34641a98d3a806b036c57a40338006327c0dd802b829a354a00fc19d19d2354c0c98cbd034a2fdc00f8ea30006327c01584ed0926352a015c0dd000629ec64f401f81ba000c72b8c9e80230044674401582aa039428d838b097d004606e813d17ed000e6a98011039a000c00a8bf701c20cd46a8400380062fdc00ac1a10021000e00f8d3b02ae00cc65e801102b607340018d4b09ee030c874828501fe31bc2498d51002a01842358d49026e01243844015805e34ec0ab91ad026e128c02490c518761c0c2349106800700cc65e808b005e007c69d81570022056c0e68dc9169a011c21980150eae38a4389872b015211a4015803518de46b482d91731a160c94001403582ca35a2015c01f1a76055c219802f008e0054714872b006632f40088fc5026100560198cbd0116007c69d801102b6073412a8259021201246928d55002a0bdc6a8401f86b234641aa8d47005630ec0198cbd002207345a68305003e06845fb401f859206fc0be801f0f3a0a3438f87590fee40f46854033831e0042015c233002100566a491ad08dd004667480d7002a0044751814b010628bc1aa8cbd1a8e12640ae8155187602342678d25022e0bdc6a48d55006a00cc02e871f0056049a041cce902aa020c04b8cbd011207843168c3a8113025c65e80831a7633a40088ea30296055400a80d71ad231bc0d580310932120c1a08b1f1a4a022433785071aaa0964531409780223a8c00a8b4d03ae025a041c0111d4600545a681ad0106025e7ac81970a5e12645fb84210a9e029c1b0849703ee1ffc7b986310699020e67480111d4632f40d8814c80670b24093401199d200540088a2f197a020c1aa8d47012e352c06b815503ea1d0c73084a31876023484681268023025c6a584a3012e352c0618ce91a76054c00a80d7068230ec00881591ad231cc7ac81ad1a8e32f40fa84b10e8e0b0416487711a320df40198d54812f005467480d702aa025c0ac8d6918e63d640d681e11a8e32f40fa8c3b0e861d1c2588e610ee20b1c1648ad71a4a34646a8835905ee34ec1be8d54812f10cc6748047002a035c6378011145e32f4081808306aa367c8d68ce901ae055400a8a2f197a020c0fa87431cc2351c04b81e118762b5c4b38d51022e349204bcce9002a28bc65e88bd010706cc041401198de00c46748155002246b473780499a76094407a401199d200c40aa8e6f1a7633a40aa81fb06e2004200acce901ae13ac27b8d4b030200540248bf7012e285207ac1391a15025e219804719d2055475180970932022461d846908f6438c6a491ad0e261e3409240979d46126405340899a7631bc018866f1aaa471c12c8f69233646b2024c0151a760604637803109ee352c219804719d2055406b8a151d46126461d8483032e32f40d88b1f1a4a19bc6aa91110e3e3e4a00aca15169a04fc182817d002a060427b8d4b0866011c674815501ae3a8c24c8c3b0906065c65e808d00920034267808386aa351a024c15d01ea0f946aa8c6f022e287c8d680831a1500560ae818118de13dc6a58433008e33a40aa84eb01ae02240d681d703c6078465e8d471876309400a8103099e3a8c692811705ee35248d68d550092298c2c68fc281132fdc04b8ea302ba0604637803109ee352c2198ce902aa035c1aa84991a8e0d6461d8d190372022484684cf0e3e349401582f71aa9025e6748181169a0c143328bf702aa06ac1aa8111012e351c1ac8c3b023e346204bc52f14fa025c89583a121de03442e082fd0fa6273c00640d781ca035c0a68d50830313c45a6816589d237420a6c499187504260ac8109169a092c1288d191a161d2c19540c3887a124c6a840a7987633a469d800d0146029c0d681b11006354c65e8111029a346438b828d03b2030c6a590e900fe05645a940c3858a09540a9843301850536674800d02a6022426783611a8d029e04480a3001a09540a980e303e63a543a28747058a396c3b88d19014e0a340ec904f064a0dea0a5c4331a9605062498d52827b2d3407280e301ae35446928c3b027a3e7c14f82ad044d04f607284831aa104e669d8b4d0496095412c8d191a4a355486582d4826f011c1a084a31a9504c60ce8c6e8257063c65e412786b23462031c06306be08d4337406180c23f12092c3f3085e101a08bc269022d047e0dc82c90501) (ReplayFast.packedGroup 6 0xe9c021817d0d7613a4123806300d2087c02f4069886a14ea031c6bb09d20c541d38dc30126083c02fc17f049900d635d8055062a0e9c02183570de2131c042803500be10ac10f807480bf042c17a8265068d01560be8364808701e404080330085011635d828f051200b2021c1290f2900d612f825b068900ce1c08383010900c61c28e310f8100ae0348118803726a44b58695005626ac33d8d7d00360e2478e85dd1345006e33d9039133a006c0f58910805700244738695005624441eb80548057002447382750012239c35885390276262407889a4803f1a64774400582b6058c0d18031000a2ea45d5801f023a2e9a00fc15b000a295c0158081176a18e48818459061d00160fe802b02c600cc5328035000a02345c18491072a0c3a002c163006607f400281a3028622f401880450e822f7c081816d070e007c004879b1189007e019802b006a01fc00f9150806b07f400281630066050c01588bd0062011438f815b17a200d45c18a3d210900d624c8495014e13f445c40338062040c002802b03fa22f40d18143025e3e244af873706521e5c02f85070a222fbc23d8c37218a0fc420c8bf0806300ac002815b02c6057c0a18b9314a62e3c08380311722018c5d082590d5242d2018c15f02b62e3c01580330e6e00c45bb8499173d00c606c80308067057c0ad8b8f000a07f445e81430586141c45b40318e424212015c1fd034600140ad816302be00ac0188b8f17522ebc5d5843d06522ed401a8033174e039c12a882d012900d65d58167175a0e244568f11115500ce0b3807900fe03fc0218b79174a2ab406d824b012900c601580050346059c0ad816302be050c03c807f020e01dc0188b9d174600cc0218c0f006900ce5ca8b97071200cc456403582be00140b1815b1746041c0a1807f025e1cdc390836901fe1b8c01a8b76806301e40b18005034600ac03b8107117a050c03f803117ca2f7c5f580450e3e1d04043809101fe1b8c5c18035811a00d40b682c1070e0fba048c16302b60da2043c16700862f841c4816d010e023415f8b82808b1ca439a8fd30a0e0b0a021c6e3008500c603c815f02c6056c00281a3005601dc08388bd02ce01fc0488bf30006029407f86e3170a036c0188bcb00870b440ea91ce806310f401880430496011428387a4814b3e24192828b1b960da203bc005117a068c0b1815f028601dc5ce8bd917ca2fcc12a83dd06521cb449a87750a1a0dfa03bc107008600140b1815f028610f403b8b93124e2e4412a882b0df61cc44134077887a041c0218005117a068c0b18143006201dc5e880e7014a24d47468325031a095c1248bc117d240d45e440a58a0e257a03bc031087a041c0218005117a068c0a1809117a6039c12a8e8d0a0e01da048c0050a0500ae0ad8bb1034600140b1815f173e2f9c2818bf4803f058c31c8bea800b057c0ad800503762e3c07a8163175206fc05e80f902ce050c03c81a317560f74194872d0eea2ed400f837f1b020294514401f84aa09641258aa117662e9431a8834800b056c0028b7902c62ea40af8b8f035a059c03c81a317560ca400f8bad074a0e243cd8938803f2eac1ee872d0eea0ca40d6814300fe03fc5d3825506fe36040528bb514522ec2002c01f035a06f4080804302b6058c0af81a3005612640028bf9172e2f545f680d717c1001624c80790942058c0af800517262f945328bd1087a039c08480d101222fac3658a288213299404082df05c20b8c08d8bc9049201dc2738be3090a1052002c1a30009035e12a843d01ce0252002c15b02be050c24c84a30b36035c5cd8929172213b412a800481af035c5e98bd707ba3e1c86d40d78062166c0838255023a2fcc06b8a2c814b14dc012899f02d225aa015c16717062ddc5c2811d1541007e0d681bd0202056c0b1815f00f201fc0d1801f17062ddc07c8b8507ba1c94386802b239e458c5bf82c1150e2d4c5be402b82ce002401582ff171a1b8c0ea402b8dee2e3200fc16302be01fc25080ff172e29ac5f082cf003e0a3415385ed178a3dcc05282d31799007e8a4862b0c5e00ac00f40ff8f4e03fa080c07f14ea2e2c5fd810117b603fe07f89548203058c5f3815f173e068c08e8bf481ff420c16b85ed052903d60dd8bb0817f02fc4f640ef8b720ba2072c605075103862f5848a81af2eac2768bf081ab11047e1405784ea0ec40b48da300ae0e4c3df864b10220772025c3070095030e1e88e77000502b629681f8814f112c5d44097a036466c321408982fa086c56240838da6008202ec5cf03a501260b08c02808f19440354033a09643bc62e401f96ae0d0c00f894a805734f43548d60803f0c9c447401b8d2a0f5c5e18f82802b126c07740118416313a001c0030022000c0d08bf701c203540158d508007000c64f801f18de040400a801b187600cc75180470a0e063c0d08cbd17ee06ec16d87370e422802023c003193e007c6378101028a04840018c9f003e31bc01987250e62011c2768d4b002a354c751809713ad011e00a80331d46006c61d8003193e007c6378101008e1c94398808905b5011e0018c9f003e472201dcb1b035500ce00d8c3b0006327c00f8c6f029605046a584ed094a0224401401b9aa6006c21e84991aa1006e00a84a31a9612646a88ea303a2063c0758cbd03422fdc019801b002a)) (q (ReplayFast.packedGroup 6 0x3cc2000c0011e61007600e8f3083bb314479841db8c2a20020eccc1d1e61075e1a88f3083ab3cd479841d38c3e3cc20e6c65b1e61071e15c8f30838b21ec79841c39c4a3cc2059c0b31e6106ee2548f30836f469479841b5845e3cc20d7c22b1e61040630a810083573a64798419f9cce3cc20cace4d1e6103e630a80f8832318dc798418d8c0e3cc20c4c6051e61061e3018f30830317b479841658bd63cc20b1c6150619058617f8f3082bf1324798412b898e3cc2078c4c51e61032e1808f3080bf18fc79840558c763cc2026c6431e6100d62b9815f01fe00d402a8177035a11147aa8e0f019603b40d481a703463ca42718a15025624bc44d8a9500990156899865f023e07fc065403582c20f4c078815f1236015433d88190dfa3c1c487805f11ba3acc6c383ab006a24120b0c0f122fe247c4828687030e245481c816082bf057c8bf8127123e3cc4078890502ee057c6bd88dd1b0e201c270876102c328cc489415f824e3cc41e9805510321bf407885d7200e2442056c321015905760b4815c80c70ef403141378c1e04da01dc183007505766d183910b4e28420acc5e3071d055e35383cc82a71ee47a3414d8d4e365a0a5c545199505160b482ab075e0c442d385a5072638848a941119ee2132c08841438d2a1a6c4db41419f36021a095c12b18550056240801481db032c0768c50827f1a9c485410b81be2a0a06cc10b01b1029630a80a51acd04f6052913d0005018e13e86bb09d2018c110824c827305f410d835308b504de2a384ae81fb03f48f240698d721e6c0344131890606aa097c183018503d607a88e511d23c14476404d984a318c5df8c2b02062d6c23480c3009a2802095c551188d04861c68819075e14fc7208d8481a7048406989c50247060c26540d381a6021c09082f1024618547098997042e08444ed8dcb1cfa20142be84fb0af227b2069c087024244c40b382f11c2645d44e2812b1ba6034a095cef11d6e1a1450d412982fa0c12090c6150241049e07c8f18824b2cb404a40cb98a20c2c065412181f2006a08fc3bf002d04762e085bf0b7a3f641dd8ffc82370c6c1d1411981fe000a08bc9b501e50446080843e80770efc1e24009801200ea04fc009013d0436004819082170024735410980122502083c0091ced0416004878a8203002475640ff80121bc207cc0090ded03d600488f281e700244cc40f180122472073c009140903960048a3881b7002452640d9801225da06bc00913dd030e004853a818300244d540b580121a42013c96d004e25c2056c3230059029e2978c44814b002437940958012274a048c009138d021e00489ea80a300244bd404b8012030a01cc0091371009600486f30095006e18380c08013006c00488f11b02014400dc039003602440438537134224fc4cf802512d626744d68539131213d422989a7096e151c2b98c6502d209cc05b8910803702443698537133e14e400d8988812314e404885370959024604a8091010e28541e38c6706361a841f086e111621b2414d4095812213e46f783990da646dc8c98c651b0202fa048c189010e02446c089b6812704ec4d94091942a024427c8093012a026e0f58c64812b2dac633409388a6135429287bf103e319c6c085411235024650a8087116213e404985130122155c2f389e512ea17dc13a916b0135024e6c080b513c1024627a80391295023608187990241021e60a8a14803714dc01289ad12d6006c2bb8c6480f311dc15d40758a5a0222027c1691af2201c75b86490c963cf429340418ae6319201cc009008223c429c85371352265c4e28dd70f7a3a0c01c89da808301042b9804e80a30024473404180a2301c8d48051009e01046c0801a80830c448d480410a6e013c340899f0276270403c8075135d01e602781eb008301e402891a90d2a01040438505121101067c18040810f46a41eb85ae810b0f8c4b74079810a46a46c0847900f1021640c80511b0225ac3bc8009202a239a03cc05112d5013e50a804f0a6e36044cf404f810e22cc0428c6500f2148c0048d81004a239c2ed90bf07a602dc033896b009e26941d682751ade1dec82140879166151c03c408580f236044598f79134d01e68d48051001231946c0896b1816239a028c0790a6e014203cc5231b020092028c9c500a225bc4de851300490146042828d137a27144df821500f21a84043808d00a244748e88c3e811b26fc4e2857d143a16044e189c1032a1f343c38e8701f6473a043c9bd016e1434040c547135d01e62f08555138a1a0443583ad04ea0c4435989c901021a5403c8f5100a20cbc19887cf0fae09541bc870b0ebe041414b85130a2e1c2203cc57d0b0201e2042c00911d1020634a83ad0622119c48a407f860e30fc00640799fb2270203bcdfb0eda003a03ac4d30d5d01a601f81c280bf44cc1274055923e01067b5891a802f00d400b8c51062a0e9c62883c10d76285430980e51635005e01a8055062a0f040be86bb0082064c1d183a71fee086c2e085d105120d9405680168083015418a8f13062a01041a240558eee0c541a58055074e0a0c07981aa80ab00d40be80551b860d9402f86131429017e29781770a9d01561e086bb073a01541158b1a80ab00d418a834702ee184c1aa84c305b100d601a80439166285201ac185099200d41e0831500aa) (ReplayFast.packedGroup 6 0x154c2be82570a2a144425d8fd9081a38aa00bc0c1010e144c04a4015808211a43728535002a006406681330fa2016c00b8b691996267c0c780991db1005e3728c7b000611a40b3810300be33ec0d08c050116019405280170ca603f438783d307121cf44c3816d195e08cc0f3406598f612d423d810f1db2035202fc1ef0262236202dc1a5032606746028ccb19f60cfc2a881550e26396c08787b30e8a110428e8dc5036603f200cc535139226b48f288071c2235c422b84550b5a205c3f587db0bae474c440804108d21b942888515003206940ce8c0519f615442b3861904ae187200cc6e50a2a14444dd888110fe11a463d8ed9020611ec24380a51e36301425e89e301521c4c3c480190e0e42f411885890ad500563728b7308d206a40d181a70332301467d8c7b1996037419f8e5b0e8a1f740d684170362312c00a88d88083016c27585d708d21b9402080a508f6120c6148d63180a141c287850b135a1b14096869b1bba0524341845501be0a4c0328a3080b714d44e48679133d010602086e508d212d43098507034206740c78c0518f6005c6654041937604cc4db402d9092378a00dc01b01e500960bc854502761fba00dc01b004a010200dc01b13350096016893d0036266c012896913120514036898c805b00b400d899b00b619a407c91a70036266c01680f90ffe243c0128969009e263202ec5d723a5016e00d814f133500b600d899b004a25a4014898d00b6243c6bc88070059016e00d899b0052263401289690d6e015c47281b508a238f43df8811005b3bc44c84025931e006c4cd91970a8e256200dc0f3004a319402d801b083a243c7a388190dfa401c4c4401b8036016c4098073005a201c270899280b7006c1e190ef003600940918c6501e6132c0b3898d02a6243a016c0f30f5e00b2012c01b07be0092016c0f3005a3acc472402581e6006c0bb8d7b1e4a00b48a380350bfe24f420e8a330d0e19144c5401b932e263c012896900360f5c48783d901350096286898a8037006c23e898b007e030a00dc0f312d204844a580f312d23dac40c86fd0ef2045c361400980b6004407f8125020e011404f8c65004a01740c18ff720920f1400d800920de4394112869f00bd002618c8dd10011006e05d9161001a077400d8100813f05fc144904880bb030c02dc01101fe011401281070a6a027404f904b00b6028c837805c81473194419873b01e2078a04fc0ff020e3e8402e906f037603fc63280f1035e11640f1839d0631017607f819e808b383c083402d927a2b3c0794025820e383c00880ff008a041c857802502ce060c88589fd001a0274016819f0df203d2012c0ff2092017401280ec808b43bc083402da03a0132008c1071c1e041c7bb80a3032e041c0bf817b013e412c01686a1024e061c37580291f4242fc18d912310420044061804501e210da008c4930022109c41481d881473d94083409f87c2041a04ec1270dca004c012c0250037027c099801a813311ec309407d8d6e18440ba407b81fe015201cc039140e26ca036c6a100d9017e00686f911f101160d7809901a201ec03e8165031203c422c82a300be038404e8287073e0114297817b005a0fe42ce80b50fc61a8c08a4045835e0a1c0b280f108b203840f083f502f6011204ec535013902261f7818d02c202ac0ca40798a8e42fc70c80f907d202ca036d1a701fe03e40144063875e051a014c5430051012650a8d89116500a601484d9008500a68f381871ad6063c50a8029030614c435b817918ca064c0cc80b7011207cc08689fd014d00a635b8531016a01b200bc15100c1004e1e1827d2246004c898819704fa0f0c0098dc3226600a41aa8325051a0e1c00b80f900060ed43c187150f021ca40518c6522621eac02484c300c603dc87781628093000c024800d02162e8c10c8bb480c727c405780c88053004c898913322ea0f0c0bf81930051005e0099133226205fc8ba83c3002e00a40c580ff023d005e1e1801304fa0604898817f22ea370c0be84ff0d76086c031914f032e01e40c780168147004c8ba84690185004e13e83c32246093c05181230026034c34a83c304fa0c6c8108ec307a6059c787898d0bc6288a069c0a300261a54091824f07860c6c761816704fa40841e9809101a603ca038d1470069004e04380710246093c1e187af132e27147368807002638440b38e0681a7114c3f440a381ae1ebc0fa8e6d100e384418d8ec32396059c70389c880e3048c09380a31392093c03887af024e028c2658167133639b44038e111c0d028e03880a30636132c8e5816716d22712051c0710f5e07dc0b5407180e2049c06b4071849e03cc2fc83c3049e048c03881110122059c0e74071824e036c07280e713a217e422985d9096e3b5c03889b70f421f448bb90172356028c2be82f101a627e40778521020a0b8478a41f787860f4c89541f5849e266a0f9c10d11a507b60bc80c281df3cec15a8dcb01dd079e6af81bf18950616093818483cb0c5c126411181f20442093c615024d044630a8110804b185401240ed81da3cc209ec6150279006e30a801a823b0474798411f823e3cc203cc0791e6101fe30a807e808b011479840e181c23cc200bc0171e61025e04b8f3083c70794798409f8c2a027a0c2c1851e61078619c8f308027004c79841df946a))) (q (q (ReplayFast.packedGroup 6 0x4417c800d071200940678018804b08cc07b80070712004404583d3033a063c00b83ab18ca3e941d281bd156e25b40168171193500461e981a1031e07bc0188bb918ca06fc57e82331719001e34a8017000e168c5e186d4800f01640d18011002e28547048059004e144c48880150cf61b0440384e11ed60f4c87685fd1c12001c6328071019e0654012804a800f005434a867b0d8220343e1857d0a2601bc40384e11ed6203c3d090ed0bfa382407480070036059401e806a800f0054234803903be06640d381a9125e24340d980070f76103c6684039802a146428b867b096a06440118475001a07c475c806510ad009e0088017142a19ec360880709c23dac02c802718ca33f46a281b90366066476e8499125d00ce00a811d12e646cc4e04027802e00cc02c8e090cf61b0440384e11ed600440138071009643b42fe802580a604ec01289b320722702019ca15002e0164704867b0d82201c2708f6b0022009c038804b07a60c4c6f085ee804f00540e1801b07a6062400981c503aa0f2414e80830196075c013803900ad004600a80170cf61b0440384e11ed60f4c02c818906ea018c2be81a30066060400981c503aa0f2400880832302019a019ca15002e19ec360880d0f860dd428c851700c615f434a8d810a1a201c2708f6b101e1e8487685fd1c12016401980150386006c1e9867b007e003402684b5004611d40718eb910ae2104032c08f10e100fe00a8269007e03ec09582af00ca3194033c19903d101960cc8b2a807f0054580803f0c2606640d4892f1136022c486808d035a2cac0949180806728541c380e90096319403280330c26152404989128067005407d803280cb0054026815f006704ac01940638cf601bc3fd87fd0b4640ba02fd1cf22be0c6c62d403b802a1ae408f803b0dd20efc0ce807480bb15240a64051818601440d0801503a60d9c0db4051834200540e880c3031203c422c80c5036d00e602e8e5900721ebc727403980a225b401c810902e6244a02bc08500ad0046008807a80bb004406c405b802245f202cc0110231015e00889c8804300440104055802202fa028c011120d00de0088036809f004407f404580220fba020c01113d900e600889ba806b004c0224031802206b407f8bbf03fa068c0c7819d02322ee45d18031176a24d41928329065a00d2018c10303fa06b40e581c917fa2e34612838902da1d0439483b917d60d645e7823705920c940188018806b2f1c5638bea8053004463280150632022401540278a92019c09f402390123c1a00ec0910046100c009896e8023005c50a85731166010463288b3217e0f4c00a86b70022007400983e9004e00d477d803912d5009e35b83c9027207940a74011916615cc00a8029004e00440c2844300a23bec020c0790035009e3c890bf07a615cc632802702ba31aa013c0150052009c4e24035802a00a401a804080230eac0084041802a00a44b7403f8b7a171402a403988a6018c0ac403581221d8c4a140278a26267a011c3b30121006601a8908802b008c09386e5003214d401c80270046005400b88e9128601fc6c3880f1d0601cc4e0852b137d00e600a8023024e006429a83bf004e43bc372807e804f004c011c0190a6a00e400a89c90bf2009c00b85d7138a008c1d790ec804700544e280170046203c6164023802a00e44a183131392271400b85f9004e175c3e88023088643b2011c015138a006400b85d7079226fc50e8413018e008c1f14039807203e43ff4039802a00e401f80f900fd00fe01380150072245413b8015003226fc2aa85f3017224542fd8017133e175c35689bd23ca203c3ef8451007e12d424583670a0e02045ae403f802e479440787d1002a24542fd85d7143a186201cc5350031009e00c8299002b285400a8c65009e05dc7b8809c802b00e400a85ad0bf217dc013803f12f225cc4038e110a4a1f9c268896d0a8e40ca013c0150bee17e4093809d00e6278a00ac1ad002e148c00c85d7004e049c04e8015007a153c24286df0082059c38091d31359010600c8017024e027401e84890d7608d41418ec10142076c8d480ad100e3c8c27083d3072d009e02080170072006401f8459100e204427086ff0aa612d402b85f312d6009c02e8167005a25e435b860f0b1e151c058819b02ad00b60168f47085235b44844057807e201c27081ad0072015c03b897880af00e44718041007e204437f8553096a203c36e801908b2009c09b90bf017a0f4c16583e9121101062a881ad002e148c00c85d7009e049c00a854f00ae010440787d10c3215f47a9889280af005c093805d102e06cc40c83972351013e01c816f007225aa01fc039007e005a020c0171de2268a01fd1e512d500e601c89a1007e15cc4ea8387002e175c80391eb100e26c4270854903d6019c48b8e05139900e601f80410072005c00c857300b2005201cc01723ca201c270803f0ae600648f58541072e2da400a83890a9200e409d8912808315cc00c8017135a00542a4899d20721a0c4d1403f8032116400b8c6502d22da402e804f00ae26b4488807d11cd0066061801900da46a200cc019134200fc4ce850d1351006600c803f807e1364369846120e214f4086813c8033006c00b8ed510221bfc40384e1101e1f443d085f90ec238d44d8886510ce26cc25b90172356) (ReplayFast.packedGroup 4 0x47ac77d8685102e13544db801b1032007c0cf80f1072e278418481cd001d0026632804500550016002805b142900160048017142a001477a84d100ba22ca002c009000a001e2308a41008500160058007000a0024008801712de0e246208a228017005400380050012004400b83ab0016003400d8165033e070c0788013003a110c3cd81ab0172044c8d140138d2a19ec6be400b8a6a002a008c0150756047c01a400d88d20024005c1ed0296030a004c017000e285463280090036178c51183d30a26011c1d5810d025e046a004c01508b228540028017000e0eac34a867b0a6a144c4cf8d7d02d225ac009811f038e0022002c015002e1a5433d8a1503de063c0d0819d0a261f142a9800b096a143428c801b02ca067c0e18459234614d407b8113133a267c028815b1afa3194002816900c225ac55b8013038e017a005c0170cf62854736880709c238442f1818f03de1a540118a230daa12d421e84b90bfe14340058ccb1c0e00342a28050801b005450a818f15c2332c2868011005e146434a880709c21b542ff83d31c6a366c40687c3000e0eac6328f4b001a03ac1d2800100660082006c015031e005c34a867b0682070475c88d10019002e00a8011031e001c1c482f9001a009400c8c650016070200cc05122da0062012c015000e)) (q (ReplayFast.packedGroup 2 0x2c29a801b0d722854297800f0012000424c90af0302356c5fe846b1aae025c8378134801301146328009130a068c034400f802a14bc35c810d0096000c0c081a3000200a2006c00718ca002c00b85350036178c002907100763d9402087af0286015478e4007800e002e00a8005002e28544e280411352) (ReplayFast.packedGroup 1 0x27800b00920054006800b08c21ae400081b5000a06640a080028003001c006804518ca00dc6af8015000e00340228c65006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26343 : (runProg 6 (evenMask 217) (s26343,get4 s26343 0) p26343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h44 h47 h64 h78 h91 h96 h103 h106 h110 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26343 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5699 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1712,Z6863,Z1712,Z1712⟩,(R u117 Z2833 117)⟩,⟨⟨(R u68 Z172 68),(R (R Z4467 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),Z6042,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u110 Z1964 110),Z7180,(R u110 Z1964 110),(R u110 Z1964 110)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u1 Z389 1),Z5183,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,Z6362,Z1221,Z1221⟩,⟨(R Z2239 u108 108),Z7510,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3341⟩,⟨⟨(R u78 Z634 78),Z5555,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1422 91),Z6719,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2668,Z3601⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,(R (R Z5783 u106 106) u124 124),Z895,Z895⟩,⟨(R u103 Z1797 103),Z6933,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2892⟩,⟨⟨Z225,Z4719,Z225,Z225⟩,⟨Z1108,Z6118,Z1108,Z1108⟩,⟨(R u103 Z2018 103),Z7259,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z462 u14 14),(R Z5255 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1279 121),Z6442,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2268 44),Z7641,(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3386⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1495,Z6746,Z1495,Z1495⟩,(R (R Z2718 u114 114) u124 124),Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4203 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z961 91),(R (R Z5851 u112 112) u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z7008 u64 64),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,Z2909⟩,⟨⟨(R Z303 u39 39),(R (R Z4986 u32 32) u96 96),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1129,Z6206,Z1129,Z1129⟩,⟨(R Z2053 u39 39),(R Z7367 u47 47),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R Z3180 u64 64)⟩,⟨⟨Z541,(R (R Z5343 u32 32) u96 96),Z541,Z541⟩,⟨Z1334,(R Z6530 u64 64),Z1334,Z1334⟩,⟨Z2440,(R Z7720 u47 47),Z2440,Z2440⟩,Z3445⟩,⟨⟨Z722,(R (R Z5627 u32 32) u96 96),Z722,Z722⟩,⟨Z1533,Z6795,Z1533,Z1533⟩,(R u117 Z2741 117),Z3741⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1006 68),Z5982,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7080,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z347 4),Z5076,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1172,(R Z6292 u64 64),Z1172,Z1172⟩,⟨(R u121 Z2128 121),Z7445,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3246⟩,⟨⟨(R u68 Z586 68),(R (R Z5405 u114 114) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1384 91),Z6630,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2581,(R Z7796 u64 64),Z2581,Z2581⟩,Z3540⟩,⟨⟨Z749,(R (R (R Z5644 u32 32) u96 96) u124 124),Z749,Z749⟩,⟨(R u91 Z1592 91),Z6830,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u53 Z2760 53),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R (R Z5754 u106 106) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z6900 u64 64),Z1735,Z1735⟩,(R u117 Z2843 117)⟩,⟨⟨(R u1 Z176 1),(R (R Z4579 u106 106) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),Z6058,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u110 Z1970 110),Z7194,(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5222 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1231,Z6378,Z1231,Z1231⟩,⟨(R u44 Z2245 44),Z7522,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3355⟩,⟨⟨Z651,(R (R (R Z5588 u32 32) u96 96) u106 106),Z651,Z651⟩,⟨Z1450,Z6725,Z1450,Z1450⟩,Z2673,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3963 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z914 u114 114),(R Z5802 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u103 Z1808 103),Z6940,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2897⟩,⟨⟨(R Z250 u14 14),Z4938,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1116,Z6134,Z1116,Z1116⟩,⟨(R u103 Z2024 103),(R Z7275 u47 47),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u78 Z478 78),(R (R Z5274 u106 106) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1300,Z6462,Z1300,Z1300⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7659 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3415⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1499,Z6753,Z1499,Z1499⟩,(R u53 Z2726 53),Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4243 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5860 u114 114) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),(R Z7034 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2917 57)⟩,⟨⟨Z321,(R Z5012 u106 106),Z321,Z321⟩,⟨Z1146,Z6226,Z1146,Z1146⟩,⟨(R u103 Z2066 103),(R Z7387 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u110 Z3196 110)⟩,⟨⟨(R u4 Z554 4),(R (R Z5347 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1338,Z6562,Z1338,Z1338⟩,⟨(R u103 Z2445 103),(R Z7747 u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3472⟩,⟨⟨Z736,(R (R Z5631 u32 32) u96 96),Z736,Z736⟩,⟨(R u78 Z1543 78),Z6807,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u117 Z2745 117),Z3761⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4436 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),Z5994,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R Z7117 u64 64),Z1924,Z1924⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z5119 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1178,Z6306,Z1178,Z1178⟩,⟨(R Z2161 u46 46),(R Z7452 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3260⟩,⟨⟨Z615,(R (R Z5509 u32 32) u96 96),Z615,Z615⟩,⟨(R u91 Z1388 91),(R Z6662 u47 47),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2635,(R (R Z7852 u47 47) u64 64),Z2635,Z2635⟩,Z3548⟩,⟨⟨Z754,(R (R Z5649 u32 32) u96 96),Z754,Z754⟩,⟨(R u91 Z1597 91),Z6837,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u117 Z2781 117),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z5764 u106 106),Z864,Z864⟩,⟨(R (R Z1762 u106 106) u114 114),Z6908,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z206 65),(R (R Z4651 u112 112) u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1088,Z6074,Z1088,Z1088⟩,⟨(R u103 Z2007 103),(R Z7212 u47 47),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R (R (R Z2998 u106 106) u114 114) u124 124)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z6402,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2253 44),Z7576,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3373⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1471,Z6736,Z1471,Z1471⟩,Z2692,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4140 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z921,(R Z5814 u124 124),Z921,Z921⟩,⟨(R u4 Z1825 4),(R Z6970 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2901⟩,⟨⟨(R u78 Z262 78),(R Z4969 u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1121,(R Z6166 u64 64),Z1121,Z1121⟩,⟨(R u103 Z2028 103),Z7297,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z515,(R Z5304 u124 124),Z515,Z515⟩,⟨Z1313,(R Z6490 u64 64),Z1313,Z1313⟩,⟨(R u110 Z2328 110),(R Z7677 u64 64),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3422⟩,⟨⟨Z707,(R (R (R Z5618 u32 32) u96 96) u112 112),Z707,Z707⟩,⟨Z1509,(R Z6761 u47 47),Z1509,Z1509⟩,(R u53 Z2731 53),Z3726⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4291 u114 114),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u4 Z984 4),Z5958,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z7050 u47 47),Z1871,Z1871⟩,(R u57 Z2922 57)⟩,⟨⟨Z328,(R Z5023 u114 114),Z328,Z328⟩,⟨Z1160,Z6246,Z1160,Z1160⟩,⟨Z2083,(R Z7410 u64 64),Z2083,Z2083⟩,Z3206⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R (R Z5375 u106 106) u112 112),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨(R u91 Z1370 91),Z6578,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u44 Z2472 44),(R Z7758 u64 64),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3493⟩,⟨⟨Z740,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z740,Z740⟩,⟨(R Z1548 u96 96),Z6818,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u117 Z2751 117),Z3778⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4451 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,Z6006,Z1023,Z1023⟩,⟨(R Z1948 u46 46),(R Z7142 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1182,Z6322,Z1182,Z1182⟩,⟨Z2228,(R Z7465 u47 47),Z2228,Z2228⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z624 u14 14),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u91 Z1392 91),(R (R Z6706 u47 47) u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2649,Z3583⟩,⟨⟨Z767,(R Z5663 u106 106),Z767,Z767⟩,⟨Z1659,Z6841,Z1659,Z1659⟩,(R u117 Z2788 117),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R (R Z5775 u106 106) u114 114),Z887,Z887⟩,⟨(R Z1787 u39 39),Z6917,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z213 65),(R Z4679 u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1101,(R Z6100 u64 64),Z1101,Z1101⟩,⟨(R u103 Z2012 103),(R Z7245 u47 47),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5243 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z6418,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2261 44),(R Z7596 u64 64),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3380⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z5596 u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1478,Z6740,Z1478,Z1478⟩,(R (R Z2714 u114 114) u124 124),Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4175,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z948 91),(R Z5835 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z6998 u47 47),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,Z2905⟩,⟨⟨(R u78 Z274 78),(R (R Z4982 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1125,Z6182,Z1125,Z1125⟩,⟨Z2045,(R Z7306 u64 64),Z2045,Z2045⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u91 Z529 91),(R (R Z5327 u32 32) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1327,Z6506,Z1327,Z1327⟩,⟨(R u110 (R u78 Z2394 78) 110),Z7688,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3428⟩,⟨⟨Z713,(R (R Z5623 u32 32) u96 96),Z713,Z713⟩,⟨(R Z1525 u14 14),(R Z6778 u64 64),(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u117 Z2737 117),Z3735⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4407,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),Z5966,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7068,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z340 4),(R Z5048 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1164,Z6270,Z1164,Z1164⟩,⟨(R u121 Z2121 121),(R Z7433 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z5387 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1375 91),Z6606,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7784 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3501⟩,⟨⟨Z745,(R (R (R Z5639 u32 32) u96 96) u114 114),Z745,Z745⟩,⟨Z1569,Z6823,Z1569,Z1569⟩,(R u53 Z2756 53),Z3784⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),(R Z6026 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u110 Z1959 110),(R Z7162 u64 64),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2946⟩,⟨⟨(R u68 Z378 68),(R (R Z5154 u106 106) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1206 u32 32),(R Z6346 u64 64),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2235,(R Z7486 u47 47),Z2235,Z2235⟩,Z3319⟩,⟨⟨(R u78 Z629 78),(R (R Z5520 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1410,Z6714,Z1410,Z1410⟩,Z2661,Z3591⟩,⟨⟨(R Z783 u32 32),(R Z5693 u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1694 65),Z6850,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2808 53),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5702 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z6873 u64 64),Z1726,Z1726⟩,(R u117 Z2834 117)⟩,⟨⟨(R u68 Z173 68),(R Z4491 u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),Z6046,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u110 Z1965 110),(R Z7185 u47 47),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z392 1),(R Z5184 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,Z6366,Z1224,Z1224⟩,⟨(R Z2240 u108 108),(R Z7511 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3351⟩,⟨⟨(R u78 Z635 78),(R Z5556 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1423 91),Z6720,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2669,Z3602⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3935 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z901,(R (R Z5787 u106 106) u124 124),Z901,Z901⟩,⟨Z1799,Z6936,Z1799,Z1799⟩,Z2893⟩,⟨⟨Z228,(R (R Z4908 u32 32) u96 96),Z228,Z228⟩,⟨Z1113,Z6122,Z1113,Z1113⟩,⟨(R u103 Z2021 103),(R Z7262 u47 47),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u121 Z3039 121)⟩,⟨⟨Z464,(R Z5268 u106 106),Z464,Z464⟩,⟨(R u121 Z1280 121),(R Z6446 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z7642 u64 64),Z2295,Z2295⟩,Z3390⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1496,(R Z6747 u64 64),Z1496,Z1496⟩,(R u53 Z2721 53),Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4204 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,(R (R Z5854 u114 114) u124 124),Z966,Z966⟩,⟨(R u68 Z1848 68),(R Z7015 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2910⟩,⟨⟨(R Z304 u39 39),(R (R (R Z4988 u32 32) u96 96) u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1134,Z6210,Z1134,Z1134⟩,⟨(R Z2055 u39 39),(R Z7369 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z546,(R (R Z5344 u32 32) u96 96),Z546,Z546⟩,⟨Z1335,Z6538,Z1335,Z1335⟩,⟨(R u103 Z2441 103),(R Z7722 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3469⟩,⟨⟨Z733,(R (R Z5628 u32 32) u96 96),Z733,Z733⟩,⟨(R u78 Z1534 78),Z6796,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u117 Z2742 117),Z3756⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1008 68),Z5986,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7081 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z351 4),(R (R Z5102 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1175,Z6294,Z1175,Z1175⟩,⟨(R Z2131 u106 106),Z7446,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3247⟩,⟨⟨(R u68 Z589 68),Z5408,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1385 91),(R Z6642 u47 47),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2582,(R (R Z7816 u47 47) u64 64),Z2582,Z2582⟩,Z3545⟩,⟨⟨Z750,(R (R Z5646 u32 32) u96 96),Z750,Z750⟩,⟨Z1594,Z6831,Z1594,Z1594⟩,(R u53 Z2761 53),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R (R Z5758 u106 106) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,Z6901,Z1736,Z1736⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u1 Z180 1),(R Z4595 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1070,Z6062,Z1070,Z1070⟩,⟨Z1973,Z7196,Z1973,Z1973⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z418 65),Z5231,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u96 96),(R Z6390 u47 47),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u44 Z2247 44),(R Z7530 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3357⟩,⟨⟨(R u78 Z679 78),(R (R Z5589 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1453,(R Z6728 u47 47),Z1453,Z1453⟩,Z2677,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4069 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u114 114),(R (R Z5804 u114 114) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1815,(R Z6945 u64 64),Z1815,Z1815⟩,Z2898⟩,⟨⟨Z251,(R (R Z4939 u32 32) u96 96),Z251,Z251⟩,⟨Z1117,Z6138,Z1117,Z1117⟩,⟨(R u103 Z2025 103),(R Z7280 u47 47),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z490 u106 106),(R Z5282 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1302,Z6466,Z1302,Z1302⟩,⟨(R Z2320 u46 46),(R Z7666 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3417⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1500,Z6754,Z1500,Z1500⟩,(R u53 Z2727 53),Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4263 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),(R Z5866 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R (R Z7035 u47 47) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u103 Z322 103),(R (R Z5014 u106 106) u112 112),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1153,Z6234,Z1153,Z1153⟩,⟨Z2068,(R (R Z7396 u47 47) u64 64),Z2068,Z2068⟩,(R u110 Z3198 110)⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨Z1339,(R Z6566 u64 64),Z1339,Z1339⟩,⟨Z2446,(R Z7753 u64 64),Z2446,Z2446⟩,Z3473⟩,⟨⟨Z737,(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),Z737,Z737⟩,⟨Z1544,Z6808,Z1544,Z1544⟩,(R u117 Z2747 117),Z3762⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4439 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),Z5996,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z7119,Z1937,Z1937⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1179,Z6310,Z1179,Z1179⟩,⟨Z2189,(R Z7458 u47 47),Z2189,Z2189⟩,Z3263⟩,⟨⟨Z619,(R (R (R Z5511 u32 32) u96 96) u106 106),Z619,Z619⟩,⟨(R u91 Z1389 91),Z6666,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2636,Z3550⟩,⟨⟨Z756,(R (R (R Z5650 u32 32) u96 96) u124 124),Z756,Z756⟩,⟨(R u91 Z1598 91),(R Z6838 u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u117 Z2782 117),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R (R (R Z5768 u106 106) u112 112) u114 114),Z879,Z879⟩,⟨(R (R Z1763 u106 106) u114 114),Z6909,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R u65 Z207 65),(R Z4655 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1090,Z6078,Z1090,Z1090⟩,⟨(R u103 Z2008 103),(R Z7224 u47 47),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2999⟩,⟨⟨(R u65 Z427 65),(R (R Z5238 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6406,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u44 Z2254 44),(R Z7577 u64 64),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3375⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z5593 u32 32) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1472,Z6737,Z1472,Z1472⟩,Z2698,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4143,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z938 u27 27),(R Z5815 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z6979 u47 47),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,Z2902⟩,⟨⟨(R u78 Z263 78),(R Z4973 u114 114),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1122,Z6170,Z1122,Z1122⟩,⟨(R u103 Z2029 103),Z7298,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z517 u27 27),Z5305,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1317,(R Z6492 u64 64),Z1317,Z1317⟩,⟨Z2347,(R Z7685 u47 47),Z2347,Z2347⟩,Z3424⟩,⟨⟨Z708,(R (R Z5620 u32 32) u96 96),Z708,Z708⟩,⟨Z1518,Z6762,Z1518,Z1518⟩,(R u53 Z2732 53),Z3727⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4295,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z986 4),Z5960,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z7052 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2925 57)⟩,⟨⟨Z334,(R Z5026 u124 124),Z334,Z334⟩,⟨Z1161,Z6254,Z1161,Z1161⟩,⟨(R u57 Z2086 57),Z7412,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3211⟩,⟨⟨(R u4 Z563 4),(R (R Z5376 u106 106) u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1372 91),(R Z6590 u47 47),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7767 u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3495⟩,⟨⟨Z741,(R (R (R Z5636 u32 32) u96 96) u112 112),Z741,Z741⟩,⟨Z1553,Z6819,Z1553,Z1553⟩,(R u117 Z2752 117),Z3780⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4452 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R Z6018 u47 47),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1949 u46 46),(R Z7144 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z5125 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1186,Z6326,Z1186,Z1186⟩,⟨Z2230,(R Z7467 u64 64),Z2230,Z2230⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u78 Z626 78),(R (R Z5516 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1393 91),(R (R Z6708 u47 47) u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2658,Z3585⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5669 u106 106) u124 124),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u1 Z1663 1),Z6842,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2789 117),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z888,(R (R (R Z5776 u106 106) u114 114) u124 124),Z888,Z888⟩,⟨(R Z1788 u39 39),Z6923,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z214 65),(R (R Z4683 u114 114) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1103,Z6106,Z1103,Z1103⟩,⟨(R u103 Z2013 103),(R Z7247 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 Z3011 57)⟩,⟨⟨Z436,(R (R (R Z5244 u32 32) u96 96) u124 124),Z436,Z436⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6422,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u44 Z2264 44),(R Z7611 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3382⟩,⟨⟨(R u78 Z689 78),(R (R Z5597 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1485,Z6741,Z1485,Z1485⟩,(R Z2715 u114 114),Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4179 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z952 91),(R (R Z5838 u112 112) u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1834 4),(R Z7000 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2906⟩,⟨⟨Z277,(R (R Z4983 u32 32) u96 96),Z277,Z277⟩,⟨Z1126,Z6186,Z1126,Z1126⟩,⟨Z2046,(R Z7342 u64 64),Z2046,Z2046⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u91 Z531 91),Z5331,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1328,Z6510,Z1328,Z1328⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R Z7696 u64 64),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,Z3430⟩,⟨⟨Z716,(R (R Z5624 u32 32) u96 96),Z716,Z716⟩,⟨(R (R Z1526 u14 14) u32 32),Z6787,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u117 Z2738 117),Z3737⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4424 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z5970,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z7071,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z341 4),(R Z5051 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1165,(R Z6282 u47 47),Z1165,Z1165⟩,⟨(R u121 Z2123 121),(R Z7441 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z577 68),Z5389,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1377 91),(R Z6618 u47 47),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7786 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3505⟩,⟨⟨Z746,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z746,Z746⟩,⟨Z1573,(R Z6826 u47 47),Z1573,Z1573⟩,(R u53 Z2757 53),Z3786⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),Z6030,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u110 Z1961 110),(R (R Z7171 u47 47) u64 64),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z379 68),(R Z5162 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),Z6350,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2236 u108 108),(R (R Z7487 u47 47) u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3321⟩,⟨⟨(R u78 Z631 78),(R Z5529 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6716,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2665,Z3594⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5694 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1700 65),(R Z6853 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2810 53),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z5705 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R Z6882 u47 47) u64 64),Z1729,Z1729⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u68 Z174 68),Z4499,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),Z6050,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u110 Z1967 110),(R Z7187 u64 64),(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z396 1),(R (R Z5195 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1229 u96 96),Z6370,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2241,Z7513,Z2241,Z2241⟩,Z3352⟩,⟨⟨Z637,(R Z5563 u124 124),Z637,Z637⟩,⟨(R (R Z1446 u96 96) u124 124),Z6721,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2670,Z3603⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3939,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z911,(R Z5793 u124 124),Z911,Z911⟩,⟨(R u103 Z1802 103),Z6937,(R u103 Z1802 103),(R u103 Z1802 103)⟩,Z2894⟩,⟨⟨Z244,(R (R Z4924 u32 32) u96 96),Z244,Z244⟩,⟨Z1114,Z6126,Z1114,Z1114⟩,⟨(R u103 Z2022 103),(R Z7264 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z466 u14 14),(R Z5269 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1288,Z6450,Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7651 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3412⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1497,Z6751,Z1497,Z1497⟩,(R u53 Z2724 53),Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4220,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R Z5855 u114 114),Z970,Z970⟩,⟨(R u68 Z1851 68),(R Z7021 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2911⟩,⟨⟨(R Z306 u39 39),(R (R Z4989 u32 32) u96 96),(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1135,(R Z6222 u47 47),Z1135,Z1135⟩,⟨(R u103 Z2059 103),(R Z7385 u47 47),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1336,Z6546,Z1336,Z1336⟩,⟨(R u103 Z2442 103),(R (R Z7731 u47 47) u64 64),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3470⟩,⟨⟨Z734,(R (R (R Z5629 u32 32) u96 96) u124 124),Z734,Z734⟩,⟨Z1535,Z6797,Z1535,Z1535⟩,(R u117 Z2743 117),Z3758⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4433 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),Z5988,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z7086,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z5115 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1176,Z6298,Z1176,Z1176⟩,⟨Z2145,Z7447,Z2145,Z2145⟩,Z3258⟩,⟨⟨(R Z595 u108 108),(R Z5409 u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u91 Z1386 91),Z6646,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2585,(R Z7840 u47 47),Z2585,Z2585⟩,Z3546⟩,⟨⟨Z752,(R (R (R Z5647 u32 32) u96 96) u124 124),Z752,Z752⟩,⟨Z1595,Z6833,Z1595,Z1595⟩,(R u53 Z2762 53),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z5760 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,Z6902,Z1738,Z1738⟩,(R u117 Z2845 117)⟩,⟨⟨(R u1 Z186 1),(R Z4600 u114 114),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1076,Z6066,Z1076,Z1076⟩,⟨(R u103 Z2004 103),(R Z7199 u47 47),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z421 65),(R Z5232 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1233 u96 96),Z6394,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u44 Z2248 44),(R Z7566 u64 64),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3359⟩,⟨⟨(R u78 Z680 78),(R (R Z5590 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1469,(R Z6730 u64 64),Z1469,Z1469⟩,Z2681,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4071 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z916 u114 114),(R Z5808 u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1818,(R Z6958 u64 64),Z1818,Z1818⟩,Z2899⟩,⟨⟨(R Z253 u14 14),(R (R Z4966 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1118,Z6146,Z1118,Z1118⟩,⟨(R u103 Z2026 103),(R Z7290 u47 47),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z493,(R (R Z5300 u114 114) u124 124),Z493,Z493⟩,⟨Z1305,Z6470,Z1305,Z1305⟩,⟨(R u110 Z2322 110),(R Z7672 u64 64),(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3418⟩,⟨⟨Z705,(R (R (R Z5616 u32 32) u96 96) u106 106),Z705,Z705⟩,⟨Z1505,Z6755,Z1505,Z1505⟩,(R u53 Z2728 53),Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4264 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R Z5872 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z7036 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u103 Z323 103),(R (R Z5018 u106 106) u124 124),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1155,Z6238,Z1155,Z1155⟩,⟨Z2072,Z7403,Z2072,Z2072⟩,(R u110 Z3200 110)⟩,⟨⟨(R u4 Z557 4),(R (R Z5350 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1340,(R Z6568 u64 64),Z1340,Z1340⟩,⟨(R u103 Z2447 103),(R Z7756 u47 47),(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3489⟩,⟨⟨Z738,(R (R (R Z5633 u32 32) u96 96) u112 112),Z738,Z738⟩,⟨(R u78 Z1545 78),Z6809,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u117 Z2748 117),Z3763⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),Z5998,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1943,Z7128,Z1943,Z1943⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1180,Z6314,Z1180,Z1180⟩,⟨(R u44 Z2198 44),(R Z7460 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3292⟩,⟨⟨(R Z620 u14 14),(R (R Z5512 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1390 91),(R Z6670 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2639,Z3568⟩,⟨⟨Z757,(R (R (R Z5651 u32 32) u96 96) u124 124),Z757,Z757⟩,⟨Z1599,Z6839,Z1599,Z1599⟩,(R u117 Z2783 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R (R Z5769 u106 106) u112 112),Z882,Z882⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z6914 u47 47),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,Z2859⟩,⟨⟨(R u65 Z208 65),(R Z4659 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1093,Z6094,Z1093,Z1093⟩,⟨(R u103 Z2010 103),(R Z7235 u47 47),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z5239 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z6410,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2255 44),Z7586,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3376⟩,⟨⟨(R u78 Z686 78),(R (R Z5594 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1473,Z6738,Z1473,Z1473⟩,Z2699,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4167 u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z941 u27 27),(R Z5823 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1828 4),(R Z6981 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2903⟩,⟨⟨(R u78 Z268 78),(R (R Z4979 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1123,Z6174,Z1123,Z1123⟩,⟨Z2030,Z7299,Z2030,Z2030⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z518 u27 27),(R Z5307 u124 124),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1325,Z6494,Z1325,Z1325⟩,⟨(R u110 (R u78 Z2383 78) 110),(R (R Z7686 u47 47) u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3425⟩,⟨⟨Z710,(R (R Z5621 u32 32) u96 96),Z710,Z710⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6763 u64 64),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u53 Z2735 53),Z3729⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4303 u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z987 4),Z5962,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z7053,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z335 4),(R Z5033 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1162,Z6258,Z1162,Z1162⟩,⟨(R u57 Z2089 57),Z7421,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R Z5378 u106 106),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨(R u91 Z1373 91),Z6594,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7768 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498⟩,⟨⟨Z742,(R (R (R Z5637 u32 32) u96 96) u112 112),Z742,Z742⟩,⟨Z1567,Z6820,Z1567,Z1567⟩,(R u53 Z2754 53),Z3782⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4455 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z6020 u47 47),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1950 u46 46),(R Z7160 u47 47),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z5126 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R Z6338 u47 47),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2232,Z7477,Z2232,Z2232⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u78 Z627 78),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1394,(R Z6710 u64 64),Z1394,Z1394⟩,Z2659,Z3586⟩,⟨⟨(R Z780 u14 14),(R Z5677 u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1689 65),(R Z6845 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2806,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z891,(R Z5779 u106 106),Z891,Z891⟩,⟨Z1789,Z6924,Z1789,Z1789⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z218 65),Z4695,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1104,Z6110,Z1104,Z1104⟩,⟨(R u103 Z2014 103),(R Z7254 u47 47),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u121 Z3036 121)⟩,⟨⟨Z440,(R (R Z5245 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6426,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 Z2266 44),(R Z7620 u47 47),(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3384⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1487,Z6742,Z1487,Z1487⟩,(R (R Z2716 u114 114) u124 124),Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4183,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z954 91),(R (R Z5839 u112 112) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u44 (R u4 Z1836 4) 44),Z7003,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,Z2907⟩,⟨⟨Z281,(R (R (R Z4984 u32 32) u96 96) u112 112),Z281,Z281⟩,⟨Z1127,Z6194,Z1127,Z1127⟩,⟨Z2050,(R Z7361 u64 64),Z2050,Z2050⟩,Z3158⟩,⟨⟨(R u91 Z535 91),(R (R Z5340 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1330,(R Z6522 u47 47),Z1330,Z1330⟩,⟨(R u103 Z2438 103),(R Z7704 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3441⟩,⟨⟨Z717,(R (R (R Z5625 u32 32) u96 96) u112 112),Z717,Z717⟩,⟨Z1531,(R Z6790 u47 47),Z1531,Z1531⟩,(R u117 Z2739 117),Z3738⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),Z5974,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z7076,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z5060 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1167,Z6286,Z1167,Z1167⟩,⟨(R u121 Z2125 121),Z7442,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z580 68),(R Z5403 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1379 91),Z6622,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7794 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3530⟩,⟨⟨Z747,(R (R (R Z5642 u32 32) u96 96) u114 114),Z747,Z747⟩,⟨(R u91 Z1590 91),(R Z6828 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2758 53),Z3787⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),Z6034,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,Z7173,Z1962,Z1962⟩,(R u57 Z2948 57)⟩,⟨⟨Z384,(R Z5174 u112 112),Z384,Z384⟩,⟨(R Z1208 u32 32),Z6354,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2237 u108 108),(R Z7488 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3331⟩,⟨⟨(R u78 Z632 78),(R Z5542 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6717,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2666,Z3595⟩,⟨⟨(R u78 Z785 78),(R (R Z5695 u114 114) u124 124),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1703 65),(R Z6855 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2817 53),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z843 65),(R Z5753 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z6886,Z1734,Z1734⟩,(R u117 Z2836 117)⟩,⟨⟨Z175,(R (R Z4563 u106 106) u112 112),Z175,Z175⟩,⟨(R u117 Z1067 117),Z6054,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 Z1968 110),Z7193,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z398 1),Z5199,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),Z6374,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u44 Z2243 44),Z7520,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3353⟩,⟨⟨Z641,(R Z5572 u114 114),Z641,Z641⟩,⟨Z1447,Z6722,Z1447,Z1447⟩,Z2671,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3959,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u114 114),(R (R Z5796 u112 112) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 Z1803 103),Z6938,(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2895⟩,⟨⟨(R Z249 u14 14),(R Z4927 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1115,Z6130,Z1115,Z1115⟩,⟨(R u103 Z2023 103),(R Z7269 u47 47),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z472 78),(R Z5272 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1299,Z6454,Z1299,Z1299⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7657 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3413⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1498,Z6752,Z1498,Z1498⟩,(R u53 Z2725 53),Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4239,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5857 u114 114) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),(R Z7026 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u103 Z317 103),(R (R Z4990 u32 32) u96 96),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1137,(R Z6224 u47 47),Z1137,Z1137⟩,⟨(R u103 Z2062 103),Z7386,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1337,(R Z6558 u47 47),Z1337,Z1337⟩,⟨(R u103 Z2444 103),(R Z7740 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3471⟩,⟨⟨Z735,(R (R Z5630 u32 32) u96 96),Z735,Z735⟩,⟨(R u78 Z1536 78),(R Z6805 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u117 Z2744 117),Z3759⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4435 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z5990,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z7112,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1177,Z6302,Z1177,Z1177⟩,⟨(R u44 Z2151 44),(R Z7450 u47 47),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3259⟩,⟨⟨Z599,(R Z5412 u124 124),Z599,Z599⟩,⟨(R u91 Z1387 91),(R Z6650 u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2623,(R (R Z7841 u47 47) u64 64),Z2623,Z2623⟩,Z3547⟩,⟨⟨Z753,(R (R Z5648 u32 32) u96 96),Z753,Z753⟩,⟨(R u91 Z1596 91),(R Z6836 u47 47),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u53 Z2763 53),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5761 u106 106) u112 112),Z859,Z859⟩,⟨(R Z1760 u106 106),Z6904,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u65 Z202 65),Z4607,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1087,Z6070,Z1087,Z1087⟩,⟨(R u103 Z2005 103),(R Z7201 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5235 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u96 96),(R Z6398 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u44 Z2249 44),Z7567,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3372⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1470,Z6731,Z1470,Z1470⟩,Z2691,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4127,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R Z5811 u124 124),Z917,Z917⟩,⟨(R u4 Z1822 4),Z6965,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2900⟩,⟨⟨(R Z254 u14 14),Z4967,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1119,Z6162,Z1119,Z1119⟩,⟨(R u103 Z2027 103),(R (R Z7291 u47 47) u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z514 u27 27),Z5303,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1310,Z6486,Z1310,Z1310⟩,⟨(R u110 Z2325 110),(R Z7675 u47 47),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3420⟩,⟨⟨Z706,(R (R Z5617 u32 32) u96 96),Z706,Z706⟩,⟨Z1507,Z6758,Z1507,Z1507⟩,(R u53 Z2729 53),Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4275 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),Z5954,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1865 u108 108),Z7038,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u103 Z327 103),Z5021,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1158,Z6242,Z1158,Z1158⟩,⟨(R Z2082 u112 112),Z7405,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u4 Z560 4),(R Z5373 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1368 91),Z6570,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2450 u112 112),Z7757,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3491⟩,⟨⟨Z739,(R (R (R Z5634 u32 32) u96 96) u112 112),Z739,Z739⟩,⟨(R u78 Z1546 78),(R Z6817 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u117 Z2750 117),Z3775⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1018,Z6002,Z1018,Z1018⟩,⟨(R Z1945 u46 46),(R Z7136 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z5122 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1181,Z6318,Z1181,Z1181⟩,⟨Z2226,Z7462,Z2226,Z2226⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R Z621 u14 14),(R (R Z5513 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1391 91),(R Z6702 u47 47),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2646,Z3581⟩,⟨⟨Z758,(R (R Z5652 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1603 u96 96),Z6840,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u117 Z2787 117),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,(R (R Z5774 u106 106) u114 114),Z885,Z885⟩,⟨Z1773,(R Z6916 u64 64),Z1773,Z1773⟩,Z2878⟩,⟨⟨(R u65 Z212 65),(R (R Z4663 u112 112) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1098,(R Z6098 u64 64),Z1098,Z1098⟩,⟨(R u103 Z2011 103),(R Z7237 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z6414,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2259 44),(R Z7587 u64 64),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3378⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1475,Z6739,Z1475,Z1475⟩,(R (R Z2713 u114 114) u124 124),Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4171,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z942 u27 27),(R (R Z5825 u114 114) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1831 4),(R Z6991 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2904⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1124,Z6178,Z1124,Z1124⟩,⟨Z2044,(R Z7304 u47 47),Z2044,Z2044⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u91 Z522 91),(R Z5310 u124 124),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1326,Z6502,Z1326,Z1326⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z7687 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3427⟩,⟨⟨Z711,(R (R (R Z5622 u32 32) u96 96) u124 124),Z711,Z711⟩,⟨(R (R Z1524 u14 14) u32 32),Z6767,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,(R u53 Z2736 53),Z3733⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4371 u32 32) u96 96),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z989 4),Z5964,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),(R Z7067 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z339 4),(R Z5042 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1163,Z6262,Z1163,Z1163⟩,⟨(R u57 Z2095 57),(R Z7431 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R (R Z5379 u106 106) u124 124),(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨(R u91 Z1374 91),Z6602,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7775 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3500⟩,⟨⟨Z744,(R (R (R Z5638 u32 32) u96 96) u114 114),Z744,Z744⟩,⟨Z1568,Z6822,Z1568,Z1568⟩,(R u53 Z2755 53),Z3783⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4456 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z6022,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 Z1952 110),Z7161,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z377 68),(R Z5148 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1205,Z6342,Z1205,Z1205⟩,⟨Z2233,(R Z7478 u64 64),Z2233,Z2233⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u78 Z628 78),(R (R Z5519 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1409,Z6713,Z1409,Z1409⟩,Z2660,Z3589⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R Z5684 u124 124),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u65 Z1692 65),(R Z6847 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2807 53),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,(R (R Z5780 u106 106) u124 124),Z892,Z892⟩,⟨(R u103 Z1796 103),(R Z6931 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z4700 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1105,Z6114,Z1105,Z1105⟩,⟨(R u103 Z2016 103),(R Z7256 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z461 u14 14),(R (R Z5246 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6438 u47 47),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2267 44),(R Z7622 u64 64),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3385⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1490,(R Z6745 u47 47),Z1490,Z1490⟩,(R Z2717 u124 124),Z3671⟩⟩,⟨⟨⟨Z88,Z4187,Z88,Z88⟩,⟨(R u91 Z958 91),(R Z5843 u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1837 4),(R Z7006 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2908⟩,⟨⟨Z302,(R (R (R Z4985 u32 32) u96 96) u114 114),Z302,Z302⟩,⟨Z1128,Z6202,Z1128,Z1128⟩,⟨(R Z2052 u39 39),Z7364,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u91 Z538 91),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1331,Z6526,Z1331,Z1331⟩,⟨Z2439,(R Z7715 u47 47),Z2439,Z2439⟩,Z3443⟩,⟨⟨Z719,(R (R (R Z5626 u32 32) u96 96) u114 114),Z719,Z719⟩,⟨(R u78 Z1532 78),(R Z6792 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2740 117),Z3739⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),Z5978,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7079 u47 47),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z5075 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1169,(R Z6290 u64 64),Z1169,Z1169⟩,⟨(R u121 Z2126 121),(R Z7443 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3244⟩,⟨⟨(R u68 Z583 68),(R Z5404 u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1381 91),(R Z6626 u64 64),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2576,(R (R Z7795 u47 47) u64 64),Z2576,Z2576⟩,Z3534⟩,⟨⟨Z748,(R (R Z5643 u32 32) u96 96),Z748,Z748⟩,⟨(R u91 Z1591 91),Z6829,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u53 Z2759 53),Z3799⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4465 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),Z6038,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z7179,Z1963,Z1963⟩,(R u57 Z2949 57)⟩,⟨⟨Z387,(R Z5179 u114 114),Z387,Z387⟩,⟨Z1212,Z6358,Z1212,Z1212⟩,⟨(R Z2238 u108 108),Z7501,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3337⟩,⟨⟨(R u78 Z633 78),(R (R Z5548 u106 106) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1420 u32 32),Z6718,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2667,Z3596⟩,⟨⟨(R u78 Z786 78),Z5698,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1706,(R Z6860 u47 47),Z1706,Z1706⟩,(R u53 Z2821 53),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26343 ok26343)
