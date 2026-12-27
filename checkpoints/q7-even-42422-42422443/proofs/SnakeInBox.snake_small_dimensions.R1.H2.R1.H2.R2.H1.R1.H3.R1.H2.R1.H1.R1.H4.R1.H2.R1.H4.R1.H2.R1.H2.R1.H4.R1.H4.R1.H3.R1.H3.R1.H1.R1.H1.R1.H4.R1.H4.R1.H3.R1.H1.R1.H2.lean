import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s31749 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3539303) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 112156629106718) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 124805576917028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16980484269) (lf 1153018272636338212) (lf 16980484269) (lf 16980484269))) (node (node (lf 1138699) (lf 837764097751072812) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 8486466138791496826924) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 747685508469276684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986798679)) (node (node (lf 1812111379) (lf 136348502523958) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 9372080995515052818484) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438467608) (lf 792721505279934484) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204310388927)) (node (node (lf 34636696870935) (lf 1144039658738401380) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100906021045) (lf 963882476886474828) (lf 139100906021045) (lf 139100906021045)) (node (lf 135805324288199) (lf 846768000148668454) (lf 135805324288199) (lf 135805324288199)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 1144031961552699422) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 1022420480512458788) (lf 7047028805) (lf 7047028805)) (node (lf 16040714415) (lf 7010609516003201613862) (lf 16040714415) (lf 16040714415))) (node (node (lf 5167521805) (lf 1144008872412823596) (lf 5167521805) (lf 5167521805)) (node (lf 3288702993) (lf 9371756733043346669614) (lf 3288702993) (lf 3288702993)) (node (lf 14027448463) (lf 7010510422517748121612) (lf 14027448463) (lf 14027448463)) (lf 113643491687329514818043960)) (node (node (lf 1237015) (lf 1116994971229945914) (lf 1237015) (lf 1237015)) (node (lf 136351858458792) (lf 117654187327542) (lf 136351858458792) (lf 136351858458792)) (node (lf 14765605018) (lf 720660612841160726) (lf 14765605018) (lf 14765605018)) (lf 3178761)) (node (node (lf 11476983971) (lf 927836086473162782) (lf 11476983971) (lf 11476983971)) (node (lf 8523341871) (lf 1117010363385905238) (lf 8523341871) (lf 8523341871)) (node (lf 13282196222757233557544) (lf 846777895753318456) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3350935))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 783720899605282860) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 1022431476434206768) (lf 13893214411) (lf 13893214411)) (node (lf 17248690353) (lf 1153024871048380472) (lf 17248690353) (lf 17248690353))) (node (node (lf 81604190059559036492267526) (lf 1144009971924451374) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550840499) (lf 1144009971320225838) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 1153003977508569102) (lf 14027432137) (lf 14027432137)) (lf 1121531562716496056)) (node (node (lf 10268893333) (lf 1144026464464650316) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 1144052852273938486) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 7305658333195195957270) (lf 53332555800657) (lf 53332555800657)) (lf 3293461)) (node (node (lf 99517413531813) (lf 1135002771930857502) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044462) (lf 1144052852273938528) (lf 139650796044462) (lf 139650796044462)) (node (lf 892971) (lf 882809991307231294) (lf 892971) (lf 892971)) (lf 3457357))) (node (node (node (lf 1106053) (lf 9060483102) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486540) (lf 1116987273641377836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 140752723673156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859763) (lf 1153042463637340222) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1135006071070359604) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995749) (lf 9371783757939645825076) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713690646) (lf 6936768483318561112078) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 140754468831420)) (node (node (lf 102264984453258) (lf 1144031962022789206) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094124085) (lf 9150548933142830039098) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076773038304280644) (lf 891800697484918810) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227943)) (node (node (lf 783718705347707014) (lf 6442893342) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1613893) (lf 124805308383252) (lf 1613893) (lf 1613893)) (node (lf 1071986468854513834) (lf 972891879459455056) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3342681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1135019264605519902) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 124807187529788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 7010609514903689986084) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 963864887183458348) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 1035922479141093420) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 855771899526365196) (lf 1695823) (lf 1695823)) (lf 16712130791)) (node (node (lf 12013707411) (lf 139647037456438) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 102261024309302) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384969) (lf 891800697082265620) (lf 14564384969) (lf 14564384969)) (lf 141304359002361)) (node (node (lf 1288063580369010702) (lf 1144040758115811430) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 138551150198964) (lf 9298122895628379537484) (lf 138551150198964) (lf 138551150198964)) (node (lf 135805189808295) (lf 990883188224786470) (lf 135805189808295) (lf 135805189808295)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 138546787385374) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 140752723410980) (lf 13490512069) (lf 13490512069)) (node (lf 17248936145) (lf 1153029267886997542) (lf 17248936145) (lf 17248936145))) (node (node (lf 95117487743115) (lf 918829990421299246) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702697) (lf 95663954509870) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 8117396131735627300876) (lf 13893165199) (lf 13893165199)) (lf 141303956299993)) (node (node (lf 84023517546404981246148614) (lf 1144016568994218042) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1116994424494424216) (lf 1135024762163740726) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8389402717) (lf 828750302433181718) (lf 8389402717) (lf 8389402717)) (lf 3293449)) (node (node (lf 1351717) (lf 1035922479140667422) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 9298185951520720978006) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257865) (lf 936849888300892216) (lf 15638257865) (lf 15638257865)) (lf 3473729))) (node (node (node (lf 1630343) (lf 94567060045854) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 6862999537914772619308) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 1022420481854636088) (lf 13893198019) (lf 13893198019)) (node (lf 1153052362329948336) (lf 8117504242315940200504) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 113809185431691) (lf 918833288956182580) (lf 113809185431691) (lf 113809185431691)) (node (lf 12550824083) (lf 837768490630168628) (lf 12550824083) (lf 12550824083)) (node (lf 14832836757) (lf 828750301896310798) (lf 14832836757) (lf 14832836757)) (lf 1007675)) (node (node (lf 10805780629) (lf 113258758144078) (lf 10805780629) (lf 10805780629)) (node (lf 102816351084699) (lf 8412634134196832010298) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556802128) (lf 7010609507207108591638) (lf 193520556802128) (lf 193520556802128)) (lf 3326231)) (node (node (lf 8412490009117514285188) (lf 927840484519739422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228358193) (lf 9372063008604333998182) (lf 4228358193) (lf 4228358193)) (node (lf 614443) (lf 990896382364319806) (lf 614443) (lf 614443)) (lf 3457359))) (node (node (node (lf 1646727) (lf 126452897726494) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 837764095133827116) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082829) (lf 1044959922079203408) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121131061) (lf 1153049061244076102) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715087) (lf 102263507337270) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 9371864822732938641460) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384919) (lf 7010609502809062080526) (lf 14564384919) (lf 14564384919)) (lf 2089087)) (node (node (lf 4093861901) (lf 126452897726560) (lf 4093861901) (lf 4093861901)) (node (lf 8389107771) (lf 1116994970223116346) (lf 8389107771) (lf 8389107771)) (node (lf 128108474179749) (lf 1044923084815794202) (lf 128108474179749) (lf 128108474179749)) (lf 3375405)) (node (node (lf 1035923583015338118) (lf 138546787041310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931139) (lf 140752723279892) (lf 13758931139) (lf 13758931139)) (node (lf 7315693613) (lf 990910676015480920) (lf 7315693613) (lf 7315693613)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 1026933971449659422) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489704943750) (lf 124808529707088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958119) (lf 6789194543922755797030) (lf 1958119) (lf 1958119))) (node (node (lf 10403045515) (lf 1026915279751708679) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 8486529189186280128556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920481182758551566) (lf 972865489838211084) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16577781975)) (node (node (lf 801725406134829203) (lf 927843786880041018) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3825655849) (lf 1135009369000722486) (lf 3825655849) (lf 3825655849)) (node (lf 136903762043033) (lf 1044923084413141012) (lf 136903762043033) (lf 136903762043033)) (lf 141304291885304)) (node (node (lf 1319064) (lf 1144050653720461432) (lf 1319064) (lf 1319064)) (node (lf 4228341815) (lf 1144026463994642508) (lf 4228341815) (lf 4228341815)) (node (lf 9076843046387410583718) (lf 846773497706807344) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277113))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 1144039658134208542) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 1022421580158320678) (lf 14027399365) (lf 14027399365)) (node (lf 15906709713) (lf 1153022671488221232) (lf 15906709713) (lf 15906709713))) (node (node (lf 918813498284261508) (lf 95666572099630) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 797232803100295312) (lf 918829987938271278) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1712209) (lf 7969876222341210996748) (lf 1712209) (lf 1712209)) (lf 136905775325369)) (node (node (lf 117657878806662) (lf 112159246516300) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 139646433230902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072797) (lf 891800697216483350) (lf 2072797) (lf 2072797)) (lf 3244301)) (node (node (lf 88255274378863047984037892) (lf 810743593928343582) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638307647519) (lf 9298276023513268551766) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638241481) (lf 140749837697080) (lf 15638241481) (lf 15638241481)) (lf 3195205))) (node (node (node (lf 598023) (lf 8925921310) (lf 598023) (lf 598023)) (node (lf 130304812916909) (lf 9371756731943835041836) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663115) (lf 1022421581634715708) (lf 1663115) (lf 1663115)) (node (lf 958547) (lf 7305766440476973973564) (lf 958547) (lf 958547))) (node (node (lf 927820697673220230) (lf 963869285229969460) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 1026919677798301748) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960776175764) (lf 936836692953399310) (lf 120960776175764) (lf 120960776175764)) (lf 14020088513050675216444)) (node (node (lf 14563942553) (lf 1117005966346223694) (lf 14563942553) (lf 14563942553)) (node (lf 846779546229620890) (lf 9371864826031473524794) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 843875) (lf 8117504223624242528278) (lf 843875) (lf 843875)) (lf 3490079)) (node (node (lf 1368103) (lf 1035926877187244062) (lf 1368103) (lf 1368103)) (node (lf 1441185969646010416) (lf 1022425976460066828) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1941707) (lf 972885282389688388) (lf 1941707) (lf 1941707)) (lf 3244369))) (node (node (node (lf 1646725) (lf 138547391594526) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 9371783753541599313964) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 140753059471464) (lf 114912724033677) (lf 114912724033677)) (lf 2023543)) (node (node (lf 11879456909) (lf 113258757996598) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163571348) (lf 1035926877187604532) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430036119) (lf 8117504219226196017166) (lf 14430036119) (lf 14430036119)) (lf 1720444884832075838)) (node (node (lf 6241296397) (lf 138547525812320) (lf 6241296397) (lf 6241296397)) (node (lf 499757) (lf 9371972912422530613306) (lf 499757) (lf 499757)) (node (lf 8707908163813707907236) (lf 747687708834709540) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522861)) (node (node (lf 3825541159) (lf 102261024309278) (lf 3825541159) (lf 3825541159)) (node (lf 125907840344261) (lf 1022420479572934678) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941733) (lf 140752253616220) (lf 1941733) (lf 1941733)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 117654187327518) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 17181728928) (lf 5973286983) (lf 5973286983)) (node (lf 17114718439) (lf 7010591501604692099110) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624369291) (lf 1116987274514333740) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 9371981911925203976236) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 6789140486433576091660) (lf 114912858300559) (lf 114912858300559)) (lf 66527500640313)) (node (node (lf 10268876947) (lf 1026922978548154426) (lf 10268876947) (lf 10268876947)) (node (lf 94300641405253634983526424) (lf 1026932871938015286) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810635) (lf 7010609506107596963860) (lf 1810635) (lf 1810635)) (lf 3416479)) (node (node (lf 2617548835) (lf 810742494416699422) (lf 2617548835) (lf 2617548835)) (node (lf 4228309039) (lf 9372081008709192351820) (lf 4228309039) (lf 4228309039)) (node (lf 66527500738633) (lf 972874287273410608) (lf 66527500738633) (lf 66527500738633)) (lf 3440955))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 1144050653250650142) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 140752723427366) (lf 15638077641) (lf 15638077641)) (node (lf 15906513073) (lf 1153042462697816112) (lf 15906513073) (lf 15906513073))) (node (node (lf 1171471) (lf 1116988374025961518) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 9150548926545760272430) (lf 3557187603) (lf 3557187603)) (node (lf 12396576851988690042896) (lf 1153002877996924942) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136904835801273)) (node (node (lf 5972893719) (lf 1117004866700378188) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559979) (lf 1117019159478976566) (lf 105016045559979) (lf 105016045559979)) (node (lf 2089175) (lf 1044923084547358742) (lf 2089175) (lf 2089175)) (lf 3260687)) (node (node (lf 99517145063587) (lf 963865983540641822) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200551866543) (lf 1117019159478976608) (lf 140200551866543) (lf 140200551866543)) (node (lf 9150634525732254580904) (lf 936852087324147772) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260743))) (node (node (node (lf 598033) (lf 112159246352414) (lf 598033) (lf 598033)) (node (lf 130304812884109) (lf 963864884029079596) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 140752723607612) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 1153025970828460092) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1116991671687872517) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 837768493180338228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 140748226936846) (lf 1761367) (lf 1761367)) (lf 141304224653501)) (node (node (lf 3959676955) (lf 1144027564110495822) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 9150512904345811009594) (lf 4094124077) (lf 4094124077)) (node (lf 1859747) (lf 792721505682587674) (lf 1859747) (lf 1859747)) (lf 3227941)) (node (node (lf 88859811084653856798556166) (lf 102258474139678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294659) (lf 1022413881966198798) (lf 4765294659) (lf 4765294659)) (node (lf 1958059) (lf 972886381901316166) (lf 1958059) (lf 1958059)) (lf 3211609))) (node (node (node (lf 1384601) (lf 783720902088310828) (lf 1384601) (lf 1384601)) (node (lf 105015240155307) (lf 927836087681400876) (lf 105015240155307) (lf 105015240155307)) (node (lf 130305886822541) (lf 720657313635139596) (lf 130305886822541) (lf 130305886822541)) (lf 8121147447)) (node (node (lf 14027202705) (lf 125353251864630) (lf 14027202705) (lf 14027202705)) (node (lf 31339772796967) (lf 9371972909123995729972) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 7010438369321756573716) (lf 1777753) (lf 1777753)) (lf 141304358953151)) (node (node (lf 1279072875734843412) (lf 1117018060839911524) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 68723570810925) (lf 9298276008120105762874) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273252903) (lf 855774099891798052) (lf 57731273252903) (lf 57731273252903)) (lf 3457327)) (node (node (lf 7046766629) (lf 1135009369000722462) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 124805308432410) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484325) (lf 1153012775078117412) (lf 16980484325) (lf 16980484325)) (lf 3408231))))) (node (node (node (node (node (lf 286731) (lf 3211625) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 1026932871938015262) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 124805711134758) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906480301) (lf 7305739405685070168100) (lf 15906480301) (lf 15906480301))) (node (node (lf 1006739467) (lf 918828890909671468) (lf 1006739467) (lf 1006739467)) (node (lf 131404458762415) (lf 9298122878036193493036) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 792721504743063564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986798647)) (node (node (lf 1812127763) (lf 138547391594550) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 918836583665713206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495359512) (lf 828750302298963988) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17114783935)) (node (node (lf 34636696870927) (lf 1117019160351539302) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021037) (lf 8412679180088710447180) (lf 139100906021037) (lf 139100906021037)) (node (lf 135805324288167) (lf 855775199403425830) (lf 135805324288167) (lf 135805324288167)) (lf 3473717))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 125351037239326) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 1022424878559035428) (lf 5973352521) (lf 5973352521)) (node (lf 17248936169) (lf 7969840207837843128358) (lf 17248936169) (lf 17248936169))) (node (node (lf 42334217707533) (lf 810743599364210734) (lf 42334217707533) (lf 42334217707533)) (node (lf 11215841098488869093392) (lf 837765192095285294) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 13893198023) (lf 6789194529629104635916) (lf 13893198023) (lf 13893198023)) (lf 13872496543862660726840)) (node (node (lf 47832447049751) (lf 1135009369605242938) (lf 47832447049751) (lf 47832447049751)) (node (lf 136351858458776) (lf 1026938369496236086) (lf 136351858458776) (lf 136351858458776)) (node (lf 1810525) (lf 738678309885607958) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 12013854883) (lf 963864884028997662) (lf 12013854883) (lf 12013854883)) (node (lf 8523341855) (lf 1135024762163822678) (lf 8523341855) (lf 8523341855)) (node (lf 15638257893) (lf 855785095008075832) (lf 15638257893) (lf 15638257893)) (lf 3375425))) (node (node (node (lf 1171591) (lf 136348368306183) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 8412499018511429255212) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 1022435874480783408) (lf 13758980291) (lf 13758980291)) (node (lf 1153052362330144976) (lf 8117423177522647384120) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 81605370651179753903570950) (lf 98964972421172) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170915) (lf 9371972905825460846638) (lf 12148170915) (lf 12148170915)) (node (lf 14027432081) (lf 720660612304289806) (lf 14027432081) (lf 14027432081)) (lf 1153058409375531192)) (node (node (lf 10805780631) (lf 1144026464598868044) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 7600977394952135344186) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401323098192) (lf 1153012774138593302) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162391)) (node (node (lf 125905692598437) (lf 1144009971319816222) (lf 125905692598437) (lf 125905692598437)) (node (lf 17047216302) (lf 9371981942711529554020) (lf 17047216302) (lf 17047216302)) (node (lf 909387) (lf 891817190561988670) (lf 909387) (lf 909387)) (lf 3490125))) (node (node (node (lf 1187975) (lf 125351036698629) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 1135001672419295276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1044959921408114758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16510632114) (lf 1153049060707205182) (lf 16510632114) (lf 16510632114))) (node (node (lf 5435957261) (lf 1144013269854748677) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995733) (lf 7896125296833490157620) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419007622332438) (lf 7674638246268285353998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 140754468700348)) (node (node (lf 1812111373) (lf 125353251864672) (lf 1812111373) (lf 1812111373)) (node (lf 68723570860085) (lf 9298122885732774887482) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 936836693758705690) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260711)) (node (node (lf 8486285992611741450374) (lf 125351036895262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530236715075) (lf 1022413882368851988) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941613) (lf 990906277968969808) (lf 1941613) (lf 1941613)) (lf 3195229)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 1144026463994478622) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 124807321747518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735119) (lf 1153024869706203172) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403029131) (lf 94567060471852) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 1116987273641721900) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 882793497290637324) (lf 44535523106831) (lf 44535523106831)) (lf 16712130775)) (node (node (lf 10403111059) (lf 918836587491065914) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1026922976333217846) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 936836693356052500) (lf 16711885015) (lf 16711885015)) (lf 17249067261)) (node (node (lf 1288063580368977934) (lf 1144040758250029158) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 138551150198956) (lf 9371909871923351961676) (lf 138551150198956) (lf 138551150198956)) (node (lf 9076870068535266394310) (lf 1044926383753330726) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424567))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 139646433230878) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 1022413883576811558) (lf 14027399367) (lf 14027399367)) (node (lf 17248936113) (lf 8117504232420335550502) (lf 17248936113) (lf 17248936113))) (node (node (lf 112711552835723) (lf 927837189676056622) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 1144009971319881774) (lf 11879702673) (lf 11879702673)) (node (lf 131405532684431) (lf 1153022669072302092) (lf 131405532684431) (lf 131405532684431)) (lf 141303956299961)) (node (node (lf 83573018345606) (lf 927853682484691020) (lf 83573018345606) (lf 83573018345606)) (node (lf 1531963) (lf 125351037239350) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 846764700942696470) (lf 8389369933) (lf 8389369933)) (lf 3326217)) (node (node (lf 55528894308389) (lf 1116987273641295902) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576082975) (lf 9150621006130030886998) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638257833) (lf 972878685319921720) (lf 15638257833) (lf 15638257833)) (lf 3506497))) (node (node (node (lf 139271) (lf 95666437472286) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695947) (lf 1022421581366280248) (lf 1695947) (lf 1695947)) (node (lf 1153052362061512880) (lf 1153040264211398712) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 113811198713999) (lf 918833289090400308) (lf 113811198713999) (lf 113811198713999)) (node (lf 837768498751226002) (lf 927840484519755828) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564237461) (lf 846764700405825550) (lf 14564237461) (lf 14564237461)) (lf 2072701)) (node (node (lf 12416393365) (lf 1026933973664432206) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221098) (lf 8486421110491804434490) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 193520556769360) (lf 7969840199041750106134) (lf 193520556769360) (lf 193520556769360)) (lf 3162395)) (node (node (lf 8412526037914533249156) (lf 963869282075574302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228325425) (lf 9372081023002843512934) (lf 4228325425) (lf 4228325425)) (node (lf 109412288176133264657432618) (lf 1044939577892864062) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490127))) (node (node (node (lf 1187973) (lf 136348368306206) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 8412553061706957799468) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 1044959922616074328) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566565) (lf 1153042464845299792) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456911) (lf 102263641554998) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 9150512901047276126260) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 7969840194643703595022) (lf 135804250415303) (lf 135804250415303)) (lf 1720444884832141422)) (node (node (lf 6241345549) (lf 136348368306272) (lf 6241345549) (lf 6241345549)) (node (lf 4094074925) (lf 1135009369001033786) (lf 4094074925) (lf 4094074925)) (node (lf 130307497435301) (lf 140748227035162) (lf 130307497435301) (lf 130307497435301)) (lf 3391789)) (node (node (lf 1384489) (lf 139646432886814) (lf 1384489) (lf 1384489)) (node (lf 125907840311491) (lf 124805308399638) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389501005) (lf 1044953871544025176) (lf 8389501005) (lf 8389501005)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 1117005965339246622) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 124809066578008) (lf 1646665) (lf 1646665)) (node (lf 2089199) (lf 6936768496512700645414) (lf 2089199) (lf 2089199))) (node (node (lf 11476787339) (lf 1026915282100977708) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 9150611975841031946284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920480632667160590) (lf 990879888347725836) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1144050661371723990)) (node (node (lf 1220629) (lf 963872583764852794) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 1144016568389681206) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 140748226986004) (lf 16711885001) (lf 16711885001)) (lf 3162371)) (node (node (lf 1319056) (lf 1144052852743716988) (lf 1319056) (lf 1319056)) (node (lf 4228341807) (lf 9371972922318135263308) (lf 4228341807) (lf 4228341807)) (node (lf 9076870067985174806694) (lf 855780696961564720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309881))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 1117019159478976542) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270277) (lf 1022424878693253158) (lf 14564270277) (lf 14564270277)) (node (lf 15906709681) (lf 7010609521500759752752) (lf 15906709681) (lf 15906709681))) (node (node (lf 7527046280383705464964) (lf 1026916381478387758) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 9371864819434403758126) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1153049057351761932) (lf 53331750412365) (lf 53331750412365)) (lf 141303956185305)) (node (node (lf 1253401) (lf 1026932874152804428) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 1117018059967332406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 936836693490270230) (lf 16980353229) (lf 16980353229)) (lf 3326221)) (node (node (lf 88255274414891845003001860) (lf 95661135872030) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672815) (lf 1035953265466703968) (lf 69823216672815) (lf 69823216672815)) (node (lf 136904835899593) (lf 855787294031331388) (lf 136904835899593) (lf 136904835899593)) (lf 3293509))) (node (node (node (lf 598021) (lf 9060139038) (lf 598021) (lf 598021)) (node (lf 130304007577741) (lf 837764092583657516) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 1022424880169648188) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 7674701321951836094524) (lf 958515) (lf 958515))) (node (node (lf 7600842263877932630150) (lf 98965106982964) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 1116991671687888948) (lf 33538661720085) (lf 33538661720085)) (node (lf 14765719700) (lf 972865489972428814) (lf 14765719700) (lf 14765719700)) (lf 14020088513050138345532)) (node (node (lf 14564139161) (lf 1135020364721520718) (lf 14564139161) (lf 14564139161)) (node (lf 855786745484361882) (lf 7896134307331279798330) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876195) (lf 1153035863883120662) (lf 1876195) (lf 1876195)) (lf 3522847)) (node (node (lf 56628003282983) (lf 1116991671687872542) (lf 56628003282983) (lf 56628003282983)) (node (lf 175926021685304) (lf 1044959917515800588) (lf 175926021685304) (lf 175926021685304)) (node (lf 1941675) (lf 990899680899203140) (lf 1941675) (lf 1941675)) (lf 3424599))) (node (node (node (lf 1253521) (lf 138547525812254) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 7896125292435443646508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 720654015100207116) (lf 121510062301325) (lf 121510062301325)) (lf 8523817079)) (node (node (lf 14026940557) (lf 117656670355510) (lf 14026940557) (lf 14026940557)) (node (lf 828761849185206420) (lf 1116991671688233012) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577650839) (lf 1153040261392826382) (lf 16577650839) (lf 16577650839)) (lf 14093884496544902529086)) (node (node (lf 6241624085) (lf 139647037456480) (lf 6241624085) (lf 6241624085)) (node (lf 8389107757) (lf 9150620990736868098106) (lf 8389107757) (lf 8389107757)) (node (lf 1044961022799544484) (lf 792723705108496420) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3359023)) (node (node (lf 7046766631) (lf 1026922976333217822) (lf 7046766631) (lf 7046766631)) (node (lf 15369609413) (lf 1022421579084578838) (lf 15369609413) (lf 15369609413)) (node (lf 2072813) (lf 140753058922600) (lf 2072813) (lf 2072813)) (lf 3391845)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 1026938369496236062) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 1022408385884373028) (lf 7047028807) (lf 7047028807)) (node (lf 16040911055) (lf 7231952430489609371686) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 1116987274648551468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 9372062976718496792620) (lf 3288719405) (lf 3288719405)) (node (lf 14027448519) (lf 6936714439023520940044) (lf 14027448519) (lf 14027448519)) (lf 13872496543863466164312)) (node (node (lf 12147925139) (lf 1026922978682372154) (lf 12147925139) (lf 12147925139)) (node (lf 136901614280873) (lf 1144026463994478646) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810587) (lf 1153024868632461332) (lf 1810587) (lf 1810587)) (lf 3514795)) (node (node (lf 11208532131) (lf 94561624227870) (lf 11208532131) (lf 11208532131)) (node (lf 4228309023) (lf 1117005965339394126) (lf 4228309023) (lf 4228309023)) (node (lf 66527500738601) (lf 990888685782925360) (lf 66527500738601) (lf 66527500738601)) (lf 3473723))) (node (node (node (lf 122887) (lf 3441023) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 1144052852273938462) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 1022418282294476848) (lf 15638143177) (lf 15638143177)) (node (lf 17248886993) (lf 1153049059767681072) (lf 17248886993) (lf 17248886993))) (node (node (lf 43433863553039) (lf 1135002772535476270) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959873587) (lf 9298122879135705120814) (lf 3959873587) (lf 3959873587)) (node (lf 14027448525) (lf 720658413281001486) (lf 14027448525) (lf 14027448525)) (lf 1153058410315186392)) (node (node (lf 3825410069) (lf 1117004866834595916) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 1144040757645852726) (lf 105016045559963) (lf 105016045559963)) (node (lf 2089167) (lf 140748227002390) (lf 2089167) (lf 2089167)) (lf 3195157)) (node (node (lf 99517413499043) (lf 95663954444318) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819316910) (lf 1144040757645852768) (lf 12819316910) (lf 12819316910)) (node (lf 909421) (lf 972880884343177276) (lf 909421) (lf 909421)) (lf 3293511))) (node (node (node (lf 598041) (lf 113258757996574) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 94564442882092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140365) (lf 1044959920871243838) (lf 51132727140365) (lf 51132727140365)) (node (lf 111830139851395718072385586) (lf 1153040264479834172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 1116991672560844852) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447603) (lf 8486340042399976734772) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587159) (lf 1153011674090078222) (lf 48934106587159) (lf 48934106587159)) (lf 141304224522429)) (node (node (lf 10404224882845061103626) (lf 1026938371710943318) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 499771) (lf 9298086856935755857978) (lf 499771) (lf 499771)) (node (lf 1876069) (lf 828750302701617178) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 88859811120682653817520134) (lf 112155286749214) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356277955) (lf 1022418280012775438) (lf 13356277955) (lf 13356277955)) (node (lf 1859787) (lf 990900780410830918) (lf 1859787) (lf 1859787)) (lf 3227993))) (node (node (node (lf 1646745) (lf 810742499852582956) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 8412643133699505373228) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 720658413146783756) (lf 130306960629901) (lf 130306960629901)) (lf 8523800679)) (node (node (lf 7674638256168252850316) (lf 126452763508790) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 9150620987438333214772) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 720660612706942996) (lf 53332287348809) (lf 53332287348809)) (lf 17249067247)) (node (node (lf 1279072875734843404) (lf 1135032459349426276) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 8389107765) (lf 9372062984415078187066) (lf 8389107765) (lf 8389107765)) (node (lf 108203214782563847118798918) (lf 140748495519780) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522863)) (node (node (lf 3825606697) (lf 1144016568389681182) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 1022413882771505178) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676941) (lf 6789194542823244169252) (lf 15906676941) (lf 15906676941)) (lf 3424615))))) (node (node (node (node (node (lf 548875) (lf 3228009) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 1035940071326973982) (lf 12416524455) (lf 12416524455)) (node (lf 127007486173379) (lf 124806382223408) (lf 127007486173379) (lf 127007486173379)) (node (lf 8523735143) (lf 7674674287159932289060) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812045835) (lf 918828887084204039) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221903) (lf 9371909854331165917228) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 828750301762093068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986667575)) (node (node (lf 10134659219) (lf 138547525812278) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 927843783054671926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297584074776) (lf 846764700808478740) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17114718399)) (node (node (lf 34636696838159) (lf 1135033558861054054) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100905971885) (lf 8486466156383682871372) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608413863) (lf 936839992696242214) (lf 128108608413863) (lf 128108608413863)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 126450683084830) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 1022425978070679588) (lf 7047094345) (lf 7047094345)) (node (lf 16040927441) (lf 7231979452087373643814) (lf 16040927441) (lf 16040927441))) (node (node (lf 5167751181) (lf 95666437537838) (lf 5167751181) (lf 5167751181)) (node (lf 97318524526737) (lf 918829986595913774) (lf 97318524526737) (lf 97318524526737)) (node (lf 113813078204559) (lf 6936804511016068513804) (lf 113813078204559) (lf 113813078204559)) (lf 13872496542763149099064)) (node (node (lf 84022336846697872777953286) (lf 1135009369739460666) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1116994424494424216) (lf 1035945568885194806) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725987057741) (lf 747685509140365334) (lf 68725987057741) (lf 68725987057741)) (lf 3227913)) (node (node (lf 12013887651) (lf 94564442800158) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148527) (lf 1144031961552781398) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904835916005) (lf 882806692772347960) (lf 136904835916005) (lf 136904835916005)) (lf 3408193))) (node (node (node (lf 1237127) (lf 138547391594503) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 9371729710346070769708) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679563) (lf 1044959919931719728) (lf 1679563) (lf 1679563)) (node (lf 1153052362330144944) (lf 1153025970560024632) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 81605370723245044590043142) (lf 837768495663366196) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12148170899) (lf 9372062977818008420398) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 747685508603494414) (lf 941365585509941392) (lf 941365585509941392)) (lf 1024123)) (node (node (lf 12416393367) (lf 963883579015348302) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 7896125300132025040954) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401323098192) (lf 6936804516513626652694) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227927)) (node (node (lf 125906229502117) (lf 98959670804510) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650796044462) (lf 9372063007504822370404) (lf 139650796044462) (lf 139650796044462)) (node (lf 909355) (lf 936853186835775550) (lf 909355) (lf 909355)) (lf 3408207))) (node (node (node (lf 1253511) (lf 125353251864606) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 1144008871808253996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 140752723689542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389599349) (lf 1153030369411907652) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 1144013270325116980) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 8412634130898297126964) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384967) (lf 1153018271159943182) (lf 14564384967) (lf 14564384967)) (lf 1153060608667254972)) (node (node (lf 4093861909) (lf 125353386082400) (lf 4093861909) (lf 4093861909)) (node (lf 4094124077) (lf 1026922976333529146) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076771388835266596) (lf 972865490777735194) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309863)) (node (node (lf 1035920284480454790) (lf 126450682740766) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11953832472922519257092) (lf 1022420479438716948) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8389501029) (lf 1044949473497514064) (lf 8389501029) (lf 8389501029)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 963883575726948382) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 124807724400708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735087) (lf 1153025969217847332) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476770955) (lf 1026915279751708677) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1135001672419639340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 43435743043599) (lf 891800696545394700) (lf 43435743043599) (lf 43435743043599)) (lf 17114783975)) (node (node (lf 12013723795) (lf 918836587625283642) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 1035930175722176566) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 972865490375082004) (lf 14564384921) (lf 14564384921)) (lf 17249067257)) (node (node (lf 10805772432) (lf 1135043454465704056) (lf 10805772432) (lf 10805772432)) (node (lf 138551150149804) (lf 1117004865827766348) (lf 138551150149804) (lf 138551150149804)) (node (lf 9076870068535266394278) (lf 140748629737510) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473719))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 1117018059967332382) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 1022418281623388198) (lf 14564270279) (lf 14564270279)) (node (lf 16040730801) (lf 1153049059096592422) (lf 16040730801) (lf 16040730801))) (node (node (lf 112711552868493) (lf 963865986695086126) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 9371783754641110941742) (lf 11879686313) (lf 11879686313)) (node (lf 16040714383) (lf 7010609501709550452748) (lf 16040714383) (lf 16040714383)) (lf 136905775456473)) (node (node (lf 963853893275631750) (lf 963882479503720524) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 136347495694390) (lf 34638710399003) (lf 34638710399003)) (node (lf 1567320846489067596) (lf 855771900197453846) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 3178765)) (node (node (lf 55528894341157) (lf 1135001672419213342) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 9298194958719975735382) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904835915945) (lf 990893083829436472) (lf 136904835915945) (lf 136904835915945)) (lf 3522881))) (node (node (node (lf 204807) (lf 95666571690014) (lf 204807) (lf 204807)) (node (lf 130304007577765) (lf 8412526040109193527340) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 1044959920468590648) (lf 13893197963) (lf 13893197963)) (node (lf 1153051262549885104) (lf 1153042463234687032) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 113811198697611) (lf 927840488210939956) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482805) (lf 963869282075590708) (lf 1482805) (lf 1482805)) (node (lf 14832672917) (lf 855771899660582926) (lf 14832672917) (lf 14832672917)) (lf 14020088513050675347548)) (node (node (lf 14563877013) (lf 1026933973798649934) (lf 14563877013) (lf 14563877013)) (node (lf 855787295844221082) (lf 9150503897146556252218) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1585320401323098192) (lf 1153025968278323222) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391773)) (node (node (lf 8412526040113556504708) (lf 98962489376798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094107697) (lf 124805308317708) (lf 4094107697) (lf 4094107697)) (node (lf 1958125) (lf 140750240350270) (lf 1958125) (lf 1958125)) (lf 3178833))) (node (node (node (lf 1253509) (lf 136348502523934) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 8486340038001930223660) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 140752723837016) (lf 121509793849485) (lf 121509793849485)) (lf 8389566517)) (node (node (lf 14026940559) (lf 112159112134710) (lf 14026940559) (lf 14026940559)) (node (lf 103915996881045) (lf 9150548929844295155764) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 8117423154432903200782) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544902529086)) (node (node (lf 6241624091) (lf 136348502524000) (lf 6241624091) (lf 6241624091)) (node (lf 499765) (lf 1144016568389992506) (lf 499765) (lf 499765)) (node (lf 1062977070778040516) (lf 1153022670011826202) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3440941)) (node (node (lf 2751782949) (lf 927843783054671902) (lf 2751782949) (lf 2751782949)) (node (lf 15369543875) (lf 1022413882503069718) (lf 15369543875) (lf 15369543875)) (node (lf 8389500973) (lf 140751985180760) (lf 8389500973) (lf 8389500973)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1135020364117164062) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 124809335013468) (lf 4899528773) (lf 4899528773)) (node (lf 1958095) (lf 8560081975002093977638) (lf 1958095) (lf 1958095))) (node (node (lf 13624270987) (lf 1035922481221517356) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 9298185928430976794668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 1044923083876270092) (lf 114912858300615) (lf 114912858300615)) (lf 2039929)) (node (node (lf 10182836929063844724740) (lf 963872583899070522) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639543) (lf 963882476215304246) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 6789140490831622602772) (lf 16711884953) (lf 16711884953)) (lf 3195139)) (node (node (lf 10805772432) (lf 1144052852877934716) (lf 10805772432) (lf 10805772432)) (node (lf 4228341791) (lf 9371981929517390020684) (lf 4228341791) (lf 4228341791)) (node (lf 1908841) (lf 882802294725836848) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 1135033558256893982) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 1022431475763118118) (lf 15638012101) (lf 15638012101)) (node (lf 17248919761) (lf 7969840213335401267248) (lf 17248919761) (lf 17248919761))) (node (node (lf 918828891447050372) (lf 1026916381612605486) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 8486430111093989425198) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412305) (lf 720657313769357326) (lf 53331750412305) (lf 53331750412305)) (lf 141303956185273)) (node (node (lf 1677910037) (lf 1026932874287022156) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 1135032458745249846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353229) (lf 972865490509299734) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 88255274414894044227608580) (lf 837765192095219742) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 69823216672799) (lf 1117018059967332448) (lf 69823216672799) (lf 69823216672799)) (node (lf 16712016073) (lf 882808891795603516) (lf 16712016073) (lf 16712016073)) (lf 3342661))) (node (node (node (lf 204817) (lf 102263641554974) (lf 204817) (lf 204817)) (node (lf 103915460010125) (lf 918828887084285996) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1022425979681292348) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 7969849227131725791292) (lf 974899) (lf 974899))) (node (node (lf 927837190414786694) (lf 1026919680013271092) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93091568025198314593337380) (lf 1144013269854765108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14497120404) (lf 990879888481943566) (lf 14497120404) (lf 14497120404)) (lf 114852565098911132447113276)) (node (node (lf 1269787) (lf 1135020364855738446) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 927843784262795322) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 738678310154043418) (lf 1892579) (lf 1892579)) (lf 3178789)) (node (node (lf 56628540203047) (lf 1135006070465789982) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926021685296) (lf 140752723214348) (lf 175926021685296) (lf 175926021685296)) (node (lf 1958115) (lf 140750643003460) (lf 1958115) (lf 1958115)) (lf 3473751))) (node (node (node (lf 1384593) (lf 139646903238686) (lf 1384593) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 918828888426643500) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323533) (lf 6124958620587021942796) (lf 130306155323533) (lf 130306155323533)) (lf 8121147495)) (node (node (lf 11879587985) (lf 8926265398) (lf 11879587985) (lf 11879587985)) (node (lf 846776247694688404) (lf 1135006070466150452) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 1153049057485979662) (lf 135804116066455) (lf 135804116066455)) (lf 141304358953199)) (node (node (lf 6241624077) (lf 1035953267547095140) (lf 6241624077) (lf 6241624077)) (node (lf 1024061) (lf 9298194943326812946490) (lf 1024061) (lf 1024061)) (node (lf 1062975421309026468) (lf 828752502127525924) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408175)) (node (node (lf 3288670245) (lf 1035930175722176542) (lf 3288670245) (lf 3288670245)) (node (lf 8412634141899923931268) (lf 1022425977131155478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941709) (lf 6789149506826970382372) (lf 1941709) (lf 1941709)) (lf 3424613)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 1117010363385823262) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 1022413883442593828) (lf 5436416069) (lf 5436416069)) (node (lf 16040911023) (lf 8560118003799113007142) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 1135001673023848492) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 9372080991117006307372) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 7231862344203410636812) (lf 131405666967751) (lf 131405666967751)) (lf 13872496543863466164280)) (node (node (lf 12147957909) (lf 1035930177802911802) (lf 12147957909) (lf 12147957909)) (node (lf 136901614280857) (lf 1026933971449659446) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832722075) (lf 1153025968144105492) (lf 14832722075) (lf 14832722075)) (lf 3547567)) (node (node (lf 11476967587) (lf 837764092583575582) (lf 11476967587) (lf 11476967587)) (node (lf 8523341879) (lf 1026938369496318038) (lf 8523341879) (lf 8523341879)) (node (lf 13282128667113555558440) (lf 1044931881311469616) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506491))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 783720896786710572) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1022421580829409328) (lf 1663051) (lf 1663051)) (node (lf 17248886961) (lf 7010609525898806263864) (lf 17248886961) (lf 17248886961))) (node (node (lf 43433863536651) (lf 1135002772669693998) (lf 43433863536651) (lf 43433863536651)) (node (lf 3959840803) (lf 1116988373153349678) (lf 3959840803) (lf 3959840803)) (node (lf 14027448521) (lf 6936651389728249266190) (lf 14027448521) (lf 14027448521)) (lf 1153058410315186360)) (node (node (lf 5972893717) (lf 1135019265209892940) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648939) (lf 1135043453861691446) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114521807) (lf 6789140491931134230550) (lf 17114521807) (lf 17114521807)) (lf 3227925)) (node (node (lf 125905692565667) (lf 1026916379263352862) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650796044462) (lf 1135043453861691488) (lf 139650796044462) (lf 139650796044462)) (node (lf 893027) (lf 990895282852692028) (lf 893027) (lf 893027)) (lf 3342663))) (node (node (node (lf 598057) (lf 117656804573214) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 1026915279751790636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 140752723623998) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023651) (lf 1153049060572987452) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 1116991671687872519) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 9150422829054728552500) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 6936723447322287325198) (lf 48934106488855) (lf 48934106488855)) (lf 139104127525053)) (node (node (lf 12550627475) (lf 1135024762768031830) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 963872581281824826) (lf 8389107771) (lf 8389107771)) (node (lf 57731139018789) (lf 846764701211131930) (lf 57731139018789) (lf 57731139018789)) (lf 3162407)) (node (node (lf 127005338443943) (lf 113254932594718) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624729795) (lf 1022421578547707918) (lf 13624729795) (lf 13624729795)) (node (lf 1859755) (lf 1044943975939375174) (lf 1859755) (lf 1859755)) (lf 3277145))) (node (node (node (lf 1646761) (lf 94566925910060) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 963864884700430380) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 720660612170072076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523800663)) (node (node (lf 1204243) (lf 126452897726518) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 9371981916323250487348) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 738678309751390228) (lf 66526963769431) (lf 66526963769431)) (lf 17249067199)) (node (node (lf 1279072875734794252) (lf 1144039658604183652) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107757) (lf 9372080998813587701818) (lf 8389107757) (lf 8389107757)) (node (lf 108203214782563847118798886) (lf 792724804620124198) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309873)) (node (node (lf 7046832169) (lf 927853678659469342) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 1022418280818081818) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 6936768495413189017636) (lf 15906676909) (lf 15906676909)) (lf 3457383))))) (node (node (node (node (node (lf 286739) (lf 3260777) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 1117004865827602462) (lf 15637749927) (lf 15637749927)) (node (lf 127008023109831) (lf 124806919094328) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927759) (lf 1153022670682914852) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812062219) (lf 927836090164428844) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904783) (lf 1026915279752134700) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898083468) (lf 846764700271607820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114800375)) (node (node (lf 10403094675) (lf 139646903238710) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 963872580610506806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449987383320) (lf 855771900063236116) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1153061708850118846)) (node (node (lf 1288063580369010710) (lf 1135033558995271782) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 103916332548268) (lf 9150548943038434689100) (lf 103916332548268) (lf 103916332548268)) (node (lf 131407143297191) (lf 972868789715271718) (lf 131407143297191) (lf 131407143297191)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 136347495694366) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 1044959919126413348) (lf 7047159881) (lf 7047159881)) (node (lf 16040927409) (lf 1153025969352065062) (lf 16040927409) (lf 16040927409))) (node (node (lf 81000834017446539126980612) (lf 837765197128482862) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 963865983540707374) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 7010591487311040937996) (lf 13893197967) (lf 13893197967)) (lf 141303956300009)) (node (node (lf 84023517438318590189256710) (lf 1144016568860000314) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136351858360472) (lf 1117010363385823286) (lf 136351858360472) (lf 136351858360472)) (node (lf 6510321741) (lf 792721505414152214) (lf 6510321741) (lf 6510321741)) (lf 3260681)) (node (node (lf 8338730055520019054755) (lf 1026915279751708702) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576148511) (lf 8486529212276024311894) (lf 34638576148511) (lf 34638576148511)) (node (lf 16712016103) (lf 891813892027105336) (lf 16712016103) (lf 16712016103)) (lf 3440961))) (node (node (node (lf 1368199) (lf 94566925828126) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 810742494550982700) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 140752723509296) (lf 13758980235) (lf 13758980235)) (node (lf 1071986469257216176) (lf 1153029269094957112) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 96216999387275) (lf 837768495797583924) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550824099) (lf 9372080992216517935150) (lf 12550824099) (lf 12550824099)) (node (lf 14832836805) (lf 792721504877281294) (lf 14832836805) (lf 14832836805)) (lf 1040507)) (node (node (lf 14563877015) (lf 113258623926350) (lf 14563877015) (lf 14563877015)) (node (lf 105015911211163) (lf 918836585008037946) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556802136) (lf 1153022669743390742) (lf 193520556802136) (lf 193520556802136)) (lf 3277079)) (node (node (lf 6641602578041397330052) (lf 918833285130780702) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228358201) (lf 9372081021903331885156) (lf 4228358201) (lf 4228358201)) (node (lf 811051) (lf 972881983854805054) (lf 811051) (lf 811051)) (lf 3440975))) (node (node (node (lf 1384583) (lf 125353386082334) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 7527109346167288709164) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 1022435876628267088) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121131109) (lf 1153049061109858372) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 1144013269854748679) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 8486421107193269551156) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577667287) (lf 1153022669206519822) (lf 16577667287) (lf 16577667287)) (lf 139104060407996)) (node (node (lf 6241345557) (lf 126452763508832) (lf 6241345557) (lf 6241345557)) (node (lf 68723570860077) (lf 1035930175722487866) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132933) (lf 990879889287249946) (lf 130307766132933) (lf 130307766132933)) (lf 3326247)) (node (node (lf 1035923583082487942) (lf 136347495350302) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11953940561512800755716) (lf 1044959918052671508) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693645) (lf 140751448309840) (lf 7315693645) (lf 7315693645)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 113256140750878) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489772093574) (lf 124807858618438) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449731119) (lf 1153049058962374692) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 1026915281966759980) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1144008871808598060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182758551622) (lf 936836692819181580) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 17114783959)) (node (node (lf 12013756563) (lf 927843786745823290) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1116994970222805046) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043081) (lf 990879888884596756) (lf 136903762043081) (lf 136903762043081)) (lf 17249050873)) (node (node (lf 10805772432) (lf 1135043454599921784) (lf 10805772432) (lf 10805772432)) (node (lf 1564735) (lf 1135019264605683788) (lf 1564735) (lf 1564735)) (node (lf 8781695141208057757862) (lf 828759099197292592) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522871))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 6862972516324592599178) (lf 1135032458745249822) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 1022420480646676518) (lf 15638012103) (lf 15638012103)) (node (lf 17248919785) (lf 8560118009296671146032) (lf 17248919785) (lf 17248919785))) (node (node (lf 774698310208405636) (lf 95663954444293) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 7896125293534955274286) (lf 11879686289) (lf 11879686289)) (node (lf 8781587041621250719886) (lf 1153025967607234572) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 136905775456441)) (node (node (lf 117657945956486) (lf 112159112298572) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550665770) (lf 138546787385398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810637) (lf 882793497961725974) (lf 1810637) (lf 1810637)) (lf 3195149)) (node (node (lf 88253503491431971867082756) (lf 1144008871808172062) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705567) (lf 9371981935014948159574) (lf 69823216705567) (lf 69823216705567)) (node (lf 16712016101) (lf 1044936279357980728) (lf 16712016101) (lf 16712016101)) (lf 3547567))) (node (node (node (lf 335879) (lf 98965106622494) (lf 335879) (lf 335879)) (node (lf 103915728511117) (lf 9297969755648862617644) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663171) (lf 140752723574840) (lf 1663171) (lf 1663171)) (node (lf 974965) (lf 7231979464182001549372) (lf 974965) (lf 974965))) (node (node (lf 783705509597364358) (lf 927840488345157684) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286629) (lf 98962489393204) (lf 33538930286629) (lf 33538930286629)) (node (lf 14765719748) (lf 891800696679612430) (lf 14765719748) (lf 14765719748)) (lf 14020088513050675347516)) (node (node (lf 12416458905) (lf 1117005966212005966) (lf 12416458905) (lf 12416458905)) (node (lf 855787295844155546) (lf 9298077849736501100602) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 827491) (lf 1153030366324899862) (lf 827491) (lf 827491)) (lf 3490077)) (node (node (lf 8412526040113757855876) (lf 1026919677798285342) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1441185969646010416) (lf 1022418279878557708) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1941731) (lf 936856485370658884) (lf 1941731) (lf 1941731)) (lf 3211601))) (node (node (node (lf 1384581) (lf 138546786844677) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 9297996777246626889772) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 1044959922884509788) (lf 121510062301381) (lf 121510062301381)) (lf 7852564533)) (node (node (lf 10805715085) (lf 113258623778870) (lf 10805715085) (lf 10805715085)) (node (lf 846777897163571364) (lf 1026919677798645812) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16577650887) (lf 1153030365788028942) (lf 16577650887) (lf 16577650887)) (lf 1720444884832141374)) (node (node (lf 4093812749) (lf 138547391594592) (lf 4093812749) (lf 4093812749)) (node (lf 8389107765) (lf 8486529196882861523002) (lf 8389107765) (lf 8389107765)) (node (lf 1062977070778040484) (lf 7010609509406131847194) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457325)) (node (node (lf 3288670247) (lf 963872580610506782) (lf 3288670247) (lf 3288670247)) (node (lf 13758963909) (lf 1022418280549646358) (lf 13758963909) (lf 13758963909)) (node (lf 7315497005) (lf 1044956070567280732) (lf 7315497005) (lf 7315497005)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 1144027563506122782) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 127558583844968) (lf 5436416071) (lf 5436416071)) (node (lf 1958063) (lf 6936804525309719674918) (lf 1958063) (lf 1958063))) (node (node (lf 11476885643) (lf 1035922481355735084) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9371972904725949218860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448523) (lf 140748226920460) (lf 14027448523) (lf 14027448523)) (lf 66528305946681)) (node (node (lf 99516071190675) (lf 102263641866298) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 112156629106742) (lf 8120639541) (lf 8120639541)) (node (lf 1117012018962432152) (lf 1153022669609173012) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3326211)) (node (node (lf 10805772432) (lf 783720896249823262) (lf 10805772432) (lf 10805772432)) (node (lf 8523341883) (lf 9372062994310682837068) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755045) (lf 936845490254381104) (lf 66527500755045) (lf 66527500755045)) (lf 3391803))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 1135043453861691422) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564335817) (lf 1044959919260631078) (lf 14564335817) (lf 14564335817)) (node (lf 17248919729) (lf 1153029268558086192) (lf 17248919729) (lf 17248919729))) (node (node (lf 918828891648401540) (lf 1035923580733145134) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959857203) (lf 963865984212058158) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 7010429358823966933006) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141303956054201)) (node (node (lf 3825410071) (lf 1035940073541779532) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 1144039658134208566) (lf 105016045559987) (lf 105016045559987)) (node (lf 1761487) (lf 990879889018814486) (lf 1761487) (lf 1761487)) (lf 3244303)) (node (node (lf 95119098552483) (lf 918829986595848222) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216607263) (lf 1144039658134208608) (lf 69823216607263) (lf 69823216607263)) (node (lf 16712016041) (lf 891816091050360892) (lf 16712016041) (lf 16712016041)) (lf 3211591))) (node (node (node (lf 335889) (lf 112159112134686) (lf 335889) (lf 335889)) (node (lf 130303739076749) (lf 927836086473244716) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 1044959920737026108) (lf 51132727140421) (lf 51132727140421)) (node (lf 811059) (lf 8560145037491505184828) (lf 811059) (lf 811059))) (node (node (lf 927837190347636870) (lf 1035926879268028468) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568025198314593337364) (lf 7527109350565335220276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14765555860) (lf 1044923084010487822) (lf 14765555860) (lf 14765555860)) (lf 141304224653533)) (node (node (lf 2080595987) (lf 1144027563976278094) (lf 2080595987) (lf 2080595987)) (node (lf 4094124085) (lf 8486430117691059191866) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 747685509408800794) (lf 1859779) (lf 1859779)) (lf 3195173)) (node (node (lf 88858040197222780681601030) (lf 1144013269854748702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175925887434800) (lf 124805308334094) (lf 175925887434800) (lf 175925887434800)) (node (lf 1958091) (lf 936857584882286662) (lf 1958091) (lf 1958091)) (lf 3490135))) (node (node (node (lf 1646737) (lf 139647037456414) (lf 1646737) (lf 1646737)) (node (lf 97318524510375) (lf 8412634126500250615852) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 7010402336126691033100) (lf 121509793800333) (lf 121509793800333)) (lf 8121147479)) (node (node (lf 14027071633) (lf 9060483126) (lf 14027071633) (lf 14027071633)) (node (lf 846777897163456660) (lf 1144013269855109172) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1108004270018969750) (lf 720658413683654676) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17249067255)) (node (node (lf 1279055281267048460) (lf 1035953267681312868) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 4094074925) (lf 9371981919621785370682) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 846766900637040676) (lf 1892455) (lf 1892455)) (lf 3440943)) (node (node (lf 3825541157) (lf 1116994970222805022) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 140752723296278) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 7010510435711887654948) (lf 1941677) (lf 1941677)) (lf 3457381)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 1135024762163740702) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 1022418281489170468) (lf 5973286981) (lf 5973286981)) (node (lf 17114718383) (lf 1153022670817132582) (lf 17114718383) (lf 17114718383))) (node (node (lf 3020038157) (lf 1144008872278605868) (lf 3020038157) (lf 3020038157)) (node (lf 3288703017) (lf 810743594062610478) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 7969732107153134878732) (lf 114912858267791) (lf 114912858267791)) (lf 13872496543863466033208)) (node (node (lf 810731505810817156) (lf 1116994971095728186) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 1117005965339246646) (lf 101716906541208) (lf 101716906541208)) (node (lf 1663131) (lf 1153049057888632852) (lf 1663131) (lf 1663131)) (lf 3383707)) (node (node (lf 12013838499) (lf 918828887084204062) (lf 12013838499) (lf 12013838499)) (node (lf 4228243487) (lf 1035945568885276758) (lf 4228243487) (lf 4228243487)) (node (lf 108807751456828358694338600) (lf 140749300826160) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522875))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 7895990184446622285868) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 1022425978875985968) (lf 5302231115) (lf 5302231115)) (node (lf 15638077617) (lf 7969840217733447778360) (lf 15638077617) (lf 15638077617))) (node (node (lf 43433863667727) (lf 1144009971790233646) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959840787) (lf 1135002771931267118) (lf 3959840787) (lf 3959840787)) (node (lf 14027448465) (lf 7305586271203111387150) (lf 14027448465) (lf 14027448465)) (lf 1153058410315055288)) (node (node (lf 5973155865) (lf 1135019265344110668) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 1144050653250650166) (lf 103916399648923) (lf 103916399648923)) (node (lf 17047404750) (lf 6936723451720333836310) (lf 17047404750) (lf 17047404750)) (lf 3277077)) (node (node (lf 125906229436579) (lf 1116988373152940062) (lf 125906229436579) (lf 125906229436579)) (node (lf 17047216314) (lf 1144050653250650208) (lf 17047216314) (lf 17047216314)) (node (lf 1007725) (lf 140750106132540) (lf 1007725) (lf 1007725)) (lf 3391821))) (node (node (node (lf 79791760605869320014184452) (lf 8926265374) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 1035922479140749356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 1022425980218163268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023603) (lf 1153029269497610302) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 1116991672695062580) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 9297996781644673400884) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788998) (lf 1153012773601722382) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 140754468831452)) (node (node (lf 12550627467) (lf 1135024762902249558) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 8486466146488078221370) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162274341) (lf 855771900465889306) (lf 59930162274341) (lf 59930162274341)) (lf 3211559)) (node (node (lf 127005338427555) (lf 117653515976734) (lf 127005338427555) (lf 127005338427555)) (node (lf 1017924579749298371) (lf 140752723230734) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1663147) (lf 140750777221190) (lf 1663147) (lf 1663147)) (lf 3293529))) (node (node (node (lf 7379454317793767374980) (lf 837764097616855084) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 8412679162496524402732) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 738678309214519308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523800631)) (node (node (lf 1543675923) (lf 136348368306230) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 9372062981116543303732) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 747685509006147604) (lf 53332287348761) (lf 53332287348761)) (lf 17114783983)) (node (node (lf 17044242358287) (lf 1144039658134208519) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 9150512914241415659596) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563297027211302) (lf 828753601639153702) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375413)) (node (node (lf 7046897705) (lf 963882476215304222) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 1044959918455324698) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484301) (lf 7010555471708161441828) (lf 16980484301) (lf 16980484301)) (lf 3506535))))))
set_option maxRecDepth 524288 in
private def p31749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ec4a984b1088a1bc2806c5af0ad9402e0358033006e01bc14c82b104c63ede1aa83d48de3182c3638033007212147db8fb30de21bac4c283a10ce215542d386110b1a22ec32282770bc13ede2918835106e3eda804c8110fed1cd601d88230e6a030a2bdc6050af51c9640b872500bd3fa67f4805e9fe7017c7f981aea00f19ac2f2854f05e60bc40d483550ac61b3c802c7f5103e20b2801cff91fee1afa3a1c8230e853fde0a78ff6928b122c26e89448e77209439d412781fe049a800c14702551e2e40f878a9fff0db41b88a4e8fb7205c3ed4ffd9f8e1e6a7fdc7cf0e5f20943974ff982a23fde07a807e9feb258c4b2807e9fe71d5c3914ff19d221e227f7c5070e4f017c39387dc9fdb0ba41c44fe99fd21c927f5c7db1fd3205c3e84759902e1d627f3c97d130201fa7f2ce7707a13f8e0a9807e9fc308641b383329fbf0a9c7eec61705253f6e0fa81ae9fb314a42a44fd787b6133a7eac3751b793d2e30f8f4a9fa71a3430c87069fa31b241d48f609f571a147d54f879f0e1c1a3e9c81f0fa53f3e0a9820f1f9b03e403f4fcb8f5e1e7a7e4c78d1f8f20443fe4f238d920ea47914fc58d920aec1d3832e9f8720d43ca86c70dda19541974fc19d8a209a7dfc6c907223c8a7decf390bc13eee0c88c189f7320ac3f44f6d9eda20a27dbc7e70a913c962a88f249f6b0e8c7bf4fb38cf618143754fb181d603427d7c5db0a413eb614c83d49f57048c1844fa987f215ea7d3c1911be13e9616384cf07d2009a7d1c7111f4306446df4f9f8a4e17bc0528ebe9f3b083c1944f9b906e1e8a7ccc60d1ee53e5e25d84ae9f2b0dcc7c9c29b07a93e4621a807e9f1f111429785209e833e2c1a88521058e3d023a5c8230e953e36393805e9f17177c29047938fca1e4a38fc71f0ed13e262fa86429f0f197c1a54f85901a172a7c1c5f71f03112c7ab4f7f8d8a19f43774ad385fe2b4a38cc71910513df63358f7b8e3e209c3674f79844e17827bbc65f06a53dd61f9847c9ee71b1c3784f71845a057c1a84f6f80ee01ec0c74f6d8e321fa42a44f6b8c161bc27b4c6c50bda0dcc14d86d31ecf0f547b2c82910561e927b1c6151df93d8633f86ee8e371c6c3f74f5f821604c27aec67f0dd53d362f68f4d0dd53d6e2fb838c9eb31834363867f07661bb27abc6150bc111262268449004d3d5636386cd1ea71dec7a8c6c70cf63d3e30286ec8aff15442bf4f4d8ef61b4a7a5c3b90e0d3d2610382010add3d1e2aa855903c5202e38f880b0b953d162e58827106e202a7a0c2c908a23d027a1c09902ba3d0622780269e7f111c22180269e7b0e0c300825c9e773ca441d4f398aae15640134f378cfa1baa79ac8110f813cce3018efc9e631b1c3764f2f844e0a4a796c5530bfa3bf23bdcf2110691c7638e877a9e3f1b1c10b8f1e9e570f341814f29903e1fea793c21b04e13c961fc857e9e3f0e8414d86f31e3e09c2791c2bb065d1bae36386ea9e4320dc413477990221de278fc779102220f278ec1e10c3a0792393c80f0e4d3c6e1ed840a9e3300dc100819b03953c5e07a8196815f00cc12780ae9e2b04243314f1385820d2a6ecc4e70cc5375e6eb8dd9082e3782788cf111b1e07fc6ce4f1183f607f46d74f0f9e1e37ac2128de09e1f109c2118de49baf10642118dd69e1b00d40a5807e9e1716142178ee88b0f15542c385e09e13066c0e44f0780920f7422084089e0b154c2ab83f49e07370c20d8dca9e03303c20b8c109dff10a4215847c9dfb08842f04d7183e607e46b84ee9808e3ba277dc1fd03f235ca77cc107023d3bde1dd861f077d3bd60b083471de7147c2f04ef1820e052c08f4eef9da602c4776c21d0c063bae22285e09dd30794012840c9dcf13bc3314ee5809210bc03f4ee38dfa367a770c5550d1a198a76fc2551da53b76173831e9db7041c175811e9db33b4c0588ed78c06097276ac0ef03193b4e01980ae8eaf20943ab4ecd808e3b32767c2011d9d3b460a781949d9f011c0cd81e49d9b0794007807e9d97011c10181e69d9317e437048158d8e19fc1da86f2902710e403f465b904e1c7c3ca8813065e171c32d45bd8b7a170432d832f102a207c3cc4ec38d8e0ebc7618eaa9d8f3a342e484649d8b20dc3ca4ec39d261bb2760cea50a853afe259843f08c53af62938ebb8966152275cc5230a413a362f78e8c9d6f1b1c1d6860d04361bc474983329d0b153c33785e91d093ad618683d29d670b0417a4eb18aa615b2757c1a9053208e2756c4450a413aae36383af02b20d9410c83329d5321041ea87ad8e3a1eb2753c4330d753a9673a87e69d470b043314ea18246061a74fc2c11d3b146c1a84e9b838a3a662a983f30ae93a5e33685ed06f21b3a747c6c71d2d3a063638e8f0e3e209c74087970e3220e474bc6ef0de2193c2dd86ce9d030cc43298e809d2b1b1c0ac85291d1e1c7c41386d10c9e194c37783311d2720e4748c82b0f2d3a3e3638795106a0cc432a86ee9d1b029411e4e8b856e0cba744c5310dbd3a1e29886e69d0b06b42b24e838966150a740c3330b821b3a191c30f0d3d0c861918079064139fe33285eb0d9d39f627e86771cf719a418b869e9cf30a6c30683a107a21bb473bc7a31ceb20dc41a4e738bda0df43694e718e3620fa737c0a5190d064e1b880a502f506460c88073032539b621f83f9091d) (ReplayFast.packedGroup 6 0x403467e8d7d0ffa1ba4030800f00de3d3c0f083bd2042389c77188b3114e22dc2f2866b06ba172a771cee306ba24740ea88e89dc718343628df70cfe07543768975106a17947be47fd9afa00e48068061001e01bc0f090210f831f041ce83a111491f06030806f001e07843e088b3116e228c2f2866b1c4a0d542e547c18d8a00d401b87c111ae23ec1608e250cfe0bcc1aa837f061639e444a47c18c1a00d401b867b1ea220d441e883710221e8c3fe87c105823894179835506160f4a3e0c8d5118607543e04e25806a00dc7594df791f219ac8144d7d9afa0184037800f03c2408401c900d20462626030806f001e078401b8039120e22fc4be8989077a249c1cc854f0c121a0c0ea8e251bee0d7410d855d1f7e3ff42be4d7d80da01ac0ca8d7c8ee700d401b8907117e23944c48399058218240ea82f505e60d541bf830b113e085c14d8271079e3e6c3b94d7d80c201bc00781e1204235f43438e1b006a00dc77188a30582409417a4ee380c201bc00781e1204201ac01a8037205e40cc16082f506fe0ac4818889505363b8a819c8d7206307546c6502f80d600d4019803700de230c16082f506fe0cec158887d053635646808163190535f6030806f001e07840358035006e241c45f88e513120b040ea82f506fe0ac444f829b1af933f62318039201a0184007806f03c2408467e902d8cda0dbc816836f0cda1b141d0860d205219fc18686ed1cef39dc1e9502d9166229445b85e520570e742e5502991f223ec2f285ca99fb01b4035819519f9409e03682cd00de0c7c030800f03c2241c45f897d1bf326246bfc399056a0c342a786090d0607546fc83030b2a1e3c2be87af100133f6030806f001e0784810806d059a0c7c6bf9023120e0ef445f8989073233f2811c6870776386a790c21b1f7d1b4636286d09d17086c7454d7f80c201bc00781e1204201b4166831f00724034006800b1afe3c8434386131c363bd48114f219e4225f26bfc033006e08841318d7f0d0e386c812c33b204700d40198fc29aff0184037800f03c2241c45f8989061a07546bf50218b4e1a244ae501f8482178280ac1d1053209c27e1cd13192e058c6b54f7b8b4e3d4e30886449e4301ac03782b1006e22fc44f829b035a3802731c6cf1e423f0a727ce4f1cad397e731855d1cbd1f2640887c89e9f0e841cb88a69c9f15747274ecd990e058c6ae4e299ef61e523bbc8330f5a0f422e5c6c51ea61b3a231c5cb0cc2118c2ca8039201a25ec01a80370eee1e5c44e89030fee238417986b909a91fde0d687f68edb06b43b645cb8b9638660368d5580d6063267ec1d5061a3862406cfc92039172e01c900d12f61ddc3cb889d0c2e118c2ca8037101a240c3fb88e10b9633f449183911c1933f601a803705820bcc35790151af1172e01c900d12f6118c2ca87770f2e227440689030fee2384035806f00da169c0388ecd0c2e00d401b85cb0c9238a47a7838b05ed172e01c900d12f6118c2ca87770f2e227440689030fee23842f485a7130a153c2e58035006600dc16082f5067631fc67e81631aa91fde2f4854f0cde0dac15a830d0ac60b543c1c7f710221e0a406c7770f2e227430b8463007240344bd8035006e06b44708903101a19247a782f30cbe0b0435f89230fea1e5441b87e709f212c401a803912de153429184d69e9f1ae401a803909a938a6035800b00c2089c14885e109320342406c4630b4e261401c900d12f61ddc3cb889d035a238448186830bd2185c2a78035006e38a4179865f0582405449186c90fea1e7c3d788410b961c1c7a789928b971e5c44e890312461fd43cd8811101a0864364861704f2178421e85cb0c0e112c4a94e2992060c2c3578e29202b0e3c1ce8707132538a60d688e10532240c4388ea3124608641ac8fc50ff71fbc1e747f584320d647df4797806600dc153821d04bd1db6337854f0bd20a6c10b836b0ac608e43fa881f0ed91dde23185a7130a22ec3048595007240344bd854f1c52240c34181d50afa1fe43fd87fd1056207c40887970eee1e3480e88e1203e405444e85c38536170a80fc8bb00d600cc01b806f05320ac413882150436098c1bf8922a03b0ad41868302a037176432450198ef21e6a714c3a11c521a1c4c95017906e1dca80ac033006e097c132821504420d5449190139f7e240a808c1ad1841118e23180371852118c01c900d12f631842ae8c70a01f07b461b500b84f60a041a94e29871e0e844c98e1b8c261c1a6fcc037007237d470e855d1c352576308858c8de300dc01c8d751b5e15746d24463807240344bd806d00d600340308463132621c40ca890302561bc4091853912b91fbe76287a28de300dc01c8d391a5e157469144638de2254c30a8643096225bc23186710d12261430286eb106a20dc3f380350072135426b84f90a46150a3e0c54f006e00e46fc857d0aba38a22e1c21704e1118e4388039201a25ec37889530c2a191432184b109761aec27c893d0bce25bc2a780350896178426b82150a4615143f687ef10221fc43e0880d107e118c2e188151205118e36384630b960294306889d054e22ea378c4892016185c3788642a017182c24486c71176240c33f83b30de620d441b87a311760ecc37886430c9a176480546f180d601c437884c4a01b154c80647c78ff6207c3e346f192de)) (q (ReplayFast.packedGroup 6 0xf40924115805a0452060c03b0181030e01d80c2818b00ec06241d9807e07620edc03f03b5075e01f81d687cf00c41f341b5805e06d21fec04107f90ffe02083fe87f701041fd440180821002377c6c70ddd1dae415876a8e9b20ac3a647bf90561efa3f8c82b0fe51e1e41b87868ec7203c3b147e5901e201a39cc80f0e711ee640787b88f5f205c4024761902e1d823a2c8170e891cf640b873c8f1f1ebc3c747858f5e1e123b8c7af0ee11d4e3d787528faf1fc43eb47c38fe21f0a3a8c7f10ea11d3e3f8874e8fc720447c247b5903e20723c0c81f0f011e863d087b48fc31e843f047bd8f421ef23d8c7e510111df63f2877c8ecb1f943b2475b8fca1d6a38ac8250e291d7641287e28e5720943d8471390461c4a394c8230eb9017e395805e8e471ca402f47218e46017a38bc72100bd002638b80088e2b1c54004479f8f3e1ebc4208f309ed71b1c7b5432f8d920cba198c6c906610cd636483348d9b1b1436646d58d8a1b52369c6c50da539fe3628e7e8ac7153c2b145658a9e1592810c043204132be2fb8caea00301148004fb180863ec24aec55512b9346e2fa8d1a9fbf08747ef4f1d808e3c72057c0f1015d3d262a98f489e37012478d4f3d84423cf27afc0451ebd40c63058f369e1308047844ef1806a3bc2785c2071e153be601a8ef8a05f022c76f41e1808e07820f1c04703c5079602381e483d3011c0f4440d80921032208c0490821102e024840a88130124204440f8092103a0f3c04703cd072601b81c8a05b14cc75640b5806602d2058c0330161069e2ac81a687bf155c1ef411f806a047a069c04301a5035e02180d68b2715542c9412d808a04b2098c045026104be022812e81ab010c06a40cf8086033a068c04301a102ce01980b2816f00cc05b412b808a04aa2b7c5530add15ce2a985728b2315542c8458f8aaa163a2c6c5550b19162e2aa858a838f00dc0e341cf806e073a0e5c0370395073601b81cc87eb00e41fa4e978d8a3a5a2b8c5530ae115d62a985748933010c24c500d8be240323cbc5f70f2d3d1e0238f469e0b00e4782502b8a5e3dd2814c44b095d1c4e3898008a04f03946d44e71819e024c04ac0950bc1380e20685570cc537d663d8cf702c634823e5c5dd0cc51bce18687f7035a380c2bc8df4892f125c262457d8c0a15f2248c6c70c1612443798e710f95126607684992041409610e80ed01e60a44767825ea047197435d5021812a03427fec043008e0a427dcc5af0d753e6e2f481ad04713df62ac85dd0396097a753c43f09661242657c2af195d15b6753856c9cc71a2c28586be9cbf05440cb4e298d761af40a9831e9c1b322468381711b9137de6618c7302c632d268ecd671a6e05fc66a4d1b8c2a12ec3244cfd8a261aea657c615097e19225f2c6c51c5120d62a886090d0620d248ec21b0ffb0eb43fe48299f7220a241ac1d50af91ff630687958d8a398a38fc71f0f291f0633585e50d9f1b1436747738aaa4082376c22104bd118e3438e1a80c301843cb861708c61b1401c900d0ee620d43e087fd1232223c10c839711f219fc791879f0f5e21047a886ed12ea182c2aa85a70d1216347bd894b0c86162c13b84950b0d1ff623187c100c21e5c3b98039201a179433587fd123a0e741cb88e8923b20d436285e50cd61b3c41388370f2a00dc01c85cb1c1a24742d38e5e8ffb1e5c41a86c50d9e209c41b8795007240341c785cb123a155434487fc923b20d46fb88950fea24723e0c46300c21e5c3b9883500724034036806b006600dc3e086871c360e3c657891911f2223c3fa8795106e1e8c0ca8be4995f018423187970ee61f043438e1b071e20d4362806d00d600cc01b85e50cd606543678827105220dc41587950f4a32bc5f2887f108e0aec0ac8330995f00cc01b887d17cb35ec1ea8235192d20d61b9835d10fd1f063628039201a249c4be889f120e0d742f2866b1c521fd23b9c7c100c21e5c2318039201a00d401b822719fa262468d883505820bcc1858be50ee61b1401a8033006e23e4447839d1c1a3474657823502e20f447b28e728ee71e5c3b98851873a0e8c42847738d8a19ac2f286cf105220ac3d28033006e00e47068caf0b960f4472f82350ee5382e36285e50cd61b3c414882b0f4a0f4a41ac46300c21f044c48d1b044e33f401c900d11aa179433588350d12235c81588c2906b118c03087c11312346c1138cfd0d8a00e480688d50cd617943678827106e20d4036806f11860c7c1ce86bd1ea2169c46b4d1b807200d401b88e505820bcc5f28d1b0d62135268dc2c1120e01b40358875031a0e6c605866297cb389470c902493131a1c7a5476f90221dba3e0c06100da0b34037831f08c60dbc3cb838d0f811ff630b85a70b1a09f47bd47c1806a00dc7058d1b05a239023b9c5a7112901862318039201a1ff4030865d0aaa0eec70d89891e9e3172030c7fd0cba17742aa84630072403401a803317ca1f043b98e1b1c3233f403088a31c4a0cec771cbe1179a35f60b18bf899fb00cc01b835506e6389467e406180c201bc7a3855500d640bc6be8c3903aa235c1bf82b1112a0a6c6024d7d8aaa30bc71281d511ad33f6131887a97cb1ff42aa846300724034816865d00da0b34037831f007240342aa90271c3638641b79025006a00dc5f28c2105a231223fec4630072) (ReplayFast.packedGroup 6 0x44c8b9518f89da04b28c4d189231b372c21091871b8146268c491871b82462e04e9173a2e638328c4c075230e370420e8dc501da333411a8083082a370c8be8dc70a1a016402e8413181613246e4817508ba05ac6d980a71abe1cc477c8759059a0b8c0da86630ab61ab42c085b8a30f02748c2d17d1b8e132c8c1c4c71c1914362868dc722fb108c6e2842722f945fe706847122f3022c058450d8a1a45fc6e2841d1b82105c6e18edd084a372c8bc861b082610142c0814d1a0e01940368c0b0b460fd426384410bea198c6e484830bc206940468027021e46060b38d5ea2ff45e48bb849b1e0545ee2fe85e1048a15ba8bcc50d22f637148bc8dc1084245f68bb8dcaa2f314348bd8dc500e6104c262850d22f637140a69178a2f7104c20b841d1b8641ac6e0517988de11c470651778c7637328bac5170d6637328b9c4151b86104c20e8dc5093645cc039852f098945ce2098421083e10546e58dc71b86139420785a70a2d45c604480e701a145be798916d9d260cba8b5c08d01e602c28b4c2090395459e15a830d05a9459607a8ed09f2300e47c8516394d20dcc5b551618b763cc28afc6790cee2ca28aed0050ac1456e32a832ea2b303746cb515782960ba4194515581be331a8a9c60d04361e528a8c42318d1453e0a582f4a29b03ac1408e708f631c8c3d885a0a29701ec03e8326a2932efc2cb8bb6a28f01d48a3457b8cf63d4479d857aa28f01cc193514580f60c9a76ec4291db9450e33d8f51208645063da883aa27f06640d7513d8496072289dc28101d60ac27aac66b1ea944e61b9835d06de292289bc2c1211f0d44847834ca26b17b436951338ef6432a898c221069d44be3bd86d283171a141cd81230316122c271512d817e31ca895c0ef016d44a60a1812ea24f186c2f0512581ce02da891c60d1e6144860bf8ccca23f1e0416b511d87020b0437085d306a1446e7b290f0a2333d7c6964f778772089c7bb8f4aa22f19943685115869a0d3c32f85d90e0d444e15b8357066144461138352a2173e34885510f8ce61bba886c30d1b45442e3ee8502a21318041c186e09ff73fec05351078bd61b4a882c10b0259440e1cf8f68a2030c3415a8304880f186c34884070b1543fe0d6866f0ac543f61da88069f330edc7cc50fb86c6207287cc21d04c143de10e8292a1eb08742f050f3835a0b52878c36f1d6943be18a869ea1db0cfc33150eb86ea36fa874c1d51f55439e22485e0a1cb1b343bd86eea1c715543488662a1a319b42f690d0a1c3022401350df8bda1b3282dc66d20b543763058814a1b7050409550d985820d4286bc1c50add43560ea82709f933f2418150d3884a3fa2868c3790da9433e160834ca19b08b41a750cb86f6432633686d09f8b08641b38fc4a18f1ed434f4273817e183c13950c582623d7c086834ca1871c9439b50c185763eaa85fc6651fed42f615d8330a177051c09750b9840a079a85bc07500f2063a85ac1d51c413ef60af815d068e3ef2859c6f90cc542c603b8194a15f0a6c1e850ad829e0c9a855c3e9099d42a60ac8330a14f0b0417850a589621522851c1430255428639d8720a13f07142fe8574a13b0d6410c8332a1371bbc7528546a1330cec1df509786fa3a2a40fc3af103d3b667c7852f02be3b6284ac2210695424e0aa84d3022605e2848c8290a8d423e11383c29fd33fa425c508d8bca19ac366508b8126035a844c2211e25421e0468ed2a10b06ec12e506d8d1241b2841c8310e9e05ea840c5a51e9941fe1d18f6aa0fb17b41b986cea0f73a4c3775075a0ea151a83cc5a50d7941de27e8546a0eb1fa43f387191cea1b342dd86eaa0e706446e6506d8b4a162c2c885cd0c3a3d2483681e0a0e31dec367506f833e071a836c19b0add0fde0e883f70b2541ae1ed8408a06b14bc81a8f4d07e610ec28b814d09ad3df62928ff709663df441850698d9e419e7e08330a0cb02fc67350638452031c14950619bce377c2458cd8a0bf081c0f0505d9e2a0b7c08f505b86f61b523d0c3e50f42017a82cc5f90dbd415e73884aea0ab17ac829c3750da516ce6f68ddf09ba34ea2b6c5b30ad90fc62fd83f11d61414604880cea09f1c6440d504d84160c9a825c10b2093051409550478bd614ac366504586ea0f4a821c6670b2e1a72820c20f063d40fe0a5811ea07b089c1a5503b8122035a81ccf15023d40de6f98ded0d3236c281ac52f07e6133a819c1290e871d0c38b4f758bf63dd2815c0911f61409604880d0a00f17e47444ff78a4a3f862f586cc9e9b17ec7a64fdb8bf6111481544978966125a7eac0ed01a93ea62ff85350dbd3e9607b818e9f0b139428b4f7d8e36150a7b0c10b02553d361f98eb09e3f179436a4eef81d6035276ec3db08193b6e2cb869a9db30b247d24e958d8a401a745c6c51e9939c60218e709cf30a948124e738aa63df2736c0331ddd16fe0198ed88b7b16fc2de48378d8e39e22b6c5530ad920ae3408fa8904b14a47ea48238c1a3c7a40fc3691d29125e3038e6c88cf119c24b457d8aa215f240ec6c91d15049e01e81268af715442bd4817841e3fda408c6c91fc1203e0178fda90131b1473948078d8e3d82402c14b1db51fce1058edc86671b2419945618a9e15820d8c02f036106ce01781b2835f00bc0d743e580620f92053c02b014d04a601e8128824b))) (q (q (ReplayFast.packedGroup 6 0x33be677814f1aa9444e889816705ad13d62ed85530aaa2d945778bb309ea3d428fbc20f23ed47ee32e8cef23f3397c35f51f78416097a8f7c0f30989463e10581caa31319bc2ae82d499e7301c60082d117c133be3f28ed099b70e745844cb9854e19125efc7091d11210e08387ef81163ce23f2c07501ea03bc739459f8b3e18043b3c5310e4f1c3c36f459f87060e143008af316d2167c36f87270322146c5fc472782b2289a2cfc5551772176c36d870b177e19ec1cb86051e6213d641c8e9122260554290440387221fd43f783d4809b00f40268cc080a31c9c280404f8b9a174c149404d97be010401f8cef19be13d42c28589009a1aec35e84ed231101365ef803f19be010467784f50b124614026918f19e5013665c855b080600fc66f876719ce2f7c0208cef09ea16248c2858519ea15dc028804f0d32167c3f287dd009a210c0964cb9880600fc66f876719ce2f7c0208cef09ea16248c2858519ea3c6466d91f719e61a6446e91ef05a2047c65c51f7807e337c5ef804119de13d42c49185231d3ba62fe8eb089eb00fc66f804119de2f7c8fb81e50042068c27a8ee90259463e0a3918ea3ef00fc66f8ecf19b60104677807d00f247dc67984ed081a008c09651f7807e337c1028ce7040e33d403c840309f21a6436188dd05a232e48f8c105023d100e0208cef09e2210c201803f19be01046778bdf23e1210e0a18cd8809b0104677804d00a21364276850319e5100e201804119de10b421484d4880701ec0208cef17be04142018ce705be210a201c04119de10b403e807b00ee100a8f8c12d004646142c4840c880700fc66f804119de2f7c20181e50042068c421c4f50259100e679803f19be0104677804517be16142c491f119ea461434c812d1086100c03f44f589ea198a774c07b00f23ba28fac20503c947ce0828141025947c62c285890d7547be0a0814519720b4467351ed8336071a709c0f11da509be1378e12a3d70b1c115834aa3d3052408f51e78b26417c2c551e39f1e14bc8f151e582be43328f1c01105823b641f484d723c3053477c51df81e203e424051dd8d56198a8edc0e920a1476631c862d0bc1475e07a8e5ea18f0e744038315218e20ea0e7c20b039d46d63b98f7b23aa080c8da51d58c22169c32151d389aa11dc26951d18be60e04370464da0e21baa325c64d0b9a192a415c5511055473e0c28ccaa39b1b34827869aa397051409751c980e604aa8e3c5ff0a6a1b9a8e2c08b069d470e0c88d3aa38320ec3da869aa37f39d47d951bd8e161b828cdc5e9062e06b48cd51bb873a3cc28dcc209056146de1e1834aa36b03e415851b39e62171419751b18b46184432151afa07e1afa8d6c43507e9123e1fc9031107a1f2424751ab87e640328d4c5951e99469e33986eaa34b084c1934e9b8c063a6a8d1c4452343113c1fa519f876a3a828cec3f30bf615d417684d6a337158c34e87f1103546660a88fa4a32f39d479851958a5246328c9c66d06c61b3a8c8c44508f946361ae86d2a1af17f486b51818b6e018403f405d8d5a198a02dc05b00ba0c648c08114a3170b440d75127881a10247839126a31305143589187825a461608686629e0702240738ed3016245c406784410c423c0a38bc22503be187414744878efa1c5a23fc4870ba211fa236c47b08da17828c1c2c704560d428c0c7930e811ece3ad87b28ecf05141028324880315e40ec84010f7a1d9a3bec72903ae099c06746318056038c38b46258c6218942f0449f886a17d424f47498f7a1d22151c7230efa0a8a8bfc0790a2d45f621c843700fa01ec35d8326a2f701cc28b5177824a001c0eb5175885e103a772c15121623b928b9c5cd0bae120a781c60321e93b960a88516901f3b14402c7a307a5159e08590008a1b17442ef825c89d71804373446988d211d42f0449583ee00bc01e81371f19104e222848280a7014c6c9841301f2371420e8dc101e24612209c0531b26104c6e08421083a372c31f8dc48827014c6c9850d0072104c6e28417084a370c6e582111dc9104e209917d1b8e132c2754413a2fa131c6e340538826370c20b8dc500a632248bb849489d7341c6e4917f2301127e2b383f4882745f46e3805319121254286841309ca45d224ed03909ad12562098c0b1b963c0c21284211b8a3704079847107b60fd4262849d092a45ec05b43e3821e198a029c3e3013a45f46e380531b9610848c18dc080a7014c6bc820d22fa371c28684131816127c6e184151b8215a42758663033e20140e544eb8d5a16e43488516893f45f46e3850d0826127c35684eb0a2d127e24f8c0b0cc6014c6bc880585c20b746d983cd1b45127e0298d79041a302c24f8dc10ad2198c3acc19f0395127e8c583e3a2fa371c24f83e28e5b0b9408f45818402078224fc0531af2143401b88051df2368c17683cd1b65014e8be8dc700b2104c6058235231a45cc68391871b82105420e8dc31b8a014c39684c91b9211740ba80a71b66020c1718ccd0cc6127c2c084eb081d1cb68be8dc70a1a3be41f1c4c91abe05ac6e44053a30e37048c68235231245cc6839191040e360c0cc805d0e621cb43ac880f03620b341f1850d00a6014408f8ef901fa1c4c0428d5ea32300d48be8dc70a1a3b946e18415099637028b9c09d22fa371c0898e0d22e6131c6e05173813a) (ReplayFast.packedGroup 6 0x3ba40e5523988ee02c291bc0ef1da548d62d785f10c89118e3868462a467022407380b090ef21dc43a807ea463022c2df522f85823762916c00d002a01fa0cfc19f059548ae005801300fd0b7616e8662a4531a2c344840c8f4301041ec87a0a44f084c2dc522585d23bc2911c08d011e1782910c56907e947b610091eca43f0f642bc83fca3f7020c22c80a69ff717dc8fd47b781ce3b4a395c41d01be11640418ffb09710f9620a83d907f60f9439587b6903b0d5c1c9881c9fcb199436744ab8cfe0e741868fe51e6112961c284ea850b129425585e084f709ec14285e0a43b08d4053521b80e601ec2fa84c48ecb06643b2875b035e0a6c0eb41db8eca076a810c4a72041486629f844b0a4106ce0f681990365485e28584d4a42b1314909c5f509094846049827b01a5204e07c8812a41f021c060520d84ba098c07880b0a413024479c47ef95de1fba807c5dd04c645a41304c37986e403c613520785a644fa901c0e70112033a8ffc0370066098a8b4c5530ab245a28fbc16917f147c60cb8c06a31714d41fa405b8c02016c743514f81ea45260a48196a28b052476a5141980e30241e68c04a22715542a98ff3842645142dc4cef88e602c262ac321229e0c9a61bc1f903e6306a611c031005e308a615c1991fe52f9e2bc8c54976745047a84afb98122f84578c16f17992bbe009806301612b961758f0491bb083c19347e58fca31140f78c368fcb07f40f98c2a89cb10b427243358fc61e6c19a472980ea01cc194457b80f601f419444f5823e134a20bcef900ca210a14ec14123e1016e1c285530aaa180402d869511ba13d457287e5182e0a742dc843b086a306436d84ce853b2b94300838500b6237427a87e5182e019c037807500f208448ff829d1086047c00d8f8f01610a76300838500b6237427a8ae50fca305c8fe8c01040e300c0cc803f0422301460381f7005e1554578823117c233cc09d918b0eaa1d5c18a83cb15f61ca431d870b03ae304457b829d0af6105c39047e58d2a154c2aa85591c321f940cb807b00f205240e585b917ce3134567c315159d2b9627a88dd00b60e14300859515de301c70c87e51cbe065c5728149240d2bbe2a9855515e2165c18b8aee95e30c5c57844f591ba016c34a8383070a17542a985550c020c2c6778f051802452460b84f516ce2ecc57886670aba3034889864308622402889c2b706aa155436d870b182a2eec1cb83d30f4e1e943c08e91222513d6300838519de016c34a9149182e23741c185530b2e30645b286db09e945262a98555042616e403d83289e0b154c2ac918e89eb1c2c8a4839709e92fa600d80b095cf157460648dda3ee23745f4843715ce0e149018f0508e23552901d1f717d20e142ed84d7029a480a8fbcae70db630625fac041007a2fd25f4c8dd00b62fa403e8439086248325f4cae70c02237402d86950baa2fa49048c170d32483c8fb84cf0db6167c57251f78bba1804782847123ee301a907cc170d321a549068f050a6a134c8ab8c06a41b1a5426784d50db6455c5724be98c020e145f485dd0aa6155431d91fd0b7208444808fa900f2097c26a920b8162006c08f520998262b9e300838511ba2fa402d86950aa615546778ae6a40f1b6c2694c6d8cba15542ab84f70936102a46ec05b0d2a0e142a985550c0223746778e190fca2b9e72f819700f601e40a485b909a61b6c572cc7118da1a6462748dd9832237402d83850c021b6c34a85530aaa08c4608920709ca3c04607804115ca18f48fe85b9180a300403c81eb0426081c072802f0a2e301c60184e903322fac09b8723062e1d6c0d74ae5a40e1a542ea85db182e0c846038ae51e0a120c127864695cb304460a85db08fa303422b83170aa61554573859715c9481e6088c150d2a176c2a9855900f601f421d84330652072c60b847d181a301c600855d08ae0c5c57248dd98321b6c60a88dd182547f62a98559041a072a8fdc2af0c9124067d48f0480b7016c36d83850c02240403587e518312fa6035807501e603e473949018c020e1402d86db17d22402272c5550aae13942064be9983238648fd480d8d060e6441a81d510192bee03a8079032e306256ec46f15a710c41fa490180b61b6c1c285530aaa15643008c1919de38643f28c4f032e01e40a1814903962fdc5f48c2903ca0b445698c388b3f0ab4109864480b7167c1c183850c021b7c387870b23fa24041aa82ad182a2bec03c807500de019c6038faf1df22f840b88bcd04aa2b740458cf3040e3ce402d8c0302163ade17f8bea95bb175456e864695f70ab403c80750baa176c2ee82130416191c12f852115bb022c77c80b108e2135a480c9010652455c0a984d2920347f41aa85550ab224040f28c0718060bec1df8c0a9203154c2ac81cb23fa016c48085530ab2072c679803511b230546aa8e731826190446ec541182123662ed8521108700d4421405b8bba155411888d915f62b7457f88dd0cf618141cb8f311802301c41c883f108207dc748874d0ea21eb41ea8faf0532055412f8eb70662274c04e82bf0312061c0bb805b01ba04d415151fd9c321f948fe81970292134a5f3cc2717ce0b44626520589f2152a901c11f020e1482900c16b179947fe2ee825f1ce601d403c820d032e305a8fec7e51cbd355660a8bcd02d605c45fc91e117c1)) (q (ReplayFast.packedGroup 6 0x4d6630b8eec99b74d4c66d535786d620da9aac799107646ca57ac35d06ae2bd29a9c397072a28aa7bcc6171ef14d462f6837320e14a6e30b929aa69f080c158534d86ba0d64546534b8c3e3de29a4c15f02ba3ce29a3c61f1dd94d160ac8d6aa62f4c5c1a9534386821782947c21b251e3efa9a0c5a30c8d4cfe1ca832ea67b0a6c554533b87260e544dd5339872a0cca978c5f509764bc2857c373215d4cde25d844109014cd60ac8d5c904320843d683d2a65b0e04996416f82de31f2999c383212940f61dc903ca66318642c550f58c02016c87a532f807200dc2ba532d87724ad2567c317159d43be33c90eea6570e6c994c6fd1b454c9e22880b49b6b321c6dc84591b694c962f6907d0536085c11d882e9d5f3abc2b753238b2e2e52990c6d10f0b1e1441950af873242ba98fc61707854c763db84aea5db085c14d92eca637488c05a5319862a4a4c1e885950cb70a6432345bd86ba1b141c882bb0d0a16f432d86cea62f08841c65315a4e2198a32bc1592179171e2e38657065d4c4e1cc8906a6230d4c1a782c107194c3e9858dc8a61b058c649530b867636f2984c6890b154c1e32f86c0a60b3f0483e5303808e01242c947638bbe097a0ebc1d70ec61d1a85ac399216941161cd9044a6030f2c6e44be980e62fa23c1c78322cd4bfe1c9821b066542f61c890bca5fb184493f47838f06159297dc6210896178211dc76f04754be630c868d0b194bde2e885df04c5089640790bc83bf08940ef81a6a5eb00dc019825aa5e7007c0118160a5e3110424152ef87923722775c5f51dd52576348895ca5db02942f7823aa5d701e403982b0837748340dd8f431f794ba66af8d0702c632223f1c5ef0fc54b9e10782b0a5cb05bc0b88dbca5c70db44ea52e182ca356a96fc22105820dfc1a8508986fe422296eced100ea42b296dc37113594b661dc92d7844e0d3a23cca3513d207544e0446b88d611e42f051118772444296ad22301614836906808b04c54b4e07880b6a5a30dc41b68a50a59f1694966c6890b194b2e2ca81a90add4b1e9638aff061a2cfa964c0f324b5415e2ec85dd0bbe415a04cc0990116120a963c317062a2b52962c261246643da961c9c3073227aa960c32705e515fe7e3857ea57f022c05a52bd8bee192295dc21b0576075495cc30304e24ade3bc878ca02b1844323901512b9421610f9084a56b089c78952b38c2e0a9c2fb864504ba4ac62ca81a90ac54abe33f8e751d8a3cc42e28fbea55b11142fa8fbc8ac7179433585629ee30b047b8815d1e723a8a8b0c6730cca1e943d187191cea458436752938cf24a4a799c4451e654aae62a82eea55317dc110825c866b086c30486c906694a9e1b5829b042e3e6a952c30d072238f2951c35d04361f04950cfc11f7d4a7e2cb8834a53b0d7436788271d8a0e5c33f8fbf0b8a41c294dc21d0bee17827b1c42f0811326e2fb844b1ec5062630680bf03123cc21bbc0a506ee326a8e2c0b5011a47123b8c771106541c68388f30a1f7464c7e090faa1530adc1b090a8a5330c3c33c869ca30316d48c0476583ee1d923d0c4150f41431e33990c6a33719bc8cd4e038092380a3cfc67f0f3d1fee1ab87fa8c9b19cc32650db820a436a247c60b091d39ce2e78e72a52b0aec94a4129827204a290ec0e12439487e210921ea3f7037c8fd525f889e497a903c1ed240d1fbe01987ee8b3f17dc2cf50438cea410a91fc20d247d4a061069280a4b3111c92c529782361352910c435244116161038584a27f07b489f500f8b9e403a415c607105546c62f891b0a27b082489e515981be45628aac0e522a915f633d857c824f04d4093528b81ce4a2a3dbc0890f6d013601d804ca0d710a48354f1b88523c6a784c0371e111e7e1d4879f1e454a5610c83a9065d49c61629270a5270c5434e4ec98e163b223fdc3930ff62072948c2a721f14a3e7e588330da10fc62d883f09fc716ec2e0916e8f67083c7f143e781e602da0d8c4210aba02c4769845304620f9c3d981b0a51b10ac24d840ea47f10d491f412989ba040c094528b811245c431080cea5131a442c852119d6207220d8c1f30aba06640d8409581d6034c9088094a50f081c2c186a70b714a1607684a120494a0e31084aea50315a40e5527f8bee191a93ec0f124b549ee0759050a4f303cc2399178a4ef0a1c2f052758b9a176412e48138422204a939c099012e1782925c0f324953d267a481e4a4e30b0c013456b8ad60fd2937c025039116060cd8580a4db128407684c4a4d7185422092698bea17827f8c15d004d0c2615d83091fe20cba933c27b233f03ac738445f887e117a8bdc42b08150a5603b917a851b0a542ec828c996f17e43734815876e02fc65b4753a33e1d4c4208814a4af495c23e52659e720f6c33182c7004d498641790090ac906269308188a4c743f48cf92618ea220fa92fc01f004649760b08520a4b7022c769464d8cca193292cc0ab0446026a92bc6031da611fa92ac4f10259494e2f8856e88030344067848904ce100274cc5fb1d31494612285e0a49f11a4058524d885a01fa925c4710161492634c8502a48f06446c84cef81e633ba922c4a101da0342132c6a92309096e12d85d304c91d26094874907fd490e244853ea483146c269523f8ad216e22c2c58503c948f60a98326a47710ec28b4ee9838e) (q (ReplayFast.packedGroup 6 0x2d2c2228b6714da2dd429489f503220e8c4128c151b920e2c94d83c09f9f2dcc5a585f51f1e2d9c5368b750a52184c0c88df1182a1bdc5abd27307c605823dfcb5716ce12cc5368b750bd63f643df87e896e72d9c5368b750a522dcc2a385491d7613e42588b5709a6133c22585370c2a148476e84af1f73041c7b6c09102c12dce5b38a6d16ea17ac29487e90e32414a536c5f31d1214c49ba8b770e1e2dcc4fa8e8706aa29b45b74e478d161b02720c3e1099d15b62f885af246a3ee42b686431f9e1af2615c66b1eda1b325b7c3a31cee443a586c5eb0a561b4a56dc70f1f5129b618a8b0c8f7f14943df871908be3e7c865908d07c229b45b7909f15b51d86323864b0be61c4213bc203034209dc0f044938f92124a0f6c1ed18551d163a2876122ed38c6127927c9c0f09248f64d6d81d6467c30a80d49a2f04bc095868b230932a62198039008603ac3d94af78cd21e043da916725964a62574c38309d5239e1cd83d282f72bdc34a871115ee4fd4574880f15c21a54190831502f632ac47380a514a1239e5748b010bd60c5411083751fca390441987ad11ce35b40b18d171b620f4c8f4838f05920d4a473c33b1c8a238e1cd89d682f72bdc58093f50d2a0c8418a8ca902f60dd4720417b813a2ba42f5866511ce238c18a8355049e096412a8fe5246638c4703882d106214ac67380dd03ea1ed43a78e4d252643bc2138e471a2e04040bd4e478b2a381c266856f1c8e157457c4101827a04048504ca9960229441b9838d1c812bde9fa8ae9101e2b8434a8321062a4fe41c18a51014a2bdc655912b1b612bde5748a51014a2bdc36d85271b5a44ac65453f98a621c4a9fac695062a4fd4580866506ea4fe49ad882d10661ed43d692930b2a3d3457c904315fa18449fe829907ad4ff62fa93fb8e2219129fcc52915ed4fd64078ae10d2a0c8418a93f5238d4fde64281711a054fd67c7833b0322275c1cd8da2995332ac36d8ca8a09f413c9ad53f3888212ec23e53ef816a4afc1168350a747006c039811ea72b18ac911538d89fa3df2868d0d106f206b49d1882ca5bb12ec30a8f88a33b158c802908c901f1a541958315101e0e4496e50bd8a6a46748e3480f901e20141ad8315072208949ca4e438c2e0874153938c901f0c541c893ef101e4fbc18a8391100a0aec33c8695217a3c840aa93f10642390c9f981d106061e2c952c7a707a5390e1c8832b077a2a8456092a51f1e390c2938ab2a7e70cac1df93bca7e314c425253ef8c020d5474353b38c2e087415393b304c14e5640787f5135d4e369ca82909d5f17c49c685a31d5d4f9e1ae93e6a60b4c143fa53eda2e2097a9f5c4fd21dd4fa633290ef10364f9e74887191f7e170436753e5a09e1f022cfc2ad0b3d4df6330937ca5db0dc497651e38032478a873c5f121cd4cde2fa9336a1ff17a487f4487807e121a932c04924c910060f98400a7c717d432246a18f021ed416a92cb0d414f8621b84c4a6631a3499853a78bda4e9a9efc53b09894f760d081e8a65f17e499753db80de00dc01a806d064e0bda9ecc0e31fd14f5e2d18570a7ab01cc26253d38966117a96ec711077e4b729e8c21b065d419e1ae90670da14f3e1538290a79b401436653cb854e49fa402c35b10094f261ed83f4a7830a9c3234cb98bee185c65c52dd9c8a4b746e653418c2a12ba873c6112681200e30a90e687df133c26983ef27811d5e3ab8802a53319a494c432389fa0c8a9e3cdc902ea32229e2c5310dc54f0e21984d6a783047403f53bf87c2135a310c62121ed0c1618a8304a77b087430b82a7051d4eee30b8290a143428408a53b9862a0f4a402c3a9062a4abc4024fd1a52a3f2c4208fd09cdb488c736535d85760ea49ae53b7843a0a429dac5d10bae19129d9d2330521093611f824d0bc14ec60b48c968b1f18442c753afa0d6163a9d6c22105614eae28f8fbc8b17184434885a30b1504360868130a75317dc32253a5a74a0cba9d3c3671f8a4e967e086d4a71b18449c653a38f020b529d0c20f1e194e7e01c80330909447e88f882ca73b0d9494a539b84321e7a2cfc20b24ea167a9ccc02102c14e5e8c281308aff15fc3ea5395a466097a9c6c5f127194e4e21c84c4a717086c9c5539188964a6a3f1c43f0fc545be10381e6a0f70eb4306821b22dd3aae1d7907b1d554e3e9398160a71b168c322538b8c1e10fc4054eb18be23ac29c4c5f704bd4e1e1f583dea70b39d476291b2a707182c37553818bee09823fec367043217b43fe537f875a448a9bec5531e120bba959cc9b04423de430b82a708a24aa413091711cda0a440798ecf1e32168c93f4e81872e3a0272ec21d2565396e72d8e5d0d3239029bdc0b5257e023c290537987ce4b4c32453778d1e198a9bac5f30e161b7a9a9c3170ce64d5a66dd35319b62db29b9c2e10cc54dc60ea8d82a1ab085c14d90d4a23b1bf488e532b862a4caa9b7ce750ed14db601b803505e94dae2f6929ca6d30c5411250af9eca42ba9b3c3a122450afe1b882be8e2717cc37342bf86ea2a3215ec2bf057a1c4c3aa81ae95eb2bd456c836f16d54d361ba835b16d5458e9a69162a58b08742fb82a725894d9641d88069c87391436d8e42a6c73de41e153619cea443a9afc6150976191a9aecfe3253908961ad839102b2089298ec4bb263a4bc29adc3750da1) (ReplayFast.packedGroup 6 0x3f1c184460786d21e6c417933f0aa3194c36743099e4614e45d081bb16d2289c0ac9019151608641b486c90dee14ec5cd83091f8a2ee42a8860710561f8c2ca8b8d1e9a2ed479288109f8b3c8c29c8a270c3e406454585ed03762da41b4858d0b2610bc204925f0a461b4c4138ec51f8a2cb2184c1bb16d2074459683a70d0a048c18448358d0220d280cc1bb16d20da494e9019171a14ac8b086d2a0334a740dd8b6906d23c948bb8abd21f62bcc88e9018a2ef3c8c0dd8b6906d24d1c2a99177176944764138ec522394a762f58b8d0bca2ed47918539206946ce2ed845126293d162a785e51e8a1f028d8c5550aa616e284ed09d1f9621048d8870b177d46c60dd8b69075e46a284ec1bb16d20e540ac909c9e4706ec5b48f230b8216ec5df835d0f3e2cb2791c1bb16d20da45df81bb16d244bc791516da06a2e32791cbbf03762da48b685c5165a3c8c7e5883310823a3a8cfc66b253945b65df81bb16d21e548b688271cea507c798516d83762da410c8a8b2326467c57947958f2a46c4329916ca3633cc43278794a33f06ec5b48369203144b61b39294a23b3c84596510d965a1e740dd8b69144e0d6c32b507f856e46ca80cc7c10da62ed42958e9b17193cb61cb915a9d930e9479081d5203209c2139c20d039108ee163822b06a508e691180ae837744b48868f2d04764b6483f911d06162cb41868af305de06a41a885df0bba17642e9834d03762a2c55e829b042e460c5138f25248e467c10482b1039201dc07c8ec9177a17b411c8769202e09cc5cd84af0e061bf429e91b11c05447611d910d03762a2c79692d9157a0a6c0c8911d228e4b9c6c8912d83760dc4545511d83762a2c886819104763cb483f912d15e60d349878373223a2ef2987c23b284544b6166836b22070c846d0507f83762a2c11d8191165a0b04579832106d60c346d0423b965a08ec579830d06423cb40c88a271e4a06ec545838d180e368c1dc8339157a0a6c6c786130be6467c896423b86aa3cb40c88a27221a3c940dd8a8b05820e048888bbd157a0a6c11d8d5f1ab22fe419c86131dd644340dd8a8b171a4b4c7cac0a518f908ee0dd8a8b1e4a0a6c10b85ed22063e540b5823b0f513cb60c88a271e4a06ec5458bbf261e4c9c5798381177a1c448cb8f2d18322af419c861720fe3bac5c69379014a325a993d30f03760b341c681bb15162cb41668321061a4c3c0c88f250be6368c60383c30672185c7bc8eeb08a22e3405a80a519094c3e596910d03762a2c84782c115e60c841b59424a32f18347ca94110f46193c8cb507f8be217cc83f8bb4a25b3bac0dd85e1264e06ec54585e11dd6112c5c68b9b014a44b2886c1bb15160dc40c8910d12d625b40ae815f1e723c94a1383c30a36147c9878f790c2e4ab42f98b8d0a562ef2a13c1bb15160dc40c8910d067605741dc9426a21b50a45df8f2503762a2c596819106e236cc7968bbd07022bcc190910ca853289c792853917422cb47af8123032234b2a13ca8b157a0a6c5968a271b224bac93d812b199634ac05f8123173614f45d051a9900e2cb286ec23517993c96596839b144d20d63038f24837720d40dd8af3061a2cb241ac1bb064220d45de83830376509c5794f2d8d961ba43888dcc906b2cb45139429176a154c0dd8af319362e6c41a8bbf0c263cb4228832103220c3482d839b1b460ee455e505b84ce02fc06b8cc8906b50a45da855319362e6c5968a2703762bcc86e883d10723f1c38c905b171a3ccc9ac8611157a2ee48d48834a0b714ac2f5905aa8570e6c8785429a8520e0c0dd8a27177a0d54579942b0f8220cc3d690f1165950ae1cd8b2ca0ff2ef41aa8bbf0f82209c73a8fb520fe2e8429b8b9aa8532cb40dd8af306420c34a13c36d28455096186942383223682a10c08b004d06ee1bf85f7284650844b6896b0375508e3098bbf0c222ee433d86151736185c55e9089071e4b7c0aa8189144d508684492df12da25ac9564f558bca3d529b6c37f26d9507e33f8b2c97cb196432885c50b762f94197541d86b60dd45be541b806e00d417952c180de00dc01a806d25814db6160936d037550661ad83711339505e66981851a693b5e110837f1dad505601f81ec9f13184c7c44c2b8bca14942598c2aa7d30d749f4481186ce20447e087c0837706ec96f541386ea382a822d0451065504683e8f651f294a462fb9290a7171b249c551e9842e05641b291e8a81f090c70941bb83764222a06c5df08f9502e71b855d1c014d3e075827f269d2a961da8aa4a813165c5d9c39d17664a4aa03c52b211950164138e752595500e1b28a62a80320144f453ff90721c649fac52921193dce1d08f72a5970e7440352358ef63dca8f4c3ab0665456e7b986ef0b8a456a8bbc7c122c3209c7628a270cae2cb25b0c53916c1393e2fb92750c9115fe7278e0889c715fc271512f87522cb21fbc3f709c5443e2f28529185542be33f935ca14342bc83e509b8c2e3baa829c39d16e541163d68fce83770d1c0dd4fcf862a41125bbc6330bc1196e258865a96eb17d47bc4b7386ea0c548b083d296cf46fc4134b5f8f020b625a5c6130d0e15b2536c3a3213527d6216840c8f7f2dcc2978b4b0f7e27d429b8b5e93eb27d429d8b7693eb2d9c4fa8a6d16ea2dcc2978b4b0bd614a41ba912f1f692dce7e78b7716e6))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c62e51e9829e3062488d1130d6a17542e791e912221924803c0f71da124462a99113063a1ad42e7891101ea016c8039089230224244ca92a3125147a603b8ed0a3a7084c5dc4f2b842246c25cbc5530aaa3cac54b4b938aa615545cb8b92a383154c2ac8da6a37f0c5c3fd4233980a08cc60451a98e321f028d3c5dd0cc2210c1a8941ca34317542a9855700fa083c9fe83f4a2ef154c2aa821322ed465e8e983f4a32317542e786470d6a19228bbc4350b7145b63cb889ea2c303dc324512f979a301411a8c00a1bb437460042cf9802301c1678c08a23b18f4627510d9afa2f8286fc06f00d60ac2764c553153a2c045be83591d9230825e7cc3b183e08d45e750cd83ee07ec60e50c78cba1b0431d86bea18300dc2ee85cf04c20704079807ea13b11c41fa501986e64c92276c5550aae13b42064c33983615746195007855a0abc7f34fc58bd614943694f979e2e30625cbd323172d3df62ca85cf0baa4fea79dc37920213cae54d859715313c9633585dd0b9e41f43e0835506de09745284f2389f21352790c48301e21eca3bbc7770f812b9e5738c009db712a478d4ec9978e06b454e4ea1a79a1582623c7b705212f566148c47046a2f52735c1971809390e2a985590492369e10481c897bf042c9044bbf8b2e31c25dcc43923612e862978f8f088a17d423e84850986496a48dc5d30bb2191248acd6b02d6325a3bac7751a25244607a92e6921b35ec64b82351b3d1dd60b88c968ed71dac3ba48eb81de097a463d317069922062fe85a50add1b5688f86d48fe3142c35d47c785d20c7a2c8c4970f8e20aa2a1c5b50b6e01fa26fc82b0f7d10fe26f8925087e2444032806909f214dc225853b0a2e24a424789170092011c021890d0a4a185425784b10a861dcc3f391bf0f7d137e21f8911002a004c225853124b9123e30a8049008611047cb443f8fe2245c27c8881087e249447586510c9e142c5dc8915091e150c3f587e70fa639d426f903107f2246a247c9170a4a231a21fc7f11102245c024804709f217e4285891517722e8429186df0d661aa43848f4d0b2224a448687bf087e123a5d0cba10a852ee625988c697431f9c73a903117be24a2475c8810fe2245c27c8f7d118f46ac48648818fe2245c27c892111d6401c49286651efa24347a683f30b2a2e8434d881b0e3214a486590df118e427c4404ba18ce619d448dc92917421efa475c06500d2145c49087f100c6019c27c891b0c9e194c4758bb910aa0654193932a977323ac490806500c601240338929177a20ec3c587b5064e0e7418a858b0d460c0c3df81970af2369a48dc06500d2145c49087f1122e13e448d89251efa24347a685950a7224a45dac67323822ef248dc91b0e1624a248dc7f11242245c27c8673177a20ec41f87b50e361a6c2ca8f4d121a20462938e828fe3012402384f912361fc44088925176a1c2c31d870f1252163c49087bf0cce19cc5de859723812ed64088925091201a403187f11f521312408c91b0cd6012402384f9102224a49218bb5124219cc5de883b0f6a1a6c2ca859725121efa5dac91b008e1dcc5da87be9023018c032804917421efc408870d0a7224541fc81951bbd204603280690a72145a3f8c91b122e13e440889250cd61fc44908bb9105a209c3da8e75177a24a45d087bf0cea3b6a5dec60b234d2ee69fa891a8fe3246c4088925008e1dcc3df8bb50e1a19ac48b84f91efa24347c485f50b2a1fc43fc882b0a7224523f8c5e50cd61fc438c8561211a0f842919190976b245c49493ff1f65204640889290a624dd2408c91b09f2204438789210cce431c4754ba18c321a349814b9b9bb6122c6f14b8d8b4e4c225b4c67f073a4072596c3a1232d2bce1ce8f50957b1a2c3314a8b84f639c20c4c3b70311289e05880b70bee488a4b6c04924991c7630782bb07221a140ea88350ff22004748871d0f1e3c847958f2692d7177c2e9939e8f87110423883db095d1c7e37b90ec84eb3eac95b82748d9312cc2928e6a8b63207438f92a68a671824764449d875a0e9e306879486670c847224331874e4302184c6fd1a750b6606790512199070e79281c2837706ec5b4912f03870c245de81bb16d21b245df81c30a66471c1aa8f8f02aa46a441c8e9106660cc410c82b71516129457941c383762da45968af3056e0d840e1832f1f96210436491a9177d070e5968af306122ef4513805b0be62e343648bbf221a1f0c0dd8b6912da25ac10a85c10b8a172410d8abd0c2e43d415392fb17363a2429881c31c86097c0e88e6d00ee01cc07986470b2a0b648738bb91ea23cec2be42d9a3424a1c24e41c38a62185c87a8451089e0a9c0e18f1905220b6424c876085b3083491081cb09ae133c010814d023d070e29885f31d12016c0de81c3004e0b6432385b12502135c2678119021211866ec851685b306a41b082b7096218ec77483e108be11840b5817106621e647e5878110820b643278f30965b289c18493f11779289e1848bbd15162cb484e8a26965b0c245de88118be63a223f1c42b08191b2629c8ba1165a06ec5b4910d0ea2289c0ac8ea0861306ec5b483691e46406454585ed06122af4513815923d20eac7e5881110662ed4369852b0a7245b2184d01903762da41b486cb0612181e1c58fa0861306ec5b49019151608642f68a270c0e) (ReplayFast.packedGroup 6 0xc7c03a8ed08f0706cc2a9855707ea471c1aa805b07c2155459d8bc3153217a45288afd0cde06b43c14a518aaa2cec0d985530aae0fd48e3918b12020ba41c084d30f7e1adc4078bc88dab11bc0d989110cba01ec03e8433064e1c3c35d446f83663184488855508de2f2c36a807708523b443fbca51181d1b5648881b308de26545db85551796318436a8c37007217542a985cf0aae0fd422987f715ba133423b8b5f0c8e205c6098c1114a2317c5e884891e351fde2a9855703660fd4488846f132a2edc5a0855517962f1c36a803918c217542ee85cf09a6052c61087111776191c23884bb0986097c205807f153a0c6c58081ad0fee306c2bc8c24977719045dd4c218baa173c81188dd0c892ede01c85530aae131c21983f50baa176c2e78bb71e42191a237c9110baa173c2378c210c861adc3884c218aa6155c0d9846f08660fd4610803912222ede2ea85cf09861ecc32286b727f911be0d9891108de408c8d08bb688df308463089110daa30dc0d980390baa154c2e785550aae11bc2148f1b07ea122422984bb0c8e205c5af8c131776133423b8c1117a33004601802f007e2f845e6813d27b12eee10785db0b9e120c26980f11e192d7e5af8427084a319a5afd15118d511be3888c2108de2d7c14c820f0c822eec61086d503660c2c2a9855717a20c7c03d814b232d2f462aa855317862f443e08f6507ad2f463308355234e0bd25ddc5550aa62f0c3358bbb061630cc5ca852517a23f82619c5550aa62f0c18585db0b9e120c291908d17a320cc3d6925f07ad2d7e2aa8553178619ac59d86d5036624442ea85dd0b9e155c323843115ba0fd426984710986044c12f8f0d15320c6c1b9907d15fa20b415a81ad16bd11be61081b318c224442a9855708de30cc5e8843107ea130c7688a509867318448881b30baa173c2588647186631844888f6f14a130ce01c881714a12b762a9855715b92f466348579186929466018579182d11be36a8c250e2206cc488830b0baa17742a985cf0aae30cc03e820f06360fd43238c3f08de11c4269825f17a2044c11a8a9714a22994335836f056a447c7924c33984230cc0d94c5f8baa173c3238817181d30ce61980771da2303a619c5db0aa6173c2ab83f50a5e3e3c26988431e1a130c2414c2183663184488865d0aa615542ab806900ce0114024898b07ea30844b684f7091e14fa610d2e718e11b5632e86610366308421985550416054c193850b1c061b542ac85530392016c78282e718c224446388c59187231942bc925e98431b5410589110cba1aec5dbd1e9064d1b56105896d0ab2154c0e4805b1e0a0b9c57281a903660f8463089110baa173c2aa8711063a1b543ab8bb7132a2f2c5a090c10862191c1538ac703aa0e645f3c3c318612ede2f2866b24c242323abc52309a51b562ac85530416072402d8f0505ce06cc63089110aaa26045e18bc721820dd42148be718ad06ce0d986d505ce3c1236ac1b306aa244418585d50aa6173c36a8b3718be044c17487c706422be410782b50c8a1c3c5e38bb70a5219b499082d68dab06cc36a87c70eae06cc36a87c712da13523e3c14b0f8d25b60a986b7064d1b569438c61186630844b685790aaa2cec48885cf0baa083c32281b306aa4a1c185929d249a2f2c7be85230bca19ac35b831b09aa2bf408986d4984317542e78911041e191c322807d036615542ab8c2118be1034174829d18d931862aa855923e9317e0d9875718421352629c5550aae103429b840a98431adc94e871092db317c2ae8c248eaf06cc48885cf0baa1914721864301f2083c32e917d0aa613540a98c611fcd06ce488865d0baa173c4b681b30c8a1aec8f488dc83674a1c2ee86610aa6173c91686950e1e4b640a58ae50eae0c7c0f5820f040a3bc412e835122723b246298c21036619b42ae8b37152e4c145b84757a5b22b9401a922d0e1e1a544b69287122215542ac82cd0636079461b81b30eae30cc94b899517962d0488981d5158e0a9c1b892b6a52f17742e78373256e098c94b91a68eaf154c1ba8bc68367314c6108c2f084215740d985a18eae168296cc96d09a948b6943871100b62e5c8a383711da230224b6c9110baa173c96c896d086e190a4b6c153250e24442ea85cf0aaa15642ab92d90c861914370820f01f223740f2922d24560184013896d13164b9e61c857918c94b660a986610b9e1adc19083270e22082c96c5287922219842e78c71250e1adc0a98321064e082c388929d25b30bd426486e6a53b1b6c9265287a53a4a1a95bc37515394a7648880751da2305a94bc5d50bba155402193cf250143062e785dd23fe175403f82af24fe430412e5287a50e24442ea85db0bba19842e784d5006a052c3e38c57283a0d2c1a88fbd25130dd44ca5287922231c4387832702961352940c909131607544604be797ce30ba92fc3751795493626b84cf05d21adc19046d5856a1b52630cc7118c21574614524395ce305a89cc35522723b22889c5d50bba198494b8f39283a0d2c1a8809105220f0a62ec5d50bba173c155829101da1922488c9110bba17542aa85590426079462e863f052203b488985b50d72464463684a10a7d46460a2922d2091317688986b5183245948c849118786444c35a821323d20c7c62e920912223062904caab0736270a62ed1130d6a)) (q (ReplayFast.packedGroup 6 0x299413982ef15aa2a7480841b58b2a154c59b919d035218f40da46cd8286173c29186e71682241c48485d50bb60dd46288faf1f7a0efa32dc55502862cec2a98b3711d6165c59f870f16622d04294855302862cdc5a0866b0bca19740d985551676165c59f86c109f21b3441888330e361eb41ba85d50b9e14a42a6865b07a923ae0a18553166e316c4758b4100b62994480896d184e05ee0d6817b15a925b602d85530ab2390c0e6838112da0ef2480c1b3189a198462b8a9d079a240417748eb836619742ea85cf0d961c4460b86c102a23c5c8cc8646836b154c59b81b30bba19842e781b485f3404456a42a58baa173c32480f7230106d612e82ef14ca3cec56a414391d606d4152814305f22a6c0d9865d0b9e1af403082110b6a2be4460900318312be657c80651f2d2be62e782a712fe317432e81b30d7a1afc721866123020534563c2f307192b0e2ed85cf23be120491580ae953723ac0da897f054a390c0d98661189e30e496382ff05e6436c5fb497f8aaa156410181e491d70a940da855305f2050c475865d0e2206cc31e86c10aaa156415481e512fe0a641aa83d50f4a1c6454d830d23ae301a54dcb010f822be24bfce430366198417991d721b61e0a475c29906aa2b0c563841b9ece1f02201c66b260906d620181b515360efc0a1841b0b431c447dd441b854a2d7c20181b3036a2a6c19d81911832305c6038c0517f21acc31d8adb03f6304c6088c0301ca108c01f82ff17d6436c5f08101805a04020dac6610bba100c0a182a505f206d42d083530cba16540d98f7d0d8217542e78647086e19842aa8191180e30147888bf90626142c28a812f1c062fac6078bf505fe106c6018ecf051230045ca8bd7005e0374861920e8b430cec57e41b5854a050c2018b5f03660e244b68bb70b4206d409985dd0b9e0c4c603838b11d6065a2d0c5950366197461185a11ef906d61c48bb712da06d22d0c4cb0d8106d62ca81b30cba17742e78f7d0d2a1b0426581b50716451412f41b58b2a154c77d9243180a3004606897f084216840da82a10f612ede0d9866112da0bca5cbc2ed21b62e543db912f01d245225cac5d50bba15542ac829103ca01d403c818d17272fe45becbeb02fe2f5a4b6c5dd0baa1554767896c96f717542e7864496bf06cc1868191180d2b161868c06954300d42ac85570122041c0134a9b8baa17741478adb18b51b5610c93a488070be40a18ac70aa62b0c1528355036619742ea86610b9e156420186d515360bb4139864709621f0474a88311efa1c6c36084f9158214a42a64a9b85f20a9420186d502862b1c1aa81b30cc20bcc54d83c318792a6e5228113153605242a98ac30baa173c3e088310e9e065c56080f70a52191c0be8595046a467254dc55315861f04418874f158214a46028c01046a05f236aca450aa62b0c0d98559039a2944550440388060be415281b306fe2a8418683c31895100e17c8143158e154c56185e50cd60a941aa8aad057641a40ac89c282871b5415281430702016c1aa82f90baa154c2e785550ab23eec36d870f062a2b145e28b7b1536070c20182991042191c5af81e51d9e01d403c8197182a305c86e92430a4e11c45c94b5f8baa17744b64821853217542ee8adb12d91b5615281430366312c0bdc381077d050e02d82a506aa154c36a817b02862a5c3378b5f0b2a3eec3878a9b10424a4a5afc05b036619746268b9715ff1c3c35e41438aa6016c0d98559039a1b5460f82f902f62bfc62582a514a22d7c5be828102862f6a5bec1b300b617542ed85cf179e191432380f30db6496c2904b5f8aa6156402d81cd036617542ee8adb16be311c5e74b5f836644720a1c1b30aa60efc518833b17fa05fc603814317dd2bfe56181ad148905ee36a81b302f62bfc3878c4e95fb064460546d595fa173c36a86de95fb0a9436d8fba95b715542ac8911840e079236ac70f258d0a961528c51036631241df830d03661b5433085dd06a2312448885d50bb6173c4728fbc8dab198462485550da92446022804712210a961528a9d953a016c9684a9d86ea0db458042a58366198417785530ab20a9403381c900b64a22152c66105f217741528351153a1b2ca0e4a9d8cc2177417c82a506a215540d982ef1d9e17541ad8aad16fa016c8e0896d877e0a3a152c35b0cc2177415291b715590a960d9866128360bc40838f39012215541778ecf0baa177414891c1054a436c8a48783980e3adc60146d585de0bc476790db12210be62aa855904ce07a44b683bd186207543c182f918a20d741ac8bcb00b62a6217cc5550ab2099c0f4896d077a30c40ea81b318960c5436a878305f20d549e8879b0ede2a745e5805b15324bb456d8b94953b15542ac826703d225b41de8c310aa607545e192a30f05294618681ad183d25b62aa855904ce07a45f3896d04ce06cc1e18c4b05fe302c5f9814382863c5a4b6c26712da29441e18c0b187a476c1358bdc94a3099c2ee866107860d4a4b6c5550ab2099c0f48be692232fc417f8c2e9203470462247838f7e075455646d597922cfc0ea8ac488df01ec03e831e836706cc23786d5085224043c1870f06411e0e2a9855708520fd48e3918b05d2139426946d588de06cc63089110aa6155c36a890107ea462c8e387830fee294476882e900ea25b42694a51829e) (ReplayFast.packedGroup 6 0x32a45704add8aa6155c020803d181e2fac21484ed232d1b3656e8ac70aa6156457086cd227a390c5288af1979a47dc6044ae18baa173c3234add9e0a2b941738be118122b74570847724652b865788c0895bb2f840b98c14958f2b1c2a9855708620fd456e84d314a23e3a56ac2131e192b1e265809981322f824a2c5530ab208c4139912e8fc317542e78f2b0c91017e41085db00be06445fc87e1128a1482562c5e50cd6172a4a2c7310baa154c2ab84c7099a11dc0a08be107ea059403b8c09016e093c93f47e197f22f34886873d82d6133460a47318aa6155c218909c88e319ac2f28ea081ff0114085896c8133154c2ab843115ba0fd460a847101fd017e02f88210aa6155c04c843115ba0fd42698471233210ce5f08c1501ff05c45e6409980be208404c85530aae3dbc1fa92410bb6173c26381510e61026602f803b1042176c2a985cf0aae2f8460880df0fc210cc26384e50ace0fd460a8f01181e2fac2298483013205cc245813501fe30240578c050e7a1f4425c473d805a154c2ac873d0e4a04540f581f5059a072c60047e180be49020a0c5530aae10d48cb405f8172208401c865d0baa176c2a985cf0aae132c08384cd00be05046098c1518221f8479c884301322f341fa817508b610d42148c09182e12bc60792250916301c360869916fd1f866088c13017217542ed804500922b145f584af128a303a0a0c4cd0bb6154c2e78557029205041fa87319daa120a0a0c1492161017e26684cb0aa615542ab843107ea11c45638f1b08a600ec32e86750282304c5e68c15181e136427b802b0106036c0ba8419053a302417692251802301c0fb813f0e4a017c39887e115a9050601d85530ab219d46098bcd182a303c04180db02ea10646049225180e04fc5708079028204740e58beb1802431c26e849523621f749248c1695c319d49128c07027e10640158ef9220a0bb45f58c0109ba07dc24a87250fba1cc456ac503243a1a64602863f182d2b1e2a98557086212ec1fa4ac58cba011402484f69557010c8704aa1829a10dc28b4a9d820a3ce254dc105200129c623983e694a3010c55047e38aaa155c3f1496d8ab2155c01994209203080c13f8f4691d70a0482848e3841e0a0418f913b0776414496f482183223032366c6611c860bc48b4465b811202ba17cc29712fe0a4a0dac39d114906ce1ce8aa282f719bc3368a94828706d40bd8143036615542ac82f903ca01d403c819507362b144eb42f982860e3c2ea85dd05f2482414b865b036a05ec0d9866107360a9443a89d706a60c345ef8bef060230b232dc5d50bba106e0218047052d0be60bd8399028506d60bd8143073206d49048142836b050c1c785d50bba15540da8ecf051e0a9c8e041b582f6050c1c781b521120a920dac1b30cc20bcc17781b502860e3c2ea85dd05f2011c4bf829315420d4c1c542f98366198417982ef036a050c1c785d50bba0a3c14b804308350a961cd839113f506d602d817b028606d415282f907020e6c4fd42f982f6050c471855900b6154c0e6814302f606cc1cd82f914a226ba17cc55314610a960bd8143071e06cc2ee86610aa615641a58b7114e20e6455682a5039a294457042a58baa1774330937d05de470414741b582860e440bdc2a51682050c1c785d50bba06d44bf817b15560a5c48481b3054e29948e083730cb6154c59b81b30cc20bbc17c465ba3821984563866108372a84805838a854b06d4152863d036a016c8e08a650aa62cdc0d98661185230640d68ad5229e0bca152c2a5036a016c8e08a6502860e3c2ea85dd12fe05ec55582971212154c59b81b30cc2313461383c7035a31c462b8ad50db60bcc63787b715422f4c0b58bfe854b155459d8553166e06cc32e85950b2e2bfc59f41b58baa15540a18559071e17740bd8aab051e079403c80751cd606cc0a185550baa0e3c2ee817b15560a3c2ac81e500f201d41e591f082f7050c1cf89ea82870a9402d85530ab2173c0bd86df083609cc0a1865b036a306453285d50c922f54239912a854b06cc0a1817b0cb606d460c8553166e175433085cf16822dec2ca8c4f0f8220bc804856303520a94963864905e619d607b9148854b050c32d81b502f62dec0d98c191212197435f81510549196e0bd81430b9e0d543708375168106d60bd8c5902f6050c0da8b410836196c795807b1f2d196e0a185cf02f61b7c20d82111c86241c48481b30cba198435f85b51ff213241798cf315a9106e0bd81430aaa2cec2a98b370366197435e8bbf167d06d62a98143166e0a6420d417b8cb618f433a855302862cdc0bd8b410cb616540da83550f8220bc8048563035220c43a789090bb617742e7825f013a1b3408988431d7205f2366c1430aa62cdc0bd8b410cb616540da83550f8220bc804866b0bca15841f088330f5a06cc3308e9507a64b1c35984d48ceb050c4848553166e05ec5a0865b0b2a06d41aa87c1105e40242b181a90366198453290ff15aa0bcc2ee85d50c7a2b6c33a829b15560a445508b9713d519d62a98143166e05ec5a081b506aa106a0bdc1b50cb6050c2a98b370ab2016c53282730c7a19d461e817b183919d632d805b028629940da85950aaa2cec2a98b3705362aac3878b3f0cea466c56a8381104106d632d81430aa62cdc0d986610ab21b340da8b4100b6))) (q (q (ReplayFast.packedGroup 6 0xa5c46d830d11fd0a5e18a83171185084601a803909ad07b60368035007201c429c81db8a2e13520ebc68703ae1c347a541d78e1a075a0eccd5f224234b20ebc06d00d6065401c8035242e135c28d934500da01ac0ca800d025a00d4019891311d2048c6fa41b19a1e4c346b3419991f24cbc481414991de253c18788cc8283240c470830f131904461bf8e2481b317b436a40bb835a029464c40a18a9e202c3b48f9a810f011c02185df0bae0a5a02bc429279101561d183951559012e1219086801300240c88bea8013012c00480d900be0f8472f84d4809700248a280548013015406c805f07c219742ed85dd0cc2154c2e785590142076c5fc80091822037c0728bd7180a010c044890100b248cc3db913d0cb6300c088847d04623004604835102921324609804b041e3c340d88c1703da10bc6058c0f09ee0cb418084dd160d012e60482cf0f060da4564400983b62fe408180550bb6075c5fc80550aa6156402c8bd701ba021c602913d0c7e30044bf814100be303c1ec8c170096015c0188c030fee066400487150f7a1d7c90f80bb03b1076e02a805f07c2154c2aa855903b63044108896d00b2011c0248bd701ba301489e863f24861fdc4bb421183b6304402a810705a62f5c06e821118090b4e0ed92851821084693c8c1515f22f820edc05500ae03642a985590421028602a805701b2154c2ac80a103b63044108c0df01ca2f5c602805914a244f447582d283b7015406c80a124b6016c02f83e124f2076c08384d683b715544b68059008e01244c38bd70fee037431f8c048143015402f83e10aa6173c2ac81db042201645eb80dd180a44f431f92430142016c1f384730c821b7a108c1db00aa176c0ebc01b03ad076e5fc805501b217743308c1101be03945eb8c0512021edc32d8c0300b630241a881ed18160c041968b10829330044808c030332036433082cd05de045c89f87550422238c60540a197f22df42a98a2e80b300cc2ac85571555015620080e1090e13b421a87e300aa30fc5f680e11886137460280d92292038406d8bd901b2017c5f1816301422fec1f28489204901562768487086a1f8c20080db01b2017c1f085530aaa18fc0a4805512fe3b445f58bd71826305c60187f7181e0c0426e8c0b174e0a04573905115ca443202ac1490802036c06c805512023b445eb4055829213b431f8487086a1f8c02a805900ae036402f87211da2304c60187f7181e0f6426e83ff0e921eec00381da8e43052406c8ed117d50526276863f090e10d43f1897f02921cbc32e86c10e42301a397c6750a011c862aa8c13182e1fdc34c8b38829325fc3c181491e2d10d632e843509ed052602f83e10291140602f83e109a913b6243840101c6036402f83e1182206540a4c14909a9121e200848701c6304407091d71881121e06c8e5f080203846028641183111c6720805e886b10ac6364401886a2f34200805f07c2054426a440188022f3221acbcd0292100606c819483db02240f6421180ae0364180877c83db0a040674141893605020ebccef0a4105062aa855722f504960eb8124823314dc28b41058aa615643f2913d186d03f626e8500814f011454e4099884612dc7f5850080bf06447dd805f10422f5c20081050c7a03f404c80a681fb1ad48bb40a790423eec02f8bd7020a2f84603813b182200b42a98557080210d41fa84530b2a301407281fb01fa46c4359870f182605042698423179a25142918119180247f41668adb180600fc390872f0e76029c00081148233177433085530b9e06a416882f304be293c2388a4c81fb301c60281fb182203945f0813b005a155c2a9843507ea010c01c85db0b9e1564103820d18063004679803f0232304c26384830112009c07e81150e7e1d047c687651e020bfc2768bea823300fc60280e517c200b427c8423028225140f641058aa6155c200843507ea010c01c85db0b9e156426584cd18261cc460884830846039c0448027020a046408d8beb1f2247f409c81eb0426081c1088c01180e300c602802f05fe066407284868e63133460a8a5117f21cc490046cd82d62fe2200cac715c22b742658c131822305c02180390cba15542ac85571202300c39e80e3179a0224013810517d6100460386c10d320bfc59c8edb0fed100656e80430aae156401c8c110e7a038c5e68089004e04145f584cb18261b346008901180606640758c17084a083c7868429181e1374200473d8d9a30044808c03033203ac56e84cb1826294460b8c11084a07e401780430072177433085590aae1cf45e68089004e04145f58139090e0c0417f8c0b180e083c0a587c711ba0d4457ec70d077d1cf639e8bf895bb305c608842517c22b745e680e315c22bf409d813d180e32a46094afd8d9a30044808c030332305c0fc802f007235f44808c0301d6010c0488bdf17d6121c18088eb18152b765f080430072039c0448add026a2bf45f54add8086155c2ac80390112009c0738be11822305c3668c0103f22b740728c0524060a041698afd97be2fe40b3923918290b4e6058c011202300c0cc808901ce2f842ee866117d604441808e310efa302417a834b0eaa0b4c903836515912be6718817318112b769198c170d9a30040fc802f1822109456e87210e76010c2ab85590072022401380fd17c211dc269811519e6) (ReplayFast.packedGroup 6 0x209c73a8f5911f108f61be83e5014a1f044138e751eb220bc3b783e5042e17ac11e81ad118506d620080a3085e06d4243869b10f1121e20083e5085e06d42f5860d090e223c48c821706ce1b52243c40107ca10bc0da85eb0cd6121c43f835d1239121e1be866b0ffa1f044138e751eb223a20dac2c128360c2c01a80371d660d540518487116606d470544878582506c1858035006e3acc1aa83e5090e223c41b80a50c9e4c92243c3a10c1a0b04a0d830b006a00dc759835507ca17ac3358ac50eee41c414d867d112a438c4444401806a00dc200848706fe3aca243c4010072427c2fb83e50bd6028c243869f114e246430683a10cd641c433f88e88d3f00e484f83e50bd6028c7a783a71166467c45244878d9600d401b803906aa0bdc9ed80610d6e1352200c3e50bd6214420084870d3e0d748a9469f8bee1a7c1aa91ff04420dbc462469f890e1004306885107ca17ac8388673093b19f433f88f311fe00d401c9216890f19ac33684ec880321441f285eb0146228c336842f11660dbc3e085cb104e22dc73a8ec50aaa1004798860b115641fc64d88a68803028c01a80390ce619f445c921711590f96051849d07ca100424388a91192220c1d0842f1266179405188a90c1a00cc01b90fb1216088412f836f053212ac476459b8a521b422ccc61117190f9624e80a3006e00e42008575090e22a44998883074219ac2f283e506aa0dfc8a9890a87cb38941f2835d12150e9e10d83a6893b16642178231014600d401b849d1d660b041aa941b0616166c454893305360e843bb449d846212742cd890a893b17b41b38219093a1a7a36ac3ad0f291a7e0518033007222a47a793370f2a182c455469b9166229c452866b26d5166e01c8ba08b33028c2178599114623543068373074248d43e04599885e028c33683790b3222cc83e81ad105a1e048b388a48b33183474b88271cea3dca276c42f11a9101e2f8803700724f5a200c5f50bee220a1ffc039201a1dcc4ba43e5806a00dc97a82f705320c2c3bb41d7806e00e42fd8574837719fc1ae935c829317cc39340a38376028c16981488147028c01c900d11f1052605180390376075c019867f02920c941f2837307fe24cc99b894b0c16258c2948e8a87ff075c1ce8039014600d490b895b03ae14ac40488271cea3dfa1f2c0a300724032192c039201a25ea0a4c0a3007240340a443238d12169c35d41bb837600d401c84d70646148c84682d312050c8e19182110a464234169896e86470c9441f871b006a00e41914325a596075a0ddc1bb007200d4418871b11ea0c8e26b84d50a4613e42a341db8ee622520ddd40503ad05263cb888e823312ac48140bb900a230a051c487014624bc0dd84ed03ae23b4402890b07fe2324169893d0a520ad4187866721a21e5c44140a385a613b40dd81190b2e16540a480a30176075c1ff88fb100a1efa05dc06d006a00e4038840703b5028e08c859509da06ec2cb814907ca01b40198037007201c405d8797014621ec46b84070a2e234405284fd1962157464f40a383760f94276811903ae19cc85f882d0f02165c2ca86670146101c44a88fb035a0de415cc30f056a0b52051c06f00da0c9485f882d0f6a199c00680710a2e04b4051887d06462222051c59b0b3200cc01b81ad01461a640528c9e814706b485f882d0f6a14943338035006600a401b90d11932345434f8d3d056a0ae4051813509fa050601e9032817713b40368033006e01bc4708797113a0c940a080ba829313b40dd811907ca121c0358071098a10043cb8148880306ec1f281d70422148c20090bf104e39d45de88ef07fe20144874401806a00e44a98f230e2905260eb806d006e01bc2008149113a254c0d684b3064a0504702414983ae42fc417882d104e40243c08e75177a1b541bc8e8511de052415a9188880323344708bbd0ef642fa08cc3e503ae06ec33984ed080204645de82d30d36254a1ffc2c1258104660368035007201c408c84d487cb13b40dd866703ae19cc01a803905a625bc39783ff0a463f8441687b507ca13b40dd872f00da00d401c80710e42076a397c2d312de251c47a872f10721c64a03472f83ae182c33991ba8e4316542cb840712cd1c567418ea51779100641d87b50cce100236ac797110d06ee243893903ae06ec27682d3131a149484688271cea21ac87e88fe89db13b4217897889db13b4217896289db10bc276469b8ce600d401c8665217e20b43da83e489db13b424389330f2e223c34d897b0cca42fc41687b5252623e234dc06d00d600cc34d44ed8b2a00e401b857312c625e4243893300da01ac0198797111e13b44bd869b8422065c0528371192e1b6c64344eda17e209c73a84ec8cb70c541e844ed83ae23e487e8864890f00cc01c933700d600cc01c80710a5e111490a847e880300d401c83e59e461a6a0ebc1d70c2e050c1f28401128110be01b8039085317c42ba44018a5e25ac77543e583ae0b4c4c981d722da0f94036806b00661b2c0c780a50e22325a1ffc06d006a00e4038811909a10f960eb800d00da00e401a9217025a21d44b0806b0066135c0c7851b1bea048c483432d87164f6a169c035007214c426b41d783ae00d401c84d509ae217c27c85230a6214bc438885706ea17ac167d0910da507b61ca835b1b65075e0eb81ec852f)) (q (ReplayFast.packedGroup 6 0x2c03580d30a9e211445d82cd006a00a401b93db21be399c7078cf51cd232cc68f8e2d06aa0dfc118855f017a0f6424681d312460af40b1833480c30b4c386806084e300cc01c82d30332075c99b80370532028c45d829b113a3b5c2fa825f0bbe120470c892307261774005806b01a625ec0508993001e01bc4c68271064a078c4c2859719ae09ac6c542718c2600d4019800d001618ec6e68c971a26058c77a8d6a835702fc438419983560b4c0cc88e10d8a028c45180a111ca00e413888db201a1c342d388d500c2235c33585f50bee18cc30488c910f6085c14d8373264a3d1422a8e3684e3066416988e104e21794276427183320a5c46282d311c20d74332827105ae3f9214bc2d3033223843328271052e0b5e41687b505ad0a5e0cc82d311c241f443d85f7044247fc1aa87c109d906ae050819911ca184c16988e1006600dc0d588d50cd60a5c40d87190f8241f41aa835d10f6403c97b88c5065317dc77e429785a60664470829711b606ac46a866b04e20b5e94988c2852f0b4c0cc82710146228c05088e50e1a01842fb90df10f60a6c71d42718142066447280a311460b4c01b80390b2a06ac46a827111b61c3403085f721be21ec14d940a84e306642ca81ab11aa028447280a3001e01bc2cb827111ad066616980a1014601b4035806f00e20e9c1948199117e264c4c8831706de0b5c2ca81ab1fce0eb43e0889f104e17dc762881d124e0a5c14c93130eed0b5e050899105ae25f420383e503550b5e16980a113260dbc33687c1105a1ed49498906852f00cc01b86ec835700dc01c8572833300dc01c82970ae60e9c037806d065206640d58297064a260c00780a303c622e44bc8d7f11fd0a5e1d3806f00da0ca40cc81ab0b2a0ddc4bc829705ad0dde05188b9080e260c40688fe85af028c0d588b906de01bc038855b075a16e444c87c10bee028c45c8033006e209c4198ec50f5a207448f822104be0a6431e83cf071e3f4a0d5c36f0cda01bc038831706ee156c2f287c1105e20b441990090f021ed43d684870b2a16e434e90ff0ac6158435286550356107c16b813d094618ec1e983d7014601b403580290016033c0ca8cc9204e00ec13682a289471f0441987ad1fa612761c783d2890f0c5c1bb806d00d606543784377806e00e42438573062e0ddc05188b300da01ac0ca8865073e4ca21bbc0a3116601ac00583770a7a12721bbc96300da01c428b837712b51276069894b20ca2192243c0a3090e10bc45944878cda0c5c051806d00d600cc0058039019e06541f2840710ca0e7c6d28db1190a5044664863b017e1cac6d443e580de01c421785b883330b4c0518037007222ec1f2897b0be2101c2b889850b2a20340cc43e5874e0b4c4c683170cd201bc0368329014622ec1f28923103a1e64200c7b505a6410c4c283250b2a4a4c48143e585a6028c45d83ad113a17dc309806d00d6002c007806f03c2240c6bf89850aaa1a348f38efd0946254c0c7905b10e10eb6051803704620a6c0d690df1bf50e9e01c8035242e403405080a300da01ac007801100de01c40f0831f0ee610341d383ad120e37e47f343ad80de0b4c386868700c238a42fb859500de028c00781e1007240341d6876d07fe203447c43ad80de028c00781e110fa20340ed43a780de028c00781e10ee600e480682d3014200dc45f88b3114a22dc38686f300c217dc43c437789fa392a1b0c0a1014622fc2ca859725f222da192c0a3001e01bc138c1e125f106d636f8601070d044610d8532817719bc87940a181760dc41bb83a101760284339936705363aa2050c0a106ee02ec14d83a1042e18340da849d26ce20f442087790f5a09c4088832511b60f941aa8f92864b06d41bb83a10176085c306829b093a4d9c41e877904e2044442087ad1f6e0462088c1d1131a1dcc4c281d51205028605d82310146437c1bb829b0742085c30681b50d8e00dc1b59353022219ec192932f0be60d844bc89830bd216c40d685550c22028448f8dfd1bfe10f419c85e086c317cc99782310146437c01b870f236a38040d68974864b26344c283250ee64a9c0e88769202e170a088c37701760dac14d83a11d524d9a05dc377036a04441d383ad0be60f9405d836125ea47fc14c8221123e231433983a1062e4d9c42087ad06da0f421b0c111036a0ddc1d383ad07ca00d401c887b113219cc9b3883b0f6a3c8c73d40bb822206d41bb83a7075a0f9405d887b11320adc339836120f502ee08892f506ee06d41d383ad07ca100405d88da88030a641bb8111036a0e9c1d683e5052e1fea1d6c89d131a4bd42fb829923fe4f6c11088e1237e248a1d3c111036a046444e92f50bee0a6403091ff0c7a19041d3822112450e9e08c83770c1a06d40518035001e00dc03783ad074e238417b81e112060c2c3b9867f257626121d3c37704360eb430681b5056e0d5c40e907b0f3619c433d8779202a261208cc5f3074d04461bb860d036a0d54169889d0bee044410d879f120504461bb83550c1a06d4019803712460884088825f11c20a6408c43e58be64f6c1d3c70f0dc10dde05181b505a622ea11ec3ad074d06d621781b508020f94051823d114621e445981ad014621e445186cb006600dc1c68376847b10040da823d111e21ec1bd87c1104e39d47ac887c847b06d411e84ed1d2e) (q (ReplayFast.packedGroup 6 0x66414b852503ae216c42a86c909663544715853f10a6201417f886d1c921adc10842bd832a2e6a14bc199002a004c0eb8859088a49720ebc1630332005c294806500c600540098043008a063c0b08d1c8333058c00b806500c6012402181d7033224ac0c78529052e376c2458cd483330b040b180170aa614942f5819910b614fc33188f10ce21a2c1da90e50cca254214bc06500c6063c6f14199802e058c16086cb0aa61b2429f8dd904221c4200bc163002e06644aa81d7127e09c6259806500c6063c2938de283af018c00985fb08263a6c769419980ca018c00a801303ae063c0b08521045200540098161077e021c0cc827110da2154402885284e3010c02281d883330e841d1884c802f066400b822910d9005e0cc8017196e09c2108c049008a06aa00bc1990422005c138c98f0453074c29f401782c6416400b827104521c3c46f40178bf241640328063002a004c00b806707063b4c0e38195023e104c2b784d30d6624ec44d84b3014a323a138c049008a10fc49081ab0a7d08a61d78f6b10723a44854421192aa254438790588333019400a819910b625544678cb706aa13d433485f90ce613e447890fd061e0ad4350883a83b7201442a419982c62ef441d87b500ca00540f181db033213d20edcbbd107e1c6c032801503b613e427a41e3888a3dd20edc8111195066627c86731cf5058e43089490c1614fc0b18931033225942a981d3038619cc9c1883b10721c640f184f91bb20acc0ed89710bf232dc1aa821111a619a4350830f11ed08460eb84a5122e3b0c44541db8ce64e0c41c871903b5078e0e981c31262134c47b8805122e019400a811f03ae25c40edc665208d075e1c08cb683a70124022850b03571a2c27b4199803201a42ad83f5099e13e428581c30cce2ed402480470b2a165c2c7896882c725240328063009201140338069088a3dd47fa816309ee1a2c34888f7038625a4333940882c711147c78861002a004c02185f5082611f41f084cb00be37640b1935902c222c41a2833f017e0edc40a8ced02e633a20b1c06300263b4a088c06500c60652068c00b04563fc2067c27b1ad9033600586171d9e1a242d38cb90ada3c2205ec4ad094e178205dc4e92175028e0a2812b025e13cc8c2400d8bea16643b985551ef6475400682771e0e4762050c5ab1ea5024e24c80d501a21314049861724d1001639c87b9018600141fd40718056038c391406fa49633bc268406d8582438a035c68b0fe1018615a830f017500e61bf82ee806f37341e58db0806b051468b40298452033404d4011801603e440987b30d79003e2f885af0add00362fa8611098216a4321400b814600dc01c800d001610a4459400b801a028c00580351171002e008866b01460034452806f001e078400588a706c24f9c40d9292801b002c036806b00da002c01c8199005221fc84f8919002200342fb8061123e23a418a941280db0034008819906ba0e4c03885f700c2028433292c105664f447e5883300da1b42050c00d00e217dc03080390332427c4bc8011254623fa038c029001a002c051807100662262038c00b03320b4c34a832c80db148c1084029801600a41c9806b873223a2014c42f053600441b9800b005224643bb88e9062a247c0518035801a002c019c3bb08c500a62178217053600441b985ed0146003c03780291fca1f044bc81e111f204441ff40298332209c4198ec50f5a0cbc1e882b30616506a006c0a1001a10bc4be400d8022002c0508927014622fc9518906801700440cc8035006e3acc1bf80a1001a227c2f680a3117e0d5400589410a564bb43b7882f0da5002e005803300724cda005c0a1001a255c005806b0146034c0cc88bf006a00dc759837f113e0a6c86f806d10ea063405f8cc6801b066401a80371d660dfc014807100da0034095806b031a002c05180cf05824b0401980bd10f2118c030833b0bea37d46fb88a902fe3e5205ec029033200d401b8eb306fe01ac036818d05824b0403780a3001e0784019829b03b621f40ea8463190233fc19d81631aad01c6051884b0536211a014c029033201ac0368035006e3acc0c680a306fe437c6028ea2805306641608687258100461698011127a06640388035006e3acc1bf889d014a028c45d829b005201b40358033031a320a038c2d3124600a4019803700e20d541ac825b113901c603882d31246240c03780a3001e078445d8111130a02f43b9898c817b0b4c491890300e2028c45d821b1f7e3b143d183a50cb501c61698923014622ec481821b005202844c9829b113a10bc97a85f712f60d540308fbf131a1e6418a8667080100a601480a321bd00a614c82d3014622ec0508993033217dc03093db06aa0dfc491839304360f543d28e912025004616980a113260664051806d007201bc03886130bea018400893db0052190486f824115863baa014c2d303ae02844c985f500c209c44bd8037007200a470c8d731b2a15746ce4029802217d401980390c761114240401185a602844c985f500c209c40198039266e254c005806b0146034c45d801103563392008c2d30142264c0cc85f500c201c4037801127b646c430980a321be0904775401185a606640eb897b0142264c2fa8061131a0c944c28597006600e499b80710022102c007806f0146078c309864512a6) (ReplayFast.packedGroup 6 0x37221ebc9a7152a061c0068a770bd60dd436988330e1a1eb45498fcf14b9061e0c383318a522a520c3c70b001903a60748a6b030e03a453589a70a7229fc1dc8a5d07360cc40918a4d058244440c8911886632a541b7817b2856166c3d2418794ba269c1cd83b9001a1c249968a9306420c540c88da281d303a452e8315044a269a074c00d0e1a2a4a006c539001900d66a991291bcd003653f89a7150e00d45218a5d01d22a443468f4b14d64da45498773001a16a40e88a77152a0cc429285eb0f121c648c640e994fe29744d381230a7629ec543868507f203a42ca882b0b221ffc53b87510fae138427e8f8f15260554231838f030d03a653f853b14f60fe42bb8a5d134e048c0748a930d0e33f435e840f2396353a074c53b14f60fe452e89a702462a1c34284fd09c21f543e987c90fd6125c53b8f890962152a01ac9a7006a03a45484035806a1b1c3b98a9281d329740ea86830c1214e429d8a7f14f6048c41a83f909c6200432c878f07ad00d67e98267077614ec4d3868d0aaa099c52e8a7b006a02fc0748ce7061a3a8c52640e981ae035400e807503c100d652e86c71526269c53d80bf04ce03a454885550ee6269c5498a5d040a078401a801d01ae3304091853914fd03a6133857703aa42e466f80d501d23632363ca5d0d2a0c5429d8a7b04ce269c05f86c719ce03540748db08d8f451c06a8ed119b1166e38c859a8ca30d6c740418b934e19f4446889107461bbc41d8839107e21043e987190e361d443d686c7152a14a42a3854920ee13ec27f86f306aa0f541e986d30da203940fd85eb0ca219b47c68fe90f22062c18c46f38d8e2a5433e83a30dde21043d68a5d0dd2498ca15869f02aa293489b8a6a8d8f19f41d186ef107e1c6c37990771526046433e83a30dde20ec3c586c68de719f41d186ef10761e2c37986c794ba0e8c33e92630d8e29341c0815914d51bce2918a5d24c60554373c6e70de3174429046eda38e29da2b6c44f0ad91b56292869e8d93152441486d28d8f048c88046c588e2198a350c3e100bd0c7e039831e840f078410282070d791a7e1ce867f06ba0aec34ec2d71fc6209c8c6469b841a084c1794019897e0aac06580190c91078e9e184d28253488c9274125807a04a420c874281fb04e420c80fc81830e7473b92ca80070d8c0f1400183de1d1439b80c10002000c092467984120bba337c68920f100462d38f7b23aa4c0c35e86bb086e054c008465b8c2217cc2f045838b063b3a2f7c5ef0ede3cd40528ec68cab110c1ef45ff8b5e190a2fdc6870d7d17e62d790d68bd30c6c78645c3811605822d8c20b063d16ae2b482f28acb17942b283fe8b5317cc3b345718bfa08841bf92df038a3a6c9064565a00a00bc018866b0ac9030e86180c2814f0dbc1ae8ad68017002c05345438016150a2b6c00b2365158e0058b4a87df002c1f745618016200a2afc00b2755153e00592ac8a7b002c7b84533801649c227ac00b24c913b60058ed88947002c7de448d801639ca243c00b102d12060058f408893002c224445580163d0a226c00b1e7d009e005802680ff002c03f443f955e0a6c539442f8e1a1afa203c613263d10069df805e87ff19ac78f43fb801610dc7e643e599b2061469d409982721374245809887af0ec487440cd819a16021e7c02f28290c1633c8304875f19b486843ad8bee4eca1b0c61506c1034604b80d0874f17948cf42a5873a0a9201cc2c1007100a62268028874b052c0a686c286ef49cc77a436188824c7219ac5d320ad0cb633e8eaa864b4c046cd42d7873a4aba15bc0310f410a5e1768e0684e3092c93e41e38e323a4415b91930b820cba0ebc00b26923eba0cccfb321fa23f20cac6912605058e28584d2802f005c30a8043009240a400b40198b9a17442574017802e25cc4ac8019132a0194031818f0a52075a00cc0170032078c4a14019802e25641388972802f005c0b1801900d206640ca829710b20fd416b853f099e074c27c871510d90b5e2938858852f005c0ca886703c621cc2f2866b088a066402480470bea11f41f0853f03a621b45de883d201215842ca85970b1e21a20cac19900920a5c0ca81e3022214fc192848b05ae377a192c04319b20b5e0e9871083af010c0eb4195832a0664034801700320fd449a82d70a7d075e0eb8cd485af012402381d3099e24ec27c8667176a16542cb858f126d0a5e0328063008a063c6998069002e006416b83f5052e058c0cc81851ed620fc38d854b09f2133a187c1851a650b5e2228521002e078c0cc8297017e058c03180150026495c0b083e100be2dd445a910f11790a5e021806500c6063c668419582c6066400b801900d2114c1fa84b3052e114c032806315de0b5c22e81951b9d0b5e0328063032a323a14bc043052d066600b8163003201a442d894d033225540f183f512560194031818f15de149c169cc931bc60af622c8dd283c7018c00a8013088a17fc2908413238e38c481781611e7a3b4a0ccd3ff05a5005e0b1801703320af442d88cf0cda0b4c41c87191fee078c49542d3a1fa23c215ec01702c614a415e8199002e14fc16981e311950b4e02482d70b160b4c49b42d78bf6104c756809d02aa0dec84190ca85a744cc7d942bd82c6005c021852509660a5e67881d780ca018c02482bc8333058c00b8047008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde62c081e905860bba1afc37906be2d3a464c345077d11d623a88c88b37166c29042bd857a324a0d8c1b111d631f40b88cfa91d705ac0b38c7890bf217c68548e9922a37c2472c38b0712095417948df91be344a410cdef104234423f8c1871ce11e5e3cb815305e11e5e178904d05e906d60da838888b71e5c3f8445788b6115c645481383ae204a39ec73d0bc1238e37f866291c31c0c40948df82e636fa46dd2f32359235e6cf8cd9119e34ec0008d8c91ab0b1c0134275876209d2469c08b067e0582468c51b1095233e6d88d3b05fe3632466c17302ce35720d0c1a103c1232e30182470bc123269118ed28aa315446b5417b82f6496429948c5843e097a461c35b06da0dc452448bf86020bfc72248bb9a9a350c17d8d469173335c6b4817f1a710a061408eee8f731ee46cf460f8c1e36fa432c8651b7922de6b58d3b0302373245ac06900ca145a459c4a7151522b612792d29157198c35e82db1c511dd63ba8df0915334cc668817f1ac5229e988838a85c30b8483748a59d462112451cd37030a335244fcdc51a6606046b1489d9b22320c0ba8d9a91373f048ca487b826e21ea223c447013522660b6817518f92256767873105e5224e1ad837506e229ba448c5cf0bb611f2447c3cb1b211cfe226873f07bd05ee0bd82f6911b1324290488986760e2a17cc5dd05f1221e0b28d66910714cc178487f85e20bdc330825690fb321c64183cd190921ee17f800090f3366c6de83cd1b591e6601e87988083010401e8d30908f488c423475184a2407a3a4c5190bc105be3a4875102de33ea43ac35b06ea27e2438c07d22fd0ade15b8c0e90d7198c171884490cb324c0b48d6690bf323c0b88de290b73054604816d17f115ee0a9857b0a2d13962728568906f366c41b8d008fdf1fbc290485785da097a396c25b10a21cb2131c5cf0bba098a42ac24304a61782428c5cf0bba0982396c14d1e2a1cb4331484b9096214463c81751a1d21460b992e51925212e64392e51a09211e22280b0885b10b42074845829a40e2352c30d163d161e10e908a87b3017c3fb8bd71822303c1ec8bcc87bb4be499883dd0b0d1a8e351864f0d4920de0b88c82904305c464a481d854a27641cb89ea902f351471e83011c2d095e12b92508ec717443b143df87be009a40ad1690412092483786628f3301043cc4135826a33dc09b8d0283e707ac0f381f28ff71fec07280e1191d204e1a286629023490c897800c901b2b3c0e1480b885a3e12401ccf71a0e061465a48018ba650323a2c1811ab900fe01e803e83b307643a28cc3030a34823dec2fb1a490f961f287bc8f670cdc33143e581ca1eca1eec3dd081100fe020803f1a810cc61988d7882770f946e64135827604d469447ff808e01fa201c9a5145227c4511840313c11ff677b927707751fee64180e31b2d1fc666380db19051f963f887e4861f0c3c66847f181c6037c63947e5991e036c66847e39ad633640bf8d3a861f0c3c6e247d78af22ad23eac04301ce01fa3ded15922aa338a3ddc7c10cd645723dccdbf079a36c23d9c0dd19a11e8611a800c8f3300ec65f479781ba03846394265827a04d469a412d84ca04b23cac4f102611e462fa93f28f1f051c28b478d97f22f840b28c088f071bf4388477d85c6198a3bbcc9102d23592172c2e50cc507ce3bb81f303fa07bc70e41f38eee38440f98e2e8eef07c40ff81fb1c291db610181e08ed31da44ed83b3136d1da61db8aa48ecf02944d5475f8d2213da3aacccb1aba05fc695475182ca05a463c47499d9a34123a2c1d90306060465d400184d600023a1ced123f11d060fb81fb1c011cfe1f4802684eb07541fc82748c1f37c40ba8c968aa337c40b38d12865f0d9c10c85ed0aa20cba2b1c70d0ac500463448010892708742a985fd0bc109d605f860f1f5609d43c685c909251cf60ce81c68e6704f409f8d028ad3176c2ea84ae800f001c08a43fd8ad249bc91043d9882a0f6424591fb07fa1ef439947398c3a4b3a398c1a303c91cbe52d812314f91cae5958123173911766e7845d191d1c9e6688d8504d6365a378c5310de23a22390c021023d1c5633f867b0cfa2c92283c4230a0d1bce30d84ae8abb13248d74237846e1574006441b8ba6173420d46ed8dda2a7c1db89c48ddb0ecc1da89b08da300c4017802b19391b1e33f83028d3f02e424843319b9615746e042d19b4635e41688d06850f157421087b0830f0a1c24c85e081d309cc177400d950e061c54a8331001a20e438c80e91f1e415453b40e9830e2a54198800d107220fc38d874d02aa151c27c851b09a6044c1ba8178801b03a41c7800d152e201c52e43318662061e34f8a6b01d21b1c293818714ee0cec7c746c78d3e29ac449853103ae03a41c7800d152e4fe419b833b0cc63e3c290867114ee112c3778a7b107e1c6c75d469f801a0cac1df80e88b37113c2288026830f149c376417b85860722074c00d152e29741ce80e9149a061c54a817b06de2a1c2cd84e18f4a43c20c3ca5d01d22934186836d001a2a5c2988149134e2dbc54940e981d20b040068a97073a061c54a83d78be6062e1c08e86830f2a1c0068a970d96062c53f81911b9a302c55e871081d3003454b8a6b100a2a4c2d48a950d3e14a4543400d950e0034385800d0dfa0f5c0748a43134e0e7c0c381910a5e) (ReplayFast.packedGroup 6 0x46049d449839aaa21aa4bec617054e4af24bdc1b10db605ba4bcd36726de4bb24bac0f112e2150c48c92dd25a525c62478aee91571af418d88aa92df2bbc2b6487b81ba21ea4b6cf1d20c5211e2bf8e32889311241ef46e78a621b9a2e8c5210ba2175c423496b9a52349c1e58d2c92cf17cc8a6496384ca34324a8c9511a0d23de47b896292cb0c5c18689e692c726d41c889b292c30e7c1ca839b1545256e116809a92a72144172825a838f082c0e34951996a060c67d42d9a5ae0b620c0cd651b8e060469a494f8aa60f8a3d0c65d0d8115fe2bf8e090f4232b20cec19d1b4d18e66e38d650306334a316c4990c7218b4933494d8ba2175c3234947a0d63c1c909405580aa2072372c5f30dc9251609c813d19f111d620c8474927b1abc33148b38ba61764323488f9ad633640c18dcc87930f246d9888f1b4112b625680eb0c6e22ca481d0ab004d2406083802691bf496c42548a39146372243ec67f0cd6439243cc3ef0161204e09c881288eb109c6ee425784ae0f9e079847507cd204e09f8d288e4f1cd4393854119a609ac6c3455f9902157c64a47cd9f1e4dea3e1c8df1be11cd66cd8d970a82366238ac6a70cc5193607991788c7f371c6e485411b8917a66f28def0a8237aa2afc5791919130e09b8d3489731c54377449ba72a384a0dcc1b905dd068610281a087d324f451b408388e21c4c041432d89fa152a15fc9471b790a1e2938b8883db21f46f840838a7e020c14382bf1b7a112c04181ed09020a1c1f4815d02be0554295849b17220cb45d0449b857e2514295849b14022c5c9318b80893718542fa92f10f220d8477f87b70f8648a427a43e9857e2f045468a29074636cc29f834724d64afc7378b8e865b49ac1f480d0850f25440f641bd837a003a0f6c49b010614fc30a81ed16ba2db45b589f11f6a20e438c87c116ca486426985f1129507b61438083065a07b44d28a2b14320e5c7bf8839065f3a4438c832e83db0efc0f6432d97462f04546832d14510a1e24d80830a7e0a1c225893f2536148410a81550972130c5b689f1074636ca261c44b0a4205547408a2b00aa36ca25ccba316d62f045148abf0cfa240499c449b81064d3215ec5eb0c99020e4a6849b097212046de815d02be147c29f84890c2a130c6f887110bd218dc70992670abe3de42f084af0fca372497580d124aa37a46498cd5057a34dc04187cd030a1cd22f4cdf1090221e46cd86ab10264bba261c6151be2190431a855f25de366a25dc31d120512e624d894d112636f2251c5430d75126e4a7848102ba253428f853f0c2a126c4a289471b7e12ec25e84bf0c8218d495f84a31b6636441e585e91b41126e4a6894f090214fc30a851f093621f438884b90bea2dd4775847d0826480c3e180d0897321f430a92bf09863a8c3558689097218dc93384af1dba133a261c3710a4e0db4525449b929a253c240853f0c2a147c0ae84bb097a12fc24d92bf098618fc4a9884b207e3c3456a8ea3040a163c34949538f7236c431c83c70946373231fc63f0bd3212c2f4903e89871c443208635125e128c1a491dd0791130626184c100fd253e4a6894f12a636fa4abcd5d02d6321a4aac07b27a9253e29f861512aa251c31a894f243125564a6895386b60dc42948a6e929b25344a8cc9b0a7d0a1e29f9391078107e60fc8286843f087c013494fa71e041c269494d8bee134c29f92190c2a252e083938e8793252c1e483c71b1d252e6d183cd1b2518fe3dc863f0d8521f66f685411bcd12e60ba887c857b12246f184230fca12bc2028edd057a12e24a3cdbb0a8236e24a2c7111b7d250607693e0925f18a4497493f8bee3d5a49ed40113f124762ee85cf0aaa15640f48ecf27da0be22c5c6150976247468d45858b0a3c642c58ece927711a4324447fa2e2024c23f4939874239dc9b34937972202945474935a7ee0c92499c80513c12336466826904da31d2466c8cd18ed0c961928dac900317d42ef822d100212142618ed28907120c31485e08fc317542e787e10c85024e0768092925f18d42f048c580ae439c78d419f8596067c462492b96d61eec5b24927887610dc3234923886e49b2210c43b086e192a20ac05f084210546314921862a0c5c565491f8a363b8a48ed267095d0aa615482ab00fd246615682af00fd245e29490ca922b17ac29284b30d91244e1cf920891db23b46c9490f8cfe0e742f59070921717d49af490787264f42481c31b00fd030618680c092033a4c9bf48ff803a4e6247ec2ff16311ece5c989e48e8f1ecc1c442e1862e2732141c51b1f8509e613c82830bc1084e109923c840f0694013419fa6e6067a0d1c1a3040d0956106825505c1049e6678d3102fe3582002c127000a1d1a47dd0db0ee90de685c83788f7717943dd40118be6004200cc6170031033602380cc91a7043c46942f98baa0be21fec20d07f9196e2aa865a8887110c9c348f9868a42ca11acd75046a321247bc3990726276202ac39f00a9232e91188ca91eb087c1654037806e367a479cc7b02e233da478cc7302e232d2477cc7b046a348a476cc89046a35e2475cd9f19b2037446b48cd84d63282465c8cb1da5221e330886a88af398472683cb1c710b4e22b82d288bb17342e9828e88af115c22e416d91d6221c687816d19f5221e47588cd110d23ae68288cd1b79)) (q (ReplayFast.packedGroup 6 0x40e403c8955085241bc35046e59b661d1469546a19b6a35dc4e3899f035a280a284c2ff1b0510d60c883c8836b06445224095812a01bc3738a7f0322302404a806f0dce3e3c0c881b5086a142437d86f70bee198c81c8f1500e64b54432851911ea17822d9c5f70c264b540798ffa8a13025403786e714fe3e8221aca7f1f4506d604a806f0dce3e3c0c888d102da14640cf8a450f061bec51388550e520f220cfc711148902561c481b50db601bc29084510896175c7c7860100b60644385853f0a12134c14e8435077e16cc04a8f0301ae067c3b145b3877e3f7c0ec80550c7e070c4f8880f13c110d61c486db09a60a74267870b0a42112c2eb85df1f1e180402d81911556190431d8435086229744318691098a455c73c83c514dd14261c481b50db601bc290844b0e1614fc7c7805b0322211428481b109ae47bc12791a321ce0efc3b1805502cf059c6e4457b8e0600da275c5190ea1107671388bf1a9900162d98004836b0e2429881b480df01bc1c3851b0e26107403783870a3606443c187110a7213ac0838ef123c211c457a83c889d701bc1c388c30a360644468925b25921ca414a84d1857e20346d0441d80de0e1c28f851b03221b943e181071de247840b08471083a1ee2037c51f0a36064403781071de247843bb847109a213ac0b0809727022bd420e44d180de041c0b080970a3647842388ef10a3e06441c481b50c024e3c37d929b125e0f0402a863f101a368a037c6a10a3613ac58681910d42234428f851b0f061c4429c853b0dee1bec8b88fdf032229fc6d985f70b86022c200894f10aa491c2bd84d100de0f8432382bf0b2a4cec495457b832236cc2bd83cb1b412c360c886a10a361f0a580c6f70df62d5a57fc3c1006d1a861c4805b0a3e146c350870b15fe234c123893f124214fa57fc51f0712016c350929b0e160f0428d819100aa383257cc62b0ea11a861c4851b0d412bd63158637271d107604b91d903da1074313863324e529166df8a451a252346468816e952314045484aed81ae4e8c06a4aeb88e647ba3afc2951f1e4f82379c75f0de614fa56fcce91a9205fc6b74add8bea104a0b8cddb1a1205c464649219242134a261c813098636aa437c0732071218e03a807d1f5e14847c184c51299067e0cf875e8acb218c2b2886e959f01d403c920a959b3e3c5354777820e170a3b3c7771b75162e3b3855f1465110699b84411dba162a54cca991b7d1d9e3b38a069597094c07892d5088a21524c1c699221511b6117846c92af139c4c1426f803640fc4ab426984d209ba002cdd71a26336469d9061000a377a564c07b0b7123364668da0958f0cec1c343018602387a54cd3b11ad5205e110908685f70bec40b8d4905fe3882522c1651ad510760e18af51cb505066d88d3b1ad6373420e8de71baa325c6c681030062038c0f8813702811c860f381e900f21c82050c0a103c1235e2e9901a814302840f444ef948a29940ea8a98833f13bc7738f15033d106620c841f1cc904d61f2813511ad2b0e7d48a6a957b03c455e4095854e016c04a42fb902e0bf417d8d3e957b012c96a4aab8be62aaa422c4e710892ad653f8a9f04424e02556d05f25fa07a2555c629025303cc0944a97845a0f7a136c26d190910d64aa8435207123369708d0289e32334651426d82d2356a103c04509e613c432a82070cc509a6134826c84d73884719826b19d1255e28092229133091c12c85e090cb219444c895695271504648816b1ac9059e6af81671a0d050617e8140924310046ec4837952e20da352ca9312421a924b1ccd51b1234dc6d6887b1b3509961328963027233da20ec41d1bc2107c6e7441d884610746e84aa580f6047a54eca9d1c692a8e01e803b19792a7e1ba8ffe953b38fc6a58ceb10f6388a136c26d19b906ce1cb81b28003332c6958d810002364253fc36d14fd2a5e1e58a4e84df09bc6704a95959a0c545764a9392422baa025c0f1009611b218fc075063d2a46911806e862f0c3418b8b26951f185c9624a8b86ea2452543cec51e5929fe1ad837515bd0a1e2948286934f085c341c6830c12269a342c2b5061a1a1253dcc9102e23432008c70f0c22004205cc0b91d4d29de3068e8a8bff17c42ff4a6f85320c9452683cb1abe05ac6444a6b816a4e8c05b4a5d9ab2366c0b58c82949b36b45268d5a949f4fdc6d64a4d82d63212525c321006d29260d8833b1c19290e1ba9367165a20e48d4800c936b17dc98c4405880a009a4d3c1d507320ad418692b8932719943368aec93231994850498f86ea445a4c6c3990c124352440c375161920d605290188b5b1dd48f088e889bf165426f41dd83ba16b496644db8722136a1d0c4bb0d7d05160a2918683670e840d944db8cca136a3bdcbbd0ef6445a26dc2bb09b64fa2402cb87100a2c522e3cec50726171c9c54789838a220226dc5bd27ce136c3c483048dc70e6430486e28ec70a9c7ef93bd253648cc76787628d0b1a140ea83991f9220d21f5c65f0d7d06f60de900d07d6009a3b5c451089e021c01346e3a5da1dac86a46a1836a1b8a235c0b71da60f9c236846b0bea023c23e449b8be622b4057824f0a6a3ea4047864109361a8423e4935844e4eb239ec8371c1a0f2c49a44298be23ac421486230e79202e0a6880a930b1f344744975995e18542fb897112ea) (ReplayFast.packedGroup 6 0x44243008f030786101c3508aab21ea0a9c9db87610b0a14321c1c06f033e0e0c26880510e8a2b0c241474587061c8636d87cc8907067c298819109a215420cfc4d100a2120c566805109062a7c39084d1033e0c840c88f03119a332c21e8d5d03061ca66df86fd1b65120e0cf81910e421344028806f1e0644c411086fd06a214e40868482833f064439084d100a23c0c388819f053a120e3f1832109051c9e311862f24451c86028838d049e064439387210a32226437d870514951c9e0288191071a1c441278a4b00de0e3402882590e4214649b1472189a201440378f030e4206440b687290e8a1c9c3c186fb0dee17d4898922310de3b4a393c72109a20144781832103221c9c0b6476b8bea24ec324822107cd1d16037805109a21c8457784808e5306440b6829d0e2237c43f18f8f0ec51c86037838d04421c8439487110df63baa394c0510322134478183210aa21c9e14e87e309051c86028838d04b201bc2688aef0e421e0c38886fb0476231c77e92230592113c01347219e0606442a8829d159e1f8c8ab8763087a3932376c6130bea0f9c11c86488d4b197c44344d18a36134438984d10be6014403783411c620e0c95f86a50c261c2c49d46a580a201bc268838324b601cc77c8341067e17cc49086a089a3146c2684509a67a296a268c5090322014403786a50e22184c32686dd24b62a7c376872909a11bb629c82948dbb17dc28f8efc8d4b1a94284819100a201bc3e18ef900ca01cc8bc925b1e6613b420390948d4b14240c891e10f851a7e32492bd0bea4afa326d2c90c9a0884234450980de14240288e3106760e340c88a4b0e22184c799450980a245e4394838d04b238c4037833b10c622fc38844918a721c42194c1ed017b40dc0e1405180a202f4330806f0bba0d441a983290f061b6c7d743299f7602f2092c12505fa1ef2092c5091a5902f6028806f024a184c0c880bd0e160c84194843d149a12440a0432980a201bc09280bd0dfa1c2c37b81910c261a7c14e903903b201cc16c902106520e3234fc06f00a2049405e870b0322184c0b781b109230e342f485191df902f60c88321017a120e6d8843d92ca271418a89d2817b10f40378051024a3ddc24185f30179120e0c88051090617dc1c68a98890710f40378051024a3ddc05ec48315da35b425088d70179120e21e829d00a211d60c887e2887b0644241426d93ce13f44ef412580a204940c8817795321b9c388414184da3682092c05100de05040c887110db617cc4bd8125047605dc4ab8321149a4b1c21e82271ef20d4c164876a887b01441908a4d101a10f4537896514ba1bb4320863e887b0a7402881d915da3e2c05e41779f161a82092c14103220144388897b053a044c2f986db00de0e0c1aa838f066e0ce435084d912ae3b9c3318321080e0f0c3388a4d0bc24b1c40686ef107a3cd497d86a51d5a04944b289991f3e271a092c38f0dde20e43a6843d0dba04940158c9318f605dc549817f0921049652e81fb027e0e3c377883f0e3610f423a87fb024a2a4c34f88a8824b04fc69b8de91a3a359c6ed8289024a0bfc6c44475808212c424c863b0a96116c45c847513051b76320914d1a3a2a4c454413f826e04fc69a46a19f0214fa32dca2109fa28aa293c9270f1d0506028806f0322149c32d88e90d4214fc28c83210de23f0c14e88e9099213642f4823b071a231c1108efd055a197c8ec86111e3a13dc78d81408d43014403786f119360e3232dc5270322292a293c19100a223a42f4806f0672149a2f4c6dd1eb5149e28c84070bc113c64df8a39135629dc51b448380a23f0a0f9c4a11fa901460c880510a362152028c51b00a21c4c0c8805110963be4039806500f201ec083851f23c201bc06b861303e6120c2d691eb0322212c77886131df201cc032807900f6041c8f091e50a7614e481284f112aa149a2d6c9350c6e1782293d1eb0322212c14e8ab51e5e078417d82bf0e8a23c2278c9470e7d120e8f586131f0e025c49a88d712064f7a0f9c19100a2035c309884b1df23bc4083806f07721e0c1bb85f725d61ee206bc7110c1d01462d6937500de0cec19f85ad266617cc0c8851f1ef24d0c02892eb0c563be43ba405180de16b42f9851f2686185429f84d91ef2057c06b83410cb60cec19f819108b63a24350892f090643b47738dd909e60c840f9879911863be4390813311e217a4293880d1b56109c028802b09e222ba293c63f0e4e149c3b492088bd30c842f4880d1b5d23c6451896291870c8404a885f02e2293c24586a48b5b01bc1c685f70b5a22fe309851f268516b60c887110eea3be40398ef111f616b41c685f700de0cec1a083551936147c8128f79268604ec43182bda3b207b48b982bc90c7064401b48559aaa11c23b1c7630a4e14a45044845886a159c53d8de8857b070c2148a0114520af45154763940214ac5144745962e14ac59742bd8c1a0af2350c6230c5e4d0a21ac0951c1a061447988a288532ac455f89bb0a56228a04ac8f119a901be0c8809511860e1c60486a1012a10a403785f3070e40b405b92d326361ca43098617078210d2350c429012a0e1c0378191159a3e3c05b92d30e5229143c183c8885310a40378095070e1b9a214c095070e0644037816f10ca0a74461851915321e0c388853b0dee1b947c784cd0cc6))) (q (q (ReplayFast.packedGroup 6 0x156c179826707fa20840ff83bf108a1cf432084af0fca217c4fa80c5084a15dc39b87af0b3904d6002806f00a20e2c063c711017b1bdc751403fa1b63f0a002c03f0009013618a89e0800b001429c804d21b60014028806f071602f409f87b7018e04d445b413f809a436c00280bd00de04fc3f186ed018d04fe02690db00a2001405e806f07160b043f180c7016a08b41a981358e063a8a063c04d21b601441748005017a01bc1c582c1222223a46d884c91d463b8438188a7070a4f74092404d800a14e400280bd00de01343768fc2809b02f4037804d025e01cc05b8fc2809b001405e806f0716014416085511f861edc53888ad016e3b843f18075228e225409a4029894e00a2002c005007f02f437840298c2a12849338648800b001405e8f8e800b0144037838b058200a47738dd909b20ca405e82cd0cc6438c28c853709e6001417482ed023613340ef803f0f6e02d445680b71b62007403a813f03ca23aa01fc1df079e013401f8dec809b0e2c453823b152d00fe20c88130da236c41e7838b06720f0c02682810512367c3a081a7007e0f7c06381e727261fec3918d7b119e1d946c641e79be61a642c5404d87861064368895b009a0f7c0d3827d08b61d048858315121a266a0efc7e3116e37b489282810786204c20c8c971af624346cf828901c2079a002cfc30f6e29c445687e307ca0012014c0bd1f1e0144037838b05820ca41e084c921b6198c28c853f017a00a43db8a71016a22b411683530d260f0c30d86f30b120a42014c32907821334028806f07160b0426490db05da0ba433186710a4602f41aa8db10052229c45b8ded0ba6089c278865b0d2e15d40ef84fd1346287c4dc883513fd077e5148a43137500a602883c105da0ca426680bd05d2046c037838b0582436c331853f0052014416086630a3214fc4ad87e30d260f0c0ef83cf080a11221e7c047119e214a014c04309521a4c1e181df00510f0605e8f8f065201bc05e8fc3071602d445680b7003e08b41e0432980de261405ec0bd0a36115a05ec51b0652014421e82e300de0e2c1a088890a3e436c6ec82e9017a127c1e78036817b02f40f69285090502f601b83010179127e718803686530ca424f851b26e9127e28d8329087a014408e910500de2224028843d05d20e2c28f8613268617d429d80372056120e09d87631be10ca628d832908af17cc36f4329887a0144171909905da0ba4037838b0682057c28d853f020e147c01b91d90602005c19484cb10164d04224934f034d10f628d843d00de1dd4718925b228e00da21ec06f11123ea49bd87748603189c5bb40298052112217ec8bb05fa0c021e7c51f23b22b721d5c3b107562c22136c26d13c100167738dd900090f0635082950b9a14642f084d50be217d424f8ad30c950e164f0826d1bd90af62ec85d312950a0e274852680df0644028838500de1c443098283057a146444c42bd850601441c2806f0e22184c2fb874900a20e1403787110c2617dc1bf86f716ae1e0c10e837f0a7214ec33193970b0e0b8c0ec88f725d10a0e028838500de1c4430986f70506091c44c8eeb12dd0a0e028838500de1c4430985f706fe1bdc5ab877d036106d65378a5c80df06440378259048e06d4141805106fe3c0c28d85190bc21c1430f8dcd111e23da141c05100de093c12c8247036a0dfc14182e905c61ddc29c83cf0af61b12141c55111a60f041f186ff1de506d60c881b500a201bc1bf8f03077e3734447881c836b146c0c88051070a01bc127837f036a0ba414182bc879f0a542e842bd9d5a436c78183bf0fc61d8c22b428380a206d4037837f0eed06d603780510aa2022c123825906fe05841f186a109ce134a037c191036a0af4037805105060b8c33186ff09d506d60c8806f00a20dfc1c282831fda0b8c0da428385060af60c882bd04a201bc028837f0eea0b8c47481070783238c9c7419f820e067a15ec19100a201bc3ba82e305d206d62bd8662833f184c2fb938e80df01bc0cf82bd229e06d20f3c3cf1b1906d6028838506fe01bc153819f036a0af47f68db105c6090415685f70782146486d86630d421d4445b84e70d22189c6f681e71be61a6409289e6857b06447e141b5832223a20cfc51b00a206440378241054e17dc1c2837f06aa1dd47dc82e303221dd408383c10d4223ec28f938f0276376415e406f80de01441c2837f032223a47e18fed0a324a6c57f406f80a217dc0c8837f0a361dd4176810704be17649c7405180de01440cf85550b9e154c33085dd0baa06d41a8843d24fa496c964807700ea16e4323443d833e1774330806f036a0d2c02d87831f7506d60da82070db6067c028805b1f5e0e0e02f83e1257e4b244484207832230640cf41b5871a067c330806f0b4206d437e88c70a36067c028806f0cc2231c20b8400836b01440cf806f049e16840c8865d0baa1c1c7a5833b0642480c0da829d172610f462741b5833e16842ea85cf0c9219145dc85010a7221c20cfc05100de3c0c268819f0706120c0c883210b0a14340b688cd087a06d437d86fd0dae0d348e2834f03b2488c1648477040e43120dac051033e0e0c03784d1090606d42c2d1310dfa4422241c383033e1344028806f090617cc81691c5080e4c6a286d1c714d506d656181b4890701bc26883832306067c02891310442) (ReplayFast.packedGroup 6 0x1a7a0a0c24b237104d6311872708d902be8a38a2680df01bc005800500a202bc16092df1f1e4fba057c06f0016001478183bf03b2207437380ae81af03cc2398a26815f1c4443a8e5880df014405782c1001601bc6ec851b0116133c925801701ae49f407882ad10f1035e005808b015e146c028806f05823764267924b000a1c4c38888d70d3e033e2038f1280df033c28f851b1e06014416080050a7e18544b8864d00de020a067c51b000a1c4c38887c2815f002c045800500a2146c0b092f30eee0054162888309a6078c0a98460815717cc8de400b80a2035c32f800b000a033c0b7811d0156219446e814109921d9c30980af1c3618dc29c800510ca14642f0926704ee0764092826c81af002c00280d70155033e002800b02de014405580cf05be035e33186f71531033e055800500160f24057c0050dfa2a62055c00502ee002e28d800a81230c9c3dc4001953a0bec40980008017002c02880050156212c083860f0dee3a8c57a400b800a227402880ab26ea184c4258107015e147c067853b0122035c00586f71d460b9415e938f1fba24bc2f8862f11260afc265857f12c223da06bc051000a02bc4258107015614ec04880cf26ea184c30786f71d460af49c78eeb1fba17c421484030756026a048d03b01224ad40b040cf8c261b740cf40af8a36001405586fd0c1d02ae38980d6815300ac63f409ba78e36ca037cdd910164d0429f400b8c1e00160c880cf000a02a4005849b00de146c0f3406f88662a6c238400b8152001402d80cf0baa173c00581d70db629c4324400b800a033c0da80510152016c2ea85db0bba19842a985cf0ab211c436d806f0c8a1924139843905e6002c7d4926d018a026a054c0cf000a198402880a91c86077c057801b20920252054c0cf000a17542ee85cf026a077c07f81ff0152229c53887830c9102a600580a9015608bc14187110a7247ca141c5d50b9e19149c98648845f14dc8f941ff819e00140da850083bf033c00281df03cf436c77141df800a033c28d813483af03fc7d741b58baa173c14141358cba19847d785670d89033e0028051019e04d417481b500b61c2c9ba851b1dc629c48a587e0836b014409a82e9019e00142ee81b5041e075c48f824f1c6203c41c582b10772229a0ebc4331c623eba0dac135000a17542a985cf0aaa06d47f98646836b001409a806f0f06014417485dd0cc206d41bf83532592146c21941b5800a04d402882e905ce033c2ea85dd0b9e0e2c12f840124f22a4429c853b0ebd01be2ea85cf00de191209ac0cf000a177433081350e161e0c0da8e430c8218f44bf81d706a638c428d81b283af00140da80cf026a1c2c4bf863d0c8215542ab838b0462093c15782a70a7214ec20880d507b106d60028051019e04d438587830baa177433085cf03be191c56d81b506a6146c0eb81e580d2019c8d841b58bba1754147838b036a079490185dd0baa0a3c28d81fe83cb146c0f341b58716017c1f085db0cc2173c23e81b515de236447241df819e04d43858783000a1774330805103ca077c28d835283bf0e2c28d81df277a079c90181ff972623dc6258bf3186230f443d8bdc83cf17742e7825f05da3b8a0f2c005026a0144067870b0f06177433081e506fe0d4c1c184330a722a8423841e58cc20e2c0da88e50eee3eba0efc5550ab224740f484a10c4106d62ee85cf04be0bb421940cf800a017c1f085db0b9e014406781b505d2306438886410db611f44568432836b00140678e4300be0f842ed85cf12fe04d438886410c7a1b6c23e88ad0367173c2ed805f07c211f42a98c0717d6490c16988fd180504d660c8004819f01440028c190e220e042ea81350ec2050c2ea85dd077e2b6c067413580a2001460c87110db60e0402d8134819f0a3c067413f980e04dc5f5413582860efc23880c78baa17740638293019f06cc60540c780be0f842ed85cf0f6e12842428940818b017c1f0851b099d025686d82f280df474c324400583220012026c10102f900160378051000a025402687b7018a1bdc37e80c70efa25ea063c38b114e0b043e540c5818a01bc02687b7012a001402887110db60e044bd82e9077e1edc29b852108a23ec40da404d818a0014028804d05820e049bb8710809b0254002806f07161b6c3e6800500de0e2c36d8051018a02544bd82e905c629346ec866326ee13cc0638641077e0764026881d0c7d013602681c2818f29741df8a6e818b001402880c50702031a062c00500de0e2c36d809500a2486437b877d0f9a06c204ac00500a202540628381092103160028095018a3c0c037838b0a363ee436c851f0a6e1ff4812902b1c1a451c41b40c5800a014404a80c507021b6458086db00de0efc28f80cf05d20b8c08382bd1bb22bd44978fdd00aa18fc6c98da303860c5428440cf87021b6c49082c505b6234c57a873c812b001404a80911e064a140218051018a0e0436c8fb925e62c0428f85330d421b6c26981e309ae104c28b83f5019e22cc0a985aa818b01bc1c5871f0e21025602881350702001436d806f012a496c14a877709a5025602881350702001436c8b010db6025426982bd0d41025602881350702001436c86db00de2c0435082bd03c6135c28b8153149e025428f92f311fe22d427c80510a7e1a84244861525e2025c1fa8533045e)) (q (ReplayFast.packedGroup 6 0x3a8c81c40df98f634cc22c8d2e81b302dc969807501b1037600482c123ba429a06cd233016a02dc146801d12d9031e1ba92e2818b094c96940c3825e2fa409840ab871e223a050c317152902663b680a081030884400406f8c3a077202fc23f0339016e184896a80b300bc0fc404f8d02138a018c0df013100260c880310012017c1f085530aaa15640278067008e01240f28c150fee305c4b4897715ce072402d8529130d013e018804f0802002402c8bcd02ea0014604405980622362027cc150063013c0888030809f013c02d803100c6004c7698058809f00c4009804f19de0166004800500b1013e60c80090062079403285d50b9e191c063878311ba02aa018c00900a200c433080c7009e45948a782f080b3146c578404f8012014406380310cc2154c2ac851b15e244f406182ee80630644018804f018e01bc02c404f8012154c2aa80d90062013c06380090b9e1b842aa855301ba03a4062808115923be206ec031009e031c06e8af081d300240a591a481bb173c370805b0012154c2aa850d018a489c03b8535016d013e018804f0cea2b8402780090aa6155406cd0b71ede16e202cc5dd0b9e097402f83e10aa60162027c0091832031c0188783228219842ee834b0b9e2b9412e819e8063140401881510baa173c493804f1f4a191a027c009216e46c2018c50101ba031c00485d50cc2154c2e7855900620bc44938647009e07340e5885101b221c2018c501018e03742ea85cf02a6249c02780311e0a082c860404f8b9e175432385dd04ba29c402740dd818e140400485530aaa10ec913914081b314dc57540c780120012061c20f18a902f646e82ee815f0d9c06c40ab9816301c1e38c088103198403c80ae80b3300492182330019013e131805f0aa602f201dc06900c61312018c05f07c2173c2ac820b242100260c880590cba17542ee86610aa6013c018803b001205dc5788a510992020435b864105de254c78482910e1a050c1e18f13018d020602c803100760024264860e801300ec01880590992216c42181d3006200ec02c804f0992216c079917908a603fc0048843008e017c2aa855713ea306435b86b3027e041415b406f95ca450201dc05f00b200c4027803b02ee0bb41f085cf0bba154c60c86b30c82097c408403b80b200c4027850b0aaa155c4fa805f01e600ec42180ff244a38c48bc902f008e002409f845300de0ada01dc03100b213247d7403180622bec027878d24f21002018c401123e15542ab80590a1627d4027843700be00c493c8cef08e629c457580f3115a004c00d80810112016c28a84890a8601fc6028bd712ea10540f5803b01ba1adc800813f1726030a027c0590a16016460c80ab01d2013c5788a5109ca14fc37e8462809f016405580e902ee47cc60c86b702f615542ac82ed0992013c52884e50a7e1bf417c81e9036503a607480ab80b202ac28584010a3605f43c6812b00b61c82095c78d00b205f435b817b025614fc2729203026a1eda0bec17b0baa173c321417b80b21acc60c417789923552074c0e900b2017c1f085db0992046c44887ee81d301642ed84171119032610682ee818b19842a98559018901660c88058818b016c36d80e8817b30046048bcd046e305a057c20d05de3be202cc0c50a02436c02c406f80de02f202cc177218e05dc02c804f0cba1afc57886db0f4214042ac85570e1a18f42da85b718a602bc27b811b023a14fc2b4804300fe032401340599f5e05dc3d0865d0d7e140433085530ab2016402d86db04e60bbc286405982ee01642ee866106a2154c2ac817b05de44f48a040598cba05dc35f87a10c7605dc32e86bf0e1a02740be850102ee436c3d0865d0b6a16dc62984f70a7e15a402c81170fa905f61aa85230cba05dc35f87a10a02044c2ee86610aaa155c14e838906a60e3c37e81430b6a05f441c88071f6612e427b840b09521eca0bec74d02f905de28085dd0b9e052c5728c191f5e05dc57882e90db60e34820825e82ef30643878176833f224c604417798321ad42ee86610a0205dc1a8817b0236436c02c8b9310ea30220bdca7f181105de2ea85cf05d20e34137824f19de49fa09ac5d50b9e4f02095c5dd0cc21bf41a988e4817b433461d40af891a0e32055c91f086501be0fa81ef1835013e5e686cd1829002e02880050016000486d80a305e2197c29c93968017000400280510016436c05190a680170014000800b00a2436c05182f705e20b14095807300de02dc125804e80df001402880010146436c17882c5025601e43ca82c305ee002c01c816d1e06011423b865502f6009c52281c51d62023484d8134809f0014000800b00a2028c86d82f1058a04ac0398a270c2e0f141e440398216170a005c00b21b605ba005c51b21b6212a000c00500a2002c03786130072000416092df06a20d349f7808d0dfa384c3b54001801601bc309800101e2289c2fa92231596384a000c06f001600e47c7800100de002c30980ae800301bc29c8051000a01bc0058f03017a00e405586130f721bf40ec88751f1e0f945138075052a05dc98d80b5009e00740f0800082ef0f942fb9085151e2ab400040bd80de184c00580f3144e3e3c01cc051000a184c0bb864d017a0b04309869f24fa09c41568c55007105de045861302c21ddc28f82c507c60bd437b827104ae) (q (ReplayFast.packedGroup 6 0x17dc0308a2b0e1a05c47448a2882e3018451584630e1a17dc3098171086602b41738263077505c61ba818b14320184515870d0a76283c0c881bb144a21842b18a230bee184c0b886430b2a20ac3fc82030e322b7425383fe82e30dd4365818b1432018451586870a76283c0c881bb144a0fe42318613251a36dc10181710482098c1bf8955047d090622083ba8407118c2fb86130a32077413783ba83771c3429d85f70b32169c3b98f7b23aa080c157842b0ffe0f741d28241048623420c5c0610a7228aa030c061031617dc37482e1090a16a451489f1037627342fc8a23074e2782170c5a914521a2c17085f904a6288c4f083a713e10b862d48a29139a19b41bd82e104da283c30588610a16120c27689e1121e2802170c5a9037727c4514866d037627820c5c0610386062c49989f08317062c2b8805084af0dd47f2418b944627840c58a290a622ba20c5c1c30d96062c4dd8f59107a20e47e38719253e423451287630c22098a0c5c3750d96070c37487c1105e20b480487b50316273494c85950e2232e20c5c6cb06fe1c4472e4061934a12b40e1806114520df433284b908e501860e1836513e226942f98061031626ec113861707ae0b845008fa90a6a3d341f983f11d32095c1c0863d23da0a42170c1c305c226941b88453014a0c5c25781c305c2064437489e106420e746558ca708ee2b1c52644af864232921ebc36507ae27c20c5c67326a64d9c4e6883d217a1dbc9768a0080c3288c1b289f10be626940c58371139a2784030839d26c21dfa256c5a9134a12b45118371095e12e64138e7525962782256c371201a003c8d583e10352280425385ef105e16a44048a28894f148c0a4876286cb26941b284ad094e288c25788271d8a4e744f044af8f8228a2253c4a7134a0d9410c832b0dd2003c0d489e119b64a543cd8fcb0ede21047468f511402420451244ad8b52129e49981c2841740fc10580211dd10dae1b5836f1359129600d8aa4893f1ac491e449b85c6072a248c14b0b61024e2508092891b4c2c68e443f84e60bca0a0c0f1028110562858e46833724448fa86c0818b3b3c0cd8f1d2611012e20a804b018903d63a180f522c110be0f1855c87274124983435b8322002a1acc00520790d5e1e1834e850f0e7ca084225970210fc5c3828717160d6455789ff08c60e4c1dc8b45162a0d6c32b879d0e361a1c1128547061613e42174287970227fc2468a7306e210fc5c38191050e148c1ab8b45162a43f4060883915c61c6489a8b890e1e4742246cb81091a0d5c5a2448d8bee1ba4242c22108510a1e0a489ff07462e043748b89050e207c4128dc9168a0cec90c443f83221a5400543938a464dd4143435987260d645c4439393fe118c13383bb162a0e3c496856317061a1c309866b282229cc1c98ae306de50ac7b287c0872717dc96f823703ad0d66133870b072600442318b85162a0eec8e8835915c629cc21f89a6872717cc38580050dc1086e1ae821b1f7e3b143d1839327710d66384910886af2c54402835714e60d645c4912d0bda226a1abc48506ae0d7457193f11711121633f83a905763f8c16b8827090a46545c4448585ae1e8c1d48531094a3ad4571435986b24e6c30280111709120e34581ca88ff14a440444778db61c42239c5ed0d9d088e1ce899a843f088c10f44718cca4732236c8d7052111ae2fb81dc817b4bac6d380bc88d325f4230c26f09323f7a22cc0a30d7d115e34582528867184c219937888930d6c99a4441871205441c541878516061a014c2db03950026004802881af002406b443d80121892180c009060104a6004812888770024393443780121102219c0090b6510a600486a0857b002415e400180120002212c00915f1106600485ac80170024005441780124d0a025c009009510560048abc8827002444c414580120512208c00911491016004846a8807002445544018012259a1fec00912790fde004862c87cf002425643e380124e5a1ecc00921350f3e0048714878f00241f343c5801224ba1e0c0091f050eae004893e870b00244354383801247721c0c00908fd0dde004874684f3002413c43678012232a19cc00921d90ca600487f0862f002498d430980122d5a183c0091de50c160049372825b002409641878012061a051c00901450bee0048d6c85f300245ba424d80120932049c00901250bae004937685cf002473642e58012289a11cc00904710b760048d1685a700242b042b780124aca156c0091ef10a560049272852700249a5428580123bb2141c009268d09ee00492fa84ef0024775426f80124a6a136c0091935098e0048f3284af0024935425380123a8a127c009245d092e004827a847f002481c423780120f8a119c009050907fe00482dc83f300248c241f580123c0a0f7c009224d0176004805c83d7002423441e7801223e20f2c0091ce1078e0048f1483bf00246ec41dd80123bf20ebc00906ed073600485e08397002433141b58ba6176432140c3a466030a0d9c6172795067e01682a2833b0ff4179404f8cb2013a0bec00911c105de2fb817682f717c43234177a112101c9b6417586ea4b6a0a8c5f7043a0a9c42b92908287052c1758f9c827f3d7c09d40c38186076209ac021039104ae33b831502460fdc183410587360c1207fc0090296417449e40e98012) (ReplayFast.packedGroup 6 0xe1e332938c870327b40918b0486df411482343338a720ccc10b8b6286672d8429c8b0716ba42fc41987ad1f9e27ba194c5950b4e16443df42ffa17e20c438d852520ed025e04b8f8e85a714a483a41eb848e07aa0b2cd5f02ca341a158c0ed0651087e38586170232262410f42a98c2611aa114d0890665051e1b793e51cf904b60a3812c80d71a2c114806a852b3e3c0af91e300010a4e01d81768453398c07f8162843f05c41c3400180020e920dcc00103710846000821e82ef00040bb420980020e820dec0010379076e00093a083a7000425140838002020a0ddc001055106660008918832b00042cd418f80020f7a0c6c0010e7d034600080d0831300041fd412780022b5208bc0010a850446000856c817b00042b1409980020fba043c00105a501fe000854e80d3000429e4067800214ca032c001090d018e000848080c3000422a404980021132013c001004d011e000807e807700ec37b8252807700ec30985f5088a105c7c7404585820baa021c463000900ee160804305d600ea021c2c105d600043098d1b0bea19143248439037601147e991151f0e45d49428043244e110c068404585821c0c0e54043800210e416085f505e20bbc106923f098216e484f8655022e06fc01383c7052a08b4223403b83760004160903d0c2617d401d918325be0d4404c92eb017a177c46e838105de082415884c123be48fc321403b800200ec309854e8077184c7c391151fa6118c160903d012e422470991eb058217d421b8001017a4bac1f888dd081e0bc42218900802f13fc2a340158a5237c2009c1b110960cec21a40018222063404380450002004c294852b1262123c1144013808a0004023851f0a36018c01d8013008601242cc818d002e21a41eb84b10cf6181429f846709f20842009c03b009201140008599008e147c0318155002a004c4b489310cf60584030848f05f225240c488b08077114c023851b0a3e018c0438043009201140008599031a00540098161007621a4136867b0c0a425c4244043808e063400a8013008601144518df102c2005c1a383c480c7011c0c6808700c6005400989730a520194058894302c2146c01d8c9304da02944504065831a123c4ac808712e614a4023806500c60054009804300ce01a40b08877088a0be446080bf0a363352023c18d008e25cc0218045008e049c0ec838f010e0124000859912d23d4441c87191f1e24c40c7852b1012222a0c7c18d085a0f0a093c08710a6049c2958f8f10b1049e0438127109250144044127810e08c4216884d1eb220e438c90cb211a213c0ca92df03b621b2023c0450002011c2bb80870a5206340328063008601140338069031e21dc484812708824a042bc842d0c2e22e445085af130219ac9d38929044e12147fe418f831e0e3c02380870a52063402180450cf618147aa8f3110721c6448b8809032a049c22083c30af210b445c85af00190656433884f0bf221220c7c047010e14a40c6806500c6010c022806700d2076443b84731f6620e438c8917211a213c43385f910122122023c0870a52063403280630092011c021804500ce01a40c781d910ee21a442985990b1e100c30881950cfe21b42ca886710ba179420d418f808a00040c68087009216644c58869033220e438c83c3085a11fc44b418d80ca018c0218045031a063c000870d0fc601140328063031e00042318687002a004c0b08197868a072a0c6c1970e1a06320cbc06500c601140cb8000831b118c088838f010e0194023804510a643ac6c68d3b119e0bfc3f99413001e219a043c18d0092044402280010b32261c0238477094e055428f890503a6184c343808708c611ac129829306762a7c6c041d390e62654302875303a6257a253c47700921664021818d10e601140888127130e11042bc88b903b2011c2038293044e0a44242c63d0fc511060238043008a110223bc18d10e6044400a801300860114492816103b211241c5842d077506360318065031a14c40a48473808a0002238c6130399119e76086ea88833494662817f1aad10b610e82a70c2e3ff2043c3b9010d100e02480470805106e27e84708807168c2c74293917a261c0ea8904810f021c20d829287ff185c23643dd8a82505a1ebc48f10b10e9e30b82ae824f01240218045024d0e9608788d502c10e062d192f88373007429984bb037107be30181ee86cb184c13b43438eb20f3a173c21d054e4a448b88fdc85c310b48ba86ba855f17dc4be8cb904de0a9c7bd8e790872119a14dd08f077d098e1d18b12849f0efc6d9403b8076005a120c00527f1085e00293c483771a1c12941718e1205c20c5c24f1c8d05c630090f50a321b7a057c9e10322002c0c581191452018451588610ac6288c3358463071e1a1c0b889a50c2606ec4f882bb015e1d8c7c785f5061106ee0c8800b00c228ac231870d0d0e184c7a589bb037617d422281cd04070d0c0e541bb8322002c0c581191452018451588610ac6288c0b889a506e228043b192ed0ee20ffa0c5c06114560644005868702e2062c4f881bb04a60e320ddc171134a018451586870e1a3d2c4dd829b042e278400891d1144a1a0c4e6418b93c20644005817106560e2c0088a25070e0184515870d0d0e26943fa879b1f8e072c20182db0b2a398c50c882b0a76283a0b8c1910016))))) (q (q (q (ReplayFast.packedGroup 6 0x89c02f92eb0bfe0c9a07bd24105820bc4105849f039503b628d81910105018607b80610015035624c80ed055a035207bc2c101ee19d476882f0830f26bc4cd83b3132d021e043822d004d03e638685fa80c3018418e811d214d01860c48061063603e42db86c30e1a0b04105908f214e0d1c33a83c880c316dc07c831b0d8601f403a818705820d4403083c483130b0424182c103be011c25e818883bf0b0425f818983961a1c29f40f9858203e417881890d62072a0c4c2c10f2e03e6160814d031203e40ef8aa0831f046c265818e8313082c0c440f984a60b0435882ef0d520334356868701f2246c20383c327c6248c14840f98582422478992b503961ac435686a905de03e448d420b841e19e207cc0f92371082619b81ca835f031c1298874800f1f7c3ec875b0e76001c0d74201851a4a2c147414f829e16c20f9c20d04a60d0a0f8c457010507be778903f02120d320b1c48305c6058a0e0c38b00760e32056c3a9057619fc34e4099a1560264108811b09a50266301825d04c20704056809883cb0a540e541b98b263d8c2c641ad8d0e001206ac0d50c2a07920bdc0af02f600020c3c025037106061ae8f2c82cb05946d94031806237220b5ca49109505a633482b8818b080406241598bee0ada0abc25b108d04f61c2872c8273104c43f41378a26145402341338bea11f2092c12506d2500a092ca5306fa2c4208fc2fd083904568438404821b061c0f940fd9cc60012079c695059a0142075c52f07e61e4206dc0f3008d00c668381731b65000634a809f015e436c0c880db1a5a014c64481f50a361ddc0458dc9000200c48448253257e49f4964872f0d0e114c1f2830f0a7e122425b87d10f9e1f6c3ae852d06fa36cc91280eb0986141c6e34031999a022c696810723c2047c6e384cf00f601cc925881701623b4c1878453215607bc0188dc280031a2c12991e1090613dc7eb800081c709fc93d40db813e436c0c88d2d007a00ac34a80af0a36038491280531b4604dc0758dc701b63fbc0fb81331af1036e06d80e3199a4a146e240eba3c2132c28586a500ba0bb419885730e55038604e809a813f06446af835b0d2a02bc086819125d2436c0ec81570dca34b4644803d005605ac6e4811500a6038404f8da30296132417484cd047e060481f83fd04161a2409c8fef0042372c8fa8d70813f02bc0c8810d25d2436c0ec8c8902d63724070805306b61a540ab86e5022a00ac696803d01d6056409b809f1af207dc0b487250fba1f440928d9311da03f413382a281fb34b405781d901aa12a46e184c901fa0602092c0af03b20fdc44f81251dde0bec24484a9066a094425b8353014a29a2092d00b04fe04f2070c0e101c6364c1fb8dc4813f34b409b8c8900564ba42648181026606b4070809f1b260a5c124812514b506b6029803d1fdd04ce0fd81f11b260a5c6c14115991200ac696803d015e0764974865f022a0b8c03d81330296024c6d186a5113e060421185070fba038c7c6816903f620546c941699a5a12546bc415782d23222075c0af0322043497490db03b201cc07581570cbe045411f895301d22194372853122c5055e0578191021a4ba486d81d901d6364c1ad807502b2055c1048353044e06b2104c0af02b2120c696812316b906b6974823b069a07843e381251b45055e5848353044e0884284413d824a2c2208ac65f05c608fa086c0af02b2064405781f5027a07640b38165022a04348e5812f026236cc061807300363b7c222847b06ce0bcc2ec835305a22b6209ed0db228a076208ac0af0a7205c40c8800b0d2a06b405781d909d218e426c81651b6625440298d5f027a14140ab87d90e76120c08a80a31c8e095416841ad83224ba429c8171015d05ee0bd83b507622b020bdcaa9076e2cc20b8c3a307362cc20a4c253077d013e13a812307f2013a095c0a309ed0466153821d271104164eb81ad135d032e16481ca80df16bc0bd40118a7214ec065801100de1c2c5ad406f8022032c08c86f7020a187c259812b16c613f44fc854b0fda1fac3e4878b0fa6125c03787be82571c2c00841198e1a1c2c5bc41058022032c5b587090481032e065853b0a7204145458b52820b004438680cb06ea245429d82ff16b1032e06581c3015e0dbc58440cb8e1a0042037cb110736048c08286590255006608b84bf01960064785846c806b082403d81d2802314ec01a868702321efc0378539002219bc2d2906d1c5241ac0ff857280230644008861f006a14e408c87bf0d0e1c1c3b985a70b3209f414486450c96486c215812f08124bcc3f14011806a04643df80af13da27cc259910f002227e208cc149006a1a1c229853916a60f8c0b8811916c505c629c8a8b16b9052601a814909b215dc34383e305c22d541fc8d4f015e048c584414989b200d434383e302920e048e141498966125c19487c90d761fb490241198322187c0b886870e0e04640a485f3043e0ac428d8519060a1f8c2198279121a267201ac03507420ccc10b83a516220c5426c8b6b216e3b9427e90ad1c950e964fc8b1102462dac26c84fd1bda42ec69d42b18be61004158864887430e8401ac3330a762d6458784d908a6070c25989f7024600d44aa8fa5025e34ea1d0c3a107490dbe332836e874b0ccc17fc53b05fe2d521d0c66506660e1c584836f015d) (ReplayFast.packedGroup 6 0x1ec0e6870d0d56120c0d29007011a205c0e982cb077e0246084810f02c9023680381a5011a080c1a481ef02dd02361658109021e05ba03dc07b0896111418f84c480f71adc355807b086208fc26a40858192224a03ec4e9025901e646b808d281d01c6064847880b303241c6404d891a228a01fca5b005700ac29c804c80570324531803f0a5200aa01fc0c9007e0492015c0c914ca00fc5298a63012200aa01fc99b0192298c02c8839107e1c6438d803f14aa14a47ec908d09623f6c006403f819200fc52c8a63217e3fdc530866d0d16094c5234059819200fc52c8a6514c63e647d98a3d14be089c348853704a6295c523837b07b2245452a403f89b200fa026c059009a14ec52b40598192296407b8a62809b032452c8a6314c21c340268a5503220704875404d8192298c1c38a61017a30ac03e403f819229945318a590a5200fc52b903110721c641ba802a807f03245318a651336207c529803f0cd61994336800d14c2291c075825314aa1a240c38a5e807f03245318a650a5229644cd881f14a6112c33e861505a613e401f8a551f1e17d420b80ec807f032453185eb03024392015d135211a445c883800d14c246ac52a40238192050a00bc2c109064b7c2918f8f03961a2405580170f6e29c405a80b7003e114403b840d250614fa00bc0c90582148c05592df044e4c441c7913706aa064413381cb1f1e120c05d85190a7e122413d804d004600ac00b8059007e34ea02cd1370582120c96f8383079e1aa431b83c50be23c443fd80591bea34e42618d271a66133417680df11de2214869405985ba04c404a80790269005e01585e3226e0d5433882c1059a1a541958121007a005c6b58383079e1aa431b83c51e1e3c446b484c31ab21fec6b1814121a5005e01e80850206029402c86ef03ce20fc420871b0f5a15242a3801700e20f4a052c103010a00f436986c9106220cc38d87ad0a8e005c1e983d500e313ec0fd863100e21d2c3c9815b02460c6202cc0c91476048c5a040238582120c89b822703963e3c0118c7d192e00f40908689059a1a541c183cf0d5218dc1e28c951e1e3c442618c910ff613740808c8d18f23b741768c8b00b231fa026c2c1090644dc1aa822703961a247c792df059a08940f080a518fa008c29f838f0d1200f40268a21175e05fc6398c9709520a241e7855e809b19c437781e7192e20e4150829f079e1aa41e2874d1e1e013464841e181922a0c5428a81030f2d9c44040bb9f1e4b7c06482c1090602bc0e5867103c202ec5d18b8f151a2cbc052818683c30b0424180af126e2e9459881878246008a05dc6ef10721c64883913514e9008e11382c1090631ec29f822f0176028c16e8131012a09ec26a807b004615aa055c2c103961a247c7848325be44dc1e1835504760d4c29f81e90ba6176418b83c303221a2433880ab079e061c0f083a3013e1bbc0f3883f05321c6c85288b283c30f0c4898c891b0613bc05281e0830f03241e18187041628ec4e192c31ed1082e106820a830f265c0c3899b26e226a2106c979014a26cc1ce8c888417032450489b7133e1da47b440ab878637340048c970156061c96180a50ed107860648b9916362acc1cc8f68833b0c7428a811d03c21b0c0ce84d483cf3aa437741e185b60faa070c0e1093638320efd16b0251074e152881d072a098a0dcd08903ce4b7a0dac5290da50626187863f07ba228a0c0c3a3044505f61b888e682a70c548a1414da076333419d8cca825f04bc0988079004600840f081b88287224c30341418056029415141378dfa38f2093c26904d5046e4ef83151439025616080948133054c35c923a80bf1aa40e5404393c601f459a80431646017c1ad4091904e3b1473a818080fb278c03e8b0b1656024440f8b368123010c048407d86ea2cac04c8b190a4a441c418871b00862c8c75d807c8133010c59182950a6e14e42418b1d166e14a43bd8b3280872cac0648b3500862cdc33e852906ea278c40f8fb514da0e8c5858839108213e438c87ad1012441c48b83d5001a2c64568829906fe14bc04c404381922cd45958043001a0dcc07b8b330d0e1c3423181cb1f420cdc1c5404381922cd459580430e1a03dc599404381922cd4595852906ea3e8402180f716661a1c2fb861301ea072c1bb8df105b60b8c088851b02723f0a07bc52920ee20a44c740c98b520d6a048c539164501f629b8b1c80bf14e459b83a30322120c02f870f1b99017e1df833711921b9a02ec6230c5e0732023c0c9008e0474269806100be235c74f40478582018402f864b008e0174048404780fa01d4023869a81930b04030805f0c96108407b814d008e01d402e923d00be1ee2023c047024e032207bc2c100c2017c325869b05e248f402ec06100be0b04325805d08ae018402f88d71e260b041a8817d01d9017e0a0814301ee115c08e82c10416017c09b81d30d0e03b202fc2ab00c2017c0da8f1302820b040e586870785017e0a0814301ee046c31986270b5e017c0eb8f1280bf0b0402f83fd05dd050e03082c106a217640da83fd0bfe017c1774141858205040a192df06a221941168e1282870504160820b0c1e09c4955414181ee0b04105814102864aaa0a0c2c11d3a0b041778189044e0d1c0a08a988313146c86740f785820bd4178820b00c203dc96f83510bb2)) (q (ReplayFast.packedGroup 6 0x13f4069837d023f001437b8fa0823702840468687023613f4069837502ae014208dc0f30207064437b8dec81e71a3c3438ee50015032e07b89e6814b14a482793ea81431a1c00286f70e061a34343868f0cbe40f48f5834d1ebe07a408f83210322011a046c6f70d0e02340e1868f16420c540508a7d0d1a2e7c057839b04521c041dc8ab703aa11ac0528e1f0642451c1bf8ed1008d02968b78ecb2769028e051903b06a5028634686870d1e0774050803b044a02940658b27025a2a9c3328286819703cc37180cb06de2eaa050c2310d0e1a3c050837100b2064488140f3824e0dbc55c40a58256277c4dc8a1d02362642046c68d0d0e1a3c0798103025a032c18a81ad02560e6c0c881cf229605f405285712112023491386f90b2e37ca0bec6870d1e03cc081812d02560c5434680cb0cbe05f43d48779131a0d6409341ad8d0e0c8434780f3025a040c18a81e1025503ce343868f035a06d44e580f3143906d634381ad06421a3c05081b503c30e6c0c881cf9b621be46d141b58d1e1a1c0d680a10642197c0da82210a5206446d88dad0dea1be4235851d06a506d634789df0d0e1a3c0d6899303ba00ac1438aa6835b06d4346865f035a40f41bc868f06ea055c7d081cf0df22a0485a8a3e83bb197c0d6903c839f11fc41987ad105e1dbc343868f007608949768ab91f9e26e20dac6870d1e2c9c09686650a520dd49ad882f0ede055c01f80050d1e0b0481e8aa725da00ec1124157a1120dfc37c8fa08253185c2fb821d12fa04a408c40ab83a6093a053cb0301560dd40e78b510156029c5a494050f81029e0e78b510156055c5a681b515ae19b4053800f0352459c3bf87811cea20b40f041b58156055c5a681dd0f12299c2f681cf16a20dcc5a392cb10721c640da41dd82ae2d342fc81cf16a21efc5338af310721c64055847f168d055e055815714ce17b40e78b510cca1a5433f839d06e641f42e59351105e1efc2e2876f026a3aba0abc157015619940e78b5121ae16545d985a30f7d055e56b80ab03ba299c74b8157105a05a63c087b502d24a640d4859524a507762fe8ad7039e2d44055866503ba2bdc416883b03c31b3c2dd8f5c83bb2b5c1bd80aa83b718442f88eb10ade16044ae93ae809f0754304804e839f02ac0e78b4d0a72089407b8b46839f2d1c05e8b490a762d0c3868539044a1a1c0558529211a20bc4188fc70e36151c27c832309be1aea0e6c6c1004a1aea0e3c08b1f4106f609a8fa081b749d412d8e4f0b3e4ea421c80da8147089c845407b810a1b92012c6ab00f606440e380a3037a146c96f838300520b7c0e686fd0df614ec0b791710096076487b8024839b4b7c1df81d302c906f635b86ab037a01ea0e3c70d0d5601ec35b81bd0a36072c16f852f04a600a40c881c711a20efc06c41c7877a01540b241c1877e0be41e141bd83960b7c26940c9819207020d7c0c9035d05d60648174836f03241b540c78192031a0d2c0c910e906860648564833f03243b1419581922a7a0c3c0c914fd05fe06483e882b703241bb415781920d7a0a7c0c9114d051606488c68287032498841418192457a09ac0c90e2104c6064838a825b0324594412b8192287a093c0c9157504960648a14824303244e0410f819227a2081c0c9176104060648a3681db032459740eb819228ea072c0c913f1037e0648a3481a7032459e40cb81922eb205dc0c913a902ce0648a08815703245a740a581922a0a04ac0c9135902460648a2e811b03245d4408b81920e2203dc0c900420e2401086ab0672008435586b703960a54065833d058e065481f84d50e1a03241c685190bd20f141e084250852231409540659f1608ec2908353089e1144013c2c9004d009647b8164804301ec38686ab0d6a0c7c010808d116625340128091046e022c918925b22f201940de83c323d6463a048c8b3063e0d3c20388b304ee49fc05b408d863e18ac10784190a3e14640314025863e00947788ed111a100b628d82be804b1ad403d88b300420c7c1a882c91da240fc0b740218d56009435a807b0d6e1c34048869503c608dc0fc8021063e3b440b74021863e0084315827705c90086064801b004229fc18f894d248e01941de80551ca6395c72a8d491a32108c07281fd128a00f401687b10ab6463c2df406587b209bc059402581220c7c03d86b5004a185c1ec808d003a01949e580b280cb2bf404680250c2e024404a8637060e019204ac6170e2e0a3c102873107050196237831f03b601940b740258192024453f807b0e1a1adc35a83bd00aa02540468e571ca611bc18f8025003a029405586150c22034c85c840b19d238840938e5109161f5a055c27700de02cc1fa81cf02ad029600e8e571c6607f472980e51caa108c237831f046217dc93f83c104ba06dc30880d3029e124476791911546099468c8127033d0256064870d077a29fc02a846f00ca36ca048c0c900f61ad4459846f00ca29fc3868091077a01546d940918bbe174c13c81d31b650236165838280f7032431a862900f6023453f81dd153d023638690070c6a18a403d81cd011a0e0c1df81d3034a0244165408d81921adc046870d200e020c29186ab028a18d4314807b039a190418581dd055a08ac06a81c707860684007812707060acc1a486e5136226f44cb83af1381023618f86350c52) (q (ReplayFast.packedGroup 6 0x1b601586650cda19ac51889d70bf228e2027c02b06ea0864057804f00da27ac7df8fcb106611fa036c02b015e0e5c1ba806d0c9e194c9c2882708fd01b60158397065e20e41ba907d150e209a027c02b06ea013c0928fa0809f08c41958130805701c40488089021e00ac05680eb073a0b04036848301be054c080402b8112013c01585f5085214fc7c7852f0442020406883db06c1013e087804f015b02ec06380c101d502560aa8192809f02cc044802b021e067c0bb809502ea094c058874f0326055402780ac816303ac1ce87ab107e0f4c7a8831501be1a24080407180e2022408785f1016202ec160835b001e16bc0df80e51e9203142c481ca81cb01c408780890be203941ad800f012a039c15681750c2e089c42087ad01d60e741ea829900de12649dd40e781d6043c33f81210b0205fc41140e581d60e7433f8f5d2246182c090800308960ab2058c09501d60e7433f830d26ae06dc09080b103a240743c580e48163089c18685f101d60e74058810102d21e9c41d83d11ea20a6406f93bb01aa439a058c617044e17c4075877301be181425582992776035403740718112043c07585710bfa02ec18680b106da03943c58b6903a22bdc080877323560eb403840b1821e02242b880bb061a17f401580eb073a0d5405883c301ca1e2c5b481d115ee040439c80df1cee3d42072c0eb073a4a92058c355021e02242b880bb061a03ac1ce867f016240743c587a710760f447a891230532037c090846121cd02c60e8808906aa043c2b880bb061a03ac33f93bd12720482044c10f01ca03ac1ce817d05ae1e8c1ea80eb021e19fc07282bb005605f483d8121073a4d54794813f077e0a640c080df0c0a4e6c3cf800d042a17dc9de8fdf03a23b3c2be825f0b2a039c0449171121602c20c0c0eb0cfe0aec83d81210b4e06047e88094830311840d9417d821e039415d813f00560efc075839d06aa50640c083cd02fa1b1c3c59364830350642fb8355027e00ac1df8181043a4ef47ef82e7054e097476782330b31060609f80e5021e03ac1ce867f024218349bf883d0ef23c9c0e8817e82fb074414c817d02ff1dcc038417d843a117410090f8804f0b1c0134157830a34aa0a6c3750151051e35381f282830dd42e5413f82fe03aa09ec37515890036006809481ff1abc07f41378936254a095c1fb03ee364c1268d788093012417c41278d72084a091c7fb250a116a075c0eb00570d6c091802b0a721c3429d89890256000c08781210396094c0d180bb0ee61a1406f41238c26048c2fa8f8f06b61a1c184412382460496386835a824714e409580b3015e048c0c8812701be0494096c53b0005049e191800a824b12cc2c884970b2a1f243f6832d02021a1c0e64123832213e40cf80b301ca02bc30981230a76002c00180bd0a2a144c25981a5012215142f387ed0fce3cd42e38ebf1f3e117c090809d012a0f840dd813d055e135a091c687001503b634481e4800703b41ad868b0006094c4e489dd015e04941ba830d122e20cc3d683d3071e0e742318a1681db000c09283750a7e00ac0768a13024a0dd45068003015e094c09140ed8056118c38682091f41000e093800301d9048e4e48e7d028e206c5088719206a39fc4fe40038246285c0198123142e04944f689dd072204b44e4800309c104b63438125017a2844335812c825f0444249412da60a2684088826e824f048c29c8a16824727b409280af0ca205547c789fd0daa277208fc005037902fe213841f0f7502e62d781cc815b197c847404f800a1a2c00b9218807f17ac29282ce804304c41298058801b013c0578375007e00344cc830d032201646d08fa1004206f2006c9af030200fc1ba8529015a26741608b731356072c1ba84830d12268c4d48f7f158a20e40068719235622044cf404f817e013c1ba8191004604c441285390a761bec37e86f70a360f8c37280b8817f0dd404f80591f421c34028409f8056094a027c11f06ea013c09883bb0245013e08f83750a7602bc520839f0a7229f43978191005600fc53c804f017e2a240a68619025e027c1048d2a824729040578191073e36ca08fc375015e064401f85390736047c01583b904a601646d9411f94fa048c534813108923d7c69540a980b23e82017c02f0151046e153861712fa1a9c93f410382524ac465c40d3800620e41b1915b1f823a3a065c46306b502e606986f708c602e412980508173034c37b8463015e040c05c810f020205040728315072213f406590ef1cfa1a8c33380bb0b2a024492990d703fe0c14a0c81368197043c15d83911036206474887870fea0c0c04a81d1277a04840d789068173118c08180af01e6034c231810301da1bdc057835d0196279c05c866b00a228b408885f1206a11c450382150a4a4a8488340b993ce0e441ae85bd260a4f9c5f289ab0f8a046c1428fdf0172281a08dc9e7137e1c749518a33145a168c0ed40cb8206032c05741038256277c50e89ef04360e44332835d13724c149f389a30f4a206c23089b481e703dc4fb40cb89b6032a076ca13024a277450684db13d9019e16282c300ce0f6c0c640d38e0e0286343835a811b04fc447402b80561a1c1ba811e805700ac07686870386023434780af0246064418a839b039e472c69d86f91a5900ae07981030142046c015808d0d0e) (ReplayFast.packedGroup 6 0x14440e58199068a0f2201dc2210bee10a2019c0110e1a17dc110842900220884019868b02ba057c22283c50a3613dc27a813280670044345870d0bee0884906802500d202e40a38159260e46da016c33b067e0dfc2fb8011044203540fa802d0bae00cc1e0903a80670a9c08c93bd00de3c62008c01100a100b611083ab04de028a008c22106fe3c4c008806100664e0495481b903ea00ec93f802d0292160c9dd403b84420dfc0674033854e00b6110837f1e260a4c1e1401183220dfc023400f83220044045800f030e00cc0168ef1079100ce008808b001e061c00180330a7640ac0168db319960a740ab403982e6200a019c08b030e02aa016c51b00062344018803903ea00ae8e78d2a801f022c0c3800f077d0046045801080471ab41c24015812612949224011802206440c38003002a1b9414e816f02ca35740c181f51995005637e83be8023061c7d0400f8dfa3e82006c1950151001e0b681b103d609640ef4003800e0144015837500061c347d08007011600ac001846306ea1c347d086870411000e0078003002200ac057839d000e0dd4294800d002a008c4e8868901da07344e384f9007d008e0078003073a00ac057800706ea2bcc09e8839139e1c648d58fc5138d0056003802b0b4e16bc4e8813d139d00361ba911b2191000e01989d9001e00342f8900d23560fb41f0802b015e0dd44ed85eb1f8a149441788271e6a39d49e9801500060b1c1648086801b003c02180230a1600ac1ba87c1104e39d400a865f10621c6c4179009000e27140578295039a276c2ca8ebd21fe000c136800c804700ac1ba80430f82209c73a8007001e277c33e8f3720621bbc9b3860500060e3c4d989e501da09b422580d9044e16640c889db00ae053402c83c51b69005624189df1e6e181401e400f93d600ac00389d70cda0dd4186800f14621f04416878122ce04140d4802b28260e3c9618fdf03ea0462007c00713ae0c3415a802b0cda02bc1ba800f235606a450582d50f0a3fda003c007002a00ac019802313ee27ec82989d8802b00cc011800713f6004600888271cea00cc96589d8802300ac057803306ea1f047e289f32356029a003c023000e00cc0158613015e00b44fb870d08c61a1c1dd8011014e17d407a8014805b00b4015825710661eb4015802300660dd44ec80cb062a1272016c023006600ac2f285eb0bda27cc0538e9b0019008e003802b004600ec22280af032220942948015026a00942fa8ead0676105c31583248047027c0158375000e067c0c880af104a0dfc006913510621d3c7d382c1026a120c09a81cb24321aa4849400780560dd4011800705820114241811e800f00b40278135004600ac285868b0d2a064426c82cd06ea0efc0e980ab00a6371c098802909360c1420a87330462368c6838d790c46140c088812b000d013e092802d804600ac1ba8fa1005a0bac16d80fc805b0efc0e99072804700ac1ba8191005a013c098802301561c34015802d006627bc07980ae809f00cc01689ef015e00ac02789d900b627dc33280a480b71c3423183a70775013e019802d13de02bc291802b13f603dc4fb852f0bf2029c4ec81d313e617ac43e402d832202bc01583750582027c02792df06fe42540af8fa1037a017c06e83c3005a33bc0a8404f8322002c01583750a46003489a88310e9e0b04027852f002e0254505404f80560dd42919135104e39d47d992cb007b072c34489e4806700ac1ba832b007a00cc0278391011606443944033809e0e44015803327ce1e941ba90af007a43c44eb404f807a0cac01589c5009e074c06989ea809f00f4195802b06ea014438681c6807b00cc027800d005600f42fe909f038a435c1f0859500b64f9c40d929300da01c4440406d9d36022202dc02b009e003401e8e9b13b617ac86b80330656016c0e989eb0282168c4f2405b809e003401e802b1d36276c44088310e9e1c6c4138ec5105e3cd42f5806c807b00f4021805b00560dd43e088310e9e1c6c4138ec5105e3cd42f2804f001a01b60158375015e14a4036815525fe05e44d981130506276c09693d309660f84791854c80db00ac1ba8f8f0a76276c48a800280b700ac1ba87c1104e3b1473a8f2d13d500f6019804f001a0cac0158375215e00f41df806d101e28e49518091138500f6015803d0d1e1a1c02d8a2d09b6286a02dc02b06ea1f044179009009e003419580cb0df2040c1dd403d805600cc9f387e90f4a0aec1c8804f06ea02bc0c8852907aa0f4c0d0928f20ce0a641858311062605547c785390a760f8c001805b122a151c2a4803d140602fc25a82a280db00ac1ba8043215e28c2019c02b0cda19ac027800d006601b404089c500a2273c8d589c70daa02ba040c02b009e0034019806d0ca6193c1ba832b03a63f8c9c288270da608f41df86650cd6020451689bd01231184137811b0221020674d819e806700ac336866b0066014405e89ce806700ac332866b009e00340408a2d0d0e0444137832b0065020601586651d36020444080898bf2281a040d0d70b2a427c1f081c50bfa00ac332865306ea20bc4138fc71d8a241c04085390a76000c0388225140e20ac3c48a0480e30dd44138ec51f7e17042958070810326cc4f3861f0d0e04ba038c8330f5a209c762882f1e6a0e447df82150b92119404e8fad04bd)))) (q (q (ReplayFast.packedGroup 5 0xd3c37e83570092065420380030f6e44ac08a91c90ea9005e00485d30bb2064401c801702de011418b40178072016401c819106b60024028870d026208ac160804f00a6005c0d840538bb2174c1e382391165014601c85d900a20f1c03c4051832200247e140398322177c2ec846b04de00e4123800d00120ef402a92e88073177c2ec846b001e06441ad800902da05bc12182450272035c18e803901b5013e35a85af087d00e635a927e8013013c0c8800b00121c342648051077e101c1e182270a32009402e846b260e00e484740518322002c00490db00a2000c0ec870d0d161a9c29f861509420f9c93f88b3029e050c03d4051809e0644005800900a2009400190db03b2132412986c10c7a07d424d813700f501460c890db00060764027800b0012132400781450cbe042411f903f00e64c1c81082d9067a017200ac8b7000500260c890db000622dc027819100160034029805709920054004853f05021a2c02886be8013013c0c8800b00a6015c007800904da174c217865f00b20d4202bc04f0322002c006805300ae0f0c14584c9023a398c36180190a7d015e16f82e90535014e00190db08e9014601280ff0c95013e0289145009d01460069219001a013c86d800b0a16133c0d583db00d6142c34590db000607d424181e303b205241df903f004e10ec360404f801a148490c8451089e0644432800b02c6120c013800e809b02dc03982dc8097052c074868b0d62020a022c52f02d900e602c8017026100ae01580391145010e7d08047032900fe28d8016802317dc10e8129054e25f4234810d27760efc0668010807b0f2c11a4035807a013401f8802803300642da81ba805301fc95f400d8142003405e835a801b06440058029001e00d4386846302b6018c28c82a9001900d6014800f0322002c0cb84628053044401480350a42010c264804e8087094c0e582c30322002c38686bd00b609cc01082f6806b064401481cb058a04441298035023a3db42e182bd00161c3435e8117060210f407d4035806a146c26b4029806a072c01482df09ae135428d81910c2614e40b7809901ae012c325870d001500d60e582c30222094c02180570a72011429084cd098e000c02780290322002c0b780c3004a166401a819b01e207d4309805b078e0ffc1dd404f81f20d6a022c1cb0086094c46d81250396010c022801f07ea3dbc67e800a808b072c162825302c1010e033809706c900fe27c81130ead00f6a0b8dc68077234c0e5403384420f040198011067e1c34241853e8067147c0088033021601f4110805d08d60e4c203834a806700440c8870d00661aa435b803b0a1e) (ReplayFast.packedGroup 4 0x1400b801b0ace412c361851f06820c0401b401b8006001400c8059005a04ea00cc003109600c40fa802a802f0054103800523c23bc4731853f010609b402c401580220014023834121120b04001800b0a3e057c241808d000a10a42fa92bf0b9a14fc0059285095206743ba922505da0054011818f0c96038c0d340158d8607b400c817a8023146c002400983a604c404d400780220f0a002c191000a001c96f800b002a1c342fb801700120efc0e9842902ce1a2c285801a800f002c00a870d000a17dc00b800f08521a2c28580070786019400dc1cd0a320172003c00f00160054002826f0c2e0024228844f0a32009c00383cf03650056005800d003600142fb801708520f0c285868b08b2005200dc0050012185c1d3800712f9001600e80050036002402c8131032206c4006803e803b006c00b814f080e001409883c7022a03c4037807500ee01641608009008a02d400f801d07ea072426a82f30d6e00e2022c4450192070201cc1270c950016002801b8012012400b8045225617d491b808f08e2006c85187b7000600e486c80850382074c56f40458f6e000c00b803921b2002400580850eaa01140264039802e0024007834f0072013c52280ef080e0452027c009009100e60048039009306440b74039801e005c1a882c92306)) (q (ReplayFast.packedGroup 3 0x8446f4017800a49ec31b824a8003000c0038135002a000486d80050066147c00880170682016491282ed078a017420a8253085214fc35485f50c6e4afc091863f03123c3c788839f0952006a000c00302e2000200dc4c30c7e1cd4020802f007a0a8a00bc0050096005c32f8349082201743604017802e017c0f84015800e04d4002833b068a101c00a81070a36075c025862f002e017c0c58082802f00148f08483010500562038005000e00cc00d4007802a001c00b401b800a0e3c28d802902d5005e00280150676010a00ac011002a081c00280170036159c7b0904b00e60fac00e884b212a496a00ec015040e) (q (ReplayFast.packedGroup 2 0x32242fb800701c1000e00080050016146c00181d3006238340988247007617dc003c68b0851000e1df8001800a001c09a80010022000c28f802503ea005c41b816a8007001400a8007026a0044000801b00320d041aa80330006004c95f80350bea142c214401b800e0044000800500663d847af84f300e6) (ReplayFast.packedGroup 0 0xd032200041df8001000a000c15e8777001e002c28d81d30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31749 : (runProg 6 (evenMask 217) (s31749,get4 s31749 0) p31749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h79 h91 h96 h106 h109 h111 h112 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s31749 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3792,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R Z4995 u79 79) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,(R Z6294 u16 16),Z1790,Z1790⟩,⟨(R u117 Z2788 117),(R Z7511 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z175,Z4136,Z175,Z175⟩,⟨Z1163,Z5160,Z1163,Z1163⟩,⟨Z1973,(R Z6780 u16 16),Z1973,Z1973⟩,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z392 1),(R Z4360 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z5417,Z1358,Z1358⟩,⟨(R Z2264 u42 42),(R Z7070 u16 16),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3255⟩,⟨⟨Z717,Z4692,Z717,Z717⟩,⟨Z1533,(R Z5673 u112 112),Z1533,Z1533⟩,⟨Z2647,(R Z7413 u16 16),Z2647,Z2647⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R Z5028 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),Z6362,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2848 117),Z7588,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z243 14),Z4188,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u32 Z1196 32),Z5207,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u111 Z2012 111),Z6809,(R u111 Z2012 111),(R u111 Z2012 111)⟩,Z3076⟩,⟨⟨Z493,Z4412,Z493,Z493⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5474 u91 91) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7173 u16 16),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3351⟩,⟨⟨(R u65 Z849 65),(R Z4910 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1562 32),(R Z5799 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2692 u56 56),(R Z7434 u16 16),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,(R Z5066 u112 112),Z1104,Z1104⟩,⟨(R u117 Z1900 117),Z6470,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2905 120),(R Z7696 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z302,Z4252,Z302,Z302⟩,⟨(R u121 Z1268 121),(R Z5297 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2068 120),(R Z6916 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u68 Z574 68),Z4510,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,(R Z5508 u91 91),Z1481,Z1481⟩,⟨Z2465,Z7220,Z2465,Z2465⟩,Z3418⟩,⟨⟨Z901,(R Z4935 u79 79),Z901,Z901⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5852 u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2725 53),(R Z7453 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4096 u79 79) u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1126,(R Z5099 u91 91),Z1126,Z1126⟩,⟨Z1947,(R Z6626 u64 64),Z1947,Z1947⟩,⟨(R u121 Z2943 121),(R Z7793 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4306,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1319,Z5339,Z1319,Z1319⟩,⟨(R Z2214 u47 47),Z6972,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4618,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u14 Z1506 14),Z5556,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2581,(R Z7300 u16 16),Z2581,Z2581⟩,Z3501⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4959 u79 79) u91 91) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1712,(R Z6110 u16 16),Z1712,Z1712⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7474 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z5000 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1813,(R Z6310 u16 16),Z1813,Z1813⟩,⟨(R u53 Z2819 53),Z7522,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4154,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1172,(R Z5173 u112 112),Z1172,Z1172⟩,⟨Z1977,(R Z6784 u16 16),Z1977,Z1977⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z421 65),(R Z4368 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R (R Z5424 u91 91) u112 112),Z1367,Z1367⟩,⟨(R u106 Z2270 106),(R Z7075 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3291⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4706,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5678,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2659,(R Z7419 u16 16),Z2659,Z2659⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u117 Z1065 117),(R (R Z5040 u79 79) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R Z6398 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2893 120),(R Z7611 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z257,Z4206,Z257,Z257⟩,⟨(R u120 Z1215 120),(R (R Z5215 u91 91) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u111 Z2021 111),Z6835,(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3084⟩,⟨⟨Z517,Z4420,Z517,Z517⟩,⟨(R Z1446 u96 96),(R Z5479 u91 91),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u14 Z2364 14),(R Z7191 u16 16),(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3357⟩,⟨⟨Z864,(R Z4916 u79 79),Z864,Z864⟩,⟨Z1566,Z5805,Z1566,Z1566⟩,⟨(R u120 Z2698 120),(R Z7438 u16 16),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4052 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,Z5074,Z1113,Z1113⟩,⟨(R u117 Z1909 117),Z6494,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2909 120),Z7719,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z311,Z4266,Z311,Z311⟩,⟨(R u121 Z1280 121),(R Z5313 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2175 106),(R Z6935 u16 16),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z583 68),(R Z4528 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1490,Z5526,Z1490,Z1490⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),Z7248,(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,Z3430⟩,⟨⟨Z913,(R Z4941 u79 79),Z913,Z913⟩,⟨(R u32 Z1608 32),Z5867,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2735 53),(R Z7457 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4104 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,(R Z5108 u112 112),Z1134,Z1134⟩,⟨Z1954,Z6666,Z1954,Z1954⟩,⟨(R u57 Z2950 57),(R Z7832 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4314 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,Z5362,Z1326,Z1326⟩,⟨(R u111 Z2222 111),Z6992,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3211⟩,⟨⟨(R u14 Z660 14),(R Z4656 u112 112),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u14 Z1510 14),(R Z5569 u112 112),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2602,(R Z7305 u16 16),Z2602,Z2602⟩,Z3527⟩,⟨⟨(R Z969 u91 91),(R (R Z4964 u79 79) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u106 Z1743 106),(R Z6166 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2760 53),(R Z7479 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z5006 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1817,(R Z6326 u16 16),Z1817,Z1817⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7567,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z212 65),Z4167,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,Z5178,Z1178,Z1178⟩,⟨(R Z2001 u47 47),(R Z6788 u16 16),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z436 u105 105),Z4380,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u32 Z1399 32),(R Z5429 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2278,(R Z7080 u16 16),Z2278,Z2278⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z4726,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1554 32),(R Z5692 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2663,(R Z7424 u16 16),Z2663,Z2663⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R Z5046 u79 79),Z1076,Z1076⟩,⟨(R u68 Z1857 68),Z6414,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2897 120),(R Z7642 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4228 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1229 u96 96),(R Z5251 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2030,Z6858,Z2030,Z2030⟩,Z3088⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4488 u112 112),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1470,(R (R Z5493 u91 91) u112 112),Z1470,Z1470⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z7195 u16 16),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3375⟩,⟨⟨Z887,(R Z4921 u79 79),Z887,Z887⟩,⟨Z1570,Z5814,Z1570,Z1570⟩,⟨(R u120 Z2704 120),(R (R Z7443 u16 16) u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4062 u79 79) u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1117,Z5087,Z1117,Z1117⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6534,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2917 57),Z7734,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4278,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1302,(R Z5321 u91 91),Z1302,Z1302⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z6940 u16 16),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u68 Z590 68),Z4544,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1498 u125 125),Z5531,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7279,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3465⟩,⟨⟨Z917,(R Z4947 u79 79),Z917,Z917⟩,⟨(R (R u32 Z1628 32) u64 64),Z6002,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2740 117),(R Z7463 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4114 u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,Z5114,Z1151,Z1151⟩,⟨Z1963,(R Z6710 u64 64),Z1963,Z1963⟩,Z2999⟩,⟨⟨(R u68 Z372 68),(R Z4328 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1337 u122 122),(R Z5398 u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u111 Z2233 111),Z7023,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u14 Z670 14),(R Z4668 u112 112),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5576,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2609,(R Z7398 u16 16),Z2609,Z2609⟩,Z3534⟩,⟨⟨(R u4 Z978 4),(R (R Z4972 u79 79) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1750,Z6194,Z1750,Z1750⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7485 u16 16) u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R Z5022 u79 79) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R (R Z6346 u16 16) u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2843 117),Z7579,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4178,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z5186,Z1182,Z1182⟩,⟨Z2007,Z6795,Z2007,Z2007⟩,Z3072⟩,⟨⟨(R u106 Z470 106),Z4398,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1418,(R Z5448 u91 91),Z1418,Z1418⟩,⟨(R u111 (R u109 Z2323 109) 111),Z7128,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3331⟩,⟨⟨(R u1 Z814 1),(R Z4905 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1558 32),Z5707,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2680,(R Z7429 u16 16),Z2680,Z2680⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z5055 u79 79),Z1098,Z1098⟩,⟨(R u68 Z1863 68),(R Z6446 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2901 120),(R Z7684 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z281,Z4242,Z281,Z281⟩,⟨(R u57 Z1245 57),Z5282,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2053 u56 56),(R Z6900 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3098⟩,⟨⟨(R u4 Z555 4),Z4502,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1475,(R Z5500 u91 91),Z1475,Z1475⟩,⟨(R u111 (R u109 Z2439 109) 111),(R Z7200 u16 16),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3386⟩,⟨⟨Z892,(R Z4928 u79 79),Z892,Z892⟩,⟨Z1594,(R Z5844 u112 112),Z1594,Z1594⟩,⟨Z2716,(R Z7447 u16 16),Z2716,Z2716⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4076 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1122,(R Z5093 u91 91),Z1122,Z1122⟩,⟨Z1937,(R Z6566 u64 64),Z1937,Z1937⟩,⟨(R u57 Z2928 57),(R Z7740 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,Z4301,Z334,Z334⟩,⟨Z1313,(R Z5333 u112 112),Z1313,Z1313⟩,⟨Z2189,(R (R Z6945 u16 16) u64 64),Z2189,Z2189⟩,Z3199⟩,⟨⟨(R u14 Z602 14),Z4552,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u32 Z1502 32),Z5539,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7295 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3491⟩,⟨⟨Z940,(R (R Z4952 u79 79) u91 91),Z940,Z940⟩,⟨(R u1 Z1663 1),Z6054,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2745 117),(R Z7469 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4122,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1157,(R Z5141 u112 112),Z1157,Z1157⟩,⟨Z1969,(R Z6733 u16 16),Z1969,Z1969⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z379 68),(R Z4346 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1343,Z5407,Z1343,Z1343⟩,⟨Z2242,Z7044,Z2242,Z2242⟩,Z3244⟩,⟨⟨(R (R u14 Z675 14) u16 16),Z4682,(R (R u14 Z675 14) u16 16),(R (R u14 Z675 14) u16 16)⟩,⟨Z1518,Z5584,Z1518,Z1518⟩,⟨Z2623,(R Z7402 u16 16),Z2623,Z2623⟩,Z3540⟩,⟨⟨(R u4 Z986 4),(R Z4977 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R Z6234 u16 16),Z1782,Z1782⟩,⟨(R u117 Z2784 117),(R Z7500 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3794,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R Z4996 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,(R Z6298 u16 16),Z1799,Z1799⟩,⟨(R u117 Z2789 117),Z7515,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4142,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1164,Z5163,Z1164,Z1164⟩,⟨Z1974,(R Z6781 u16 16),Z1974,Z1974⟩,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z398 1),(R Z4362 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,(R Z5419 u91 91),Z1363,Z1363⟩,⟨(R Z2266 u42 42),(R Z7071 u16 16),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u111 Z3256 111)⟩,⟨⟨Z719,Z4698,Z719,Z719⟩,⟨Z1535,Z5674,Z1535,Z1535⟩,⟨Z2648,(R Z7414 u16 16),Z2648,Z2648⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),(R (R Z5036 u79 79) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),Z6370,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2890 120),Z7592,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z244,Z4190,Z244,Z244⟩,⟨(R Z1205 u56 56),(R Z5208 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u111 Z2014 111),Z6818,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R Z3077 u64 64)⟩,⟨⟨Z512,Z4414,Z512,Z512⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5475 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2348,(R Z7188 u16 16),Z2348,Z2348⟩,Z3352⟩,⟨⟨(R u65 Z851 65),(R Z4912 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1563 32),(R Z5800 u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u120 Z2693 120),(R Z7435 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3963,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,Z5067,Z1105,Z1105⟩,⟨(R u117 Z1903 117),Z6474,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2906 120),Z7701,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z303,(R Z4254 u91 91),Z303,Z303⟩,⟨(R u121 Z1270 121),Z5302,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2072 120),(R Z6917 u16 16),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3104 u122 122)⟩,⟨⟨(R u68 Z577 68),Z4512,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1484,Z5521,Z1484,Z1484⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7226 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3422⟩,⟨⟨Z903,(R Z4936 u79 79),Z903,Z903⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5856,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2728 53),(R Z7454 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4097 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1127,(R Z5100 u91 91),Z1127,Z1127⟩,⟨Z1948,Z6646,Z1948,Z1948⟩,⟨(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R Z7796 u64 64),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u4 Z347 4),Z4309,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1320,Z5354,Z1320,Z1320⟩,⟨(R Z2215 u47 47),Z6976,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u14 Z657 14),(R Z4650 u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1507,Z5557,Z1507,Z1507⟩,⟨Z2582,(R Z7301 u16 16),Z2582,Z2582⟩,Z3503⟩,⟨⟨Z966,(R (R Z4960 u79 79) u91 91),Z966,Z966⟩,⟨Z1715,Z6122,Z1715,Z1715⟩,⟨Z2753,(R Z7475 u16 16),Z2753,Z2753⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z5001 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1814,(R Z6314 u16 16),Z1814,Z1814⟩,⟨(R u53 Z2820 53),(R Z7530 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4164 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,(R Z5175 u112 112),Z1175,Z1175⟩,⟨Z1984,(R Z6785 u16 16),Z1984,Z1984⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z424 65),Z4374,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5425 u91 91),Z1394,Z1394⟩,⟨(R u106 Z2271 106),(R Z7076 u16 16),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u120 Z3292 120)⟩,⟨⟨(R (R Z730 u16 16) u47 47),Z4708,(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5679,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2660,(R Z7421 u16 16),Z2660,Z2660⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5041 u79 79) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),Z6402,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2894 120),Z7619,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z264,Z4210,Z264,Z264⟩,⟨(R u120 Z1218 120),(R Z5221 u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2022,(R Z6838 u64 64),Z2022,Z2022⟩,Z3085⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4472,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1447,(R (R Z5488 u91 91) u112 112),Z1447,Z1447⟩,⟨(R u14 Z2368 14),(R Z7192 u16 16),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3359⟩,⟨⟨Z879,(R Z4918 u79 79),Z879,Z879⟩,⟨Z1567,Z5808,Z1567,Z1567⟩,⟨(R u120 Z2699 120),(R Z7439 u16 16),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3618⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4054 u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1114,Z5076,Z1114,Z1114⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6498,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u120 Z2910 120),(R Z7726 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z317,Z4268,Z317,Z317⟩,⟨(R Z1282 u91 91),(R Z5316 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2177 106),(R Z6936 u16 16),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3158⟩,⟨⟨(R u68 Z586 68),Z4530,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u125 125),Z5527,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z7252,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,Z3441⟩,⟨⟨Z914,(R Z4943 u79 79),Z914,Z914⟩,⟨(R u32 Z1611 32),Z5868,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2736 53),(R Z7459 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4110 u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,Z5109,Z1135,Z1135⟩,⟨Z1957,Z6682,Z1957,Z1957⟩,⟨(R u57 Z2951 57),(R Z7839 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4316 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,Z5370,Z1328,Z1328⟩,⟨Z2223,Z6996,Z2223,Z2223⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u14 Z661 14),(R Z4662 u112 112),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u32 Z1511 32),(R Z5570 u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2605,(R (R Z7306 u16 16) u64 64),Z2605,Z2605⟩,Z3528⟩,⟨⟨Z970,(R (R Z4965 u79 79) u91 91),Z970,Z970⟩,⟨Z1744,(R Z6174 u16 16),Z1744,Z1744⟩,⟨(R u53 Z2761 53),(R Z7481 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R Z5009 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,(R Z6330 u16 16),Z1818,Z1818⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7568,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4168,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,Z5180,Z1179,Z1179⟩,⟨(R Z2003 u47 47),(R Z6789 u16 16),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R Z3050 u91 91)⟩,⟨⟨Z440,Z4386,Z440,Z440⟩,⟨(R u32 Z1400 32),(R Z5430 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u106 Z2282 106),(R (R Z7081 u16 16) u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3317⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z4730,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1555 32),Z5697,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2665,(R Z7425 u16 16),Z2665,Z2665⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R Z5048 u79 79),Z1087,Z1087⟩,⟨(R u68 Z1859 68),Z6418,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2898 120),Z7643,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z277,Z4230,Z277,Z277⟩,⟨Z1235,Z5257,Z1235,Z1235⟩,⟨Z2032,(R Z6883 u64 64),Z2032,Z2032⟩,Z3095⟩,⟨⟨Z546,Z4490,Z546,Z546⟩,⟨Z1471,(R Z5496 u91 91),Z1471,Z1471⟩,⟨(R u109 Z2382 109),(R Z7196 u16 16),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3380⟩,⟨⟨Z888,(R (R Z4922 u79 79) u91 91),Z888,Z888⟩,⟨Z1571,(R Z5838 u112 112),Z1571,Z1571⟩,⟨Z2706,(R Z7444 u16 16),Z2706,Z2706⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4064 u79 79) u91 91),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1118,(R Z5088 u91 91),Z1118,Z1118⟩,⟨Z1924,Z6538,Z1924,Z1924⟩,⟨(R u57 Z2918 57),Z7735,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z330,(R Z4288 u112 112),Z330,Z330⟩,⟨Z1305,(R Z5324 u91 91),Z1305,Z1305⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R Z6941 u16 16),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u68 Z592 68),Z4546,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1499 u125 125),Z5533,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3467⟩,⟨⟨Z924,(R Z4949 u79 79),Z924,Z924⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z6022,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u117 Z2741 117),(R Z7464 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4116 u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1153,Z5129,Z1153,Z1153⟩,⟨Z1965,(R Z6716 u16 16),Z1965,Z1965⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z373 68),(R Z4334 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1338 u122 122),(R Z5400 u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u111 Z2234 111),(R Z7030 u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u14 Z671 14),(R Z4672 u112 112),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u32 Z1515 32),Z5578,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2610 u122 122),(R Z7399 u16 16),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3536⟩,⟨⟨(R u4 Z980 4),(R Z4973 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z1755 106),Z6198,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7488 u16 16) u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R Z5023 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),Z6350,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2844 117),Z7580,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z225,Z4180,Z225,Z225⟩,⟨(R u32 Z1184 32),Z5191,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2008 111),Z6796,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u106 Z476 106),Z4400,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1435,(R Z5453 u91 91),Z1435,Z1435⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z7136 u64 64),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3337⟩,⟨⟨(R u65 Z840 65),(R (R Z4906 u79 79) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1559 32),(R Z5735 u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2681,(R Z7430 u16 16),Z2681,Z2681⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R Z5056 u79 79),Z1100,Z1100⟩,⟨(R u68 Z1864 68),Z6450,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2902 120),(R Z7687 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z291,Z4246,Z291,Z291⟩,⟨(R u57 Z1248 57),Z5283,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2059 120),(R Z6902 u16 16),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R Z3099 u122 122)⟩,⟨⟨(R u4 Z560 4),Z4504,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,(R Z5502 u91 91),Z1476,Z1476⟩,⟨(R u111 (R u109 Z2441 109) 111),(R (R Z7201 u16 16) u64 64),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3413⟩,⟨⟨Z895,(R (R Z4930 u79 79) u112 112),Z895,Z895⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5846 u112 112),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2721 53),(R Z7448 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4080 u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,(R (R Z5095 u91 91) u112 112),Z1123,Z1123⟩,⟨Z1939,Z6594,Z1939,Z1939⟩,⟨(R u57 Z2929 57),(R Z7762 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4302,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1315,Z5335,Z1315,Z1315⟩,⟨Z2193,(R Z6958 u64 64),Z2193,Z2193⟩,Z3200⟩,⟨⟨(R Z625 u45 45),Z4598,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5540,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2560,(R Z7296 u16 16),Z2560,Z2560⟩,Z3495⟩,⟨⟨Z941,(R (R Z4954 u79 79) u91 91),Z941,Z941⟩,⟨(R u65 Z1689 65),Z6058,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2747 117),(R Z7470 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4126,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,Z5142,Z1158,Z1158⟩,⟨Z1970,(R Z6749 u16 16),Z1970,Z1970⟩,(R u57 Z3010 57)⟩,⟨⟨Z384,(R Z4350 u91 91),Z384,Z384⟩,⟨Z1346,Z5409,Z1346,Z1346⟩,⟨Z2247,(R Z7053 u16 16),Z2247,Z2247⟩,(R u111 Z3245 111)⟩,⟨⟨(R (R u14 Z676 14) u16 16),Z4686,(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨(R u14 Z1519 14),Z5585,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2634,(R (R Z7410 u16 16) u64 64),Z2634,Z2634⟩,Z3543⟩,⟨⟨(R u4 Z987 4),(R Z4978 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z6246,Z1787,Z1787⟩,⟨(R u117 Z2785 117),Z7501,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3795,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R Z4997 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1803,(R Z6302 u16 16),Z1803,Z1803⟩,⟨(R u53 Z2817 53),Z7516,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4143,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1165,Z5164,Z1165,Z1165⟩,⟨Z1975,(R Z6782 u16 16),Z1975,Z1975⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z415 65),(R Z4364 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1364,(R Z5420 u91 91),Z1364,Z1364⟩,⟨Z2267,(R Z7072 u16 16),Z2267,Z2267⟩,(R u111 Z3257 111)⟩,⟨⟨Z722,Z4702,Z722,Z722⟩,⟨Z1544,Z5675,Z1544,Z1544⟩,⟨Z2649,(R Z7417 u16 16),Z2649,Z2649⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R Z5037 u79 79) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),Z6374,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2891 120),Z7597,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4194 u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1211,(R Z5210 u91 91),Z1211,Z1211⟩,⟨Z2016,Z6829,Z2016,Z2016⟩,(R Z3078 u64 64)⟩,⟨⟨Z514,Z4416,Z514,Z514⟩,⟨(R Z1444 u91 91),(R Z5476 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2362,(R Z7189 u16 16),Z2362,Z2362⟩,Z3353⟩,⟨⟨(R u65 Z854 65),(R (R Z4914 u79 79) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1564,(R Z5801 u112 112),Z1564,Z1564⟩,⟨Z2694,(R Z7436 u16 16),Z2694,Z2694⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3967,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,Z5072,Z1108,Z1108⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6486,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u120 Z2907 120),(R Z7704 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z306,Z4258,Z306,Z306⟩,⟨(R u121 Z1271 121),Z5311,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2078 u112 112),(R Z6933 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z580 68),Z4520,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,Z5523,Z1485,Z1485⟩,⟨(R (R Z2476 u16 16) u47 47),Z7238,(R (R Z2476 u16 16) u47 47),(R (R Z2476 u16 16) u47 47)⟩,Z3425⟩,⟨⟨Z908,(R (R Z4937 u79 79) u91 91),Z908,Z908⟩,⟨(R (R Z1605 u79 79) u91 91),Z5861,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u53 Z2729 53),(R Z7455 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4098 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,(R Z5101 u91 91),Z1128,Z1128⟩,⟨Z1949,(R Z6650 u64 64),Z1949,Z1949⟩,⟨(R u57 Z2947 57),(R Z7802 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4310,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,Z5357,Z1322,Z1322⟩,⟨(R u111 Z2220 111),(R Z6981 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R Z3208 u125 125)⟩,⟨⟨(R u14 Z658 14),(R Z4652 u112 112),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u14 Z1508 14),(R Z5566 u112 112),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2585,(R Z7302 u16 16),Z2585,Z2585⟩,Z3505⟩,⟨⟨(R Z967 u91 91),(R (R Z4961 u79 79) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1734 u42 42),Z6130,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2758 53),(R Z7477 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z5003 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,(R Z6318 u16 16),Z1815,Z1815⟩,⟨(R u53 Z2821 53),(R Z7538 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4165,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,(R Z5176 u112 112),Z1176,Z1176⟩,⟨Z1990,(R Z6786 u16 16),Z1990,Z1990⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z427 65),Z4376,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1395 32),(R Z5426 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2272 106),(R Z7077 u16 16),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u120 Z3295 120)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4722,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5690 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2661,(R (R Z7422 u16 16) u64 64),Z2661,Z2661⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5044 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),Z6406,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2895 120),(R Z7632 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z270,Z4218,Z270,Z270⟩,⟨(R u120 Z1221 120),Z5234,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u111 Z2023 111),Z6839,(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3086⟩,⟨⟨(R Z543 u91 91),Z4480,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1450,(R (R Z5491 u91 91) u112 112),Z1450,Z1450⟩,⟨(R (R Z2369 u42 42) u45 45),(R Z7193 u16 16),(R (R Z2369 u42 42) u45 45),(R (R Z2369 u42 42) u45 45)⟩,Z3372⟩,⟨⟨Z882,(R Z4919 u79 79),Z882,Z882⟩,⟨Z1568,Z5809,Z1568,Z1568⟩,⟨Z2701,(R Z7440 u16 16),Z2701,Z2701⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4056 u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1115,Z5082,Z1115,Z1115⟩,⟨(R u117 Z1913 117),Z6526,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2911 120),(R Z7729 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z323,Z4270,Z323,Z323⟩,⟨Z1288,(R Z5318 u91 91),Z1288,Z1288⟩,⟨(R u106 Z2180 106),(R Z6937 u16 16),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z587 68),Z4532,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1496 u125 125),Z5529,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7264 u64 64),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3452⟩,⟨⟨Z915,(R (R Z4945 u79 79) u112 112),Z915,Z915⟩,⟨(R u32 Z1617 32),(R Z5970 u16 16),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2737 117),(R (R Z7460 u16 16) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4112 u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,Z5110,Z1137,Z1137⟩,⟨Z1959,(R Z6686 u64 64),Z1959,Z1959⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z367 68),(R Z4322 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1331,Z5387,Z1331,Z1331⟩,⟨Z2224,Z7005,Z2224,Z2224⟩,(R Z3233 u64 64)⟩,⟨⟨(R u14 Z662 14),(R Z4664 u112 112),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5571 u112 112),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R Z2607 u122 122),(R Z7352 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3530⟩,⟨⟨(R u4 Z973 4),(R Z4968 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1746 106),Z6186,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2762 53),(R (R Z7482 u16 16) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5010 u79 79),Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R Z6334 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7576,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4170,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,Z5181,Z1180,Z1180⟩,⟨Z2004,(R Z6791 u16 16),Z2004,Z2004⟩,Z3052⟩,⟨⟨(R Z464 u42 42),Z4388,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1401 32),(R Z5445 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u106 Z2284 106),Z7084,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3319⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4732,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1556 32),Z5701,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2666,(R Z7426 u16 16),Z2666,Z2666⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R Z5049 u79 79),Z1088,Z1088⟩,⟨(R u68 Z1860 68),Z6426,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2899 120),Z7647,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4232,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1239 57),Z5263,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2039,(R Z6886 u16 16),Z2039,Z2039⟩,Z3096⟩,⟨⟨(R u4 Z548 4),Z4492,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,(R Z5497 u91 91),Z1472,Z1472⟩,⟨(R u106 Z2391 106),(R Z7197 u16 16),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3382⟩,⟨⟨Z890,(R Z4923 u79 79),Z890,Z890⟩,⟨Z1572,(R Z5840 u112 112),Z1572,Z1572⟩,⟨(R u120 Z2709 120),(R Z7445 u16 16),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4068 u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1119,(R Z5090 u91 91),Z1119,Z1119⟩,⟨Z1931,Z6542,Z1931,Z1931⟩,⟨(R u57 Z2922 57),Z7736,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4290,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1310,(R Z5326 u91 91),Z1310,Z1310⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z6942 u16 16),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3183⟩,⟨⟨Z599,Z4548,Z599,Z599⟩,⟨Z1500,(R Z5535 u112 112),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7293 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3488⟩,⟨⟨Z935,(R Z4950 u79 79),Z935,Z935⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z6026 u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u117 Z2742 117),(R (R Z7467 u16 16) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4118 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1155,(R Z5131 u112 112),Z1155,Z1155⟩,⟨Z1966,Z6718,Z1966,Z1966⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z4342 u91 91) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1339 u122 122),(R Z5401 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2235,(R Z7036 u64 64),Z2235,Z2235⟩,Z3242⟩,⟨⟨(R u14 Z672 14),Z4674,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5579,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R Z2611 u122 122),(R Z7400 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3538⟩,⟨⟨(R u4 Z982 4),(R Z4974 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1761,Z6206,Z1761,Z1761⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7490,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R Z5026 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),Z6354,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2845 117),Z7586,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z228,Z4182,Z228,Z228⟩,⟨(R u32 Z1190 32),Z5192,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2009,Z6798,Z2009,Z2009⟩,(R Z3074 u64 64)⟩,⟨⟨(R u106 Z482 106),Z4402,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1436,(R Z5458 u91 91),Z1436,Z1436⟩,⟨(R u109 Z2330 109),(R Z7144 u64 64),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3339⟩,⟨⟨(R u65 Z843 65),(R Z4907 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1560 32),(R Z5796 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2689 u56 56),(R Z7432 u16 16),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R Z5058 u91 91),Z1101,Z1101⟩,⟨Z1871,Z6458,Z1871,Z1871⟩,⟨(R u120 Z2903 120),Z7688,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z297,Z4248,Z297,Z297⟩,⟨(R u57 Z1253 57),(R Z5295 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2062 120),Z6907,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R Z3100 u122 122)⟩,⟨⟨(R u4 Z561 4),Z4506,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1478,(R Z5506 u91 91),Z1478,Z1478⟩,⟨(R u111 Z2444 111),Z7204,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3415⟩,⟨⟨Z897,(R Z4931 u79 79),Z897,Z897⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5850 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2722 53),(R Z7449 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4088 u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,(R Z5096 u91 91),Z1124,Z1124⟩,⟨Z1942,(R Z6598 u64 64),Z1942,Z1942⟩,⟨(R u121 Z2936 121),(R Z7768 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4303,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,Z5337,Z1316,Z1316⟩,⟨Z2198,Z6961,Z2198,Z2198⟩,Z3204⟩,⟨⟨(R u109 Z644 109),Z4614,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1504 32),(R Z5552 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2576,(R Z7297 u16 16),Z2576,Z2576⟩,Z3498⟩,⟨⟨Z950,(R (R Z4955 u79 79) u91 91),Z950,Z950⟩,⟨(R u65 Z1698 65),Z6066,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),(R Z7472 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4130 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,(R Z5158 u112 112),Z1160,Z1160⟩,⟨Z1971,(R Z6764 u16 16),Z1971,Z1971⟩,(R u57 Z3011 57)⟩,⟨⟨Z387,(R Z4352 u91 91),Z387,Z387⟩,⟨Z1347,Z5411,Z1347,Z1347⟩,⟨Z2248,(R Z7068 u16 16),Z2248,Z2248⟩,(R u111 Z3247 111)⟩,⟨⟨(R (R u14 Z678 14) u16 16),Z4690,(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨(R u14 Z1520 14),Z5586,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2635,(R Z7411 u16 16),Z2635,Z2635⟩,Z3550⟩,⟨⟨(R u4 Z989 4),(R Z4991 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,Z6250,Z1788,Z1788⟩,⟨(R u117 Z2786 117),Z7502,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3797,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R Z4999 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1808,(R Z6306 u16 16),Z1808,Z1808⟩,⟨(R u53 Z2818 53),(R Z7521 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4146,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1169,(R Z5172 u112 112),Z1169,Z1169⟩,⟨Z1976,(R Z6783 u16 16),Z1976,Z1976⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z418 65),(R Z4366 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1366,(R Z5422 u91 91),Z1366,Z1366⟩,⟨(R Z2268 u42 42),(R Z7073 u16 16),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R Z3259 u125 125)⟩,⟨⟨(R (R Z728 u16 16) u47 47),Z4704,(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5677,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2658,(R Z7418 u16 16),Z2658,Z2658⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R (R Z5039 u79 79) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),Z6394,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2892 120),(R Z7604 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z251,Z4198,Z251,Z251⟩,⟨(R u120 Z1212 120),(R Z5213 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u111 Z2018 111),Z6830,(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3083⟩,⟨⟨Z515,Z4418,Z515,Z515⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5478 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u14 Z2363 14),(R Z7190 u16 16),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3355⟩,⟨⟨Z859,(R Z4915 u79 79),Z859,Z859⟩,⟨Z1565,Z5802,Z1565,Z1565⟩,⟨(R u120 Z2697 120),(R Z7437 u16 16),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4050 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R Z5073 u91 91),Z1110,Z1110⟩,⟨(R u117 Z1907 117),(R Z6490 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2908 120),(R Z7711 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z310,Z4260,Z310,Z310⟩,⟨(R u121 Z1279 121),Z5312,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2173 106),(R Z6934 u16 16),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z581 68),(R Z4526 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1487,(R Z5525 u112 112),Z1487,Z1487⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z7247 u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,Z3427⟩,⟨⟨Z911,(R Z4940 u79 79),Z911,Z911⟩,⟨(R u32 Z1607 32),Z5862,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2732 53),(R Z7456 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4100 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,Z5103,Z1129,Z1129⟩,⟨Z1952,Z6654,Z1952,Z1952⟩,⟨(R u57 Z2948 57),(R Z7817 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4311,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,Z5358,Z1325,Z1325⟩,⟨(R u111 Z2221 111),(R Z6991 u64 64),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u14 Z659 14),(R Z4654 u112 112),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1509,(R Z5567 u112 112),Z1509,Z1509⟩,⟨Z2598,(R Z7303 u16 16),Z2598,Z2598⟩,Z3506⟩,⟨⟨(R Z968 u91 91),(R (R Z4963 u79 79) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1738 u42 42),Z6162,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2759 53),(R (R Z7478 u16 16) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R Z5005 u79 79) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1816,(R Z6322 u16 16),Z1816,Z1816⟩,⟨(R u53 Z2822 53),(R Z7566 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4166,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,(R Z5177 u112 112),Z1177,Z1177⟩,⟨(R Z1998 u47 47),(R Z6787 u16 16),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z430 65),Z4378,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,(R Z5428 u91 91),Z1398,Z1398⟩,⟨Z2276,(R Z7078 u16 16),Z2276,Z2276⟩,(R u120 Z3301 120)⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z4724,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1553,(R Z5691 u112 112),Z1553,Z1553⟩,⟨Z2662,(R Z7423 u16 16),Z2662,Z2662⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1070,(R Z5045 u79 79),Z1070,Z1070⟩,⟨(R u68 Z1854 68),Z6410,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2896 120),Z7641,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4225 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u120 Z1224 120),Z5249,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2026,(R Z6855 u64 64),Z2026,Z2026⟩,Z3087⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4486 u112 112),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1469,(R (R Z5492 u91 91) u112 112),Z1469,Z1469⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z7194 u16 16),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3373⟩,⟨⟨Z885,(R Z4920 u79 79),Z885,Z885⟩,⟨Z1569,Z5810,Z1569,Z1569⟩,⟨(R u120 Z2703 120),(R Z7442 u16 16),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4060 u79 79),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1116,Z5086,Z1116,Z1116⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6530 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2914 57),Z7733,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4272,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1299,(R (R Z5320 u91 91) u112 112),Z1299,Z1299⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z6939 u16 16),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z589 68),Z4542,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1497 u125 125),Z5530,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7277 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3456⟩,⟨⟨Z916,(R Z4946 u79 79),Z916,Z916⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5986,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u117 Z2738 117),(R Z7462 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4113 u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,Z5113,Z1146,Z1146⟩,⟨Z1961,Z6694,Z1961,Z1961⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z371 68),(R Z4326 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1336 u122 122),(R Z5397 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u111 Z2232 111),(R Z7021 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u14 Z669 14),(R Z4666 u112 112),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u32 Z1513 32),Z5572,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2608 u122 122),Z7353,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3531⟩,⟨⟨(R u4 Z976 4),(R Z4970 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z1749 106),Z6190,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2763 53),(R Z7484 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R Z5011 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R Z6342 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7578,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4172,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,Z5182,Z1181,Z1181⟩,⟨(R u111 Z2005 111),(R (R Z6792 u16 16) u64 64),(R u111 Z2005 111),(R u111 Z2005 111)⟩,Z3068⟩,⟨⟨Z469,(R Z4396 u112 112),Z469,Z469⟩,⟨(R u32 Z1407 32),(R (R Z5447 u91 91) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2293 u112 112),(R Z7127 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3327⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4904 u79 79),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1557 32),Z5706,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2668,(R Z7428 u16 16),Z2668,Z2668⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z5054 u79 79),Z1093,Z1093⟩,⟨(R u68 Z1862 68),Z6442,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2900 120),(R Z7666 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4234,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5278 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,Z6892,Z2052,Z2052⟩,Z3097⟩,⟨⟨(R u4 Z554 4),Z4496,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,(R Z5498 u91 91),Z1474,Z1474⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z7198 u16 16),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3385⟩,⟨⟨Z891,(R Z4925 u79 79),Z891,Z891⟩,⟨Z1573,(R Z5842 u112 112),Z1573,Z1573⟩,⟨(R u120 Z2710 120),(R Z7446 u16 16),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4074 u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1121,(R Z5091 u91 91),Z1121,Z1121⟩,⟨Z1935,Z6562,Z1935,Z1935⟩,⟨(R u57 Z2927 57),Z7739,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4294,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1311,Z5328,Z1311,Z1311⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z6944 u16 16),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,Z3198⟩,⟨⟨(R u14 Z600 14),Z4550,(R u14 Z600 14),(R u14 Z600 14)⟩,⟨(R u32 Z1501 32),Z5537,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7294 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3489⟩,⟨⟨Z938,(R Z4951 u79 79),Z938,Z938⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z6042 u16 16),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u117 Z2744 117),(R Z7468 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4120 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1156,Z5132,Z1156,Z1156⟩,⟨Z1968,Z6722,Z1968,Z1968⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z4344 u91 91) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1340 u122 122),(R Z5402 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2239 u105 105),(R Z7038 u16 16),(R Z2239 u105 105),(R Z2239 u105 105)⟩,(R u111 Z3243 111)⟩,⟨⟨(R (R u14 Z673 14) u16 16),Z4676,(R (R u14 Z673 14) u16 16),(R (R u14 Z673 14) u16 16)⟩,⟨(R u14 Z1517 14),Z5580,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2613,(R Z7401 u16 16),Z2613,Z2613⟩,Z3539⟩,⟨⟨(R u4 Z984 4),(R Z4976 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R Z6230 u64 64),Z1765,Z1765⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7492,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z5027 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),Z6358,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2847 117),(R Z7587 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z242 14),Z4186,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u32 Z1193 32),(R Z5193 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2010,Z6801,Z2010,Z2010⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z487 u78 78),Z4410,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5461 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z7172 u64 64),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3341⟩,⟨⟨(R u65 Z845 65),(R Z4909 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1561 32),(R Z5797 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2690,(R (R Z7433 u16 16) u64 64),Z2690,Z2690⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,Z5064,Z1103,Z1103⟩,⟨(R u53 Z1874 53),Z6466,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2904 120),Z7692,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z301,Z4250,Z301,Z301⟩,⟨(R u57 Z1254 57),(R Z5296 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2066 120),Z6910,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R Z3101 u122 122)⟩,⟨⟨(R u4 Z566 4),Z4508,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R Z5507 u91 91),Z1479,Z1479⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u112 112),Z7217,(R (R u111 (R Z2452 u79 79) 111) u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112)⟩,Z3417⟩,⟨⟨Z899,(R Z4934 u79 79),Z899,Z899⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5851 u112 112),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2723 53),(R (R Z7452 u16 16) u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4094 u79 79) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R Z5097 u91 91),Z1125,Z1125⟩,⟨Z1945,Z6602,Z1945,Z1945⟩,⟨(R u121 Z2938 121),(R Z7775 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4304,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,Z5338,Z1317,Z1317⟩,⟨(R Z2210 u47 47),(R Z6970 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u109 Z645 109),Z4616,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1505,Z5554,Z1505,Z1505⟩,⟨Z2579,(R Z7298 u16 16),Z2579,Z2579⟩,Z3500⟩,⟨⟨Z956,(R (R Z4957 u79 79) u91 91),Z956,Z956⟩,⟨(R Z1706 u105 105),(R Z6098 u64 64),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u117 Z2751 117),(R (R Z7473 u16 16) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4134,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,Z5159,Z1161,Z1161⟩,⟨Z1972,(R Z6779 u16 16),Z1972,Z1972⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z389 1),(R Z4358 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,Z5416,Z1349,Z1349⟩,⟨Z2249,(R Z7069 u16 16),Z2249,Z2249⟩,(R u111 Z3254 111)⟩,⟨⟨Z716,Z4691,Z716,Z716⟩,⟨Z1531,Z5660,Z1531,Z1531⟩,⟨Z2639,(R Z7412 u16 16),Z2639,Z2639⟩,Z3563⟩,⟨⟨(R u4 Z990 4),(R Z4993 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z6286,Z1789,Z1789⟩,⟨(R u117 Z2787 117),Z7503,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31749 ok31749)
