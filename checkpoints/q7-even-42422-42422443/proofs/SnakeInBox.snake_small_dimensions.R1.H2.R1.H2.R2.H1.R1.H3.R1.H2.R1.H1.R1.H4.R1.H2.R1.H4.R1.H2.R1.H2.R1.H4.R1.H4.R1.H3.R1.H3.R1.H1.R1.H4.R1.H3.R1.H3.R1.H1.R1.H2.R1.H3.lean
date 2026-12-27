import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s32910 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 972862187813453850) (lf 155653)) (node (lf 12148121765) (lf 126450683035653) (lf 12148121765) (lf 12148121765)) (node (lf 13758963909) (lf 1008901981559586862) (lf 13758963909) (lf 13758963909)) (node (lf 843875) (lf 999900281741705228) (lf 843875) (lf 843875))) (node (node (lf 1384601) (lf 3408249) (lf 6789194542823244169252) (lf 1384601)) (node (lf 97318390292645) (lf 837768490630152220) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1144016568390123578) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 8560027918612425900046) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 113258757996574) (lf 122060556140600) (lf 14026940559)) (node (lf 3557187619) (lf 963865983540641822) (lf 3557187619) (lf 3557187619)) (node (lf 123709085573325) (lf 1130500273425743892) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089207) (lf 6936714443421567451156) (lf 2089207) (lf 2089207))) (node (node (lf 50031738740763) (lf 963869285229969460) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280857) (lf 783720900679024684) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332287348809) (lf 138003609059396) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 6789194535126662774806) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138823) (lf 3490127) (lf 1044957169676255258) (lf 1138823)) (node (lf 2751782949) (lf 1144037459580928096) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 8265060178308352278580) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726957799) (lf 999913475881435148) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11476885643) (lf 3473791) (lf 120957285416996) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 1116994970222805020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 1144026463994773580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 990895281644470286) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 8926396446) (lf 122060286918718) (lf 10403111059)) (node (lf 33538661720085) (lf 1144013269854748702) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761491) (lf 1130506870898262042) (lf 1761491) (lf 1761491)) (node (lf 136904835801273) (lf 999900282278576148) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537319477269) (lf 963872580610506759) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 918828889500385324) (lf 1548349) (lf 1548349)) (node (lf 136903762043081) (lf 6493920523659648335884) (lf 136903762043081) (lf 136903762043081)) (node (lf 3490077) (lf 936831191234363414) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1613957) (lf 3490139) (lf 999895885037305888) (lf 1613957)) (node (lf 15637749925) (lf 112155286552604) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 1144013269855240244) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960348811304) (lf 6493929531958414721038) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 918813498284261508) (lf 112159246352412) (lf 6936804530807277813808) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 1008923970718318620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 1008923971792142422) (lf 114912858267791) (lf 114912858267791)) (node (lf 958563) (lf 122060555796494) (lf 958563) (lf 958563))) (node (node (lf 84023517438318590189256710) (lf 927836090164428844) (lf 8560262142076933308496) (lf 84023517438318590189256710)) (node (lf 828761849185206420) (lf 1144026463994478622) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 120960776290452) (lf 846767996055027750) (lf 120960776290452) (lf 120960776290452)) (node (lf 17114783983) (lf 999907978860085268) (lf 17114783983) (lf 17114783983))) (node (node (lf 10551681742394114621454) (lf 112159112249420) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 103916332548268) (lf 6862999539014284247086) (lf 103916332548268) (lf 103916332548268)) (node (lf 140202833862871) (lf 6493947545257412608012) (lf 140202833862871) (lf 140202833862871)) (node (lf 3457325) (lf 6125039693076896153626) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598033) (lf 3359083) (lf 120957016981536) (lf 598033)) (node (lf 12550791339) (lf 1008900880973791260) (lf 12550791339) (lf 12550791339)) (node (lf 6107521035) (lf 963872582355566650) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 999883789201260558) (lf 811051) (lf 811051))) (node (node (lf 927837190414786694) (lf 139646432673799) (lf 990910677089189936) (lf 927837190414786694)) (node (lf 62125695688749) (lf 1144040757645852700) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092016033906830) (lf 9372063005305799114848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 137455463973042) (lf 7969687075554907602964) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 5972959257) (lf 927837189676056622) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 7516930078) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 936852083230507068) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 8559982887014198624278) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 1035941173053407310) (lf 11476967587) (lf 11476967587)) (node (lf 1450145) (lf 7600977388355065577518) (lf 1450145) (lf 1450145)) (node (lf 123710025212065) (lf 7969714092754625363980) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309881) (lf 792718200973688858) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286727) (lf 3293511) (lf 990899680496353306) (lf 286727)) (node (lf 88859811084653856798556166) (lf 9060614234) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 1116988373153480750) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709669) (lf 7969840193544191967244) (lf 15906709669) (lf 15906709669))) (node (node (lf 1138699) (lf 3219847) (lf 990888686051000356) (lf 1138699)) (node (lf 95119232770189) (lf 98962086723612) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 963882476483821644) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 6789194530728616263694) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 117656804573214) (lf 122058407657532) (lf 11879587985)) (node (lf 12148170915) (lf 95665028186142) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556937) (lf 138003474448404) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 999889287162134548) (lf 2039929) (lf 2039929))) (node (node (lf 10403070090) (lf 1035926877187244037) (lf 10403070090) (lf 10403070090)) (node (lf 11584834534455804051498) (lf 810742496966901804) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426882073) (lf 16846143708) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195157) (lf 990888685111476246) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3424599) (lf 7674584212968361459744) (lf 1597579)) (node (lf 3288670245) (lf 126452763590758) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 9150512901047276126260) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 1044956069225103372) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42333143932939) (lf 9060614149) (lf 999913477492047908) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 112156226453532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 113257214591054) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 936826793187852302) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 136348368306206) (lf 7969930296323065118788) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 102260621656094) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 138003608715290) (lf 14430134419) (lf 14430134419)) (node (lf 25502318700) (lf 7969840197942238478356) (lf 25502318700) (lf 25502318700))) (node (node (lf 10478020867438799962124) (lf 1008908580038639674) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33539064438813) (lf 8486466138791496826924) (lf 33539064438813) (lf 33539064438813)) (node (lf 16711885001) (lf 7231790286609372577804) (lf 16711885001) (lf 16711885001)) (node (lf 3244321) (lf 1044917583901868054) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3408225) (lf 7969822190140798730272) (lf 319495)) (node (lf 3154485291) (lf 123151745007644) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 918836584605384762) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 7969669057857863204878) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 6040027143) (lf 846773491130138672) (lf 1171471)) (node (lf 97318524477583) (lf 1144031961552699420) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 1144031961552912470) (lf 122609439695047) (lf 122609439695047)) (node (lf 974931) (lf 675621312126959636) (lf 974931) (lf 974931))) (node (node (lf 14429659287) (lf 1035922479140667399) (lf 14429659287) (lf 14429659287)) (node (lf 12416606359) (lf 1035941170838618142) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 936845486160740400) (lf 1761367) (lf 1761367)) (node (lf 2089209) (lf 999917874464882708) (lf 2089209) (lf 2089209))) (node (node (lf 53328528777241) (lf 1035940071326973957) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216607263) (lf 8264952088618760306734) (lf 69823216607263) (lf 69823216607263)) (node (lf 123160269340878) (lf 7674539165976971395084) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178801) (lf 720660606935629850) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 999906880153747488) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 1144008871808172060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 1035930175722438714) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 6789122473134578204686) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 94567060045854) (lf 7674692312553558081592) (lf 2214731791)) (node (lf 62125695672337) (lf 810742494416699422) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434569) (lf 138001326563388) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 6051252713483388846100) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 1008901982968873006) (lf 12416393367) (lf 12416393367)) (node (lf 1405189058262892568) (lf 123152819290142) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 118211661586583) (lf 138003474776124) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 720658407912374294) (lf 3178761) (lf 3178761))) (node (node (lf 12013887651) (lf 117653784674309) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 8265069182209072152622) (lf 13356277955) (lf 13356277955)) (node (lf 15101321377) (lf 6936714439023520940044) (lf 15101321377) (lf 15101321377)) (node (lf 3506491) (lf 6936804518712649908250) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 8560181047596826542106) (lf 548875)) (node (lf 127005338443943) (lf 139646903238746) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 7896044232040197341236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15839592612) (lf 936825693676224524) (lf 15839592612) (lf 15839592612))) (node (node (lf 5033385995) (lf 3441021) (lf 990893084097576996) (lf 5033385995)) (node (lf 130304007577765) (lf 1144013269854748700) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 9371909871923351961676) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 999895883829346318) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 9060433950) (lf 999917877149237308) (lf 1543675923)) (node (lf 1466515) (lf 918833285130780702) (lf 1466515) (lf 1466515)) (node (lf 941365585509941392) (lf 1130491477466808342) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466033208) (lf 792714902438805524) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102264984453258) (lf 1116991672560844852) (lf 102264984453258) (lf 102264984453258)) (node (lf 11584834533905444192282) (lf 9371756731943835041836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691900403601495359512) (lf 6493893502061884063756) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162391) (lf 7674674279463350894614) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 6789149504627947126816) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 139646433361927) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 1116991671688183860) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365787996326) (lf 6124985643284297842702) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 80999653353768227677749252) (lf 9059942428) (lf 999902482509824038) (lf 80999653353768227677749252)) (node (lf 26941189349391) (lf 1144026463994478620) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758551622) (lf 1035941171509903438) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040714415) (lf 1044913185855356942) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182728842672787832836) (lf 139646903238686) (lf 990906280519008326) (lf 10182728842672787832836)) (node (lf 103915996995733) (lf 1116994970222805022) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832787653) (lf 1130506871300915232) (lf 14832787653) (lf 14832787653)) (node (lf 208914994790460) (lf 936830091722735636) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 34636831121435) (lf 102262098051079) (lf 34636831121435) (lf 34636831121435)) (node (lf 4094074925) (lf 1116987273641672748) (lf 4094074925) (lf 4094074925)) (node (lf 190221619183690) (lf 999880490532110348) (lf 190221619183690) (lf 190221619183690)) (node (lf 3309861) (lf 999907978994302998) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3359079) (lf 846764695037116448) (lf 1368199)) (node (lf 3959808043) (lf 139646432690204) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 9150503897146556252218) (lf 14564335817) (lf 14564335817)) (node (lf 16712016041) (lf 5903651735997144842254) (lf 16712016041) (lf 16712016041))) (node (node (lf 81605370723237347941498886) (lf 126450682527749) (lf 999902483180912688) (lf 81605370723237347941498886)) (node (lf 792729753094504590) (lf 136347495645212) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122609439662223) (lf 1144037459110920282) (lf 122609439662223) (lf 122609439662223)) (node (lf 679987) (lf 6125012668180596998164) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 1144008872278605868) (lf 1677910037) (lf 1677910037)) (node (lf 12013854871) (lf 117653784674334) (lf 12013854871) (lf 12013854871)) (node (lf 12618104419557713788998) (lf 1130506872911527992) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162371) (lf 6493947550754970746902) (lf 3162371) (lf 3162371))) (node (node (lf 10625756950164884619280) (lf 1117004865827602437) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1432213954964602910) (lf 7527109347266800336942) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 139652943757518) (lf 8559982881516640485388) (lf 139652943757518) (lf 139652943757518)) (node (lf 3309873) (lf 999887088541499418) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646727) (lf 3457393) (lf 990906277968871456) (lf 1646727)) (node (lf 33538393350181) (lf 927837185984806940) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 8486511182484352008250) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 7969714093854136991758) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 98959536406535) (lf 120958627594296) (lf 3288473613)) (node (lf 11879702701) (lf 94564040146974) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418185) (lf 138003608600588) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 6936696429023057936404) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877013) (lf 95666438012974) (lf 14563877013) (lf 14563877013)) (node (lf 1515701) (lf 1117019159478976542) (lf 1515701) (lf 1515701)) (node (lf 135804116066455) (lf 108858295500862) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 990879889018322966) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 1035945571099918422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 945866985711370435) (lf 963865983809404974) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15101305041) (lf 999890386136907788) (lf 15101305041) (lf 15101305041)) (node (lf 3211583) (lf 846761396502233114) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 990910675612794906) (lf 1138821)) (node (lf 15503515811) (lf 123154228707424) (lf 15503515811) (lf 15503515811)) (node (lf 118211393167559) (lf 837768494254080052) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 999906878811570188) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3359103) (lf 990895283120865316) (lf 13624254603)) (node (lf 103915460010125) (lf 102260621656092) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 1008918474234003532) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 999900281875922958) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 123154362794014) (lf 122059078811710) (lf 10134659219)) (node (lf 33538930286643) (lf 1008905279020367902) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728595) (lf 138003608682518) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 6936804515414115024916) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944730714125) (lf 1144013269854748679) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126003273486450842) (lf 837764096207568940) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384969) (lf 5682263784414951669772) (lf 14564384969) (lf 14564384969)) (node (lf 3293463) (lf 846759197478977558) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3359067) (lf 6936768493214165762080) (lf 565253)) (node (lf 12416524455) (lf 94560953024540) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 9371954894725486215220) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 990873291411587086) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112709673787531) (lf 95666437472284) (lf 999907980068044838) (lf 112709673787531)) (node (lf 34637770743823) (lf 113257214492700) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609573945547) (lf 1035945568885227606) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488510992464) (lf 990906276760911886) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147957909) (lf 810742499852582956) (lf 122060556255302) (lf 12147957909)) (node (lf 101716973625493) (lf 112156226453534) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832836757) (lf 138003608764448) (lf 14832836757) (lf 14832836757)) (node (lf 1720444884563640382) (lf 1044916484390240276) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 17044242358287) (lf 1144016568860000314) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107381) (lf 1035922479812231212) (lf 12685107381) (lf 12685107381)) (node (lf 1558295504352788506) (lf 990874390789013516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 999917874599100438) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335879) (lf 3178857) (lf 999902482107170848) (lf 335879)) (node (lf 11611234467) (lf 918828887084204060) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 927843785336537146) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 693632412101591054) (lf 892971) (lf 892971))) (node (node (lf 113811198697611) (lf 136347495137287) (lf 7674728336952530599984) (lf 113811198697611)) (node (lf 1071953480082833550) (lf 1117015860944044060) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8191291231262545068174) (lf 139646433362010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 693635710636474388) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 837765192095219717) (lf 2214797333) (lf 2214797333)) (node (lf 135252279705750) (lf 1117010363385823262) (lf 135252279705750) (lf 135252279705750)) (node (lf 119311441748119) (lf 138001326260284) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 7674539171474529533974) (lf 3260675) (lf 3260675))) (node (node (lf 123156108083344) (lf 1144026463994478599) (lf 123156108083344) (lf 123156108083344)) (node (lf 1548465) (lf 8264979110216524578862) (lf 1548465) (lf 1548465)) (node (lf 193520556769312) (lf 6936696424625011425292) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178809) (lf 999889287564787738) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646725) (lf 3359091) (lf 999917875270189088) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1035923578652311580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386436) (lf 1035930176393625658) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1663147) (lf 6493992582353198022670) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 112159246352414) (lf 990906279579484216) (lf 5436219409)) (node (lf 11879686289) (lf 1144008871808172062) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192721) (lf 846754801915494414) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130775) (lf 990879888884105236) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 1144009971790233646) (lf 1269787) (lf 1269787)) (node (lf 2039993) (lf 1144050653250650142) (lf 2039993) (lf 2039993)) (node (lf 9076770979996205891734) (lf 138003205521470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260685) (lf 990882088041611286) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499043) (lf 1144031962022789206) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931139) (lf 95665028546606) (lf 13758931139) (lf 13758931139)) (node (lf 123709622460577) (lf 990888684440387596) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178821) (lf 990895282449776666) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 120956614328346) (lf 548869)) (node (lf 6641602578041397330052) (lf 7516930053) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646789) (lf 9150593962542034059310) (lf 1646789) (lf 1646789)) (node (lf 811075) (lf 8560117989505461846028) (lf 811075) (lf 811075))) (node (node (lf 1646745) (lf 3424633) (lf 6936768495413189017636) (lf 1646745)) (node (lf 103915728511147) (lf 918833285130780700) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 9372062984415078187066) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 7305658328797149446158) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 117653515780101) (lf 936852081955291196) (lf 10805715085)) (node (lf 3959840803) (lf 95663551791134) (lf 3959840803) (lf 3959840803)) (node (lf 114912858316945) (lf 846758100450377748) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577781975) (lf 7231862348601457147924) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707987) (lf 98964972716084) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 9150368781461153497132) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 138003609075782) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 6936768487716607623190) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3178833) (lf 6493992592248802672672) (lf 1204359)) (node (lf 3288670247) (lf 1144037459110920199) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 9150503893848021368884) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777095) (lf 990910674673270796) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624369291) (lf 3506559) (lf 122056797044772) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 1144016568389681180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 9372062994310682837068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 999902480899211278) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 7516438535) (lf 14899970110) (lf 12013723795)) (node (lf 64324987297813) (lf 918836583665713182) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 137999044558874) (lf 1728707) (lf 1728707)) (node (lf 1121531562716496056) (lf 846758097967349780) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 33537319477261) (lf 102263507599418) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 9150503889449974857772) (lf 33539064504365) (lf 33539064504365)) (node (lf 136903762043033) (lf 6789068428839538032652) (lf 136903762043033) (lf 136903762043033)) (node (lf 3359007) (lf 972859988790198294) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3539291) (lf 6936804522011184791584) (lf 1105927)) (node (lf 15637815465) (lf 113254932398108) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 9372062981116543303732) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757367775272) (lf 6936651389728249266190) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7527046280383705464964) (lf 117656670355484) (lf 828759092620623920) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 1035945568885194780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606508239) (lf 9150593984532266614870) (lf 131406606508239) (lf 131406606508239)) (node (lf 958547) (lf 5903633724897170210836) (lf 958547) (lf 958547))) (node (node (lf 10256777027746147745798) (lf 963864887183458348) (lf 122060556337232) (lf 10256777027746147745798)) (node (lf 846776247694688404) (lf 963883575726948382) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 118761350267028) (lf 1130506871703568422) (lf 118761350267028) (lf 118761350267028)) (node (lf 17114783967) (lf 990906277163565076) (lf 17114783967) (lf 17114783967))) (node (node (lf 1318945) (lf 1008918475643289676) (lf 1318945) (lf 1318945)) (node (lf 34638576082975) (lf 7527082325669036064814) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202833862863) (lf 6789095450437302304780) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522861) (lf 6493974574551758274586) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335897) (lf 3391851) (lf 122056528609312) (lf 335897)) (node (lf 11745452171) (lf 1035922479140667420) (lf 11745452171) (lf 11745452171)) (node (lf 99739700883462732043010058) (lf 9150548933142830039098) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 614443) (lf 8559982882616152113166) (lf 614443) (lf 614443))) (node (node (lf 927837190347636870) (lf 139647037456412) (lf 999917876343930928) (lf 927837190347636870)) (node (lf 62125695688745) (lf 136347495825436) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 1117019159479058534) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 990876590349172756) (lf 991349) (lf 991349))) (node (node (lf 5973155865) (lf 963865986695086126) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119913) (lf 136347495645214) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441649815) (lf 972880880249536572) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 6493974572352735019030) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 113258624057422) (lf 12013838499) (lf 12013838499)) (node (lf 103366442483872) (lf 8265060175009817395246) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321433) (lf 990879888347234316) (lf 15101321433) (lf 15101321433)) (node (lf 3359035) (lf 7674638252865355120666) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 999906879751094298) (lf 548871)) (node (lf 10847144904496058220550) (lf 136347495645189) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630151028807) (lf 1144009971320356910) (lf 56630151028807) (lf 56630151028807)) (node (lf 15637979301) (lf 990895281510252556) (lf 15637979301) (lf 15637979301))) (node (node (lf 1006739467) (lf 3375485) (lf 999895885305741348) (lf 1006739467)) (node (lf 103915460059277) (lf 1008905279020367900) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 8265105227498765598796) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941709) (lf 6936768483318561112078) (lf 1941709) (lf 1941709))) (node (node (lf 14027071633) (lf 6040043525) (lf 990906279847919676) (lf 14027071633)) (node (lf 12148170899) (lf 1116988373152940062) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 138003608666132) (lf 123709085556881) (lf 123709085556881)) (node (lf 66527500640313) (lf 747678906165018644) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12483518610) (lf 1035926879268028468) (lf 12483518610) (lf 12483518610)) (node (lf 11584834534455804051482) (lf 8264952087519248678956) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769417) (lf 138004280361064) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277077) (lf 999895884366217238) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3473751) (lf 990882088712699936) (lf 1335443)) (node (lf 3825541157) (lf 1117019159478976517) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 963869283820683316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 5534689832924518449166) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217674763) (lf 2013495301) (lf 999917875538624548) (lf 42334217674763)) (node (lf 8707709976289488437388) (lf 1008918473160097820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139655) (lf 1144027563506221134) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 972855590743687182) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 136347495153671) (lf 999913479639531588) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 1008908577555300382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832836819) (lf 1130531060154433562) (lf 14832836819) (lf 14832836819)) (node (lf 208914994790460) (lf 990895282047123476) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10478020865789331144716) (lf 1008908577555300359) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094124077) (lf 963864885774172204) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 7674512144379207122956) (lf 16711884953) (lf 16711884953)) (node (lf 3277089) (lf 7674728322658879438870) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3473761) (lf 990893083829141536) (lf 581639)) (node (lf 3020251171) (lf 126450682544156) (lf 3020251171) (lf 3020251171)) (node (lf 14027399365) (lf 8265060181606887161914) (lf 14027399365) (lf 14027399365)) (node (lf 15638257833) (lf 990874390923231246) (lf 15638257833) (lf 15638257833))) (node (node (lf 43433863667727) (lf 9060433948) (lf 7231970450385677025328) (lf 43433863667727)) (node (lf 131403519221903) (lf 123151745499164) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 9372062999808240975958) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 7674521155976508391444) (lf 974899) (lf 974899))) (node (node (lf 14429642899) (lf 94566926385196) (lf 14429642899) (lf 14429642899)) (node (lf 12416508055) (lf 113257214492702) (lf 12416508055) (lf 12416508055)) (node (lf 48934106587207) (lf 138003474677808) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089185) (lf 122060555845652) (lf 2089185) (lf 2089185))) (node (node (lf 53328528777233) (lf 1035940073407561804) (lf 53328528777233) (lf 53328528777233)) (node (lf 1432179320012783646) (lf 8486313017503677579310) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 139653010940118) (lf 7969687071156861091852) (lf 139653010940118) (lf 139653010940118)) (node (lf 3211569) (lf 7674566195271317061658) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187975) (lf 3375473) (lf 990900780410650656) (lf 1187975)) (node (lf 1417261) (lf 810743593928343580) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 102262098313274) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 6936696425724523053070) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 95660598870023) (lf 990895284463042616) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 837764092583575582) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192783) (lf 846753702403866636) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523817079) (lf 6125039689778361270292) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877015) (lf 1008901980485435399) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 1117015860944044062) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068487) (lf 122058407960636) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 7305631311597431685142) (lf 3211529) (lf 3211529))) (node (node (lf 801734203301724323) (lf 1008923973201428566) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13624713411) (lf 8486430111093989425198) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 990882087370522636) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522875) (lf 828746997992718362) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3440973) (lf 990906277566218266) (lf 286739)) (node (lf 15503532199) (lf 139646433181703) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 837768492777685044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757942939812) (lf 120955674804236) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 9597722763) (lf 3473789) (lf 999900283352317988) (lf 9597722763)) (node (lf 103915728511117) (lf 918836583665713180) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 112157702963276) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 6936804512115580141582) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 123151745007621) (lf 122060556173372) (lf 1812111379)) (node (lf 12550824099) (lf 927840484519739422) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 1130494776001740822) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130793) (lf 7674638249566820237332) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143888236565) (lf 1116991671687872519) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648923) (lf 7896044227642150830124) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048137830297584074776) (lf 7674485122781442850828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211543) (lf 990893083158052886) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3227993) (lf 999890387479085088) (lf 106501)) (node (lf 7046897705) (lf 1144050653250650117) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 1144013269855060020) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365720617126) (lf 6493920524759159963662) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000833945388945089052676) (lf 94560953008133) (lf 120957419634726) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 963883575726948380) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364581849158054887438) (lf 1117005965339525198) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1144045712428351662) (lf 999906878945787918) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10182836929063844724740) (lf 139646432690183) (lf 999913479773749318) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 1144016568389681182) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832787605) (lf 137999447212064) (lf 14832787605) (lf 14832787605)) (node (lf 2089087) (lf 972858889278570516) (lf 2089087) (lf 2089087))) (node (node (lf 18144022421519) (lf 1116994970222804997) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094074909) (lf 1144008871808548908) (lf 4094074909) (lf 4094074909)) (node (lf 190221619183642) (lf 8559955859918876213260) (lf 190221619183642) (lf 190221619183642)) (node (lf 3162407) (lf 990906277297782806) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3408231) (lf 7674692299359418548256) (lf 1630343)) (node (lf 3959775267) (lf 783720896249823260) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 9371864826031473524794) (lf 15638077641) (lf 15638077641)) (node (lf 1117020816129196200) (lf 6493947546356924235790) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81605370723245044590043142) (lf 8926396444) (lf 936845484885524528) (lf 81605370723245044590043142)) (node (lf 1071953480082866342) (lf 139646433181724) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131405532684431) (lf 126451354222682) (lf 131405532684431) (lf 131405532684431)) (node (lf 13651122103079349665842) (lf 6493947549655459119124) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214797335) (lf 1144008871808172039) (lf 2214797335) (lf 2214797335)) (node (lf 16577257623) (lf 1008923970718318622) (lf 16577257623) (lf 16577257623)) (node (lf 12618104419557713788950) (lf 138001057824824) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3187075) (lf 6789095455934860443670) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164750401552) (lf 1117004866700378188) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685090977) (lf 7600896323561772761134) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 6125039685380314759180) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 8560009910810986151962) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187973) (lf 3482023) (lf 999913477223612448) (lf 1187973)) (node (lf 26941055082509) (lf 963865983540641820) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1008908578629353530) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958059) (lf 990879888481452046) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 98965106622494) (lf 122058139222072) (lf 5435957261)) (node (lf 11879702697) (lf 1008900880973791262) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192781) (lf 1130485979371716622) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 720657308400746516) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458905) (lf 95665028186119) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 1144040757645852702) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 138001997414462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 999887088273063958) (lf 3326217) (lf 3326217))) (node (node (lf 10773096719422698307588) (lf 117656670568534) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 6936768482219049484300) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244351) (lf 7231970438291049119770) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 999917874867535898) (lf 1204357)) (node (lf 15503581351) (lf 123154362925152) (lf 15503581351) (lf 15503581351)) (node (lf 118211393151171) (lf 9150422829054728552500) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 990900779068473356) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 3383707) (lf 999902482375606308) (lf 10403045515)) (node (lf 130304812884133) (lf 1008908577555300380) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 1035940071998275660) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 8560117990604973473806) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 126450682544133) (lf 120960238354494) (lf 10403094675)) (node (lf 33538930286629) (lf 1035926877187244062) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 1130491477735243802) (lf 6107619411) (lf 6107619411)) (node (lf 16712016089) (lf 7674674278363839266836) (lf 16712016089) (lf 16712016089))) (node (node (lf 33537051025429) (lf 918836587491065914) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126003273486385306) (lf 9150422824656682041388) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16711885015) (lf 5903624713299868942348) (lf 16711885015) (lf 16711885015)) (node (lf 3326231) (lf 7674692293861860409366) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155205) (lf 3391835) (lf 792721499508572192) (lf 1155205)) (node (lf 15637749927) (lf 95660598870044) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 1035926877858742324) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243881) (lf 999880490666328078) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112711552835723) (lf 95666571690012) (lf 999913477626265638) (lf 112711552835723)) (node (lf 34637770711055) (lf 1117005965339246620) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 117655261102166) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 999913476015652878) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 837764097616855084) (lf 1044957172629045318) (lf 810731505810817156)) (node (lf 103915996881045) (lf 1008918473160097822) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564237461) (lf 1130531060557086752) (lf 14564237461) (lf 14564237461)) (node (lf 210015244697662) (lf 7674728321559367811092) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 34636696870935) (lf 1144016568389681159) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107373) (lf 1116987273641852972) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 999881590043754508) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 122060555862038) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598023) (lf 3211625) (lf 8560136014899087638560) (lf 598023)) (node (lf 12550774955) (lf 927836086473162780) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 9150512904345811009594) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 7674539167076483022862) (lf 909387) (lf 909387))) (node (node (lf 783705509597364358) (lf 136348502523932) (lf 999907980739133488) (lf 783705509597364358)) (node (lf 1071952929991475342) (lf 1144037459110920220) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781587041621250719886) (lf 1144050653250650202) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 7231817312605183361044) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 837765197128482862) (lf 3825410069) (lf 3825410069)) (node (lf 1107986675349635222) (lf 1144031961552699422) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610110881991) (lf 882808887701962812) (lf 122610110881991) (lf 122610110881991)) (node (lf 3285391) (lf 7969687076654419230742) (lf 3285391) (lf 3285391))) (node (node (lf 2617548835) (lf 963883579015348302) (lf 2617548835) (lf 2617548835)) (node (lf 1548449) (lf 837765195719196718) (lf 1548449) (lf 1548449)) (node (lf 193520556703776) (lf 720652910354235404) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211577) (lf 990883187821690906) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1253521) (lf 3391859) (lf 8560262115688654241824) (lf 1253521)) (node (lf 90673421184014633310388236) (lf 95665028186140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827885064449117683724) (lf 9150620990736868098106) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1126030764565676202) (lf 6789140487533087719438) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 9731956877) (lf 113254932398085) (lf 999913478834225208) (lf 9731956877)) (node (lf 797232803100295312) (lf 810743593928343582) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553310987325458780586000) (lf 936826794463068174) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 999887088138846228) (lf 2040055) (lf 2040055))) (node (node (lf 32437673631771) (lf 1144009971319816199) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 6641611587432091074604) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061472918) (lf 16846127166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 999889287296352278) (lf 3162383) (lf 3162383))) (node (node (lf 11611185315) (lf 123154228576346) (lf 11611185315) (lf 11611185315)) (node (lf 13758931139) (lf 1116988373153300526) (lf 13758931139) (lf 13758931139)) (node (lf 15101272225) (lf 999895883695128588) (lf 15101272225) (lf 15101272225)) (node (lf 3195205) (lf 999902481704517658) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 122056125956122) (lf 90119)) (node (lf 1368103) (lf 8926396506) (lf 1368103) (lf 1368103)) (node (lf 1679557) (lf 1035923579323858990) (lf 1679557) (lf 1679557)) (node (lf 811043) (lf 846753699920838668) (lf 811043) (lf 811043))) (node (node (lf 1646761) (lf 3449251) (lf 792723698531827748) (lf 1646761)) (node (lf 97318390292621) (lf 927840484519739420) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 9150512914241415659596) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 7674593210272011567118) (lf 893005) (lf 893005))) (node (node (lf 11879456909) (lf 117656670355486) (lf 972880879511126076) (lf 11879456909)) (node (lf 1482931) (lf 1008901980485435422) (lf 1482931) (lf 1482931)) (node (lf 123709085573321) (lf 936830092997951508) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023655) (lf 7674584206371291693076) (lf 2023655) (lf 2023655))) (node (node (lf 85231410240267290920763402) (lf 98962086723591) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638710399019) (lf 9371729710346070769708) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332287348761) (lf 138003609157712) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326223) (lf 792716001950433302) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3244369) (lf 6789140497428692369440) (lf 1204363)) (node (lf 3825541159) (lf 1144037459715145824) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 8265069185507607035956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 999917873928011788) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7453250302387237781643) (lf 9059942405) (lf 999907979933827108) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 927853678659469340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 963883577471844430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 882783596854099982) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 9060614174) (lf 127558247841854) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 927843783054671902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 1130517866014703642) (lf 1728659) (lf 1728659)) (node (lf 2089211) (lf 7231970434992514236436) (lf 2089211) (lf 2089211))) (node (node (lf 33537050976269) (lf 102260621656071) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 927836088755142700) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711950553) (lf 6936642381429482881036) (lf 16711950553) (lf 16711950553)) (node (lf 3178785) (lf 120956345892886) (lf 3178785) (lf 3178785)))) (node (node (node (lf 122887) (lf 3318163) (lf 828750296527601696) (lf 122887)) (node (lf 15637881001) (lf 117653515780124) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 7600977394952135344186) (lf 14027399367) (lf 14027399367)) (node (lf 13282196226605859799080) (lf 675618013592076302) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 918828891447050372) (lf 6040027141) (lf 990893084902883376) (lf 918828891447050372)) (node (lf 97318524510375) (lf 117655261069340) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945487) (lf 9150621006130030886998) (lf 122609573945487) (lf 122609573945487)) (node (lf 958515) (lf 6789077440436839301140) (lf 958515) (lf 958515))) (node (node (lf 10256777031044749778950) (lf 94566926204972) (lf 122060556402776) (lf 10256777031044749778950)) (node (lf 846777897163456660) (lf 113255738097694) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120960373522580) (lf 138003608813606) (lf 120960373522580) (lf 120960373522580)) (node (lf 17114718431) (lf 999913476418306068) (lf 17114718431) (lf 17114718431))) (node (node (lf 53328528793629) (lf 1008918473160097799) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705583) (lf 7600869301964008489006) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579599) (lf 6936669403027247153164) (lf 140202699579599) (lf 140202699579599)) (node (lf 3359023) (lf 6789122479731647971354) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598041) (lf 3457387) (lf 1044923081460006944) (lf 598041)) (node (lf 12550758563) (lf 94565516541980) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 9371909862027747311674) (lf 13893214411) (lf 13893214411)) (node (lf 13355938164704931299370) (lf 6125039686479826386958) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1187857) (lf 94566925828126) (lf 122060556075056) (lf 1187857)) (node (lf 62125695688721) (lf 139646433361948) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412365) (lf 1144040757645934694) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131061) (lf 999883789603913748) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 95666437832750) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119897) (lf 139646433181726) (lf 66524279119897) (lf 66524279119897)) (node (lf 122609976631495) (lf 1130522266342981692) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 6789122477532624715798) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1117005965339246597) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 9150503890549486485550) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 999887087601975308) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 990888685379911706) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 990900780007997466) (lf 155659)) (node (lf 10847144907794593103878) (lf 136348368306266) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834057990211) (lf 9372062977818008420398) (lf 47834057990211) (lf 47834057990211)) (node (lf 15906414757) (lf 999902480764993548) (lf 15906414757) (lf 15906414757))) (node (node (lf 1812045835) (lf 3391869) (lf 6936804524210208047140) (lf 1812045835)) (node (lf 103915728511141) (lf 98963563118620) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 963882477960216652) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941677) (lf 792711603903922190) (lf 1941677) (lf 1941677))) (node (node (lf 14027202705) (lf 8926216222) (lf 999913479102660668) (lf 14027202705)) (node (lf 1532083) (lf 1144009971319816222) (lf 1532083) (lf 1532083)) (node (lf 1008921229322191048) (lf 1130531059751780372) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13872496543863466164312) (lf 6789194534027151147028) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12483518602) (lf 98964972896308) (lf 12483518602) (lf 12483518602)) (node (lf 11584834534455803985946) (lf 810742498443296812) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526963769369) (lf 5682236762817187397644) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293461) (lf 6936804516513626652694) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3490135) (lf 999889287967440928) (lf 1597587)) (node (lf 7046766629) (lf 1144040757645852677) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 9150548929844295155764) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 5682263785514463297550) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42333143965709) (lf 8925724700) (lf 990888686185218086) (lf 42333143965709)) (node (lf 1433647) (lf 112157702848540) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 1008919573745631310) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718415) (lf 120955809021966) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 136348502523934) (lf 8560226106682844512324) (lf 1220629)) (node (lf 101716973740181) (lf 1035930175722176542) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352197) (lf 1130500274231050272) (lf 14564352197) (lf 14564352197)) (node (lf 25502318652) (lf 999902481301864468) (lf 25502318652) (lf 25502318652))) (node (node (lf 18144022454295) (lf 102262098051077) (lf 18144022454295) (lf 18144022454295)) (node (lf 4094124061) (lf 9150548925446248644652) (lf 4094124061) (lf 4094124061)) (node (lf 9150593986187843141784) (lf 7969660049559096819724) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3195173) (lf 999906879482658838) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3490145) (lf 999900283083882528) (lf 1171591)) (node (lf 3959791659) (lf 7516438556) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 8486421110491804434490) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915977) (lf 999881590177972238) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81604190059559036492267526) (lf 123151744991237) (lf 7969840213335401267248) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 126450683035676) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 123152819290202) (lf 122609439694991) (lf 122609439694991)) (node (lf 811091) (lf 999881590580625428) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 94565516541959) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577405095) (lf 1117005965339246622) (lf 16577405095) (lf 16577405095)) (node (lf 48934106587159) (lf 138003608895536) (lf 48934106587159) (lf 48934106587159)) (node (lf 2040033) (lf 1044956069761974292) (lf 2040033) (lf 2040033))) (node (node (lf 10625473221738958618640) (lf 112159112429644) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1432213954964701230) (lf 9150395804158429397038) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 139653010940110) (lf 990876589812301836) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244337) (lf 7969714100451206758426) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253511) (lf 3408241) (lf 999907979665391648) (lf 1253511)) (node (lf 26941055131661) (lf 837765192095219740) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 1116994970223067194) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 720654009865863182) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 95666571690014) (lf 999902483717783608) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 927836086473162782) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750412305) (lf 1130506869958737932) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147495) (lf 6493974571253223391252) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 1008901983103090734) (lf 10805780629) (lf 10805780629)) (node (lf 1405189058262794264) (lf 1144037459110920222) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122609976533143) (lf 138003608993852) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 7674566193072293806102) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 1035945568885194757) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 9150512897748741242926) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 999889286625263628) (lf 15101305049) (lf 15101305049)) (node (lf 3309885) (lf 990893083426488346) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 999913476820959258) (lf 548883)) (node (lf 11745419427) (lf 1035951066443415557) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 8264979113515059462196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15570862244) (lf 122055186432012) (lf 15570862244) (lf 15570862244))) (node (node (lf 10403029131) (lf 3506557) (lf 846766894060372004) (lf 10403029131)) (node (lf 130304812916909) (lf 927843783054671900) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629957) (lf 1117004865827717196) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523751535) (lf 828740400922951694) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812127763) (lf 123154228576286) (lf 1044957171957956668) (lf 1812127763)) (node (lf 12550824083) (lf 963869282075574302) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 846759199962005526) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130777) (lf 990888684977258516) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143888236557) (lf 1116991672695062580) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399583387) (lf 8264979109117012951084) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987383320) (lf 990869992742436876) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227927) (lf 999900282412793878) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3277145) (lf 8560036935707285307424) (lf 172037)) (node (lf 11342766245) (lf 1144050653720461432) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 1008905280094470196) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 666610814337318926) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 94566925828124) (lf 122056931262502) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 113255738097692) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551566) (lf 1144027563506401358) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722695761) (lf 990900779202691086) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268876947) (lf 139647037456414) (lf 990910678565584966) (lf 10268876947)) (node (lf 103916265447589) (lf 927853678659469342) (lf 103916265447589) (lf 103916265447589)) (node (lf 14161584277) (lf 1130517866417356832) (lf 14161584277) (lf 14161584277)) (node (lf 69826975227967) (lf 120956211675156) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 34636831121431) (lf 1116994971095728186) (lf 34636831121431) (lf 34636831121431)) (node (lf 4094009373) (lf 1008900882047959084) (lf 4094009373) (lf 4094009373)) (node (lf 190221619118106) (lf 5903633720499123699724) (lf 190221619118106) (lf 190221619118106)) (node (lf 3211559) (lf 999913476552523798) (lf 3211559) (lf 3211559)))) (node (node (node (lf 139271) (lf 3424615) (lf 7969840204539308245024) (lf 139271)) (node (lf 3959775243) (lf 810742494416699420) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 8265069188806141919290) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 6789095451536813932558) (lf 909421) (lf 909421))) (node (node (lf 113809185431691) (lf 7516422151) (lf 120958090723376) (lf 113809185431691)) (node (lf 8781442908838841073806) (lf 1035951066443415580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491791) (lf 1144040757645852762) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056439) (lf 6789095454835348815892) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 810743599364210734) (lf 3825410071) (lf 3825410071)) (node (lf 101167016493206) (lf 1035945568885194782) (lf 101167016493206) (lf 101167016493206)) (node (lf 12618104419007622332438) (lf 138003608961080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195139) (lf 6936669408524805292054) (lf 3195139) (lf 3195139))) (node (node (lf 15100813465) (lf 1144026463994478597) (lf 15100813465) (lf 15100813465)) (node (lf 1548473) (lf 7896044228741662457902) (lf 1548473) (lf 1548473)) (node (lf 53332287299617) (lf 6493974566855176880140) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 6936714446720102334490) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253509) (lf 3506545) (lf 8560226086891635212320) (lf 1253509)) (node (lf 33538393350157) (lf 95663551791132) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 9150593969139103825978) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 999887087736193038) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 102258473943047) (lf 1044936275599540280) (lf 3288604689)) (node (lf 11879702673) (lf 94565516541982) (lf 11879702673) (lf 11879702673)) (node (lf 62127843418129) (lf 1130488178395004942) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798679) (lf 7674566191972782178324) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 1116988373152940037) (lf 14563942553) (lf 14563942553)) (node (lf 1515689) (lf 136347495825438) (lf 1515689) (lf 1515689)) (node (lf 8191327264458147414166) (lf 114355853721662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195149) (lf 8560009908611962896406) (lf 3195149) (lf 3195149))) (node (node (lf 10773132748219717271556) (lf 1117010363385823237) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11953832472922519257092) (lf 9150548926545760272430) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101304993) (lf 792710504392294412) (lf 15101304993) (lf 15101304993)) (node (lf 3350935) (lf 7674692296060883664922) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 122060555894810) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1117015861816655968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 9371783757939645825076) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 999907978323214348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3408255) (lf 936838887815757860) (lf 11476787339)) (node (lf 130303739076749) (lf 1035930175722176540) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 9371981929517390020684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 846754799432466446) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 126450682544135) (lf 122059749982270) (lf 12013707411)) (node (lf 33538930286613) (lf 98963563118622) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586627) (lf 1130500273828397082) (lf 6107586627) (lf 6107586627)) (node (lf 16712016057) (lf 7969822183543728963604) (lf 16712016057) (lf 16712016057))) (node (node (lf 33537051025421) (lf 927843786745823290) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224218816401005428890) (lf 9371783753541599313964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384921) (lf 6051198665889813790732) (lf 14564384921) (lf 14564384921)) (node (lf 3162395) (lf 990895282181341206) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1220741) (lf 3440987) (lf 7674638256163890004000) (lf 1220741)) (node (lf 11879653541) (lf 98959536406556) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 9150620987438333214772) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755017) (lf 5682272792713718054926) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552868493) (lf 102263507337244) (lf 999917875672842278) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 1144027563506122780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945543) (lf 1117010363385856086) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488510795824) (lf 990910674807488526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 918828890909671468) (lf 990910679236673616) (lf 1237015)) (node (lf 846777897163571364) (lf 112157702848542) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832672917) (lf 846766896543399972) (lf 14832672917) (lf 14832672917)) (node (lf 210015244632126) (lf 999906879348441108) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 34636696870927) (lf 927853682350473292) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399665325) (lf 1144008871808729132) (lf 103916399665325) (lf 103916399665325)) (node (lf 15034196172) (lf 5903651734897633214476) (lf 15034196172) (lf 15034196172)) (node (lf 3326247) (lf 1044957169407819798) (lf 3326247) (lf 3326247)))) (node (node (node (lf 204805) (lf 3309929) (lf 936836688792502304) (lf 204805)) (node (lf 11611234443) (lf 963864884028997660) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 8265105217603160948794) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 7969687072256372719630) (lf 909355) (lf 909355))) (node (node (lf 927820697673220230) (lf 139646432673797) (lf 990906279042613296) (lf 927820697673220230)) (node (lf 1450033) (lf 126451354222620) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 1035951067114553440) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056371) (lf 7305604288900155785236) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 837765197262700590) (lf 5972893717) (lf 5972893717)) (node (lf 135252279607446) (lf 123151745499166) (lf 135252279607446) (lf 135252279607446)) (node (lf 135804653084887) (lf 1130511271226540092) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293443) (lf 990876590483390486) (lf 3293443) (lf 3293443))) (node (node (lf 3422871587) (lf 1008919575154917454) (lf 3422871587) (lf 3422871587)) (node (lf 1515697) (lf 9150422825756193669166) (lf 1515697) (lf 1515697)) (node (lf 123710025212121) (lf 7231844329804901122060) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227961) (lf 999890387076431898) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384593) (lf 3424627) (lf 122060555943968) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 1116988373152940060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531386380) (lf 9371981919621785370682) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 7674584203072756809742) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 113258623778846) (lf 990910677626060856) (lf 10805715087)) (node (lf 1466419) (lf 837765192095219742) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 138003474399246) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114783975) (lf 8560009907512451268628) (lf 17114783975) (lf 17114783975))) (node (node (lf 50029859676187) (lf 918833288956182580) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 6862972516317008347180) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 16846143550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 8560027923010472411158) (lf 3211535) (lf 3211535))) (node (node (lf 12148056227) (lf 123151745499143) (lf 12148056227) (lf 12148056227)) (node (lf 1614019) (lf 1144009971320176686) (lf 1614019) (lf 1614019)) (node (lf 15101206689) (lf 6936804511016068513804) (lf 15101206689) (lf 15101206689)) (node (lf 3260741) (lf 8560136011600552755226) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 1044919782925123610) (lf 155655)) (node (lf 10846892702916925472774) (lf 7516930055) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1630279) (lf 9150620984139798331438) (lf 1630279) (lf 1630279)) (node (lf 15906709701) (lf 7674692288364302270476) (lf 15906709701) (lf 15906709701))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7674638258362913259556) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 963869282075574300) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 9371873843126332932172) (lf 121509793849485) (lf 121509793849485)) (node (lf 892973) (lf 990883187016384526) (lf 892973) (lf 892973))) (node (node (lf 14026940557) (lf 117653515780103) (lf 120958896029756) (lf 14026940557)) (node (lf 12550840499) (lf 1035923578652311582) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573265) (lf 1130517865612050452) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023639) (lf 990882087907393556) (lf 2023639) (lf 2023639))) (node (node (lf 102264984453258) (lf 1008905281503756340) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638710399003) (lf 6862999537914772619308) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882121) (lf 138003609223256) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178773) (lf 7674638250666331865110) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3342673) (lf 6936714450018637217824) (lf 1335435)) (node (lf 7046766631) (lf 126451354222597) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 927840486801653812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288199) (lf 122060555780108) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 98964972404743) (lf 990906278237306916) (lf 1155085)) (node (lf 8707709976289488486540) (lf 963882476215304220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 9150548944137946316878) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 891790796243058702) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 136347495153669) (lf 999907982081310788) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 963872580610506782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 138003474497562) (lf 14430134467) (lf 14430134467)) (node (lf 2056379) (lf 7674692292762348781588) (lf 2056379) (lf 2056379))) (node (node (lf 10478020867438799962132) (lf 102263641817146) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094124085) (lf 9150512896649229615148) (lf 4094124085) (lf 4094124085)) (node (lf 15101272217) (lf 666609714825691148) (lf 15101272217) (lf 15101272217)) (node (lf 3211553) (lf 122055857520662) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3375457) (lf 7674674284960909033504) (lf 188423)) (node (lf 1400875) (lf 6040043548) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 7896125300132025040954) (lf 14564270279) (lf 14564270279)) (node (lf 16712016103) (lf 7674521152677973508110) (lf 16712016103) (lf 16712016103))) (node (node (lf 918828891648401540) (lf 8926216220) (lf 999900284157624368) (lf 918828891648401540)) (node (lf 97318524510351) (lf 1117010363385823260) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 1117010363386036310) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 6936651393026784149524) (lf 974947) (lf 974947))) (node (node (lf 10268893331) (lf 1035922479140667397) (lf 127558248792168) (lf 10268893331)) (node (lf 12416606375) (lf 1008919572671741982) (lf 12416606375) (lf 12416606375)) (node (lf 120960776175764) (lf 846773493613166640) (lf 120960776175764) (lf 120960776175764)) (node (lf 1148555360443678942) (lf 990910675210141716) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 53328528793617) (lf 1008918475777507404) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216705567) (lf 810743596478529582) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144037465621446862) (lf 693631312589963276) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3457327) (lf 6936696432321592819738) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598057) (lf 3539307) (lf 990899680899006496) (lf 598057)) (node (lf 12550758539) (lf 1116987273641295900) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 1008908577555562554) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 6493974567954688507918) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 94560953024519) (lf 846777889176649784) (lf 1140973581)) (node (lf 62125695672361) (lf 1144050653250650140) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 1144050653250650224) (lf 62127843434573) (lf 62127843434573)) (node (lf 958517) (lf 8559982885914686996500) (lf 958517) (lf 958517))) (node (node (lf 10805780631) (lf 1008901980485435397) (lf 10805780631) (lf 10805780631)) (node (lf 1405154423310975000) (lf 1035951066443415582) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976631447) (lf 120958896332860) (lf 122609976631447) (lf 122609976631447)) (node (lf 3383707) (lf 6936696430122569564182) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 1144027563976278094) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 927837186790375470) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 8560009903114404757516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 999895884634652698) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3375437) (lf 999907979262738458) (lf 286731)) (node (lf 11745435815) (lf 139646433181701) (lf 11745435815) (lf 11745435815)) (node (lf 56630687948871) (lf 7600896326860307644468) (lf 56630687948871) (lf 56630687948871)) (node (lf 15839592644) (lf 8560136003903971360780) (lf 15839592644) (lf 15839592644))) (node (node (lf 1812062219) (lf 3416479) (lf 7674674287159932289060) (lf 1812062219)) (node (lf 97318390243469) (lf 1116991671687872540) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960662733) (lf 9150548943038434689100) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906480301) (lf 990888684574605326) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 6040043527) (lf 990910677894496316) (lf 1204243)) (node (lf 1466531) (lf 837768490630152222) (lf 1466531) (lf 1466531)) (node (lf 8265082710607389065360) (lf 1130488178931875862) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872496543863466164280) (lf 6936768486617095995412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102264984453258) (lf 1116991671687872517) (lf 102264984453258) (lf 102264984453258)) (node (lf 11584825526706189451290) (lf 9150395803058917769260) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691792317210438467608) (lf 5903597691702104670220) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326229) (lf 828744798969462806) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3178841) (lf 6494001599448057430048) (lf 1597603)) (node (lf 3825606697) (lf 139646903238768) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 98963563429940) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365787996358) (lf 5903624714399380570126) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 42334217805837) (lf 2013495303) (lf 999895885439959078) (lf 42334217805837)) (node (lf 26941189349415) (lf 1117004865827602460) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 9150593980134220103758) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 122055320649742) (lf 17114718383) (lf 17114718383))) (node (node (lf 83417800140907063963435012) (lf 139646432690181) (lf 8560262135479863541828) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 102262098051102) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564352149) (lf 846764697520144416) (lf 14564352149) (lf 14564352149)) (node (lf 25502253116) (lf 8560136008302017871892) (lf 25502253116) (lf 25502253116))) (node (node (lf 18144022454287) (lf 102263507779642) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 94565516918828) (lf 33538661785629) (lf 33538661785629)) (node (lf 50033349713947) (lf 990873291277369356) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227941) (lf 7674737329858134196246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3514795) (lf 8560118000500578123808) (lf 1237127)) (node (lf 3020251147) (lf 136347495153692) (lf 3020251147) (lf 3020251147)) (node (lf 15638012101) (lf 918836586081779770) (lf 15638012101) (lf 15638012101)) (node (lf 16712016073) (lf 8559964868217642598414) (lf 16712016073) (lf 16712016073))) (node (node (lf 81605370651179753903570950) (lf 123154228576284) (lf 990895283926171696) (lf 81605370651179753903570950)) (node (lf 131403384938639) (lf 7516930076) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 1117015860944044122) (lf 131406606491847) (lf 131406606491847)) (node (lf 811059) (lf 5903651739295679725588) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 1116987273641295877) (lf 1253401) (lf 1253401)) (node (lf 16577405079) (lf 1144027563506122782) (lf 16577405079) (lf 16577405079)) (node (lf 48934106488855) (lf 846777891659677752) (lf 48934106488855) (lf 48934106488855)) (node (lf 17047683296) (lf 5903651740395191353366) (lf 17047683296) (lf 17047683296))) (node (node (lf 87046200935750735069642768) (lf 112157702848519) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1432213954964701214) (lf 9371756733043346669614) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1144037465621446862) (lf 999883789067042828) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260721) (lf 990879889286758426) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384583) (lf 3441009) (lf 7969930276531855818784) (lf 1384583)) (node (lf 33538124898317) (lf 918829986595848220) (lf 33538124898317) (lf 33538124898317)) (node (lf 927853687049044106) (lf 1144016568389943354) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056431) (lf 7674566188674247294990) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 98964972404766) (lf 936849882932035640) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 963864884028997662) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434513) (lf 138003474382860) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 6789122476433113088020) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 1035923578652311557) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 126451354222622) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068439) (lf 1044938474623098940) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260681) (lf 7969714098252183502870) (lf 3260681) (lf 3260681))) (node (node (lf 29140078370853) (lf 1035945570965700694) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161600707) (lf 9371873826633658515502) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 8560027917512914272268) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162431) (lf 999900282681229338) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539277) (lf 8560226083593100328986) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 1035951068658057312) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 8486340042399976734772) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15839297700) (lf 1044912086343729164) (lf 15839297700) (lf 15839297700))) (node (node (lf 11476770955) (lf 3539325) (lf 7674692301558441803812) (lf 11476770955)) (node (lf 130304007577741) (lf 963872580610506780) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 1144026463994593356) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 7674674275065304383502) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 123151745007623) (lf 122058944577598) (lf 3422773267)) (node (lf 1482805) (lf 98962086723614) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 138003474464790) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130745) (lf 999895884231999508) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537319477275) (lf 1144013270325116980) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126003273486450858) (lf 8486340038001930223660) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101272279) (lf 999877191997177868) (lf 15101272279) (lf 15101272279)) (node (lf 3277079) (lf 8560117995003019984918) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3293529) (lf 6789194540624220913696) (lf 303109)) (node (lf 11879653543) (lf 1144050653250650119) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 9150593965840568942644) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 7674512145478718750734) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017453136398098436) (lf 94560953008135) (lf 999906880556400678) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 1008919572671741980) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920480632667160590) (lf 9372062995410194464846) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129454063665) (lf 999907978457432078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147925139) (lf 783720902088310828) (lf 999917877820325958) (lf 12147925139)) (node (lf 103916265447573) (lf 963882476215304222) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832836805) (lf 138003474546720) (lf 14832836805) (lf 14832836805)) (node (lf 210015244697710) (lf 122055723302932) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 34636831121423) (lf 1144016568389681157) (lf 34636831121423) (lf 34636831121423)) (node (lf 11658617006051033448476) (lf 9150593961442522431532) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1558295504352788506) (lf 6936651388628737638412) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 990910675344359446) (lf 3227943) (lf 3227943)))) (node (node (node (lf 204807) (lf 3457383) (lf 990895282852429856) (lf 204807)) (node (lf 11745468587) (lf 837764092583575580) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 8486430117691059191866) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 6936669404126758780942) (lf 893003) (lf 893003))) (node (node (lf 113811198713999) (lf 136347495137285) (lf 122057602351152) (lf 113811198713999)) (node (lf 1071953480082866318) (lf 123152819290140) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125297862) (lf 136347495825498) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 6936669407425293664276) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 810743599498428462) (lf 5972893719) (lf 5972893719)) (node (lf 135252279705766) (lf 117655261069342) (lf 135252279705766) (lf 135252279705766)) (node (lf 122610110882003) (lf 103360737296444) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227907) (lf 693636810148102166) (lf 3227907) (lf 3227907))) (node (node (lf 15100813457) (lf 1144026464464650316) (lf 15100813457) (lf 15100813457)) (node (lf 12685025441) (lf 837765194242801710) (lf 12685025441) (lf 12685025441)) (node (lf 193520556769360) (lf 6789122472035066576908) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522869) (lf 990882088310046746) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384581) (lf 3539313) (lf 990910676015448096) (lf 1384581)) (node (lf 33538124849165) (lf 1008901980485435420) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 9371954898024021098554) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 8560009904213916385294) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 102263641554974) (lf 999907981276004408) (lf 5436088337)) (node (lf 11879686313) (lf 1116987273641295902) (lf 11879686313) (lf 11879686313)) (node (lf 62128917192777) (lf 1130491476929937422) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130791) (lf 7969714097152671875092) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139161) (lf 1116988374025961518) (lf 14564139161) (lf 14564139161)) (node (lf 1515673) (lf 139646433361950) (lf 1515673) (lf 1515673)) (node (lf 9076798002144061571222) (lf 138002668585022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 6789140491931134230550) (lf 3244301) (lf 3244301))) (node (node (lf 99517145063587) (lf 1117010364258517078) (lf 99517145063587) (lf 99517145063587)) (node (lf 1459205866317692932) (lf 1008901980485795886) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15101272273) (lf 7674638245168773726220) (lf 15101272273) (lf 15101272273)) (node (lf 3547567) (lf 7969840201240773361690) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1044956070164627482) (lf 1597573)) (node (lf 1384489) (lf 1117015861950873696) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 7600977391653600460852) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 990906276626694156) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 3441023) (lf 972867685371592740) (lf 13624270987)) (node (lf 130304812884109) (lf 102262098051100) (lf 130304812884109) (lf 130304812884109)) (node (lf 8117504253868195217548) (lf 1117004865827897420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 7674692289463813898254) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 126452897726494) (lf 120960775290942) (lf 14161191059)) (node (lf 31339638464533) (lf 1116991671687872542) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 846761398985261082) (lf 6107586579) (lf 6107586579)) (node (lf 16711884985) (lf 990893083023835156) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143888187405) (lf 963872583764852794) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126002723126591642) (lf 7896125292435443646508) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709622509721) (lf 6124985642184786214924) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277083) (lf 999902481436082198) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3473755) (lf 990888685782564896) (lf 1351813)) (node (lf 12416524453) (lf 102258473943068) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 1116991671688364084) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 5903633721598635327502) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 774698310208405636) (lf 112159112134684) (lf 1044957170481561638) (lf 774698310208405636)) (node (lf 91277957880799342247591950) (lf 117653784674332) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405666967751) (lf 1144031961552732246) (lf 131405666967751) (lf 131405666967751)) (node (lf 974965) (lf 999917874062229518) (lf 974965) (lf 974965))) (node (node (lf 10256524826167014998022) (lf 918828887084204039) (lf 999917878491414608) (lf 10256524826167014998022)) (node (lf 846777897163571348) (lf 1117004865827602462) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120960776290500) (lf 936838889090973732) (lf 120960776290500) (lf 120960776290500)) (node (lf 1720444884563640382) (lf 990900779605344276) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 34636696838159) (lf 963882479369502796) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 9372062976718496792620) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 6125012663782550487052) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375405) (lf 6051252716781923729434) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335889) (lf 3342697) (lf 972865486348337184) (lf 335889)) (node (lf 11745452195) (lf 94564040146972) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 8486466146488078221370) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 990876589946519566) (lf 811083) (lf 811083))) (node (node (lf 7600842263877932630150) (lf 139646903238684) (lf 999913478297354288) (lf 7600842263877932630150)) (node (lf 26941189365777) (lf 1117019159478976540) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092566125265038) (lf 1117015860944175200) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1728691) (lf 7674539170375017906196) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 918829990421299246) (lf 3825475609) (lf 3825475609)) (node (lf 135251876954262) (lf 126450683035678) (lf 135251876954262) (lf 135251876954262)) (node (lf 122610110881943) (lf 891816086956720188) (lf 122610110881943) (lf 122610110881943)) (node (lf 3416479) (lf 999883789738131478) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1035941170838618117) (lf 11208532131) (lf 11208532131)) (node (lf 1515681) (lf 9371783754641110941742) (lf 1515681) (lf 1515681)) (node (lf 15101321437) (lf 7674566187574735667212) (lf 15101321437) (lf 15101321437)) (node (lf 3277113) (lf 6936768489915630878746) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646737) (lf 3252619) (lf 1044956070567280672) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 1144009971319816220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124496039062568972) (lf 1116994970223247418) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 925805) (lf 999889286759481358) (lf 925805) (lf 925805))) (node (node (lf 11879456911) (lf 113254932398087) (lf 999917876880801848) (lf 11879456911)) (node (lf 3959857203) (lf 927837185984806942) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 138003608616974) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114783959) (lf 6493992585651732906004) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738724379) (lf 927840488210939956) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614280873) (lf 783720899202629676) (lf 136901614280873) (lf 136901614280873)) (node (lf 1777753) (lf 127550328954942) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 999890386807996438) (lf 3244303) (lf 3244303))) (node (node (lf 11611218085) (lf 123154362794074) (lf 11611218085) (lf 11611218085)) (node (lf 13758963909) (lf 8486511175887282241582) (lf 13758963909) (lf 13758963909)) (node (lf 8302034753247350751392) (lf 990893082486964236) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293509) (lf 936833390257618970) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p32910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2234447886ca3ef454443542c38d060b0c35d87c5113621aa8fac68f235147ce22d91eea3e305f454751ef913a1d7c41d88990ece222c39486c30b6147b6161821b179947ae34a8738a3cb0c3458f86f10e4e08148f391e4a3d31a2c33d51e78d2a091c12d8261171e2f3417083c90edd47961cb83a10de21a5433f91e38e5e476e445876723b5478613082d6a3bf1a348d451dd85c21af28edc8990e6d47664018898a3ab2e3c3adc3b5151d0b06160823504761d6a8aac88510a9216612882bc8587092417082bc85830b040ef82c3179a085c42c4761a2aa199221ac40f0c3d0b0e21a8c430d4e30f43008c310d5a30a422e8c3f0582077c34882c30e9630dc275867f0cca21843b3886b11161af439783a10ec11ace3a58c36886b0b046bf820503be079c3598c290d5247648ea8657074230f421a875f111a1cba8eccc3f0ec21a4416191d718360f143b747618ce6199c16e82e10ec135fe3788d7ea3ab1a448ea8c308edf1cfc3b782bca3af19cc3378396a3ab0e8439b8899113a1d9c3af888b1076474e2d886c30e591ace2548733055a0b0410c86b29aff086461e4d718cb2198c35e82b10969216633387528ec30a8c5c7475b8cce18423a9c61122c6185a160c2c1185a1c1c3a983510cde0b8e29086e085830b043558c3d0d5e310c37886010d6230a43488205081e0b8a3a9c2c10d5e310c61f86b118521aac61e82050a421bc430086910e6e226444f87670ec2211c42a861f080e15e42bf8597186e13ac2eb44358de21a4444e873685c7187c42a8761113e1cda160c995043a1d4c3538c430d5230a461f87050c56189430c8bcd040a0b04339866f05c60f1460d830d06b20f541cb42e38d220b0c3ad869113260af4171867f23aa1cf444e875f10c619943018d7f1ae210d4321841523262162161c6730cde09441248c1b171e0c341dd839685831a9c62186f30d5230a4348820505820c3460d91d305850b063538c430de61aa461482c1187d475622e8c308ea71a9c62186a9185230fc31586250c322f34102834b06a21d4c61686f305830b048e9c0cb163d474628d845d0b71473e3978ea79072200e44d888a85831a44339866f0586306c1cb880305823a961e48b1e85831cfc3b782c08f8f21cc3e3480385c20eec5c742c384a20f14161873f0edf1f1c43988a08ec7038c070802500f605323a9cc29179a1a44339866f132a26444c9898f02922c7c06583c90ea6038c04d839f18360944161875b8f8e1d8c450873c8ea715247538e951d623abc21a82330abe3aac0b1836b0fb21f7c3a9875b10061dbc20a806907ca03942778ea5010e112c75451cd8df6472e1bc8722a3930db403491c78fbe4716434876ea3870c44370812506b10a4e1f48424817f00ec14980bea38322243d3411f823e047437051bf800a001c0c251bd860e0e5a8ddc707029946e61828358a29b00f41828311027541ee382914ca0eb1b6436f8572a0df41d483d843f20dd41d6220843d20e946de01e816f010d46d6315867aa367077c19f8202a363014c1f68465084546be028825704b208728d6c4c907da108a8d5c1e504d146a6393825b0cf5469e35484650cf546960288239010d468e08d813aa34308bc1b3456b823605bc09d45658ad61594370519f888a12f428a519d80a61124043519b825206228ccc7250dfa1b828cbc11b067204ea8cac03b017d1eb644487aca327221c40145098a12021a8c8c7e30fd21d9c3b2888b108216cc2da86c30cae1cc28c7c38f0da216da8c6c453010d462e44d87e2838307042eb51899136211a289c75f11391436286807f0a25461e272845908f906a60d48b6ea30b1c9c12d83bb073545b6344916ca3070c1c1a151818f2a21fc3bf517f8e0e1b828bec6a108ba45ee39b86c90b6145e639b916b8cb616c28b2c37d067d30160c083908383454442341a999ca06a40e08c79078e45948bc41c1838230128b3c20122b7101430b514f8dce1a1c8ad4c059936098412d8c0517721a8c39e88990ece222c8a7515b87621caa64dc7270f470c341cb41c18e4e459a0d4d15b19c633941d0916b07920f1c6028c79061a1bec13083bb06f21c9c1cf8add17720d640bc81c5027a45f4445888d112a1d9c3af87650f4621243d081c10bb606a406484e3014e02bc64d83d905ae199c33884a10dc214c4251516b874233948b5872719a631e48b7c18122dd45ae672917b18f245ac3b3888b22fb0e84396872f0dce1a1c61d83bd177145ae44c883919ca45ec63c873b0e7a0c34364865b0d463014130839f02f245aa8bdc3a122f345d456e51778e761cf435f86550e5545d60bd916fa2de1d9c445872d0d7e1b1439d9173871645c644e87e5911e1f928b7c7e311320e2c365873aa2db02bc13f516b8b72334a8b4c2ff0711459e1e48c0522c30c341308396a2b71b8c67286eb22be4584445876711321cec1e38c7922b6334a8b0c6e30e521cb43438bb922c231e48b2c3ad15b9458e2278652a2c3096c39383a1072e0c1c56e83b31875457e41c883b0ece1d7c445889d0e52457632a8736a2b71c9c39b830d0cb61a8c2da8c0502f209841cf5159830209442d986d10721208e3bd88871045455e1868398a2ab223c431515383020e328a8c89b1131453e343872f076a2b728a6c6ab043618ca8a5c7010e8d452622c840f0961) (ReplayFast.packedGroup 6 0xc1494b528fa51e01a205bc069251e02da94dc37906ad215642a888510394a661868356a52f0de41a04d118b4a150a687c69b0c351db643f876d00d1209627e882500d133d60b4808699e7343c67f8cf50ada06b46794d0f836606bc687856d1a5133de69c8d1b19ee15b40dc8d10a52b20bc3c8c8870f214a4e359883ea5231c94948487b911e21ec3695281a5021e52418c8310f1322243c452918b8e360a947d27f0ed54a363e888450f054a2e0888140a3831f743e64775a3821dd2944c6dd0daa4a1e027805106bd21f6442887d0da520ce43f8832a50b1e943bdc8870ef54a0e419928190fe1ea293fc8890ee949f60ba8109010d24e61d583a7127149ee08580868fab1acc3ea51c580d2471441a4825904a1db227fc43d02c217542ca84ff24f320cc412c87f10491ebe43f87aea4ef0404043418d8b3615da0c5c18d004a062a93ac35f06ae04840b4814ca4e707142ed527187de0fa429f526b862a0c4c28951898bb620e68c488389053221441448638d2e139c3328863096120864278820a4cb0434043518f82fe463a3f5c7f70fd5480e17882d290af0bc416b46b390e6215a160cc3f0d66310c34a82c11836480c39e83c7163d480e9018c310cfa47ca44cc8990fc61ce4915c6cb07111ace3598c30a41b11c422c850d096a06dc88d51f1a316222a8eac6bb185b0b741694c29875a2a3a359c6b3183647c4445889b1072475422e8c29241a171458f8c2d0302488628d85b2a41b19a4333914aa3e319f439783ab0d1a2e3a8eac7a3163d30f628d85b08f4706042da46b38d6630c43d18c2908ba19f461e91d5245616d4447883910da226c407888b0e5e1a2c3468c3f18462e3c34b918704ea1af28ead20d18611e8e6188b1f23e230c43d185c5185a146c33e85b31072226c445872f0d1a4752752c88f109130f62758c3e9033222c3afc89b103110d6300843485834884160926510761d7c44e8ea5179a09844ca926f24d630f435582db05a603fc04d80dca443499441d875f113a3a945e6926f187a48849268c3ea4431bcc910526f8de21a6c39b526d81fe0372932d26524d73a945e6926984c247fa933c40f0c3549960bc8c312403213490052638ada0d7a930c4050949497e79a81a120c14976232849ca4b7113c0434ea598622c7c75286a30e7a22743af91f124551e763d288870f3949663d59257a38a01a23eec87f0fb94956120865290c7218c447881a906f20dc3f0c8450fc1494e28d8552a46b165c91a52518d2a483a927c7670e6d493634a873690cb219433247a38f4630c2925c43d239149263af888ca48f139c35e47a3951e1e8c0be8b1e8ecf226444e87670ebe222c41d91d3a3a6491632b872ea3df116c34291eea4871d9c445872aa4831c9c130839aa47f098433d523d8a2619ea91dc74b188548e642688951082480291bc4050939483e426920f240148d62908576a4671b7c2a047a38f4621343a58c43187e480433f8695241f20e439b87670d7e483a918c89b107148062da85b30cb64802915c83b111a48aa917c07f01060762916c8490bb5488661691d7884241ea8e3c6a10e79264e8c48818909b226444e87670ebe222c41d922a8f4730dc58f8a8f038a1e8c58f8c371326263c8eb83db07b20f54910904d208222548e387658eca21328ebc72722c22f341e48c43061a475c8a551618e4e45823d1cb1f186e2a3c0e2872720c60f6c88483b5171e096c3d151c7845e176c2ec80f9087a058c03491c706dd48ae2da85b30cae48a63618728a4430e841dd9220a44f1ccc3a752258ce648728abc72722ad478e34391e2a447148c2928030a4432e3c90fc6870e5d4876393914a8af71c9c3a345758af61b5c2ba521b88da11ac01852198de21a6c39c461f8c02187a90bc6a908421c0c319521588ca47d2909c23b046a1842430c76710c21992398c7310cca222c44d886085830b0461f48418eca2102908c5a7010d483e4458728873f1c9c1cf520da3e22c7a905c685241347b4394920791161d9c41c889922f947b622e86a10d7e1b0c39b87c5895a16c23adc88f10750b0616081df132208d410183bb0582077c4c8823504061b1e12d8c9a8a2711a42338030895b144c41d42c3805a0622160c20505860b04123866d04b609845c78bcd05c21a0c34a84ad11321d9c43586bb0b7318d430844ad85c21a0c34a87370d7e1b1c3ad872b111622343b3875f0f8a218443682bf0cca12b435e42c185861a548f68b8f0582308c3408459186216e43b3888b23de1cdc6bfc6bf0e5116e62dc817923090b0661882c308ba47b45c7868f0d2a1c9c1608995132219ec23484671afe226444e87670ebe222c41d9209240e079c18a8030a40f1c9c903839ca4130e848e94d7f8e4e26544c887371afe0eec0188315072d47b616191ed1846480c8ad520782f216d2902d155113d480e3458c228b7320e444c85b924031b2439b51ff8e4e0c341cf51fd8de61cda8f6c68319360e84547872f23ca479e449881590e620528f2c68309ce1164057847c858730a48f28c3d058247b412d8261171e0b0c8f386e90de618bc2108c2ca3cf08148f38b1e85872f341708695040a18d475282c2a3db326c160872723fa0e841dd8b8f0e5e222c3b387c523da086c7528bcca3db1a5410291eca3fb19f4340867b08ca308a8fdc6bb23f3)) (q (ReplayFast.packedGroup 6 0x1cea9c2c6630b6945d63529174a707099c1cd53818c6a18c29bfc2010c2d4df61309328a6f70ecc9bcc6e70e594dde0d681b11f451b4e369888aa6eb222c33192310b694dce3668844a6e303dc92cd25903994dbe06586a525694db637192d6a6d719e4153536988ba032c35284b4a6cf146c2c18838a6cb040c250536387660eb460c536188ca17229afc07d010207629aec3b3076a2e329adc5210ae54d662908540a6af0fe429f5355a3820bba9a9c07b0a2d4d46183833ea69f1bfc3a352fda5fa1d1a9a6c29b0cf54d2e10093498d1a185a9a3c6570e514d16126934385fe0e3a9a0c6b10cf521e61e38878a67f096c1cb533d860e1b8299dc88d0bb14ce637586e30cb54cde04e80e2a66b096c994533384ca4cc61339222a65f025c8ca532d8dde154a995c42109ad4ca61dc91bca64f191c96a465ba2be16c432b865b23b61ca2992c1b10bb14c8e2c185d8a2f345448bc53218c6a101c317531f908216ca98ec57f0e194c6e8ec872aa6331aac317531783c6080a98ac3e908454c4e96b84e525374a6c44a438b8e5647c41c553118d4e1bf422384550c5d4c3e290853ea61b1ecc1fa530b912a1ca2984c12123754c1e1d9872aa60b0fd44008068a60733cc26d44018d16100430753018136036a97fd24911014bf6339839aa5f71544414883ca5f31f443b552f782de04ea97ac261072d4bce97285b4a5e3026c07152ef8cce183a976c4050a864bae08f813aa5d31dac3e882eca5cf080419e52e59d4e1caa971c4050a7d20e60e2817d10711df63aa877ca5c31e443ac52df8b76101429085970a7d48de28084650d1616ec91b52dd8d1648da96dc09b24d94b6604d80dc85e70bd41798086907316cc41c85d8a5af1a1439452d58d16101430752d39d4e1cb2439c4e510e54b4637192cf8d0a4a2c965cea70e514b1e08080e0a57b042c0ec52ad835e176a955c55b0b594a6e3b285d6a517146c93ac45b0b61499e11791c8a41b11742d842f985f20bdc04351f388b616d28d9c76b0fa20bba8cdc5830e19465e1218652a31f03fc07051758492211226cc67109b145661f48426a2931d844294dc58952483205bc033016d218e22c88629ae31a946b84d0f8786456267bc24d259533ce02692c691370c44955488f99e633da444c45b231d221e9439274910b00fc8d944ff81ee13fa441c6f524cd21fe33f91f290f30eb48ba48738d3a4522438c60125790dee37c837a90d306846e24867808e4a2a432c6011a1d217e186929a90bb1be49564763809e1d8a428c16f232d213e04a919a825f00d4097461b8c02186a0f9c03703e507d601b81f483e300dc0f843f580720fd21fbc03907ed02d601980b4816300cc05840b3806602ca0a1c047028505060238140828b011c0a2413f808e04fa099c0350265033602280cc81a3011406840cf808a033a069c04501a5082602482088417012410542078092081a106c049041904c601a81308827012c209441580961052208c04b0821105e02584168c3b180430e4811911e2042369c89b0da5201e44d8850802f21a400b47fd90d21ff23dcc8690f711de643487788f9f21a43e7478190d21e023fbc869100d1d5e43f87568f6f21fc3db479590fe1e523ebc7f70fad1f0e3fb87c2905b213c41647a1909e1e82422c87310c9209e43988708feb221444147d3910a1f4a231c7f508c520063fa8800901b1fd442f480b8fea209a3fdc7f510151fbe422885c8fdb21143f647d1908a1f423ddc8450f751ec642287b08eab22243aa47b391121fea3a8c8870ea11dce44387ee8ee3221c3d946d390f21b4a332c8670cc9118e406846280d31dcc034476b8ee201a23b4c76b00d11d663b48068802f1d6400b475d8eba005a3abc757002d1d563aa801690770f1c0c0838b0da20e3433186cb0cba1ce444e888f107616da95cc05325714ade02692b6a4db013493651bb809e46ea05fc105017d0a4e0298292a59b1a848fe51bd8e4e46f28d6c053235915ae01e856aa34700f48d1421d80a20872213c053084d10ae029842a884b014c212442380a6108a214c05308511d1e3928746a2971c948a540c580760312060c03b018104ee01e813a81bf013406f40e3809a038a0a6c04f0299038602680e081b7013406d40dd809a0372061c03b0185031e01d80c6840700fc10143978e4e0e5a1ccc72707310e6e393839a873b1c9c1ce52bb809a4aea965c3ab030246448a947518ea2005a964c0f923914b1e06d809d258b027c33d52c3884e0fbc3704db59b6a3b0c0cc8f4ea583099c13286e1257f149c2948030a57b1a6c30e52bb820212ec95b52b987da109295bc09f01b91cfe02985748d3f1a7c378873ea56b116427284b486f70dec0a4835aa56714842a152b19c263cd40cf9060a55f064c0cf8dcca55b168c2bc52aba50e00ac090821d06bd4aa67a5819f1c4d4a9e8168efb063e4132952ceaf223a12bc88c52a39ca2363c0cc8e2ea5433f3c7b881b91ce5490e010802303113a9637d929a911b3a94446516982b6472279cc03d00823ce27e0cdd91dad1f0643987c09e7316942a34eeb9f863bb40cc8dd49ba709448b448999f82374c0cc8eea90071cac4018898903f21cc40f4e179e72385c0cf90649bb337146ec81991f8d37160c9819f1b891f8e92187e2a53f0814169529d8a321b8294bc03d007e) (ReplayFast.packedGroup 6 0x2dea535c3a1060e0df419e83b504022dfa4aac69510fe1cda43bc7c310ed1946328867f12aa29d45eb8a53875a1cba4aac6510cfe1a54907872f0e521b9c4aa8bd102fe29ba4aac955080a294c1d683b516f925564aa8957880a4dfa4aacbc102fe29aa328c67f0d2a524c39783a10e521afc3738bc312ae2554993840525aa1a2c3288bcb0c2e2f1c31a9209241e1cdc5e2817911421194a3486b3104e080c30d86b904b6477c20384e3073a129c36f831501764fb2a49c67f0e5e19fc34a83a129260ed41838399277e05e49078b7ea9270e84183867f0d2a29d41cc8179241d524636b8722a91f1bec1b991b8a91b19fc394548b8dce0e9c3955489a3ee1cdaa43c67f0dce1ca2529ca6b14a64dfe345937e94a729b41d58a52a90b10142a251678d1a459aa41d1f70d7133760d48cdca903143428b810109c151fe091812528fb1c64370547b863e07c2a3cc12502461b82a3bc09301f64654060941b01b651d623286b1274d51ce35582d2a8e3009c07e821501b551be0b58563029951b60888132894f199c33884a0893f129c335849ea8d7126c243867aa8d30c4c132839ca8cf04bc1b387e10f19519616793a6a8c71a343085461806603cc3ac545f8c46134c212545d8c4e1584213545b8cda19e4251545988a6145aa2bc19f026150e6089819302611e6e22a943889bf1fec3cd44d989b2137aa2ac04b008e3ec2a29c6a70e8d5146329944f810216b2a26c07b0b59512e0838514a89304fc0098206a88f112421454458dae1502a21c6670ce2128aa20caef0b062bda9d3c68f274d50fe0ba85aca87b1dc4103543b810a01f428a54398e42194a8fdc67f23f5505e182941689271c14355821b0c61120e335867905450d7624184930cf50d561ae86d906a950de37b86e0a86b14b437054338bee145aa18c1270dc150be35487050c6150b60888130a8570ccc09d5429869e0d24370542786a21b82a12c113033204c2a11c095018150860508188a83f0c44018541d81160342a04d4090efd506e04980fb01b9506639c9171a2e20e228fdd1fb0e514fbe90d93eea82f1bec1ab525b8082496a00ad25700d21e5c3fd8143002a1042689c049008e344aa0ac0932329504e7878f0104e63692a08c7f50e1d503e37785830aa150369118542a817023c06754098f2a04faa03c1db041519163b587ef0c89437681f90e10baa4372a02d2bf0aed500e36c86df0aed45662219158a8031fd444f53ff876a487a99ec72726794ff6393830d22fd4fee12d839aa7f3476439753f78206031a9fac0fd01c14fce35482190c654fc63c48792a7df1aa433d53ed87e200c29f5c09503114fa604d8188a78f03ec0634c4198824f1a9f3c6a30e7139b60dc8e6c864f1f4c1934c418bbe31029f2c30d06b14f8e116925698833104666830d277e2ebc34393ad19761d2466b86e30b061ca444a87650bb2071456753e1a5820e7a9efc6e30e594f76130839ea7b7116c23f53d7a4ae4f5a9ecc6eb0e754f5e41a8590a7ab086c1af53d38d0a1cba9e8c12102994ee644d821d004e06228b5c6c922d54e6e1b993c89aff228c44a873d0e7619546bf539398b21394627515384a2454a9c4c6eb27354dd642188410fd6228c9dc476f8d461dba94ec6a90e0610843174c41a53a31049e393930da21b0c9c4920126e94f0644e87e518094dd6572937519014eee1e4873a98834a749e093c70bbe1d3c2e5837918814ee61e3873d0e7619743658390988316f49c488411146225442187eb27a24ee4620883b078e4ed439d86bf2775310657283ad18821cbc362865927494f466408c7324de06a4210907b17b64f2e1e493caa79f0dc49e453cd874e374a9e5c6a30e794f26182833ea78f0c342ef874f0b961bec1bc83590ace4f1637d93c3861a1c9c37053c1a53a177c2e653b5a6c64ed454f53bf87764cfa9dec521276f0c1437053ab8dda21f29b3c30f04394a7694e85df0e924d9c0c093ab0b8a4edc9c986c30da2146c9ba8ac4a76f21049dc8895276e1cb49da837127754ede420889510861fac36286e315c60eb49db53bb8e521cb434383a1075a0cf41008a64a7574d9c9d585c8a7670f0c1288c04a75706049d593930b6a1b0c9d953aba7564ee6420889510861fac17e8305276a4ede1c786590e5d4d9e6398c7f276e31642e29366a76f31fc371845d27122a7c2da8841112a1ca4396868707424d8c5cc8371060a4b9a9dac3ad074e2a329d9c6d108ba4dd455c53b18786094442187eb18094ebe12b82a6a753095c16b53a784ae19ea9d2c181071d4cb61ef8358a53b1c94380830d250e1d249d393a5111648c444888290bbe4ea41ea8359027a4eb494e817d15ae2b8c562851b0b064cb29d6c30d27571c0439282e2a7530c343808725073205e494ed29d0b654e9e18686e70dc630fc1b883b9067e14cc37053a58e5a1ca41d08687072e096c13282671296488c3704ba18d0a2e829d1c56509b54e861c986e0a73f116c3d1539d8dce4b5a9cdc72923b21cea9bac3ad02fe46441c793750e594cae354932aa733197c2d84c998d0a32629b3cc6126ce2a7a9cbc6af0e8d4e563438728a7274e242d953078dce4c1a9c8d19110754e3e34292e4a71b1b9c9c5d15f2401459e100861097431a1c5d04c41a6f61ca4620867d0d0e459c5de5389830205f454f5387909a))) (q (q (ReplayFast.packedGroup 6 0xc1c1dc9164ab4f569c24e55bb87562a6aad8c30d2b6156e607e92d8ab6f0dc48dc55b5820656ce04a9194ab630de41ac55af8cfe522aad6c6e329a156ae05d95a984ba0292ad3c68f232a127a9f8c11127e156960a8942cab4746eca9986e08b27495c41a8592ab431234061559f862204aaaacc4232ab2109aa18c12928615676045959ca2b71a2c8ad559d81ce02caacdc2890cf556663cb8142ab2f076c1035595888e021aaa9c08f2aa5564e22284c108455646268941aab1f1c1ca02558d898a040406e55738e2a51e2947c199011a03cc9479572ab170c7c1b75589863e54ba1b5c78d0fc20daa155c4552b090a86150866d055550360128023003600aca06558789be1052ac2c1752a95560e015821d27db0c449f654eba9d6163a3c4c789039d560694081d0aaff1124213557da9e2080aabdc103092e0302abcc103018155de0819194aaeb1234287557381e611dc0595571811a02caab7c6ff0b8a543aab6c245010d54663f08798a7e305449f89518aad7022c07380ceaad351e40a65567812603ec060556584824672ab1c52f285124c649a8931010d558600c8021010d257603d807f12b9557ea3c953890f721ec429861ea60b012c1f29304aabb114c2f88516aab70fa48ac84232ab31aa4318543982b250e204cc097013219eaaabc55f2a9d539e11a94e6aaab1ea40e65553895e033aaa8c1b92815544e01a9512aa9f05ac9e8554d81f64652aa5c03b0206021a25dc4bb098e19eaa19c451286520163d98804aa1f1ab43a3544389b2119426b94430d62543aaa4c6e30e55551e26584d30cf50b1e16382cb0cf555162a78140aa8709cc05a5541805e107410e553f8102020c3148652aa7b08941b3553b889218a495c5283839e4a0c2c7553982d6157c0a65537809254d63b587e106cd20c60ae81311062163aa99c567024a0532a98c4cd256d54be1158366aa5b1344211552b843a009c06d552989a24b62a93c5210b36150a9f8d3f10261000e3fb925700061042a92c09d058e037aa91c44309a24c528c6c10d23195486164821d004e037aa8fc0390872495a6ccc08f019921a64348d99032e36921b4c15f06d1547618e815b025d546e0a89519822204faa8bc827107d545600981f0aa27495c3c58130aa2303eca87c09301b55416a8281ccaa17495c385950aaa1b03bc04680b0aa171f7c1b555098126037a94ac141252a163aa77c16529dd541e3bd80ccaa0b1e943c8813eaa07054c0a0550181ea46caa7fc025027522ee0bf9220917322e445d8086a5f34be417554fd846e0872a7dc45d0b6953e6229810d0a2953de34a86eb0e7147168e2858e8b230db441b8590a9eb1dac3f091a0a9e7199c33682d6a9e31a3430754ef823204eaa76c3b922ad53ae3fe8834a9d315a42b886e08f131e9c3c4812ea84f46eca1354e783be080aa72c1052329503e28d940ea9c70c3438283589fab0c4c13283969e03185c120860e97c313cc2758be09bd33f546f481991e01538634782a8a137383484d827321a1537e082810d09411c5e38b86e0a6cb042c9b254dd81fa4c02a6dc52127f953662a184970a81535e37d83588cb71bcc28d865aa71f4e3c94554d1a6361cdaa67c51b27c1220e30088828af729ec2bd8a74a99b059c0a654b59d4e16da2bdd4d70af54f863948ea7241915ee2bd94cd14f915ee53b857b0dae1b7c28c94b514fe29bc45c88bb0e4e19fc394888b246248342d98a7102f21ab4a6793e114e5533e537867f0e52224441494d529a2503a2bdca6f14ea4ff4539851b0cfe15eca6754d7a96a2f2a2bdd4b514fe1c042bd54d58dde160ca69c72925ff4bfc386457ba96a29fc53a845d14e21ab4a668a7d27fa29cc377867f0a3629bc2bd8a770b061ca444888290fea503c38694d1880e18d431b862f14f115ee22e8a710d5a170c2bd54cf8e523a9c2d854cda96a1d2453f52ad89d6117434b867f0e52224c4458895103e48c43b284b5255a16d2985c8410cfe4c2aa65c61b0e1a101c2bf8572a993101c27184d6a98f1ab48a54807900e222aa62c893104e1ae2a61c6ad0af5530621087030ae552fe924872aa97b1a3415354bba4921ca2a5cc4e30c6a1ae2a5ad4b50d921ba43798a73068a222c918830d117222ec39392c1073e29d4a5bc1790b6552d634a8737296722749248344a9631cb4a57c88b22a249baa56c25b0776326aa55c201077e0cf2a54c21d06ad529e07882eb016249fc3e554a5a2a24cfaa51c7030c5d52863238722a93f103c96688a1293b207c2584a6f94de29fc371874914f9526e8e7920ca933225439754979d4e16caa4ac7250e024edaa34c24d071129be53786bf14ea255453d4a6f94de51a444e86e314fa4c9c9378a78a92718d416e86baa8d349241a28a7aa82318d496a53ed8e0a1b829bfc70106ad4cfe34a93318dd61cda5e5c74b14fd2f1e36f946926620e725e1c50124b92dfe1fc83f096fb19fc397495b880a1a2c30b833b0a891946100868d05450d1633f83450ca2294c397872907420ed4371895b17062f74183933e94d7504444f495d8a4216b24adc6e30dce2f32328c3450cfe1ca43718a7c868b194496b86bf12aa19fc39783a10dce29d452983b514d6256c4ae8bc116fa0df4100868d068a185c19e8139026e0ff4201830900620be412e82a294d70ed41d08a6b0d8e) (ReplayFast.packedGroup 6 0x6049d983910cbe1f9ab23d6472cc55b4e352845910c159c622e9670a5034a040a256d18ce60a9ab67c21506ad5b36b0d8b7ead970bc415256c98d421cdab63c2f1054e506c9d456578c02595ab62c69b0c3d4f9e1e293e6ad8745847ea821c9137226c090837506b15b0638096bf877256dc99496bda2ae5aee0909420acf702041ba967aa9eb08bca7a55ef874e57ba369c2ff0da6522ab5cc25705e25852864c3c32191548611b9520ad6f0f0caf956b581fa03728a9c23705f530961e1915298433094610541f861e507a612cc3509ce3092b59c6ff0dc15ac619786e0868700fc01e8342ac030594b0056afa0763e140d98e8cad5b099c8ff56ab83024dd42d956a9a2a253dab53c23504395a9634a867f263557beaf78dd2ad4715dc2ba852708495a8639286af247d5a7e1ca867aad3b3ab47d281b320c15a6e23284a0ac5b13ac34b962cac9f573cb275699834a36f2b4bc6a70c5d5a56413884aad27010401f8616ad231bfc2b9568f81fa33ca3c4c1930f115a36300869d08ba2112294c14b0a5204aa9d5c60127551f5e3eb8896ad171c1c9605689aa9a136ab43c09901895a162bf967ead0718d4b3f5681830205ec56954938d6e449210bc217292559fe37d83730e4559f634584a0acf705341ac56798332378ab3bc68b0c2159d6b208bf8ace7116442256718d4a2112b37c05100a618caa1ec67905491ee610387b90f2d07760ee943d2bc958c63499630acdb021410e566b83be0872b34c6930c6e1bb430e43bd860e0ef497346138d1a184ab33c0cf039f4a140e756658d16183a097c113025d1e2608981590f11598e31b86ed0e1d59863458612a44b0c3491256498c025922b2fc4e72b8959763598882acb71bb430d56598c021a7442256578d3a21821fdc02f07f6581ab26c6972c9959560ca8868aca702540c756518e0a086c1ad564fa862063ab26c4e70d71197e2db865f10f9592e0bf8b64ac931bd443e42bd8f8e209c15e86bb040a4e02b23c20506c20d5a330c6a70dfa18c21c8c83d108621f43f58661072159162e1950eac8700fc01d82a0ac831abc8a5447388e61af2b1fc5012c7b1194251563b815e1a2413e563988b211fab1bcf2b1c16067c82b56358d122112237c1a520ad0fae1f5846eac67096c18383bd07393e3e0d68f8ea48f1a5c92356318c6e1aea90ec6ad24394896912839eac5f121424c867aac5b209c35e562b9fda412c0ca8dfeac53116c2db562781320302b12c77b2bc9588e08280c6ac431a6435d42c380520b0ab0fc069101613eab0ed03f1e2a064c7f2561b80a6107c018561984720872981c6730cf24c0ab0bc16b0299585610d9472a7ab1c149ea561385a649b416d561180520372b07c3132bee0e7ab06cf010ca6183ab05cc9b0ce6452ab04d2130ea5581e30b8f0104052226359861e8ccb116c33288450fd620fc44447c5a3fa146c3e241f9812a03120f5c30503f207aaafec21b2bfa0d7c1ab802d2c0b05a40a6560384361c1424983570c6a0d8438754938d560b4ca498630ac0304640a641eb84be08540f545098a161422affc17d240147563558493043618d48ea55ed91161974af655fda0f6124cafdc449084557e68a791d9279557de013802b03114bce22d92f2abeb1f0c44b531ba6361ce2af9d48b23e24f32a34c2ff074651a243dc60110f516460b18590800710cc00155f18be21d3aa75c43929d54c162179304a8cf056ca3352c18e4e4b02961c0532585218e3408862802b058c00a540983725022a97c1532a5d56b637595aca93f1a84a4f479b848a1e6aa28c45528a1221611a8884abd31bfcaf4414382ae050a2cac4410b2949ee027927aaaa703b4aa9554381e2550aaadc4432ab555160ab9544aa4303fca90545782b2515aa3dc22b28f5575622495d4a32f114c8cb55ab88d256aaa06c137281954360ca950ca8bf1124a2f541786e6505a441c69d1105517622a945ca7e71c149f9541d81ce50725d0c67f174121c6378887090cf054443348658de2219242fc6fb10bd214601e885094db15ec53655df81f6577aaa6c0932a99542607d9508a8a71bf4a29531588864c52149c44305250c261858308abdf1fac44b872cabdb462c1c455eb82fe16d2a55c6d706ad193632a86592831084e18283712955035638286a9084218cc10993f3253a0c34393871d286e19341ac85290ace4afc0a4921b09c20354ab055e98d4e514c2b68632a4c741ec10d9262abcf08f410155e5887a03e43ac55e3820e031aaf0c7b310b514d629a86e08287153c08a8142abbf024ca0d86b101b5566696c86b126010056385836c8007012c2a7801500060004acc55dd808e055c3b655db83b607caa92c0ff01be549496255d984c60b3c96255d78b761732aeac6290849574e08084c525b1574635884da8b2b058c3858594a847002c1fa4823820a56ca3bac82309f5074e3ba81d29b33041c24894228f9f06bc6cc47ab8f9e1eaaad0c1072b414636121918cab9f028c050867aab9b042c28b4309861200c2ae5c1010a1d5726342845b08f149ee0b3927aa9d753ac1fa55c781fe33caae2c45908f155468fc86bca89b11142125409aaa20454a0442d980fe5132168c2d90ce60b425f5c6ad0d5e1a9c5f555c38c021a4c43055c18c8e124aadfc25705e253cc15355bd8d5e09841f082d6a2cb)) (q (ReplayFast.packedGroup 6 0x30241e48b74a473339cbbc916124725daabbccae32eef05f45ba529388ba30f49498434a4c70c3410d926927aa498c1ab977582d24f42bb9d49b2ce31b34b38577199ce32cc8ec8c9eaedf1a1c9075391875a4e42bb6c3b9279e455c64d811b28415dae1d083b9077630fc5dd86870dce1caabb4c3ab049a0f14b9dc6a310055bae91886cd241955760bc84aca9330ff41f84c9f8e5e327c3965383833e38128e3c0db26024e0a663c1af1d5d327e3738c3f0d0e1a145dd8957193d32ce39e873b2432471c35186f319c632cc60491d7198d4d0e2d985b50a361174663956f196545c617f86e72dd5333e16e82d0943b287466744358dea10d266fd4e722b532be1d2817f26852dae170924695b31714b204a1d943a2b623f1c7e3071d28763a78a1d108232bc5b5438d84a20e3263ac1072ab9200e4018c750d8a45c263ac7390d7e200a50eca1d18ea5cec66f867f29315b7e35f924ca40719fc3954ce187561a1c12687e9112a05fc661c72b0d8a0e3a63ec6330c620fb4afd4c378e021c94336825704c6488ca4a86e12c0e0ff4a0f4c0384ae480a5dbc31304ca0e7a05fc099017d287e34584052c0d10d634e8434943b2edc61b8307199e4df46018c7d02f24ca450f8a1d2d825a2c67096df19855d9637894d0976f2dacbb28ce115b252b45db8ccf229e222c91895feaecf1a54a685765a95a2edc56c914f16d6222c9188caf199d5bc63429306a4071abc9014caf82fa16d42d9845d0a3632bcab78cc2abdb0b4c179814906ee0d52326c64d2de257b43955763807e00f41a04e719ce206fc7b7576183024e94bafc6d10b65466e377919aaebb199c26b575b80fa036a134c1e104d15d660bd838ea9971bb4a65575787720e72baad07927ea3afaba9c635080e5a5a991c1c526455d460b38576ae9f5d3c2ed80f501de09f2ba7c0f901e609f28bcd23122f11dbe1e2876e8837106c26b476f84a21dbaba6c6a30e6d5d2e0bf9200ae8b1bcc563438d87860e32b9ec3c50e795cee1d68ad8a7e71084b7c932b27e6052c90d522b8e7a1cec32e922aa6370944b38482b91424f2a365c82b0aa90e2e1d6817b26361b2c1c557398d2a1cf2b2ec4eb24e5520eb2e883e9a1f48c48c58d0ea893012c02496c4a5974ca4339874698fb0ee41cc4c7b8dda19fc31b94d298f319fcb3488070e5129ae3758a6b267d31c635684d698d3111c2134a9d953a31a262fc6f90e45130e261867a98af1a54a41924c989b0fcc29f4b2da5d208bc118870e953b2cb463e973b18f61bacba28c71153a313422d8c790d2a5ce260bc6850d921afc9659274965b2cb43a48c7a965b2a74626845b165a305c420889526d9305ea2485b4972f1b9c9564a9d965a2a740be973b18f62e5c63e86eb0dc64e2a5cbd73b18f62cb454e817d18ae210444a86e326f64e545cb8c1698af16d42d9845d0a36315cab78c5eae772cb454e817d109a1d2463e920110822254b9d86bf2e795d26090974781360642ba2ca9d18f21d3463d874b18fa4cfc44e875b165a57fc6345743880a127c7808508aadb114cab657418df61c8ab9fc4eb0cfe175c4468728ae7b493463c573b8e5219fc63c4b9792ae2e5ab9cc68109e61cdc450889d114620543ad876508fa16d42ed819515390636290818ca733009c9cc544982fa2a72a00d40123f91ede3ca87b728915cde04580ccae6b0a34a73573382da468ab98c0c503f2099c1ce479f804a01ec09d41858b064c4a00bc0170f3e0612b97c89325ad5cb631b971aa68309849a0572b8a364832b94c17f29f55c9e0889512ae4b116c422516f878e45ba237c19f08dd0fee34583faac1f0994b07401584660052b7dc5bf2df519461df8650ad8b1bc4b625537806e54dab91c2f105454aa6954907cad2f1bf4b4b57218c6a5c6ab8fc75b187902b634b80acae3b21242eb571b8d2e13ac35c57198d261ae2923c681248d5a8e2ba84452d455be638196f8ae2f1b3493a51dd89d64772b8ac4eb0d795c4e27986810d795c4634a86b8ae1f4b542028635263a14fab86c17707c54a560ab9294a42313bc25844038a8a15042019210ae0b14fc2a083ff2e0959ce3429672ae1719c425245af8d9a16bc126868310895c260bd8b60983f13cc60f5707889a1512b82c139010d0e8e1d18b8d074a29921d1c3a307522a32151c25705454ea635893a8ae07160c2eb57018aee1c0c14956ff8526150ab7ec63711055bee2908597298158a60bf96288cbf05fc32f56f9884215f2b7bc7030d5618c2b7ac281052219eab79c6950d422d2ab66cb25253a2cb2a83d2bf0a265b3401854a38cee0b5a3e4c25b297902b622c84e723ca491c35c847d046218d405680a929460bac20387c92a0e12ca432c63710c90ebe1d7963b84920b84b1d56f18c9a4c6ab77c24905c209eaa51c6ab29455bb60bf8b5cadd71f8c1c4561bac3618ca42bc6af10ad5ba603d82faadcf106c1f84327864e2242328c2f10ca14e660158186a643116435c932109612226448888b10fa48c49cc482b911220aa10bc25f042d5b9612896d28ca3095c32856e3849a58d622c9634adc318dc30d56df8d4612b691084ad23f95b7634a91fcadb7573c0c75579812a55e2b6cc2ff06515b5e1e294f6a8330f14351825128315b563148354a2e705ec1e391730e714ece17086ba8fcf0c141b883568723) (q (ReplayFast.packedGroup 6 0x640c4839a919f1d2c467807500e6076401d801b003200fc4d4818702f60eb47668ed70782095c34696ca9daf01d4039874b03b2233c00c801b030e26a40bd83ad1d9a3b5c36f83d52ec53b5e3a5874900ea00f400d804100f2150c2d686ff272e54e4adb4ecd807a00ec7e04e6d8b5a150a6ddc1b1035e3aa23d1c7a30cc65d82518c68525e5273e0dc8f7293974094190904292e71b7c2a249538dae15124a6c6df0a8525267e48e6d1ed124fe77c96791f9d229e23285148f97369477881951dad1ebe0af8f1c8f5718d42498609139518b637194d48c131a2cb49459fa63a150a287c2f12c850fb62fd901887a700f402085970a8d0a4618283712ec50a06028804d0cf219c416d400985021a2c00441f181fe454a004c0451c9a51540048fb501870404148400980123ef40f883ec80130f4c0618dbb00120a040228e4d00923dfc11d86070c123eb47bd8477127e09cc7c580ff05f50fb61e980c31b7625344e780af11a90f4e3468280852b11dc4e740c385021a34022954d1c9900260228e4d001236ec07d80c2801300241358295008a39340248f7f05923e2c140800b000e015c02d805904e63deca738317066a0cec3068f951d9a3eb48d094670fb602bc98640c3801209ac02294151c99002614a8281008a39340048dbb01f6024c14f83ed0185002614a80451c9a01247bf82c91f160ab41408009000a015402b805905d6529c3e687cb0fba1ebc93f80b50a1e3b340cf8f7307a63e548d0947b062e3dec14d94e68a1f5154316847100923dfc107821b042a01147268043007a1eac7da81010982021c28784250852167c014958e8f5711dc7dd853d1f5918b622284431f6a11dc7d6429580923dfc107821b008a39341648f8b055a001402c8f9f2d860a543168dbb294e06940ce8ecd1ebe046cba3462d80923dfc0228e4d05923e2c14a956707db01247bf821b2c820a04025868f12a648144a4429585020114726826b04ea36ec34593c685071eac0e84281808a39340248f7f28aa3464141807f052a0b3416780d7050219ea14ac28300fa01247bf945507da079414a862d04390fb67d380451c9a0a0c0808fb500fa01fc0248f7f28aa3464aa39779043a18a48da94531f7a0fb40f88973084628c41e294db13610a560228e4d050603fc7c58fa702023ed407d8dbb00fa01247bf94550ce619e40f2914b043a18a47de81f112e628c41e295b7136246a44a694e704e63dea141c0451c9a01247bf94551a320a0c14a84d319e507c60f886b71f150a5606f8029004e027404f91b52cda1092141c0451c9a01247bf94551a320b34aec954701b90a06a9d8493257107c60228e4d00923dfca2a8d1901fe08dc16482fb03e254848d780491efe08dc0228e4d01fe0b2417d8d1928aa07c4a9082831f3e02741408f7b008618ac31695252b6e55041ee8f9506b20c6c453941e83e301247bf80451c9a0b2411b80ff05f607c41ee8f9485231114260851083e30a5c6dd82951f3e0114726826b000a015402c81f10f5e1ddc05881a307c23dca140c281052254820f8c0491efe51540048d1904d65f24a908283050207c2be4c26b052a0a440f8cf9f1ef60c6c0f855218592551ca90862b2a494ba635b843f25d153fe03e808129fe4652a82c1ad02a65412be3c52f0dc15f16142932ea2571d2c5515127a25612bc89345918e161642be1c16d03b15f062a794eaab0f561c43347b98f7204faab8c76924fe0654ab855138326044ca8957bf848a496a93cc4a90ba113ee21e84fb24f2163a3d5c7ab05d55ef62a791c4af77045494a57b9848a46dab93c1512e4d1e0e3dd8782af6f17e4bd657b587561caabd9c69b29a15ec63a485c6af5f17a40ec57ad82ea0762bd5c10303b15ea62ef85bcaf4f04540a057a582e25e8e22885acaf431c243a7579fa32a1282bcec0fd03b15e6e0b5855f0b5956260ad9588af331f641b35797809a014416d56818d7647e4901564bad02592c528432783260c9abcad793183a0eb4548579387660e9c551578faf1e29a2bc8d4ef24692e76bc78a69075a2e72bc7c3ab076a2a8abc6d56123295e2e11d821caf130c7ca33432585fe0e9c19254fda9fa0d5a964c22f25915e1e18e831f21315e162288514af072b84573863715c95e060778159033e0732bbfc5210af149de2289276aefb19fc9045205a4de4814b62577ba05640fc1398de2aef300bc10c8424864f0c9c395517fa83e45fabbbc87310aa220abb8c51b26715dae34286e30c6e531496b571da2863b042579138adcf1b8c63d56678d5a1194270559589ca5596b8e95018eb6492493a86c325ad527e1ea8354a68b1164a4f53438d424cc291cc6a70dfa59ba673c1b503623d72671c44708a2135a66bc3b3240532ce1d9937b193f1f5c1944133807e5592009c133002607d22bec04f00a615f23bec77d019d31feaa684d8987f1c1c18786e09813067c04596669777014caca448d88ca12341f484da96eb11941fc96e695c708bca80484399ae2dd463f8843108222545718c9f26f60ed461f933517752dd64218841112a2b8c1d68c9e90872b8cbbb934315c6339c5ba8c7f2e962b8c5ba8c7f02fe339c42188410fd6228c9378cb319c60f143828c0904365ae43f38bbb187e0e8c9a24b7596ea339c6598ae32ee221341da8179230a2eea5bacce72472) (ReplayFast.packedGroup 6 0x351c8658df31316224a2cfc3430a1e25e41dd8951128a237a00dc59f2ade006c03a814d00321c04186835907aa06248ab48b5807600fc49d48ad8cfe5ada2cfc90511ca0b74477850f00ea01cc00d801900ee01e433f874b2ade25fc0c883d507be590c45a859f115a22f4b5b88b8920b24143a4884311de01d401e803f00f21c04b22956f143216b44bf89f30b063ccc84f83d506424412482c50f12e2239435688ef00e6006415b956f01b624841e189af22961d2ca568c4112fe252c1ea83b11d412396ab788ef00ea01e4380964512fe1d241ea83dd0b5a590c4b18981122a24a4482898711c9258eb21807500f216b4287897712d2258c49b89878b060ec48664981ac8623bc4c38981116a43224c3c01b193650848ab4983836e06fc7b14981ac8601d403c85ad11de26d44d4899f116a160c866497f8e02006c03a814d06b21b7c3a48075007a010403c8e6c92fb0c7c81148ef931a0d0c4cb87490e96460c4c388ef12fa25fc956898292fb0d0c4cb874b130e1d248c18991131a19fcab7898113064b44a6a897d185b18d44cd49fb8e024a624fbc88b23160e3c0bf8a10916b0ec445a49eb833e064c6e049d3861a0d7a4e0d1271d6526fe7888df5033e40ea4d1c2ff2831266e01f80412cc12596a1e84a092bf00ec01f825b077653824a2d14f2bea0eba49ec3c525e524ee1dd82a0868724ec287803d00820d0c49e888b22a218244af96dd137e549c4e994f7078a536c4cd493d868624ec33f8695007e523437389451142209c8ad850f007e01044af897d0c2a4d2c31a93b31279251649d8943adbe52321a1c3430e661d3c4a2893b0d2a2594b6e84f30cfe143c01e80412a4e258c94b89810dce5234449888b104e462c35e902505c2267ca56894292cb13cc33f803f008222844138c7b0d7125161a1893b0d2a1ccc01e80410e9e549c4f58fad13f5231e37188c3a91a22fea52888a868700f401d8041117e151c7ca8041117e0d0c79c893b0d2a00fc4e986e318f6454a45fd1af068624ec33f86950b7622fc4e089bf241e1bcc927817f0766266c616897c8687230c49d867f0d2a0d0c7d6861d118e25141da872e868746bc01e804125ae1cbc37186e7074227dc4c08d110685230e4498827127619fc34a803f0082230c30a96930c6a46bc34686bb12ca0b844a1893b0d2a3eb4148898292cb24ec34a850f12c63eb44b248c39116462c44987c112761a5428791af13463eb44b19025133e52b446183af1285268e445918b11261f0449d850f12ca40944d194ad118e0ebc4a2493ba3b62634373850f12e21a8c49d92d7111645448c59025236a26ba8edd29710861b8c375850f12e21a8c49d91db25ad344636f8d10a5e70944b9d52b98756200a8dad4db23fa27ca8c1c6e30dce26428b8c99b295a24f2812c3c527993b3612883c5074e45c2616c03d007e0ee48c14a29a49a27be8ec948c931711d4422493b8c12273249cd18b22a20f1c915467d8d2a1aea30ec03f00824d222cfc03d00763b346ec8ef1007a00ecb2a450f8c3a409433f80410cfa00f4a93861d0b3e4a5c39783a122c2143c49c893a8b3f167c449888b104e4544937898b13de1a54b6e894304ae47524f7d6b91295262e4c5859e8c3b19f4020803d2a4e167c8da861d24de262e4f796dd14511876020867d007a549c8da8687252e167c01f88a1113a1acc4139249229e26044c586f30d36185430b8635131a199c336861d0d76081461651b5ab8219f2812c03f0082185c346894a941b011cb9348b5876622d233ecf69204a283433e91b52572453c9ef898307564df44d152b98b3e28344459151267e28128dac59f0dc61bac01e804125ae22443fa870d0afe150c28c9338a35f00f402091b4a04b19f4812859f007e010403b80790c2a185c329868d12961a544a2920b1f5a2504b7d8942941b19f4812859f007a010450691af13ee46d629085970a8546be7d6869510853f0634a8fad88b61f1233ed025007a00ec020867d1f5a274a33ed0250b3e00fc020807700f23f0430a86530cfa2704bb89209137e5bec4de51538dd600f4020854707a615fc4df94010e19221e934830d23ae086c3828886a087475c54e5025a44e167a7dec4f32989243635094d08f5752ec440459f8f5624342cf8fbd13ad3f0601e803b00823eb27dec03d007601043a78fad8b76151c7cac5f7093d167e3d5890d146a1b8c7b48a1108b64b5c448888b0fea48c42cf4f69807e010463dc6350c29167e3d5890d146a1b8c01e80410b621464364859e921b1eac020803d2a4e27e45089297132e18244eb928b108222549ce48a7914e1292467c27521151eae46787491252233c3a58f690a42241448a8583121a248433e86e318f64b443d594d49ed300f402085431ed21d243a5807500f22b642d64f698e961d2403a803d007e010403c8f950a4216b47b485468e23160c37787109f2b1d24467803d0082150c2bf892911fa2454371973f12413dfe2e496409ef74624945467d8cfa5a4a76bc51b2935233e3a488cf1dae00f402080750ba601e42d68547007e3da68ad85bc9e3b3bdc6f081991f993b5e290803f22b6233c2e9803d008216f42a248cf8d5e01d4039803d0032010403c87490e96233c1308ed71e3a4f7436f83d90a860b5c2d68ad901b93c7600d801903113b5e46782610036))))) (q (q (q (ReplayFast.packedGroup 6 0x26a634397b4933f059c0ec499d8ce231f24cdc6e719ad265e3718c7891df044c47747e982021fa203ac46d00e907c616481f093230884acb47cf81d21f3a4c6c7012b6d262e2938b74930f039cb9b4529862214a24a0c52112810026023800887230f0c1c8498184ae5b1a4bfc2292a6d25e6336930292ef1c14afe49718d2e48424b6c6e72bdd000e0ab800292d300e498249658d02597a42bc25710ad258e19d973492bf18a49614915aa66509a471c28f1045236e1da83b115210e2692487e505fe522c32c838885c71be417148cb8032101429292230a2602ec25248c186be0d5c09296048d3f0134029891509b21a7c2e5438d82f60e3243fd14d2f8d1a7e471895f0d3e23e44888c1723de49bc39b891f0d2221fa34fc69f1182259446548c18d3e257c290894112c6210444a896511824db446d496580da01ac026804f038a076492192a092c7238c900804d00da01ac027817912c607649504963809a013c0d68961835e392a469c1812d564dd49c288d28d3f257c48a88e31232271c50d804d00a61a7c14095d090ff1c0cb37469f93fe01444b6869f242e285a34fc3c910fe1a7a4afc91512a3119496e49358a42166c2a048e3926a2894036806b009a013c0ec924311c60714950494b8cce19ac26d4945836e06fc7b6494180a6013c49dc59b0df215e248ac5cd122924de7d884af1f6924a6026804f124306dc0da8e4c922b2454026804f12023b047dd81bf22452456029804d2e39241612683ab198523f6143829b09ab1354266867a91df066ca8e48e582d254cca144875a31e1354ae34821904221d246fc019238648f2469c3c70d921b449e0873a8fef0c143fb48bd803255b23fbc70705c51e0691785ac882300ccab840118f021fdc0678011082122e61f2842f07ed22d601980f30ed5215601980e70eb11fa626080dc8e631c1c2e685728c3b01fc03e86528c271bbc34b840f0c6e186c42a84b08c130d549b383588b3f00d40198d9a8a1f1a5c413881f09ce4c82259c4590d2e12c223ac223087a058c07c91c486870adc15a90b286473a3c74382b31d590ae6279928b2462211cb8142b18d06092417082788523006436e926b247d09b6014802d031d074e07580f11b2905060ab815521f9037e01b93e280f3055c0a04077832a074ca86407584c60364052407389e6139c62a40418fd21fac4208897248a16da01fc12106bd00f613082d2807700640278cf4803f03b425780d280330a4400c401d8f82224c397401b9cce0aec8174019803200fc00d915b1399006e01f80410cfe31ec00d80750e960064477860913865c6c4369249229e56bc8b8401b80360064477850f12c2278c4de86e70d3219fc61691fb05c22504a5688fd2d6e267200cc075003623bc287803f008200644b089e30dce1a1434c874b13ba13cc96b801f11262504413801d0d71007e00d850f003225844f186990d0a23bc373807300f211c4288803b008201dc135824907620b8417d8df721b2352423a87308033006428789710d2e23bc273801f126e1a1422c807300f2006c2388511007e453c4498815104e11f435e826d04e634fc422401f8a1e00644b884e70d2e1a14477939d1126209c35c803f0082007631a86128033007403a801909ce13943a58a18803301cc2878077003e0bec03c801b08e2144400c80df007600f415882730572364a01ec689049201cc2878077003e0bec3528079003611c428888ef007a00fc78990871a920c8c190963511261caa00ec01f003a252a15cc03b1bee0adc708401f80ea23bc00e86e70572139450c8343003e17044f992cf1409007e0398079003611c428880750032143c06f803b003e0104a298425138211dc6cb43438196248215cc8ef00e601e400d84710a22006428780df007a0ac415c8e3706420c7c74f83d51d2d0ae600e82b10d0a23bc373807300f2006c238851106860adc15c84b32da6222c96b44b391de00f46828d4906420f646b043438d0a01cc03c801b08e2144447795f3135e234c1d983bb22050ac647786e70d4a01cc03c801b08e2144400c850f01be00fc69f8e7d25ae224cb3982b92139007634088ef0dce1ca427386810d4a11640398079003611c428880750032143c06f801d00ee224c445881f104e1af435c8635056212cc67d84072da65a5c157821d1d090ac62738681056e0ac46ba96d280eb006c47783430a1e01cc03c8979145e279c34c86e70cfe01d4510851509d6167c4eb92d71126209c35e82e10c3a25422cfc3430cfe143c4bc8699007600fc020948d1126209c35e82dd05c22544347896487a719e42504075868628bc00d89e711de167c4498891103e1fd41a186e70a1e25e403a807300ee01e41e985bb13ae2844273936912610f4e1a1803d00823ce41e98547146a27e42bf8f690dde1c322cfc343145e23bc3738cd711bd006e1a1850f003625e42cf89b904a223bc1d382ff145e19fc46f89f72915167e1a1801b145e19fc47786e70a1e25e434c88b50b3e288445c895112be275c96b84f32aa122e61a1867f0a1e25e434c914f1126209c35e86bb09e618d44cd89d6916b0d0c287897905ba0b8445a89508b3f0d0c00d803b0082167c4eb850108ca59f22cfc343003628bc477859f295a0d0c517867f0a1e25e434c88ef00e600ec020807705f625441d88249229e) (ReplayFast.packedGroup 6 0xc7c87d4e8f9fde3b9418f8fd89d0f06640ca8ef29d0b03fc0434e7d8e92172a736cded14925bb45954ded9bda2a6c0be8c669bdb05ec0c08aca9b2736c4700831f1bd93446713901d03323d2a4d9c04f00a20d52467c0510476021a283c1a503463bea282cf37221238540d289b284ef141c282808684e3426c467827104ee37ea467c8cf1bd926ce79b9109214626cc6c94c25984a376c82881a51de5309668881a1184938de60084e717d137d627984e51571370656b8aab09ce2ada6cbce0d1e5a067c82c4d93864229526bfc07f010a0bea0c6c6f903191996039939318e501ce0398c4b09d631121d4c3a90cc935d633686672f2d35260bf84ac8d133d7c0d98e608ccb09343448664979f2f041e48b0e93470f0c5e743a5874a268a69fd09521ce0c7c7914d11a7063c8a682c3c512d91cf6ba58841112a1cf267dc5db111a1cba2a5c6ef22aa1fd49d5861b0a961c32659c45b09e631f60be81c5231216d2612cef30346369a5d4c6ab04c2086c93488872c26026c16d4a2d81064d4a515c241048a0d02513c68109e65c6250ac685239e4a2a505c43907ed28064f796dc93eb5c1c2a049ed8b36165c50e49e582265e224efc68b09a9050e023814308664b824e8c0fd2a5127263fb94ee88e71a0441384731089218e300840f10c50e261d38388929f1a5c275894e931355bc0a64735a9b61cd437986f10d9226240bc89d11971262637986f10dd627244c449d1a63e35fa4e6c6bf0d92273239ac6eb0de61bc44c489c902f252b439a86f30de2536c65c976f17512726a56885f061a49a45db839f29da087433694e70476184239ec72f0e5a195435f924e8e7735fc39d873d108245aa3dcc30506791ede11892e8801f088c3db877f019a003400787b8839f039c0e789869367385413b90a2931f5ce49ec88429313536c662497582c654d24b7c45b296a4b5a270c5210031108611a966a84331c14354966f242e108494e821900321b6c50b846d265613840808cf30d16516200cd29d242e08ec10c84210e0a1aa4b378c7d0ae65be40a5816b13f20064270401d8d0a0ed400e916c929f175cb4a86b8928f0b84b10491b87fa04dc0184905821a53e4200851491af119c1f848d1827600ac1014897805e20ee4fb83f0902700cc01b8039006a3c1c6ce84971e051efe9e28a25193516de33f93f92db916c637385b08a2307ec465853e88ff112c288447ba3e2480a1dec31513f10e16019803908b21a04273847a83571d340d5427b8dce4e3a0d5c1ab04f61d2c51989f50c021a6c96f89d10d0a20ec407881522a2224c90c8a0b24621a1422d92d710c21cbc36186e7070a16dc4c789b302f253b213dc1ab077a279491b89d114161a1422d851b04f61efa1dec6f50d3a103c1de89d125aa18d430d9155113e1d2c9378a32877b1a74300868508b211fc409880f102a45544308893110618d446b96f1131e459c1de894e88ff1a1423f483b94161efe019803927b50e361d6838c8b6300dc01a83a72db10ef6126824913664df44ba427b901e48c42d841ab806600d41de89470d0e23441da827b0e5622543d08a01035605f448d427b877a251c46883b50d0e00cc01b827b153a093413f87bf0f82462c449890502fe280213dc6e713121b8c51583bd128e23441da868704f6277c393830705c627b476b8a00877b2344a568a9d077a00dc01a865113121f0e37382ff19650ef613d89df006625bc41d89c90d0a1f0c50a9187101e205444992d726da1b043738a2b2dca26241be83bd15391f0e3e1874b145920ee41d8a2b0f861d24516483b907628b43e1ca27140219fc3e1483b944e1d2c50a86e30cfe09ec4ef948d1126209c40bd4112e351fae40c936e8f8709ec90489de88ff00cc01c963884f7289c23f89c904f6280223fc47f153a1fac500447f902e20ec449847f19f6480a23fc4650cfe1b9c4c4868b12ae26bc4a3896f08fe21dc3e1483b8f82119433f868b135e25bc3e18817a95a251a3e1c033006e5bba23fc6990cfe1b9c4c492d512ae18d49d9894684f71fac54e867f006600dc01c845b08fe203c40b881524621f0c449872f25ae0e8436186e70b6e26240bc83072c660e744a3824704c209ec170896e8fd7289c33f8c2510761fac44b872e984b0eb4468483b944e19fc0198037184a25bc41d8947049a007413f483b944e19fc01980391076272422d872f23ce11fa41dd4750e4a28b441d891a984b309448d4cfb876a234267ac1bb02aa26e4a8c91a08f9f0adc3e74019803249da61bc019186d2eee00c8bba99af00648bf4cc3803257b263ec01927e531ee00c974298f30064b8244038032100a620c0192a0d30b600c961a978f0064a0f4b7580325a2a284c0190a1128d600c927a81ab006406a430980320c22517c0192319289600c9332944300645e34a1b80324fba50cc0192809285e00c92be85e700641794a1180324b0217cc01905f1281600c927c93ff006493549f98032486a289c0190a2527de00c922293e700648d249e780324672018c0190061021e00c808693c71c9c0c549dd82ae5ef24ebc7252d65273696985b2938f071483e49c385b250ca4e0c6af0d4e08724dec01908a249924dcc155027d241634389048f0305d43c0407781de01da4dac1152a0925e633b89788967139c25949af8e4e4d02192c6e70649)) (q (ReplayFast.packedGroup 6 0x58340fd8545247227da1a3c3470dc125766c8895c9eef06d40d98ea89d873bd482390291f9608bc4f24e859d0a3b0c0aa8eee9ea33d440d881ad1f093d467f081b51ea13dd68b58b3a9843012c0238fae983f30842758c1e9b2303d46c8495d9b2203e40788dde914f11442a2895d114d367601a803700663672213c4d9088e109a74dd4530c2a185ca288667269d39ee83286b720b939de73b8e7b1ee93a0622392aa9cf706fc8324e51836a3e424a4d003136a3e923c3c78712911e2e22881070f161452727c7010c1138fe18d83b69aff35fc7b485ac9c5706ec7e34e039ec61adc7ba4defa07e1adc83f4945a9e2539a26ece47128a3e82213c6ad09ba136423584269293252471f8e51037e3d3a604c1ad036a40124e5c1591c55215672386b71c9d1e2eab785ac8ef340dc35b904e89ef21543bd941c845b272c18e831f204d037e06f84f7087e13a43bc831f1c063e5c1168e9a8ef337bc7408f7d045b06cc60440df9ef2016481880df1f2e08b47bb40dfab4a1e2c3bc8e9b01be39ea3bcc1b30ef237fa818c22b04663df48188e809ef328347bc831f1f253de65068f78a2e345c47f081bf1ea145c60de81b91f0940c60d993f09a3308cc68c47af9f761eba7abcf5b036a4002742c15b02b205447b24e45a0623d5a71ec43707ed37de0268e849bab014404347879c7e39140db81b51c791de63c3878b0ef61de4ab584e72b3936466c880ef01ee37da6c8cdd501e640f2073cd911cce039c6ea516b89e613ac59a4e6fa2d639ba6c7c0f301da363a8b6d533292945ae4a2905c9d8b06cc7484e2b82be054c7624d81809a03ec0434cf59b0233d471547df88961f7a6c8c0ef01d236428a9c4550b5938de33f86e32d011f7e08387de914f229c28b4a2b945646643294be39dea3b7c0d88f3097c32f8471b8be29e2728347b68f5902b23c4a882c6532472021a79dc0530886021a765cdab1d963cec7988033008e054c21d81b524b13b260ac81cc9c6303ac0788d8e93bb011c4ee4d8b86fa1d3a6c0c1b3036e3b226aac1b51c9d35360d981b71f511f7eab095a086df00e41b787db0fbe1ecca1192569a331104a854d0baae6053267ac1b51c6923be15982b71c61225e0af953d0fba06c4aaa47fd822a33d21b5c701060a0d5a05bc0b706d634e21fac3d506b10dae1b586750cd21c9c2e98d850baa361c6c485bd0a6e11c46c084a1086e1ff46c183e507ea20043c7943911dd1ff66c2843708e203dc3938897025e1c6c38f8d8b1aaa08cc3fe8d290242594a3fec1592872544c3c5800b0ffa0fd244bc727112e23be0c58d28912f34640c981ad27e10dae6c28d0b0baa361c29c8d88825f111c2b1816b0b5902de44b8d850db6174c1f083df07b6361c6a68d551ada10f407c822f02c636242de80b71b060dac0b689e329b204ba05bc471009625a46c0853d092e342c67881a504ea02da1b5c5d31b120dac2de81d90cea19bc33480fd26ca137498a489786d636142e983e1112e50fc38d8d8b02ea353435b83db25124d7c6b68d7d1a9a19dc33786692a96021c67882a701fa09d467f82d7056e2e0244bc7250b521d3a2bec6dd0daa0d621b5c36b07b635b21b5c9e30e4a174c2be83e107be1d3c3848d4d1aaa34a4685831d045e23bc0ad836a825f33c46a68d551a52342c6be8275063a056c097457da2a6174c1f091050db61b542be916b2f560f7c1d086dd0daa0d5c39288970e9e246e2cd9740912f19dc08c86dd0cea19bc467823b01fa0b5c05294ef067a077c48d821d006218a444b516b8e4a1b548b5874f07be1684391516b8db61b5422a84490ae5454e36a86dd2659449e33a86690b7a14dc9b251058db61b540b381750aed43f621b928ea18b1c942e55089860a5f1a6f0cde1033a3f32199c3330dc140d681a90c50452424281ac22b045e4222818c227046640c27abd035044a413a72cc1cd250a03323f6d623232a1a2c04c478d82d62eea26fc22b2b15105e2a7954509be105a1dbc22b2a5e1f643ed87910f5a545409f412f833604bc1c3878d0fda0eda5bac30d16e9376652780af15ed21a63e581a310d126be05793da877b4bd44d78fd50779366e0cd819d1b351f2e6ec87ca9c8b3d5c7e481b31cb138fe72281bd036206ec71f4e45929206bc0d68e44801f0ad400749cfa1e2273c0d68e4ca1e33f444e78e7487f30fe401846a58d0e092422e86a521e2211441f8893241a1b0c9ca50f18d9a1b049f050e7a3b24e5240cc4eb0d2e1174258881929194366371973ea19b144c25050cb9eba5d1c725432d865a15aa864c51b25f65caa859c637299542a638293b6a143144c8fa48bd82e6042c45e509f84ae4276346867aa137093495c50958d0e5da2843c11b27d51d86279845b0d7a21b43ad97170ec1164e22082330e16164a817c289204b078410150238dbe14fa7ddc15d02c2058c7774fb18cde19d426d4fab804a036a050c09b01420b5a009c15b063e004a4e4c9c92c013e56083844b2ae93e1e22985149313058494142dba8f2533201fd269061a098438086af06ae0d7c16982db007e05a407f898925b1273e0d789ce9ed30204b744f35a14243c418f8f349b8f3b647e4819f1b8d3ce68308f350326400a799c13d254206b40d98e5e9e273e1c7d78fab1d9603d4025842f2a253c0e0bf8b2e9daf592c5994eb3a152) (ReplayFast.packedGroup 6 0x21416c80c10e4a16b47828bbb089a27d4a9c95330056048c93e8f13279e080c30a4f1387aa0f04b58834093eb1d243a585ad089a4c4403882d9010a2eec7828875247e1ab4060857f207a27d4765d6650b7937be5278a490c5a29124fad27712e60e6421680c70f964a0c92280c91d960bec1ee82c913ea14946d48f6d01ee25240d881b5219536a66d48e451bdd3b2e4ae8e031b223d4411886b71e263b2a81ec7430e961ab41ea90370a5616f4232903d09b549de2329689093d37d693b8df524894a0e4a5860ea4fb4f744bc839ea4f71adc7b644278d262a720ffd6410d5a1c942138cf301b619ac0148ce318d207fa93bd24524d741c4932cf43033e387a930cf71037e39ca92bd43127d13db680981ad1f6536466c89007035a3ea2701ce031cf741747b681bb1f95380e70189cb0d6e39ec0dd8fd2939740ec0dd8fc283a7272c43481d31b6a4a8ca048fce9c2338440cf8f30a34b47c4529400f82aa003a1e9c66d07a5460e16b94f307a511a623480a49dd305c4392874310fd26768ad899d25b935fe774915a9387270c70581951ff1270e0cb89c290eb35fc43a898c9c533d340cf8e28a04f495c81f4ef187b64f3a76ec5f72f493a6e0c587ca933b539c4ce4dd1880a127a6d9d31722b536866d98dd11dcd27ae76e89eb032a36826e8c19f1ba1383e7fe8f2f0332383a6bfc74b0b921d24a2991a51afe05dc2d6914b089a4bba6bfc5c91d36460c3a480c107c659046bf4e9b8b921d24a1f83df089a409c7788e9aa04f50fc9888085204d460e3a485c9010a03041ea83c12306553c9125259951e2a0c54492d1150d07c60f883549b93064c0cf8dc89b2b365471c52579bf2067c78a4df5ac3a1adc6fa43f98a260fe441d52558ffa433a856c2bb215948f6a73931706ad486e0cd8fcea4330c2419f5081a09e0c8418e90809eeb45ac7ba84e7168d485e7368ff89ed7012c0238f6aa3133ccc7ae49c183be270287ecf8b035a3f9a6f7cef91bc6412c8388fcf20ce41ac0ad804b21f9366e6f7907090d34abc77181951b5d03063a480c1231221a490b85ed262216b40bb852b23321a9c29b87251b365bd49a44d9b8d1e1a9c91c86fd0e4a19e446f4869a43203042f6918926221d2490d47cb90d21f2c6cd96991d9d486606085ed231214dc39294530d1a185c14385bd234e172276ec9eb1da53b6e6e1819f1da925a676e89691db5485e2f685bca34b1c6ca284085810a513a6d9c193032a36ca8c4c0c10bda1d2429b945129e1422684497c6a1d31a34b0650898662461a060c74b018137de1218df69387068c6e6478b9bc606747e740c18182531c874428595160e9c54d41ff8d5a520463840c1a1d21d240ff923f0d5a1c94a3b80c108ca1a3c33d828b050a0f8c0bb8e810f16136a060c2d913860304236809909b60a7c14b970d1d0107fe87481ff08ca1a3c93041ff8e9243a43a1923f0e4a07fc844923d07aa4622844c1711d02270c16c83d905e225e48d280db004a422409d51b59ee241840dd8fcea34b252c90c82a8a31346d41f141ff8e9207fc0bb918883ff07fc43ac16b242d07fe87486ad234a48fc392857f03fe11bc1f1924505e21e1c3468874a34b57dc921818b277e0c544fc91de83ff43a43a1872507b207fc02688fd234936460d881b51ec107fe87483d910ae1d244e186ad03fe40a426d94632daa51421a1c343064507fe3a186ad0e4a0a6c8ce846d099207fc22a8d9083ff5a5c0ff5245a48a29042798a48a48b291c52495651481399615982b71cc948fe2fd87490f0143a63a490e89c37067c70d523da4320a828d7c53b2432185a874d1af21d1488e14282970cf548660b8811f28565f1a874d45324321d2c874945129e2113490dd43f2e1a16b290cc74b0d1a0f7417b82f128a651443a991671de2393a90bc725029a1c04a3c5211ab4e03028facf2703263fd28edc66b26d5473e33396d088df473c2378ef8a39f58dc0d181a11b5d11be2378de2a36b05c41df92eaa2ff58746fa86b71d0b41c48bf90129beb41fc80f81931e99272e4e58e849b831c94b274aa59b8237d42758aa49bcf3bf46f381991fa543a687491af8bc617226c8c60b1b2146963468617054a50d41fe825d178d07fe0ff8608a343111c214519d850e4d328c6d435093d462678285ad089a53c26efc1991bbd461e0b892eaa1d31d2c874829f0532514ca288610a1d31d2ca29945121d214eca7850e98e96514ca2883d907aa0efc8c386d70a5a43a28c3c74b07aa27d42d6808102d6460e3809453272e18228bfc1931e8543a63a386670ce60a944a28ef106a9430612b9336a12f1a3c2514d95833e3652847c3050681237e18788dea1070b4416b80510cf2097c131883aa06340c4b4b504fa106430418f8f0ea07b1ab4380959f22960d64727830f2a62036441d503792e60d62818c55b28a50a7614e959aa05319aca1e5027ac82393a7f1c7250a5a50a241dc83b00613c1638d91529de305ac8a985ad010a11344a2957d03c64dfa774c71b1ef108b61168ee91dde0c6c7784e839e0a3a0c793831f212d25f6776897d206d3c16741831d06363c127d7c67f298a3c6a7c2d0d3207a06c47f14f7d82b2544a78dc6e724053a0e8478f1b064243a2146c04b00920114741423d847a0a3498b86e09ef3115492a4da9806a00e40198da89b23))) (q (q (ReplayFast.packedGroup 6 0x364437f872507aa14844eb85bd1afe1a2c8ad864b24721a9c765828711bd273e1f2842f08291a264e7868921e1380e69c8d29035e33fa6c8c0c125aa16f2610cee91a712f8e2628f2e941b1a2cb1e489782424faa31fcbc706b1030679986ff0a4239dc799904f0c7e55bc39286ff2112167429083db1d1245fc1168e8528ee52143c3854513ae182c2af8fe328f2509c1829641018118fe79986ff0e4a413c1ed8e890b361484844863f2ade52144eb8e770a8a2a943058607141a157c7f194531dd60c1444b4a0d9f0a0f547b68ec28c7f3ccc82783db1d12166c79a90310e4a1bfc84485210abe156c73b8e031ea2364407a82310d6e18fc5f18c21141a3df47ac4c1fa02a06c488e48979afe58245528c1f21762f8c80a90fb223a3acc44b504f87b63a2479987250dfe1484827956f211239dca428f751d09413e799859b0afe293c524956f21b2290a81ec1211f253a2681e859b0a42413c381874f0e4a55bc2868e890d1646ba827c4510c3a35fc28b503d8b361d3cab792d50a1940de37191fa91831b7c4604c3784be30da3d7c1590f5d40a62f79126939f05e44e744df82b6137a4a3c683128d405e33f971a84430884a034f0d813a3c32808c15128d93e4e38093e49f1705b4bd54d8f81ee363a7c1c2212bb5270611a89c0815b1a0405642bd8d320af2193c6e7064d0e2e1e3838a882303bc20847b781f21eda7a6c6932ed530b63818c2c9ca339448774f099e1209cc6d84e419d1a39040dd8e529dd335f40d88d289a1334247748d3693075abc4c18e41036a399a73bce790315355673b8d4d1aa927ae04c89ea9d6b012c0228eb49e97042c28a4f35a286439435b914681a70adc07580d3251a0baa799c59b0e9d3cbe08097849d1352142864e798e4e4e82000c0012a0538ce7198e89063e39e24f5c9eb23293c1e78390292eb93c5636e90889e2710fc3214f0d859a46aa70dce1b1e7d307e83992a7183d19f68f591f70cf93c1e81482a50ce6135a782d11d2926435a72dce5b20253bfe333866d05a53bae77580f701ea437a775d04101f241ca098c15902613ba60c98d268ef31de48234d0d9a02341c35b8d0c9dbb182c1524edb9e2a1adc7a64ec59d8a3b6c77c81971dc53b6e76281a124353b16795905703263fe2754d0d1222a1adc8864ea182be054c7c94e8ba03a3d2c0c9907c9d0735a40cb8d269cb73f9435b901e9047208c237431b9e563c7c18d8f069c8f28948ff4d9b88da56a269dd0271bbe1adc9328d9a9a6b34d469686b71a7538c601a91689c53522435e4e11a29a0d6230bc1fb0c2d377e714907e8c7f18fc31c8ade92c3377c82040e792c2039a6efcec51f15372676d81950326368a6d5cdab1dbe37247e54dab9bbe37240ca8daa9bbf377c77a4df5a1fa41024b9c973209d37be812867a9b531a3c8d4818a99eb0c4c0184be19c2241724fad0171cc612bc80849eb8d1e0a2c33d49c393d63baa4b9d0811e1a0c6c77f496181ea38c24a4ca21267924fe34790970a6e1282453c1990336382a43ac68f054d21a6333970a801f03ac00741d383a63d6472d81bf1ffd074e43481d31c8d21a60de81b91f411fb67458fdf03723e0a3c5cf9b1d3e06e47fa43918a360e421fec9c30f16415a1a1c19703263cba191c07100da16b217dd19d262d0b161209316845b21a449f41ffa3123ccc4b092a083a706ec75440df87fa20ea060cbe1183e0d0c19190ad1e69029605294c710e902960528875097a1d0c3a4874b08a216b40bb82d90a2e119491f80850d5a030439280df07c60bec96a91970d1619ec162863281bf21d405284bd0e861d2c228874905b2145c2328edd0d5a030439280df28a2456c202868b0cf618cc99794e7114e14acb5840df8e921d2c052845105b24b5428b40a58e961d2404282d910ea02940b885390b5a2eec98880df288607fa06fcee9014b21d4a63923f0e961d2416c887501821c943a180a52b66062c0e980df061a1fb206fd5f72486062c16c95b32a9e02142bf85bd08de49144a4814f02ee0f8c9a882fb0406496497a83bd045a3a0c4b980f724ae33d430380de9293021416c85ad177611344b9839725ea25e23f6d18d0a561b820e9c0a50316553c3a183d527c902963a18875247e1d2c3a4808505b21ab4060872513ea05ac0bb80a507c60bec0e9863528a21fb43e589490f0e339e6f786871471252626882c90c65074e3a58df5014a03043a58749247e27d40bb83e302d601b43a188750e4a25440e9460d9d42065c72f41d385b2021417d857f018e1f2c03a92450f0e133426882c9058e074c6d48f6d01ee339c4a441d3a86a0ff4306830924b208b46738f34814b27d40bb816b00da1d0c43a923f0e961d2404282d901820f64052945103a614ac2de919922b63b2e197931683a712a42bf8951018e3b2c2688787248a074cb0e4ecb8d5a1c9431990370a5a50d430381e71d9613541668cf29d97136c33c89f905ae560a052c3d913ea05dc0b5806d01061d0c43a923f0e961d2404282d90d5a03043928f05014a37d629b8eca814b46b4268857f1bea0294997962f206d029624f84a328b614b4a1a83e92ab653cc05281e72b0600c2782c3d913ea05ac0368875247e1d2c3a4808505b203042bf96971e0a14dc81e4f0592a237d60638df51c06364493d8f5093eb1d0c43a874b0e92) (ReplayFast.packedGroup 6 0x2a7298dd411233506163718184a62318d480b530d89d612d2982d5a910754c0e1708e88a28714342de9142a39715fc8e551dd8d2e47728bad1a122e9222628d8888970f0eb45c350c7aace08b2461c6e51185422e4e6938c9e2f431c845831f1e2d3a1e28d917911163a1a97fc6a323c54bce96a94b912a12f061d983ad17813a1e743924e97233f5450f48db91b60ecc5c844018c9e1002226c64f29e211343915263832638e21f7c3ef085547660138a1ea09740fc7f281951bf13c7e78f904b033e37fa8e8c687175d45d6938842a98871a1c8ba4ba38e0a498a5c4d21f27be4f4c5d145118b4a16ec8ad84050a2102a6054875092e30ed41d98b88907b1b8c405c6e7188513f640584fc8d6b1f04b1d465f8d060b84124827c8c771b5c2a1461b8dc61c322aac6e30dde0bfc32f937a8aa30814a0b44efa2b65c3c0fd88ca89d34d0c8ec93de8957201cb7e440b92ca1ae41f992f284a7180433f86e30c6e1bb49018e371126224435988270fea59a430d86b92cc61c34111840b09de12ac0b1876b108a1eec1288253040d12de37194af24050956207869d0dea180428d845d23a220fc41e881f0d6620a425b84b112e2220c2a885550d6a13a431d95dd26365a343bf825501994bee420889527bd4bce31a94f08cbf222c918865f1121232e34788ca8cbf146c32f401d849a00724f7c6e313dd4bbe1d983ad181d4ba61d983ad18254b860bf92d30cae16d23f8c7550fe14b4e395888b246205fc2da85b30cc61b443f152c18e92287295fc68f053a128295cd2cf15954ade28d94b694631b9c518477581da1dd4a054fa3861a3e8c37d9286a55f416c50e52ab8dee1aac287c6810a1d4a860f6915aa533227c99f51d182fe474294bc51b2c514a3e382821b0fcd4a3631b8e36a0b719fc37197668da71b9c3694ffd8dee52826ebc6af007937266e48dd69c37386c8354fd38f9614e41fe4efd8dc64bfc9ef4ee79dce065c0cd8efc9dcf3b9c0d08fd286873ff41a1905a9ddf146ca4b4e1fa0e2404c0ca8e1e84230844a394e878caa1cba6edc3791365371e9128c729b4f371c7438ddb0326369a6ebceef1bae06647e24dfb9bf64102942ce211e8a067c8394d979b2e141c6f281a11b61471e9589027056e36528b5c1df13ed440e4fb93c49c0b3fc479181991c093c664fc883a995b12bc6564dfd9bfa3c640cc8fe89ee70e7c1e04c099ee63024831505f8e02543c7675001936618fa7e6cb29074e2c5a7d1ce4727893e6e224953f119d3d667fa910303763e6a6d2c0350066369246bc9b306b218fc36f88d69eaf08fc1014b939736160c5c94ecf810601ec28a4e7b9eb239ea717ce2f037a3b3a765d241238d3aae8b58eca9cbb3d5c7e6905f03763dba724ce5d1c923e8c0dc8eaa9c9306ec0de8e489f434a1475781bb1c993d6e11794a69cd33e847344e5d9cba40040df8f5aa51341e40d89120a50b06f475749f393e65562941c1b7037a3f3a7d3c0932a22085401842d5a9ce0b5275bc04b008a3ada7b9cc091ee53abe757900503723e9a7dcd1211f7206ec80d51598df64eda227c44f119d39c68ac8e70a4fb1fa40149592a4f70acc11192f8998f49ec0d88cc6a4f740140db8e60981349ec6048f5e993319fc64c4fa19f8a06f48224f599eb206c40d68fa09eb33ffc0da8f58a4f706c40d68fa69eaf4ddc7ab525993ee4d5c0185207a4b2481a93bceaf1f4e06cc831526582fe3fe2930d2f706b149661d983b5171548fe91f83b5075a2e52756cead24c25a72142c285075a0ecc60a52518c8e59fa30bc68d0c2d49167b483e2a47f56ec53044c38916130a90dc3290faf1f5c395520795160ec453051fb8df656c28a3c6e705fe1f8a1aec10706ba578a75ed1471d790d76997835c9ee73f440dd8f72936b03dc4da51f7a842326a8dad1b507c5451e75c85d51ce53ede0b081531f6d451636b853ea20344048a3870b228947b654f83ab14c946d61bc874ea35f0eac52e51ab91b629a2482c9050a1946a6bc983ad1839465e358909ea31b1c4c370518997320ec460c517f8c6e2a728b8c6fb0c1145a610d835485ab409416a5159836a06dc7244d1982c634621f8c44b088a0fc2134c67b013209a21bbc37706ea021a5c3c3b5170d449e1d583b11501446e88f911b0baa4182750c6e327110e068ac860e82833a840a08f7086ff0e041bf50fda21e415c2ea910aa1df43bc83e50f184b200c2877d1430baa4512872cf3721e60c7c85150d99cea06fc7b950cba00a3cdc0cc8e149e6b192c253964e9e1734dc0ca8cee9bf73c5c0cf8dfa9df702ec1fc4d959b2a39ca774d0cb1df637940cc8fd09c6b3cd41e38ee891df23bc78582b51c69432e8658ee5032a36c2865c19f0326373a856c68b2c0d425e0808514a1031a1c12687e2a0ff413c8da4eada0fe06d40d98eaca0ff3e940db8e4aa09f413c0da81ad2005413e7ae81b11f493f8e7f1903f01e2378a7f1c0f501de37e27c2c3c312d93df6026805309b13db683e8ec1035e407279acb2f078a2c22446c1c50bb222349bd4f2fa3de49ba1bfc37f010d3bae8f692070e593ba61e48bda9d972cf42728b4a858f4adc1634ec388ca24fa165c2cb231d3ace33f92509d1319fcaa88b7c81830f640604e778d2a1a4c5b94e41a6761cba6c8d1711c81192e3348675094103062cd80c10e9e)) (q (ReplayFast.packedGroup 6 0x1d143a190c5051638448b4807b053f1a34679428b8b9213341e085cb0e8643148cb81e6803f007c0a085cb03c20f043a290c503160a7ca77828a853f05042e587430e8a07841ea801f0782215c14f9239031617246cd835907ea0d5480086df1b7e11aca4c43598c5e107431f429f83160f0486285cb03ce0a2e11685bd26c246748ad41e783ce393a00fc141218a51dc0a085cb03c20f043a28743218a007c2aa812380f655a2069c14d0056048ca54401f83c20f540a085cb0e861d141e0885706b21ebc14f8299051609ac2e484a9218a062c3c3855b234e3b6cbd484c90972587479c903501a6007c7368e5e8ab7172c1e0885707aa1d143a1860900fa155614f90c509363b6a1acc3c1053e43142e485cb29de0d6491c8edb013211ac31f449ba6c2589a1acd4ef0c12079e0408e1083c305042e58743218a062c1f181e113d61f2a0f0c1410b961d1486285c903c25534a8884cd213d07860a085cb07c61d0c862818b03c253bc0b495331d8a4bb42de41e18282172c1f187450e8643142e4818b03ce48e41ac8ec50b7a126ca3580990aaa07848ad455593ee53621acd0c513d5079e0c581e71d8a16f4248848709b63c7496a85232afd0d1e58e8b2f0aaa2d820f3c3e325ee14940b783468283062c0a083db26be0f841ef83590aae15742ad855f2f5a05d4035810301fa1d3c39287451b4640c4319933b13ae079c6e888570542476cac1860b260937460c58b87143e16f47054da383163844727852910ae420c5c385371c150d660a083df0e9e1c9437f83590ace53bc0b3814b284e368c1ab4915a13e539a1acc5c50dfe1c9448a83591dea37426fecebd1c15374636f8da3a4663c742de49158dfe1c941ac86df0af20a4c99d92b291bf51e448a43a59b4637f21afc52125c50bbe5bb8b09163a0e945974141831614840a082ef07aa1f2c97b811d13ae1d3a177c1410a42062c17783d907fa1f2c2de94ef0a7214f43a787250dfe17143a2857900a64bac4eb8ecf06be078c8ad435f8d1e4d4a177c1410a4215240c5835f2c560ff411683c129de09ac3a787250dfe55bc177908911bd0bbe286907f05de3dd470f48df9ba23b3c976435f8a4216f41f183c10d1e1d3c39286ff0e8a0d7c2ad855f0a6e275c4d988d704ba237a1afc5bd0a420d7c71fd4ef1e390d7e0a083e307821d3c3a2956f0dfe1c942de85210af23c74029868f25d63b3c9a9414182820f540c5874f0e4a1bfc3a2835f1d8a27ae08f92f6890b062c5c3835d1c7d120e05e8483233e48421afc5bd25aa0914a35902f22b50d1e8a6834706bd05060c5814107421d3cab7941b090a157c0608787165e2d2c4218b6125f65ca2242c74f0e8a05041e0956f0dfe1c9414f89eb1db602642428547204653bc1fa49eb87820a7cbd48487017a27aa0a0c18b028215742ce874f0e4a1d141f1849925d63b120a0c18b0e9e1c9437f85c50e8a0f8c0a094ef09323b120a0c1050a4215e48cf84990316050471fd0fd242d0506a0d818b0f0e2e1c142936325de09ac14784eb21f2429c8388fb3028238fa24cc4990b792846508839e9e7b3cdc0cf90629e5350c4b294f258b7a431a790d4ef0e0e48d278ec4050a853c46767813a9deb1c0c99d4dad9b5a3c726f3cbb105c22fea6d0cda11bcd3b9e0cf8e249dab3c44861831f2109370e29093569b47368c0ce81a51da9368e6d1819b1b853b86314978a93ff497c8834485890a0faa3e6d0eb1fda06746ff4795a8b6128c4ff839e85df412c1178fe305de1f343ca8ef51ee236e40ca8f5c850703d41414e019c023c8274fc16302b63ca2696c0eb01f23a7a680cd011a593b7e01c8f249c331c9cb4f4d9f9c32067c79e48999b3e226276dc28b053e19ea75ed3631cb6066c76d8f42943315d40298a189c17382c9a78ff89d6b41840ca8e129c47388c0ca9076803f3a1475a8ebd056e007c2ea8f470326406200fd06b1df241dc00f80352c493b4621e84312269000602387a50f521e44000876c8b473cfc0c9900c887f10fc2d19141087644a2763c3d5047e3f543e482029b7f3e6c314861c9b5b36fc6d681951dc136fe0cf81931b95367e6df8d9f032a3b426dfc19f032636fa692cee71f85347676f8ec69a0334740c98d009a0f34940c98d06887f10f421f47af8f5e3eec7e54b8787662e1a776d0551dda3fda829c0830275412625391829f97412477bc15b02be3bda21fc437087e44ba2d1c439088244b22d0c5a30b42021a793c6470c1d390e02380451c853c8e8288ff103263c8a704cff71c1206647944ec7a3ea414a6dbcec71eaa06646db4ef582aa0512776c1951c11381e7fa8f270332381a0f1c1e321593b9e0cd8eec9dbf3b9c0cb81a11dbd3b9e7e5819b1de90d0e7738342a09b1484b7f96909c0341340cf8e00a6af53bc29c85769e5b10f48e24e0d9ff63cb40cc8e0ca6a753bc29e835907a6237a24cc1052f8a51aa12cc259093612642a3534f83323caa9a6c4890a850966a6c809904b255da6f9cf0f1be606647ef5349848237be3458deea67705b4975425993ee096499d867aa6830a9c15081e113ee182c2a1533b890e4cceb1785469ef713cc7bd532d849a595a995c4eb2e054c8635386fd0a1d44c6898854f1f654c7e7a39077033e388a8fcc637291a47e480b462da33618b444086572e3d4c7631a84072d2e) (q (ReplayFast.packedGroup 6 0x7c4c680bf83ca048c067932f00f619cc33b866d2d0e0d74aa680bf003e0ee416f82ed11ca54cc33c86730cee19b418293b706a60d04168826885db19cc33b866d2d0e56dc36b94d885bf01ec33c86731d02136caeb41e58246033c997807b003e07948b68123003e033c4c681e58cda19cc33b835d0cf25a1c24e932f00d6553404c801f0b9a136c24683090aca172a067c677003e0b7c06780e793922632067c3d9003e0ee409182df07aa033c786836a819f007c1dc812305be0f3c0c583d51386039c24c818b0e86007c33b955f0f5e36b40278dc9045e369c3998317292a0dac1b3856703ca1f643ee85bd0b921dec3b987a925aa11c40f48405095236fc04482ed07a2033c95181d1079a0b84a2043cd9086160c5ab42ed845e0d9c3ec87730ef60bb426180d1079a4a8c0bd8969033e3632261c3c305c22e4c5ca42ed90860bb41e18c610b0631ca24cc01f131a0b7a1e7c6730cda08b43a18dc085db08bc17691c106cd0e560af88d685bf19dc00f87f70b95048e1df801e81bf1b7409396da803f037c0919157003d037e00f874f07aa1d0c7c980df00f654cc9e140df803e037c09183bb265e47fa0a3c6d91e29048e06f801f0e4e1d3c3a1943127d5037e1ca801f22ae0f6c1ca801f230a1c9c06f92410f960e6436c831525d64bdc92240df803e1d3c1ea84c307aa0e546e483d91386369c00f874f0e661d0c0918bb7230a1c9c1c1926923fe0c347c989fb250e0f3c33c826729ce1fcc6ce87dd05be0a8c6d680151b4236fc11d80df2a66126206fc14701be00c216fc22f02460e54421892316d22bd458e8b0905be0d943b6842d0b165e6c6d64123872a007c8ab812329de007c3a783d51f25048e1ca801f22ae0f6c1ca801f0f961d3c3a183d907aa1d144e18dc91b4e1f2c1dd872724d247fc7c989fb0cda099ca7388fd01c633cc2e2812291fb23f40db81b11b1a067c71648fd9c5e4a8c0de82b71b7a3efc139831f16f5235e0aa81631edd1e6e3cd81bb036a3f123cdcf6503623d4a31fcf5113963d8a317c30d0e0e0fd227bc4c5258d12e60518188872b007c1ca84f7097218fc9af922f2e66490c2de862f021228140ec88d71ed256f497a85cd0dbe1e6c1de48d7a77e1b7c78e463f8c7e5372317c4f72bee007c1ca874f0e8a18bc3cfca1f0b7918fe9f4831525e912e600f8395097218fa3cdc4950a8512e664d942102420f7425c463f872a007c27b85bd07c63b1c8ad44f7872a13dc00f874f07be18fa3c6c10b233d18fe64d96bb1f2518be8ed91de8b5b0ecc1da8ae88ab70d54a71821c89ef007c1ca846f0ad61d3c261d4ef1f250e561ed83950ad653bc00f84b99f261d3a1cac01f07760e542de95f7143d122e4df86b71c2d12069b084da872b007c3a783d907aa1d142408395207a4fa21cad0271e3e08bc00f92b10e9e0e546ca82d7056e156c3d792b11b2a122c9ac85c889170adc93584a9008a4c7c21e84f71bc606dc2ea8b0489033c7c813801f25621d3c1ca95d31b2a0b5c15b855b0a8e007c25c850d0916120470c44b9803e1d3cae9855b072a1c9c2e284b91c32130c3038a2d1bbe4c7c9e8870b1d5a2c2a2adc57f0ab60a8c584455ba562365475681b72aae41da2aac5550ab638ac7b3455d9d623534832455b836a06c47aa4555a0a23e640d68ff088d746a42358bc08937126c70344cd82ce034a264c0e30f3e038224dcdf30d6e383a24cd583284d12161d983ad161d120e74e8f9903723fc2235c3c507662f3a20ecb25078a2bfa1acc3591a4a065c0d08ed286b340e478781931fbd0d1e01c80331bb90c8e117822921190aa67ba8b6885470304052429f82125f0a14bceed1bc2068c0cb8dca8517376459f4259810623420f4c9f71e39078634785032c7a050629e969a810b1e6c78e401f831605042e585c9218a1d0c3a2801f07b64d7c1ef808503c207a407e84cd04b2427c14f41e98316007c1ed83df010a05042e485cb0e860f840f0935f0e8a07a412ccb871c1643142de93611bde456a0f8c2a3108507a63c0922f0316366c0f482a1245e062c2a3860b080a57346fe41e98b7a1a3c96a840521d248e49a041e182da53bc7084085803e05043c085cb0e8a43140428103265e4fdc7c5946b2665021600f8141218a040c1ef83e107b6172c3a28743010a0784346962683c34314081899f28ee17249b080bb053a0784246848311ad078605d810303b201b431f4085803e05042e587451f16431408181d900da1e0412c85bc803f05042e587450b92062c00f83d903d20b640528323010a210c1518fd3052e1e1c0b5878d137a07820f4c01f07ba0f640a085cb0e8a1d0c86285c903160a2c1fe87cb0b7a14f4a77936103d21314b4d868f03e107a60c587cb07fa14cc29e81e925d61b840408db283d31a3cad592eb023e1b84b7a82a92d3601b40f484bd1e310a5eaa682f12a210a2e00f83d90282172c3a290c505161264242428b852e0414862962726c2488a00fc1410b961d143a190c50b92062c00f80a510860a2c1e082a3068e422411685bd1d86557c5f18786868f0b642aa42a3868e2d5a145c08505b20f8c0bb85ad177611447e990c503c25534ab39511099a1a3c60189150545078686284db1296126a00fc141218a17240c581e107aa0f0400f835929de0a2a1accf2511fa456a145c3c10b96) (ReplayFast.packedGroup 6 0x4ff49e18cbd13d21c143648cb883bb1a145d888930f82336c5078a130a0e30cc9fe93c3295a32fc3828bb319aa0ebc0ee450787720c1c99a97311b2d11d62e993c50a0e11d442189d9194111d60be8eb31946353437184a9291a11d44458c9124624882283c17d07e6116c34285b5107e210440a889527b6141c9e94bb1a60e4f4c96b83b50dc62ec499a8c3097c714c49e24bbba9065caa4b7c3b512dd1b463688aa8972b2abc568928b158d29568938a57074e2952575d3df27a6328a4ecc6eb0dc6457caff496f875a2baa481c3c707922f72432cb5b16f22d945a0851b0dc631d44b7435b860a0d6a405cb5f17522c0a368cab12ee22a9a364c6e3291a22443fa8893104e19fcb7389971e9a58c4b318049044613d440540ada6e6224a00ec74d015a00745678aad0e96187e4218ae52ee2482c99c91ef158a2ae428c926f0b7e530456e401d8e9a02b400e8c930c1e1d2c66c460f8d0a210c37192d7111645445b086eb27762fe4750926f078e334c5d48c6a803b1d2c3a680ad10861b8c3078b3d16ee4b5cbb8920b112622445ab8b4b0d661fd429085bf29822dbc34d8707299618d4a6d94f10c2a07b400e460f8e9a02b442186e30bbe183c65095ff0dd6457a307c17d10861b8c96b896f1126222c28c86c90da2146c3599231231657fca7d8cc9196a530467287070ae6101c20c94db19020eb41c697591816091c32e86b10c3e081466140ad8e9a02b430787f10e962b4a3f8c8c715a1183e307874b17c1183e3a5860f0dc6523444591510fe24cfc55847f18c1e1b8ca46888b22a248c494588650fe2060441194db1545219699f8ac88c1f2abc4118ae683bb1b8ca4688910fea224c413867f0d2618dcb7389971e9a58c4b31854b0b1208940ee43a98dda2e4a056c74b0bbe1d3433f83a90c1e14844818b6316722d94371948d1126205440f86b3104e536c59483ad127a2c0c3838573080e21945af94c1015a2d12481c74d0752183c2ef94db120525c68598a9c9207062c383923518422724959460f8e9636343a5860f0dc652344459151267e1d2c2ef8903031625a4ab38c092c023ba2481cc970dc6523444987c1102a52b4bb6897117664794b1d8cab17fa221c358826122c233541ec929f132d183e65e8cdb2dba22749248b7d13360eb4618976d18d90ea63a5874d0752177c3078707120510763838573080e21944ec94c10839276658383c51539183e29087070fee0dc4182857306ae19a46df860e93ab1b64481cdc3256511d6371948d11221fd444988270a9219fc4ec89d5190e530464e86930c6e5b9c4cb96312cc611d435c480b82c63cb23f8c6e3291a222c91891f2879752b45df43a990162f8c371948d1126222c3e0923122a22eec4df977123d62cdc1d4896f172a05e463d9185162a2bbc1d7926916010ea6bb886e3291a222c918915122fa2d0c34a8893104e1f0433f86cd0a3e1474b92824707962c9c1d6893d07522c0457786b123aa0bc41698a6316a90f2e4838903070631ec58a94ad15de0ebc127824b0fe20f2a5ddd23117c61b8c5ad8b410a364a5c4b78b3302f231ec8c28b2115f20ebc5dd4be3967e2de47e08b58901705f440586e3291a222c91895ff24423094648480b82fa3acc6658ca3259e2f8c4054d8d96c6231c5b24d4d99462d0464386e302fa349698594fa998f046c9f44c7ba81a0ee419894ec98eb05f476b4c2588b64b3c2da817d16b52f8e22d85b5108222545be948d076a1b8c9a58bbe97c3291c520882314a10b1e8c780ff058d2f0659c964d16892eee9348b0c972b2cdc593962916a12e4e34996e094c708144cb401d967a2cbc00e8af4945b0efc9e74a05981a0f0c64149eb8f9636ac6d083d913d5122e6128be107b2122a4f5c6b7138527969ef8b3e93bf0a9c178952493bb2cfc2738b4c93971bacba249bf8dd61bcc5ac49bd8dd61c3a4cecb4109ce2d3a4b4c969198e3f440de8e7492d3331c831495f9e7a3852246c1530919252e1d391468a231a3c28849238e96417a47ec04d1f4d23960bc8fa0876f054c1db476d8b761db20f0c0bd03c1230636b88c091af058c77b4823a3de305c92640ad855a02b23f9c95113391d863408760876f06d41db47dd81d239620a1c15702851b2e37a86ca8f5311244af477388662772193c3b3064d1db63458c7a8ed3208c76244178866105a2b7c6872135004e11580128a2f08ac4f244c3953a0eac531449d8dea5eca09fc115035a04fa24cc7690f6622e2246c1b303a111a6120833c87a3124463a43cf96862d449058b3686d701c4035851686cf3a0c69b4341a3721ee41aa87052d4d0cc60c5942123790c261b887b885db1c1c9db8567237102fe1ed80be85bf15bc2b3933c85533aac15442698dc647e205fc0bf03cb1c943a740bf803e02fc073874e8247131428640cf9e6241740c98ffe817f1d3c00f80bf131a52540a49532817f02fc3a78725019e1d149b091e8819f1d3c09180cf003e031c03d916d1319033e00f80bf0772033c3a783d503ca16f439287f713be17220f2c18b0b7a11a4182949506d626cc8b58340819f007c1dc818b045902fe33986770cda007c09180cf2a9a0d74b4380bf0662079429986e10e861d3a0f2c6790cee19b424e81e50e8614d20f2c6790ce619dc2e693a30b9502fe09180cf265e01ec00f80bf22da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c64736894a8d6b1ad49478b668d6b2da4b208b6d0d2a16e45798a49031a2cac1d686b516762d4c6a48b5c9677487c23ac59b08e91ad6b208b6d0de22da40c68b2b14920eb495745b9ac8216e41df82f1236a4f3c7c597c301fa56fa2dccb190dce29240c68b2b075a2da433f96412d722db45b38e772ec90636a568b6914922bcc1da818d16da1d24a298a1d16ce1a4c946899705ba0b841028dd7160906365248af3076a2da46488a1d031a2c1464e8b19133616e444986b5167532763939165139247ea2dccb6905c2092452483b50dce266c13c889303da209c34585b9128d06365248af3076a063464b8b471dd62d7264bc2610e4e1ac464ac46523d106366488a1d16762da49be869516ba3eb40c68b5299231cccbd04b95ac1e287a0c6cb95031930b6a3c85592c2d2f1e17185ca8433475c10c42178e0e475410d907b0d56085c131841f185a2f1c0a593d4991f1c143294c8d887a5182645c43d02c61daa644c4cf2629321e5548a930302290263dc02520a531d608a89b898df131484b4c47a39e476c84f4c3388a6233a612c12127d120ce419858e981712f498a49e7848a279a5fec1490e0e16742bb4937926e39322c9c1630b252f8e80e85e520252f2e35886ab052529565c38a548bbb17842ee42798d0e2ec4afa8278973f2dd4994473f809e1cfa5cac52129de1c244f68f1d29de16f449a482b896a207c4154b37a642224a2abc55701492bae3fb801e954f1a04b264a7f88ba1a1c996888b135129f6349928c94f329d453c874b192129e653c8aa694f71b8c37596a494f329e46238a7d295a2e7c3438b3714fe323c3718a7b0e5529fe3a68a7494fb0ed4a568b9e94f7222c91895ff191129e659b83ad22de32222ffc01d0bfd29de1d69191049a33841c788412ebd29d65538b37191216f40be8a75188e062c575901d1cfa02fa53aca7519162cdc2de8aa7038a1d246478a7728a641f4917935f0f020f7c329910094ef2a9c53a87492eda007a53acb3719122a9c0be8c911d663232539c3bf01cf039c9e74a71878e0e9c49c8389111622748bb4a6da66e4b1407149b587860f24551482d90821d9441692210bb2175c4da9252947729d45378a7f14da234c51d4a6f947629cc5388a75179629dc53792ad14f529ce53c8a7514da29bc2e28a73172a29ec33f8eef0e5129e65e58a770e021d2453e8a7b28a6543c53c826914e12f2e5e58a7b14da29d45ca8eb297c319fca674bc18dbe14cc19f434186e20d025d9c6e7074e56bc17f8c9e8f071e0c4c34bb18d0e1caa5d0cacf15ca29348b78a9e9397272c56486ef15cd2e560bf818114752bae1d69264945b0974878401b9cca006a008c0ed095e0042508c6e329a5283eb258aa318ea31ba2eec5dd003927a65a28b5111062d7a20dc9f9083600c24f2c699260527762498acc939b49a458449af82fa3c0a4cec5212d212196b54886a8fe308bc9aa836c8f13040496c46d19b3e41a230fc67f2e2100762f8801c8c1f1b245b9401d8b7600722bdc3a122ad0d6637183588aa319fc371834288eb224c359968308e9141e1838a1088eb1544438441d87ca10521acd647132d0d0e1d692d285df27640f8884284f727349c341f182fa3aca00ec74b0039077639b926f0de62b0a062c67f0d0a2ab200ec0c5003a0fcc298841d0e9a07742ef82ef04f60d640f8834303022a4a177c5d315622b9c1778ae483bb1d3406281dc883b007429880c508ea4ff40ee435997c229321a1c8230c3d0bbe37192d71126205446e85490d92259457094c11579077617781dc85f349a42bd42ef93960be4177889d24990be656788432ee22b12177d2490eb62e549b686d084f709ec567861f155909ee75987f083e31fc456741dd95922ac456992d115cd03163a5874d0bbe077400e853d0a62283c06240c7875a0ed45cd40c5818a0e841d683b3279e2c3a062c0c503160fcc2e989e51126222c40a918b018e141c51687070ae648d422181490d1a0be40f886eb068609ec17743438316279444988151116462c3599151018e0fcc2838a2d0e0e15cc34681f129ee09ec20e8eeb12ca2ce213dc68d0886095cb5c82930d624ea416980d7242637520f8c3f310862cfc58f8b3116c619fc65793db048e029c76e89ea818f21944df8a2d03e2416c13d40c592de279444988270d6620541f9899d0316174c5d089af0d2a1e241e087cb1a3a03140639623012e01f41ac86b70686458c30794c123aa2f044ee8f231dd61072307c96f0c1e26723c4c3f312de27944498815174226bc4459151133a062c18b89e90fee1c1c9e785730fce0f646df8d011a6a343407a8d070f121adc69549e9974226bcb6e89e8941f52b4507427b967e2c7c5b1827b16b127969e989e48a0f15245bb8b41125e2d945bc95c90d92141ca608b72941f0074298874d03ba0fccbb685ad133a4ff44df8ba11712224c445881522a249344d7cb3d15ea26bc5b049e996a22cdc4d78aee933b2d045b28aeb15f21a1405791e727b5183e4df81f10d2a493c6c64507933a2dda23acbe30039077600e81dd0bbe14f40c589692ace3ba21c5c3ad07161afc362917283bb077400e43af87724d420eec5d30a7a14c42ef8475278a07746498c97192a1b8ca46888b22a24ff4b6e8c8883bb14c429e81dd0c1e33620eec6851762222c8a881dd2dba) (ReplayFast.packedGroup 6 0x76010801c8a0f008428348bd804222f20f4c02103d11e5601087948b4300842d045118042144248fc021220524460108f189213008472349018042496247cc0211df50dfe010837e86ef00841bb48f78042486241dc02110750fe601083f8877b00841de48f38042428213bc02104ed1efe01087be91db0084bdf48cb8042232a474c0212b0922c601097b89153008461b48a58042335a3b6c02119851a7e010876c8c7b008463c44038042100a2c0c0211881144e0108b748a13008428440d580420352280c0212a950aae01082aa89db008451744d980422892240c02114410dce010925a86d7008450d435b8042285a179c02105e50a0601089f884ab00842894191804227da0c7c021236d00c60108030810f0084043418da8620cc2038d1210baa4472037c0210a7a04dc866406dab9e0622035c6e7259e2cf4a43888b246230f422b86e717c24b3c59a88950eca22444148749167e01acb818981281d01ae18b85d3003e2cfc029c5830dde20b2028c5d3244216d422d8a74809b1a4c31b8b9329921ae2011c7012a1e59043808aff28a62d2401180438e922d32011c6990e961b8c33f818d2dce1ca42c1889311222d0c35987f50a4242ca010c04d00a6014401184d9115201b4035806f00e20a04010890112625df44884021804222a40c780431211063e454804d00a6014401184d91201010e14092391152010c2a8802300a2014c026891f081e5c7489984e70b7623e2021c2810042063c91c804d00a6014401184d911522424480891f0c7a010c1b9418f85020084454806d00d601bc038818f11e6242449886e71401063e2e9835b0e9d013e2758cfa8047013c01080230b95013e3a2804f0046008402884810b79013e01088a900461544492890900a21a7c05289b30e8a13cc24088f88047008402888a9116201b4035806f00e2008c49288a5121224c491c84ed04a9008e01088a9124a242434a8023120224447d6923711f1008e010873324f100864548053009e008449280230a0215d2011c597004325041b58051115222c4036806b00a6008c010804d00de01c43a79239220a23a40c78925125a247c48888f70c6e05fc4fa8581032123a6582874e8e7f1c9c3fb436b80da01ac0ec4255923e24044888255160a23da028c0510bca0daa280c8a90cfe01b4035806f00e217042df893112224824480436b91520a04036806f00d601c41b589310d2a0144488977d1202140447c8fad0e7e24221b5c74b00a10bbea629548850322a449240519152249403580710a2a0a0417784e3115222c40368051009a01bc49888f70cfe1a541d6893d1d12333c47642ef915222c44a485c5124a23dc48889090cfe22ec7538a5285030dac03580710a2a138c45488b113c20a04356892511da485417788e893c3376c3a749a78d2e094a494c17f14ed22a6036806b1152076458c48a9934e24a4026804f248622a24d9c053009e44c489e49a78bd224a64d3806d00d6013402781d91251269e027804d0042008c0c489b3134e276e7af8e61037e3aba4d3c8b102fa05ec4d349b38042008c0c4806b116201b4027804d0d12008c01094ed230a17d409d91951a2124de83c8ee71e9122a62ef81fe8c8b1a5471441c183821cda2c0c5c512010a061408d752d4113b62e18f7c8903014c02684810b91010e20786f50d3a117402192932e56432441f85850b02207c35984b1110613ac27682271152191231ec6e3291a22543b2863d13e209a44ed463d8b064cacb7389e08c7318f431c88428323013c026805309b22404344802300420e0c0c84373922201341b98ebb09d628221b9c04d00a6013c49b81bf25490d6e028804f0df60dcc1ad48b1916201340278b1f136624a693b892921b126ce1ef89b2963f01b403597af11622c66026804f24861e1a39fc5970e7d2c161868701250d2a3e94d872e9043405c41084b2938f1a5cb8a4995824e33d40c34981880e138c638476188ca1d824a4c04d00a63df4b33836a90574d248ad47618d1e19ea1f5c68b2c190bbe1da89e485831a5c22c84e709690a4635080cb1055028e0518b8f13022522051c84305de1d3c4e3826b1302306c16089950ec21abcb5092f52482028c7ea8315052227e41f596068ec32f34170869904920bbc50e89c704d6260460d8c310ec22e4461149c784d6271c50e82ef951e2c7c61882ef2475271e4c08c1b0ba62a3c58f89c7172a16f24c0cc291609135639286af10ae095c4c084d52c812c164218c3116fa222c918918b0f462c7a579c2512ee5271e50e801f07b6271a4a4d4ad183524662ba85212e024c3a26ece6f1eee137248bc6b123c11aee11782330d7502667d481b91d6101d604c8074922703f4be145b9a0763a340d78fe083473f447fd81a103463b946e789c928ee1a222a8cb6914922d742dc8b2b1226154450e49138e9216e47368b5d16d23acc5b645b9831a29242dc85cb1cfa1ad6b60801e8b7306345248919173e007c3a48b6d0b9a16e406a87348b7329245b48b6d0d2a063439b889d2492266c58c875b12322d742e59201249e1be40bc8e6d074225220c6c18d165629241d68b690cfe16e4582893d16da1ad4a298b668d6b2da42dc8b050d3229240c68b2b075a19fc48b8913127a2db43a48701143a543c1298b468b7306345958b690cfe16e4579824d0d6a)) (q (ReplayFast.packedGroup 6 0x9be238874b0a1a242422c88bf014a09bca2986130eee2b02309c613227e160c56a426f88e21d2c2868a1d28a624245638459117e1a0456f977710e6103c4318635103644cc4089249262a53c423e872f04de299a498c59d10fd24b66b88a3a9213242455d88bf08e224b42868ab726da222c44a92310eca176c2eb81c30afe2ad42de801708b616d40d8911a925b1d2c55e88231569242655a88230e922af245fc4e7117e2af4238874b154922fe273890915761b8c96b84e7121222fc55d490988e21d3455248b58c6a124cbc148af8dc622d48cd8635115e1bbc2c18ad30e5220b64168894916b1b8c440875b24922b4c9a38c3c915f1a14444d2d5156101465628051158222243a58ac880a322bc56386e30cfe22245648a97116a29bc0288ab3157e2064134948d080e2b0c4499697104e5c82028c6e30e4a005c55f8181291a222c918918b00a21e8ca3a91ae916b22bc56386e3152e005c55f8d0f11165232457c8890e922b22444cac503bb005c34a888914ba077444e9249229e2a1c455976d152d22ae1e3856e83bb005c34a81dc9113005c44494ad152d22264698abe83bb0774b9c93cb078e28ec5d48a96908f231c27986810d2a211c43585d70bb61af435c844102c203d411893d68eef2b143a48ac704d24db459b8ac28ebb2464a7793588be717cc00e46658e9a028a103c2070f7622d230ac525062a1b822f8cc9b0e0a13649e144d582fa47ca213c4eb0de2315a0e3c74b09aa071c62e86ff0d5e1d2456c8a1d18aa31cc37184272e5d071e26a85f1038e13cc30a874918c64db444a876524e62a5a30ac1c709e617c43a48ad90c2a316c636845918fa2a8230ac6ff15b2071c27985f10d5e4db44498895084e1d949398a94838f17c426a874b08e20ab463089b1135a1d2456c88430cca143462c8c6b0dc64db4aca8c172a02222c2c5858d1036212444092310bb653ec0e181c702f236ec0d881af165a39ec95a90d30d3a0b24af48a9c8be32cbc26a8b2716521d2456c8b31164a5404436875689ab1d2c2f892c10be21d2442184f30d0a2cc455081c519f60e84063868d09a917c69688b290e964b4454c86e325ae22543b2932318cd139627288731326175a213c681104e143c8bf964c854328ec2138bd517ae146c15085f117b2160c41c8afc8be32f6c2138bd50be218523a9c17d2441198e2e28218884f198c5ec8bdb0cfe0a84371852117ae1ca4449889111161acc41387f522a24cfc5ef875717a617143a98019084d1d5e371881904d24c7480b47538dfe171400c89708cc72f5c30a85d305422f6c2a4895925be2f449058bd30d925bec54e46158e962f7a2f8d4b32db90a865ee8bdb0e922f7c57e8345111648c45eb95ff1475090e7e4819b1de508068b382010ea6090c150446d84ba11b433d45ed8baa26222efc3c72e710fc61ad83f08a5b5e2c1aa451f8e0e4eda28ec3710fce0d54383960088c3108442f43018756093413c427fac5a224a13ec7010fcd085e8c684490c5215a496141178ce619b40808cf2802f005c5288117111645445268461016702cc1808a4b002e294413e8a3b0e0a09fc51c9095147e1c9c18697c7042e459451e4217822e005c5288a4d04fa28ec13f8a39212a28fc18687270602292c38282170c6a02cc44987c107620ac40f686e10a5a185213ec2170c6a09f210bc3011496293413f8a39022e224c41389471476124c00b8a51022e224c4138a4d04fe28e4343894714761a54059857f0602292c44887f50e0a086c3f38217147a291437386f30e361c3452740b38602292c0598647239a02ca13ec30104f902ce00b8a5101662932230d33f149d117e2cd830382d6342a180c01714a252bc08b427f822e222c8a8801714a249bc52594ad147e09fcb5c8a3a84ff1a8cb9e427d8926292a127d39b1392523a125c5df0be217d42f685fe822f005c5288a4d0cfe1a5408b8b7d290e523452383a1147a1b0c35f920f22f2255c96a817910d628e431a83ab128e28fc9208a3a822f293400b8a5114824b5c35f8955148d02ce4638a4e802f005c1d08725016652b40738a39076228f2059c01707421c9451f83a701ce28f200bc7010496543c2e2801714961d244448a390d0e1d2c2a88a470e5e22444148a45149e339cba9940e802f092ca8785c5148a291c4448a390d0e1cbc448851b002e59243718749149d005e125950f0b8a29144448a390d0e1d2c2a88a470e5e224c3e088950eca222c9188c3d0cc65d3c230845f0a3616cc50a88ab115e045c00b82ff06061d743ab87b10eee02cc13e827f045207d200bc11702f222ac4578a3f002e2424180933d1479092e4448a390d0e22ac4578a43125a292c523949b08ba1cbc361851d0a3e224c4458a7f2cb248c4127824b002e16d2496c6a714861d2c2a8888914721a1c3a48a4d149e1b8c5d88893104e143c496971a911352b451f87490e96293452785510cfe1b8c39588930d66209c4988a3b04a21c044a08a3d05fe2224a87945314865cb452548898e92293c3718a4d0cfe1cac4498a472ee6290c2e28a450dde22224a0c72514e524c63a48a4f149a095c1788c03040a59a4b0a8a4a88f311c427984790b7a3132496d411148118b6371862c804300844ca42178042085a277c02109dd17fe01085fe8bbb00842ee4925804228b220dc0210835) (ReplayFast.packedGroup 6 0x180c1fb406380ca33a41a694291a9e356c1a6815900c633a430286010a8a056c0b5805d0c061ed43b887b30fb222e471e83f706da357c6b0843b0e12158c2f591531add0566674822502b110761ee8d46869b14ac6b3415f8bde359a0adc20b02b335041a883530dc105466ad80658a6e359a031c06500c6353c0b58ce9044a0542032d4ef02d633a4302860100ca1dc410581519a820d4c43f406580c60c5c6a7805d2f31018e674956280bb33a402e8d2f02b205840af81531a06358c6a795631a29017603186050c0201746b1815d02ae058c6818d151a9e0d2c6a0820b0f6a1eb4a7783170672056a02ec05d00ae018c67486050c0618040328d1502a205546818d4f069a350410587b50f5a107468f81150eaa1166047808d088f33e4a3b8cea883b1814b99885108390d360328d1502aa353c0a88d03029e33a41a6887e883b0c5c0adc1f51a79019602e805700c618143018601083a33e4032810f0242046468f8d03011e056c3aa8d4f0f6a0d2c21ac20b1a8101960328063029e33a430286030c025334a3791bb0a92357c20a88090f76082c223441d80ca018c0a78ce90c06180407e8435299a51bc8dd85491abe105440487bb083a111e6a0834b06a2353cbe3815b1a0510d60328063029e18143018601005a00940a58fab023203741568d030952056c6a7834b069e350410487bd0ff6104c6af844713ce27ca20ec6050c02082a121c07b2b650686121819703423b62205ce69036206dc72a425385221c943a48aeb0a421bfc3928253139224c42bb425385221d24a29855104a60ab4205956f083a544496380e127ea18746d389eb0786371a20ec6ff0e8e19cc2a88253081614844b483db07c24d7c917839b1bda107428088e92ea11076339839b0522473c91f8e051cae0adc7ef440ba75a062a129c749081659041298c0086bf4e5c9be801e84a71d2412985510dfe0a4450e85210dc60d7c56c9397003e4cf46338ded1a4a31521afca1d0dc62fdc0be8d2506bd102e14883858e4a0e12129c29104a64b0414887250e120e1605f80e7003d094ea2986ff272e2ffc96086930dfe4e5c4b58967075a094c1afd56f17d10a461af83a115ae0b045248291007e19fc3a48a1d0dc61cac4459495246214645658ded0b650d7e160872501ce0a42160cad715b60b047598aca8523292401f8a9b05220e1451d429195162b5c01f828505223c6c44988270d66102c32e835f14c2095c33f874918062874102966923aa2b52148c35f14c22a2c01f828515ae2b6c78d888b2d724544148440b807e2a6c5458ad70cfe0b044a54385951622b456b435f807e2a6c1268a8b05fe1b9c14289a91116462c1c782c1807e39b20c2c59b06bd00fe56b94ad14c200fc51d869905c20b0450e86e32eda481c71b863529b6061495c8ac085831d2452494ad14c22b5c01f8a3b05c21c9c56d83c910be0de48fd976d29ce272454592071a7e0f6476a403fa95a298456b867f04c200fc56d869526fa2a2c8a788931116209c8a891d5052349bc56a403fa2c20e84a568a6115ae590401f8ba3040a2b543a48a1d0dc659a413ac807176109be1588877128d061696a8aaa819722fc48480cb030a1a5c340827515ce1b8c96b8893104e1ae445a8a3b16d609bc5344275917e24240c2920b15a209d451d82910c3e18d431b89dc85230a445684275921222fc0c2920b15a209d4148c86b22a24d0a13ad20b0d02187c5b5863514be459ca568a891d9a2a62137c6e30d2e1a04a468893102a209c20541858e9a032c48484590d2e22fc0c2857f0b3609bc13a8ac114924b349a2829111422b549558a3a84eb070435f931284df116434b868115b62b2427282752626175c4a78ae1080e1b0442586350dee4c64422881f104e24b20c2c0cb121222fc1378adb08b209d40c28ac9058220fc44992d70d8649d456942c18a421a0440a847884eb116434b86810962208440d875f0c6a2044924886b12ca11f439786bd07e609d4a788a68830b103c57081851126521c9288a90830b1bdc34b868108e22054413850f12ca1ae433783f30c6a0614391811f1b164bda137c90908b21a5c45f826f259a4d14450881f104e12c430f84070c6a0b045248ad505221bdc98c8a3a85831a043798645259a2284413861f0462116434b881f096a03ac2588409009620541c281c112ca161424c426f83ba148413742af912622844a1426f9212482c22c8681119223145658479108e20548a88893128506162de854681971d24065826f12121a5c45f82af14de0b04563841d10361d6c0c2441d88b21a5c2588407081e41ec56f42c188e2170450e80170b7a2b44a80881b109237142ed42af855e2b1c2e08a1d002e2b449b7950110350abe22c86970d020b0456f8863081e12c440e875f22aa21ac21a82af0d790b0637e86a70a1e20fc0c2d28b15a1032e13780cb14de242422c8697117e1a0437182c1030a4db498982691126162c40a881f2b8a12c420e880511710b063a586af0dc6242445f85c91e9a523437f8ad50a1e224a065c6e31212005c06582c11036143692492d684df514c13786ff0e961c9448488bf0a1a28749cb8a3b0fee028c00b87eb290d14362a4850d119a1b2456a450d8d0214342bf86130c6e1bb4b26886f0fea186a309d5951599143622c8697133a101c9b6949d1125))) (q (q (ReplayFast.packedGroup 6 0x35ac03185490a9e01846af8cf908864c5464491ad01da12a4032808b011e33ac68f95791b5256d2032c6050c061df2031cd6b002634540888035087a00346ad80470c0a180c30088672b0e1e4c6af87550112359cabd8ceb0116023467c89d11a3d017e6b085d50afe017c0e18d67003a1542030c00d1ab6004c68a85490a9e548c6af403b801a356c007c53d1acd0036301800d001e282c6b1400f801a180c1fb80611ac2114401d8d2f02ea042c043821f001e340c21d842f00ca35bc6af87b5117a04cc3d68d4f069a34f201dc0611ac200ec017c013005e345201dc00f1a0601846b0803b00264fc468a4061801a180c71e400f801a180c0078d6f08760fda007c00d0c060fdc22a81710c0a019c0308437085e35846af84ed1a8e003c697806502161ed404381330f5a34f40fa81f3062e09ac13994ff19d5003e0098d15001e00be0d681b31a3e33e4ae98d6a801f115402e800f19f2040426080f50ee21e940e885d31f0d003e0b884ed1a8e11540098d15005e22c44678d4f001e3502017c6050c02041c675802f1a820ad43c18208805f18a438d861c801b00e40098d150ffe1fe43dd877b00c634bc006842d00ce10e421b843b085e358c6b08d6f1abe03ac6a380cd1a0603d4080810719f233ac0d989872ad60ab415a84a91a8257540178ee0819b1e440098d15008e18143018111019a1d440d980890fd233e207ac6050c0205c4467843481d7003421d8d6f086e358421c8d6300c634bc400878f0026345402e84ed02e2340c01d942c801b00346b180eb1a0614e46b340eb80c634bc02f87f90f220336009951b1a29017e0098d15036a355a006c0631a5e20043c780131a2a33a42bf800d1a0604440989457007633ac6b08d6728ee175400e8cf903661542006c601002634543fc919301ea357c01c880100c634bc0758d1f0f221dec3ff87ef0f62011c02e810900f605bc6a781131ade017c034822b044a08bc69e8d411a8e077c77082ad0592355c67c81b51372003406640f58a9e273a02fc60500be03d40778d4719d656cc471826b03e634f2084c7f900c634bc0758d1f0212421c67541098ff2018c69780eb1a3e468c18b8d671ad6018c2bf801d0026345469787f901d6347c3bd8cc719f206ccab584a90aa2018c69780131a2a1fe40758d1f198e33e40d9857f003a14cc3c887ff0fc201740a28ce90a92160c2e383690e86353c19686e081d71e440098d1500ba04fa031c7ff0f76018c032c601087210dc21d842f1ac635846b78d5f02ea042c61981331a82088469e406390021e3c3fc91930072004c68a80470c0a180c30080631a060444ad2875100ca347c0758ceb011633e4adc80fd0952104c6af95291ad503ae03188010f1e004c68a8d032b4a180c01c87f9008e181408887512022019468f805d19d251dcada8cf9021205cc6a7831f1a7a0a3c6a3822f01d601a2084c3f32f5604240af8d6282135eac2bf8d6b0bc2151a032cd0319d20664047844680c71fe401c80131a2a011c67486050c06018c087811b0ea2116468f4063807205b4400813b1ad617a40098d15008e0174be1829f01ca351c034822f0452353c19c8d3c8077067c0c98ceb1a3e36646b3401380ba018c6b180131a8205640b48d5700ca356c08c8d030076087c11382231ade351c1b984ed021203fc0828d611a5e33e467585d5033e06dc15d81ce80770464681803500ca356c0ac81690026350402480631ac6017430286030c02082c3de87710f761fec0ad823f041a351c01d8d61087a51843b58ceb01ca03b479d8cf91abe506c25484128077112c086803a841b05640ad823f0c0a18040098d4104161dc43d281191a0600d40328d5b1aae01240318d6300ba57946b0844b146a00ec6978107020233ac67c81b72f01056e30286010026350410587b50f5a01946ad815902d2018c6b18d3d1f0609ac0ad843d088235846b784ed048a351c3ef827319d5056e30286010026350410587b50f5a34f47c1815902321ef440687bb1a0600d40328d5b02d2012402e876b01ca23b46b7864105d2107208cc0651ab605641a7834919d214d2032c1591aae05a40098d4100c6358c30286030c0210e40328d030232056c11382231ade351c1fb87ff0ff21eec8c9820d057633e46fb84491abe10542a4814c80cb018c6b1843902b2355c0b480131a82017430286030c0201943ff87f910021eec8c9878f041608341138223055a0aec6b78d4719f237dc07f84492602357c68f8413284a12a4a848cea82b3004c6a080631ac618143008d4f044a082c3da87b3046605646ad42339a9e004c6a082250c0a180410587b500c6358c3de880d022635bc1198d030f5a0d343058d3c869b181418f81f48467018c6b18d4f0c0a18040098d41044a082c3de880d022635bc08c816502b6356c09d860b0f71056e30286010026350410587b50f66018c6b181598c06282a009cce906a20d4c00986e10a66359a009c34b1a9e0d4c1a880631ac6340c0ac87db10b6004c6ad81131ade182cac48d3c8227180438582330882190a009c06306960d441a993c91a0600d46a78d6319d2181430183f308720fdc3ff87f910021ec43c780131a7a077c44289450d8e1b8495981910f5202246af804b0ea2044c0c58d1e82b3358c67486030f661b840ac8a0b1ab505662988d6680cb) (ReplayFast.packedGroup 6 0x3fb419d8fd7062e37347e78d2713923d740a980471fb602a480c9089011a02d405c84370a76402205cc22b01de00cca9a408d83b63d741158fcf01de054c02380b9202602342188437201a40242b09314817311442fb909681533d747ed822b1b9a3f3c0778153008e00cc00180a92026040496382ad13221dc43ac842d01ba4b1c014809f013a03aa054c1db045610f4046c20712fe0ab48c78fe4800737347e780ef1eba12a4001808c8117018c6e68fcf01de0ff403b8d2713923d74019808b0052009404f809d25ee04ec7f6808302e2406405c80c30152349c4e48f5d02a6011c26480eb2026175479687730a92108c80640eb808e349c84b85d30ee64034ac984250a925bdc31191c50cf610e43039008818701dc03183fd0116009497b8fed017204ec0b8901900f6020c04f8dcd1f9e03bc69389c91eba054c01980c3209603ac26482ad059e41fc48a8fd704e60a0c2e985d5212e404a075cdcd01de00cc05440cd80064032061c2c90152038205cc225045608bc7ed8fd712c63f92045c0631b9a3f3c07780771a4e27247ae803301164bdc09d8fed00f605c406e80db203202a4112822f1fb60b247f240a9815202d680984c5203902a62ea8773011b4034268901c8117018c046958d20263f3c05490190baa10f403b810f1a4e27247ae808b09a240342a7907f2529022e031808d2b1a404c7e780a92032175403b811d005a37340778d2713923d7401980dd016a01fc3b9808b201902d61fe806324da412c1ea80b3845e3fb2054c063011a0ff469380772112178c38a80be811b018c80e408b8aca54b203cc9af2e1231aa031c06307b601dc03c8f0b139101e6031807900ee0f6c83f80a9022a02cc711815701160f54b15808d1372378c3cc87910fc21e941b68709016a07441ec8fe2816b174c05f8e268117022c1ea962a816701e403183db00ee0f54b15808b00f2018c1ed80771e1602a475a83d91fc6412c0a3852f02e2045483f962b13721ff43cc83170fa204ec05982ad059a0bac1358f7281670094bad9582811b018c1ec807900c60f6c03b8f0b0152011cb158155022a41fc4dc87970f2649fc045808d032a1e446468e1f016a02cc019904b1fc6550c0a18471018641aa05ac1010676258ca738fe304d60a1c14d951f016a12ec833847108fd022e115822f0166258c825406380ee0ff407e808b01722724be185e907c2018c1d99112817333bc0ce8d6881170f7c1fe407980ee147403c40638f9a022c031819d24aa441a03cc07700f20ff4a77949e80f301dc07e816d00f25f0c09d85e907b60f8401280db1dfe4ebc5c39112816740ac0ca8dea815336e40ca8f70811736e40ce8f9c80f303f40b694ed0276009418a93dd01b501de116807707b6382c453819d1b5d01de7718dcd034a382c1ed822c80cf179c80e40639b7237e46e68e130ffa37fa008c4310021017e0d8801680bb0954b3e4035a5aa017c20280350db635fc2a140358d16101478092d500ba020c329874900c60174041807b25aa1a2c2028f010ca60dfc01a805f0b563c745e0915b03fa07a4a93923722ca019c1ed80b30b96062c4b4941701b254aa033c40500ba4b54041868b1e02194c031805d00f6020c02f8035246e4b54202837f2a4e16ac2e58f1d0e261b7c5e092c322ca062c1ed8ee907a231fa031c05d01061a2c2028f0125aa456c16294e71d4a194a02ec05f006a1a2c2028f0125aa456c030969b00ba287c1628027232a187438e80630a5651f2031d15b29ce4b5416294ab1e390176202868b25aa3c0402e806188a6140c043405d880a1a2cb4d954d246e4b54232806108920172030c4050d165a6c8ad81fd1e02021c05c819122b20faa02fc0350a721a2c2028f0125aa456c238805f08a6140c2488653031e021c0a7813902ca05b450f94e700c21c9c68983c1273229546b28d311aa2350c6ae8d2119da089421c841080c3456c96a84530d1610147808503010e04e416285332319017e202915b0d163c04b4d803b11a24b5491b833b0672017c082810307c5017eaa684652f1a04cc02ec64f09b61ab43a7403b80f604e48ec9194806b1a2c2028f0125aa1194252925d020e4654229978d004e194c2d596070272151a017c5fd1e95004e1398076801f49fc42d400d9ace0174009800f005e34bc0068d5b08961224ae6401380be01742f98d66801f004c68a803b1a06044402f8d63006a01e43c9805d0c02003c25484171abe12f46b5400f8c0618140098d150076340c088800f008e1d540068d5b00ba112c7ca8ceb0116359c67c84892b9500d62a4805d001a356c00980611a29003e0068d5b006a003a030c54f1ad6302c6af405d80ba358c02fc00d02a101760068d5b0026345402e8111001d017603180131a2a019c02f8d2f00c603ac68f800d1ab656e4a6e8d6700ba174c0c583bd092a16f202ecd6100be34bc031806101d6347c02e803b1a0633a4a3b8ceb2b7212a42bf80cd0026345402380f3087a1814301858f106213ec054882e81d7004c68a81bb1aad03360068d5b002634546748035006e00cc6818d3d19d614f4081947719f206e468f9733023655e404a884f0c7a07dc480406180c6004c68a806100cf33e40df8d5680c7017c6978d61001a356c031800f801e340a030c0611ad5018e0068d5b0026345402380350222)) (q (ReplayFast.packedGroup 6 0x2542104c1e70e9629a20f3ca6502d2014c33f803b14ce06949048a5a80774b5431a915b080a1a54375933f0dc6228444f88270fea1ae4386970f09c615fc29292dd093e151c12a803b03fa04ea0f1c3ab154106b61ae84a482bf539c0af416983ce2b4c3928169157e148437f93bd03c505a60b48209147505a652f8acf035a2b440f38ad304160eac1d881691531082e17082490dc64a8413c42098412583c9be8a1e841306b45688acf0dc6079c5698a5f0d062a641d5872b11221fd498d81f78e960a420f3c1ad15a22b3c52f86e30d2a1bac34194d103ce0eac54c41e78dc61a5437586830e6e534445083b1104e063c96a937d0c6a251c51d41ad94be2b3c34181a5156a1d24569874d05224c9c96a8acd0c6a109a029c05314be16ec14881e715a21b8c9ca88910fea224c4138687035a2b4c567931b157e205cab78ab483cf06b4029874915a5014e0d6805303ce07dc10493c50a664592104c5bb05222b9c39387f7115e2b220fbc0532d82079e5ca805283c710148ad81e313ad023e04781610fb905a6b60818e80a7079c0fb8052815b1bbc2c1882c80a702b402985bb0522299c52d86e302d22992056c74903ce014c0d68b9d14d22af4343824d08ba2b9434b921f015a526a0f3c053035a295c5518a9503ce081e3a48aa083cf16ec14886e3272a224c4138757153d014e0d681a503ce081c55086e3272a22542dd8291154208240298050841306b4ab78aa2840f06b40d281e703ef005c0fac24d075606048c887a3071e210436288951351079e5348a6714ae005c0f383a101ce29520f3c18127be073e8c8888b24621e8a0e1c749154506b60e181ad039e2a64a6d8abf03ce07ce2db8ace83cf0e843df41cf839e079c0e1932708c2456a0f3c1cf1476070c0d68a570d4a079a0e7c1c3035a073c52b86872412079e0d28a94839f070ca6d91610742073c0ed8ac4838706b40f381f51476070c0f98aa124d205e4759884283e71a1c90486eb0dc65dc40f9938b0d3605e49348a95208601420e1c1f514762a64568830d0dd61b8c9ca889111161fd48a89603038507d635181f503e62b420fac6a30d0e483c0bc81f3154207d435f857b23c507d635181f30cb6536c56341f38dc6439c99841e794be299c52b977129b629720e7c69529b63e8caae81dc835b06b40e741db8de63a1a0e7ca5f0756487c4458939002d070e9378acc835b234c00b418f831e2a14544816f15225df454641a19512063c542816f1522117435087c529b62a1a0c7c1ad1476070c54081a1031e325c2de41ad83862a040b78a91151206b4543851b0de645e444586a30f8a12b432b81792ee21cbc05183a109024f120e1c16f15222a240d68a870a365aac00b41ad951205bc548801729b6234c54041a5a64e00d20d0ca8d03422274924948d0dc619920d0c16f152249340b78a910dd619920c7c16f15222a2454686950cfe208c54182af104e4bca0b7c74b052205bc54387490146160c37786e3151a19fca468a11112a18d43b2970325aa13cc541416f8e961d2454480a30dc62a34148956f150a05a6956801682cb0d6c2bc415f8c6657ec318415ba1323cac87585171ff1039e39280e682b3236c8d5415583423c8a046c08d23d9054e001860c82a35ac411e4075ab9e01d20a3c0e909190436197810c828b119c5bf41178cee045a0a1c7270c2904fe2908bfc8263179c3c641198bd617ca08ac3111135044e38081e68223012493d400182a60002087c3ad25c1043636e82fa8213059cad141058b5216ac04340f5889a539a077cfd522c2156a075c3a7166503360668b2113463072066c0c3179e0f1457d40c3878e0f2415040b992062812057d1091e6e069470a40a99f3e3fec0dd9108811b0eb41da8b98811716ec20292dd0d163c042844077890a005a033c0031a4e019c1b38cfd00ce34dc0d786770cde1c9c1ec8d7b05ae352c15b8afd02fe2c0a033c72719fa19dc33783e107b635ec6a582d71ad206f415b838715f9000e001947700ce01dc1ea857c80ef000ca3b954d00ce0efc1ed94ef1a11019e00180671a4e51da033c0032a9a4fec03394770daa35ec68b8d692b6e06ec242406780065534ab3868f01f651dca8895df283619dc1b382f12e46059c169823503b236041ff8bc280c7165c48c400380c601dc001808b02da019c012851d0275019e031808d1fca01dc001808b1fb6400c1598d2713923d741118dcd01e203f4be196b501b612a435882d30cf2097c054901300ce00c42f485fb24e2135a033cd2713923d74033815507be3fb2033c11d005a011c0198d2700ce1edc21e8431203e4064806945d2f8d02a625485f90982033480c406781e2174c023803325f202bcb0f8067202502361f08002811703f40b68d271392022c1eb82c901b6009c01283410275022e07e97c31b9a0fb40198d2713923d7407e816d2f863f9407885fd2026174c0238157087a022c467844f08924024806847707ca5f02045d0131fca407c72d82310f6e209415684a927e9000e03180771a4e27247ae8dcd1f9e0ff4045831706760cdc7eb8fed011a000c05a80a9209502d6164918e80070234031807707fa022c19b8fed06763f5c11583171f9e349c4e48f5d1b9a000c80c908901523f9407f823705921c14a9540a984e60edc801408d80c601dc1fe808b066e) (q (ReplayFast.packedGroup 6 0x452c33986672ca603b41e083d907aa0a944e0835482274bdc08941478ec64bc460440ed92d2594c6cb40d3a8a61d2438080d30106248c0b5865320dd03a69af83df099a1822068c3451116454406896dd160103461a2888b22a25b740f88bf081671abc3538c068113007c0c7406784560c6a008c24b203900062e080670002062c00880b30e9a0222059c001031605e403383e681132d8c1fd8b64802300040c5817900ce16fc1f38b448003000403385e50bd2178c2e085bf0bba174c0018e7320e241dc7e7843d00223dc42b6906b095e03b45a24011800217a42ee85e520e2178c83b843d1f9e019c2a485d32f75000603385e90bc617742a485d3082600041d0819702a63b1480c89c902c23d7494081468003177403385e50bd2178c2e980110a9217742f185e90bca019c06880f70ba63edc059800101124062059c0031eba392c7ce81d107b21e947c48fa50ef61f3a000c43d1f6e03dc00185d301d2397c7fc814707b20f5400080b31fc903a607b85d30111034620980030ba62f8c89e8eb91d0a058407489c91f660226ac097a68023104c00185490ada27242d18e85086202240c98f47002238e2044c4312032397c008c1610b1e004441a40678112177400180890bd2177403381ff0846272420b408985be278c13d82ad0bca17a42f185dd0a92174c1db856d112e04844e4926b263e06249f492b11b1e3b440448423036e034477c877f02ba20ca16fc5dd0bd2179416f83b7831609ec317916085bf278c2b688970242272470d926b27d212bc1ff427b882a17942f485c10b7e17741db841308460b7c0ff92830ada27247428ec5074209ec25785a320d509ee5f38bef02fa09ea16fc5dd0bd216fc1db8423082610542f285c102f2062c213856d1392225c16f8e1b24d611bc25783a117ce2fbc8458bc4884f17742f485bf076e3ab2211c413084510562f485bf0bba0edc20984150847107475683ff93920ffa20ece73082607fc72f89c924c510562ee84130b7e0edc2f4841513923ab220ac5bf0bba0edc2f48417082a3ab220bd2831e71105644b91c707b211ba209c9e300cd104622e914f1126222cb758c428817000c0ff43ff912e3652076c0ed095e554c3ba8b4f0f0a208c27e43fb89d20ed41d98af1266a2c5a1f3c5c10b7e0f9c9008eb3108222549bd93ff07e72c7499a8af487cf2d3c22e85b5108222549bd93ff16424cd457c42e78a361b8c3778583291a20e44164091a91a224c413881f0cfe13ac9f08d712ce101a63fa88270d661a1c12687e30d261bb431b8a7d2b864eac1d496630e1a289c17382e907ce02442d7843302c6118c03443eda8f2585a1f2d01b1e92066471243d7803e48921e8c16914b10ef63568760864f57dc0c4812114310b5e16b8ec485f7228445188270eca5c442eb86352d090a3e5db828f073d0bae0c08d0f1116523436186c5276216ca145c2490f8211cc32f42838c021a6cb92415fa2b60fec0af421982fa0bea100c69510ca1ae20e5d60f0a5907261d980168047080400b8023003e072405f80e68047008c0e4c2010e9d008e1008a1d002e008c57b93ff1126209c38096412a1e0baa011c201143a005c33f89271256452c0119641295a250434884eb16162cc424280a3151e33ec17f82511d123ebc22081cb0392252c93383268403092c3a58b790d2a174c33f801704321b0c36086e701462d8c9048b4d246e2cfc22d8fad16b227b429096fb0a7e0fcc10093db101e48c44309629048e4ca45984201814e0a2c1df868d0401086614180170e962de4bb682188507005c3a58b7916620eb4901888b22a208643a5867f16622de400b83ad127a2c2c9478282843308645b143b7a5e2000a1ccc17d25ca48821c8c6e505fe0e42020c72d0e5e1b0c362865900820e3a1bfcebb0baa3afa0e3c1c705410dce1d6847b07190bbe33f82ee86db23944ed43698d5e47820d7ce6908163fac0d78e94869b1de41a68e510d6e43d40da8f96869b3e040da90c286831e6c7f58f8f20890cf60db81b11ca50cde86b832d9d2206dc8204321ac024f3a0bbc1770e42454a14dc5590a3d079e14d9073223a40546c2832103ce005c0ca89c91c423ed4a3b8ebb07b20f5486f90fb0f9e460463a41e7853641cc80a81e722190c8614d9073202a3d140c98016862b014c2de430f94ca51d455c42fb838a3f42175c683161647745a642d78f96124468e42cda00e3ffc35b8fe08577165c2ff42b59552032c56742b385660adc78b42b39d3238ec18f8e7e855f19bca5142a78416018496e40758d6201d214fc7170df64634391429b983e41ca147c2670061099633c826704ca20ea122c24508d108e611c8235067909de13b850915ca032c5584287802e28ec64d89b48433028c10c86e707663bac9bd865b169a222c5ac91512df60a0e9378b708433028c00f86e707663bac32d876724de2d345ac821916e1097e00f8016847f0c3cb67423d8bce4af2119c257054e19a4623422baf0e424419090ea844f092c3a742218ad64bdc08e83988217042cbdb421f92d21542106cfd5273101c60389062841303fc8b0930083cf065c00b416994ca079c52d8209052205a4029840525aa18d433f9017129e21b42bf875b261e5cac52e420ba5aa101434592dd094a114ca2541e783ce29a4392805308ca1ab43458405035a) (ReplayFast.packedGroup 6 0x2cea5680b2818f031c12d80b3295a04244a0870101461d2c50e801f2a1e071433f83b32d6e0b0462d41098166031ca56825b017219fc0848213014504264cd96b71116320c8a89738818f02cca56867f04b60a84063831b1819031e12d89410e02028c3a5899b143a007c44a950f0eca59745f640b384b6003c0638bbf0166299a063c0c7143a003c53381090e025afc051801f26f6096ca878895174e1d94b2e4109801e299c33f8b8317360d3c12d40c78e96003c5df800f14ce096c059c1f11bcd003e13580b305c2031c1da800f04b604240f183d90bba00042f481b52c02409cb0e824327a1078e2ee80010bd2433c7b483dd0ed24534b008e110aaa0d54382820d234608e410e410984d6031c00783b501660b8412591130496096c1ed83d9066e55348258cc7204d003e007874e818f02cc0078ae704b64254afc80a32eda2a82059c00f018e0a84059888b22a2303434a94db23fa0a32063c00f181a1a54455825a8167003c1a28c0c801f1d2c00780c70166007c51d40b3801e1a0c13580c701460ec478d88910fa6224c41387010e9628748a5950f0cce2fb4b8d86350c2207b4a7380b30dbe0d5c1b08f5707aa0c947ea82a081671a0c3a58a1d001e031c05183b11e36224c41387012a1e2fb4b8d8635229602cc300869125aa4f0c5f296e30541031e38096bf054228ec4948bfa801f1c04135800f02125afc06381e282130ec4051400f8e9609e408480a3054a07bca29801f143a003c4a3886d2492453a007c0a30c32092434c82e10d0618d433082051e36224c3e087c7104e197c15f86bd2e2656740078f12854b1d2c13c810901460ac43e08893229d09be13581ed29ce4e041374109a8a61c04392826b060a56dc85494790212155c15281ed04de0ac431a87c125aa224c5c442a586e20b8450e8309211e0f6429990e1207e17544f24279854a092434c82e10e962874135868301461b9c78d8279112607b43e088270cbe251c4e386bd2e26029c27186350e021d2c166950f003e2abc18a8a0c859b59dc64242a58e021c941b895b70fce10844e4908e851b2b1c5ac8843051a0b7c665428d851a1d2c50e428d96b207141468bf50662329c1528c63075a0b06421804f8cfe013a152c28d17ea174c19e82a5113a0b64166428d96b20a34445918b071a318c44a876522a24f2c66587012d7e1c042e9801f1086543cb2e8ca6851b0b0463183c3051a25b405142c185824dec051434fa34a0e321a4c70125950cf6380835e86630cc43588b59067a2eb41da8c9714f232f40be8a3126fa028a19ed215266a29e40518685260e222c91884d519790cc65ac8c6310f2332c19e85c306610cf643c8ccb0e4a0eb450e81c5067a2eb4a3a8a790d0a33ec2798842867b24a465e433196b2318c43c964119950c6e34a838a85bf07c465e42d9a6fa028c1d98ac6859b49243ad91d319790a965ac8ccb24de4f2c1528cc485834ffc99a8bac854b2ea45fa428d875a4ffc9e98bad12ae29e2143c75b2492474a13dc6e3291a222c918827b021e2d7c1348b4484f72a741348b2484b7008c4214257875a005a115cc6b05fe30ba114c5b9067a3f0c2dc833d037a399a0dad03f1f1206d486a41ff8b06008c1e641d382a24bc41cf403f817e00fa0e8c29115ca19fc0e887291126209c0e993270e9d074e57292d50c6a0a4480b8abd0d16101433f8ae10d261ae4271969b0e9e00d405d80bd12ae063c202861722b607b496a8241020a07a40968bb3123e2a8a0e8d2d50c6a1b0c37186e715ce063c9938957006a2b4c55e920d2a2e405a0d1cc4f032e314c5918a9303e231220cbc1970e9231440d18a79164631241738c4e8347068c627874b0dc631245918c4b255a55bc62241a38e9231420cbc74b1895058600181130459052e0168025029640020aed6010bf6057416c871f0e2a05b4708415d8bf65f0a0a9cd29034505461309336828f257c4e49276822b062c198811b075d044e4e481fe8133074c6c886b70132044c73181bb10a9044e0df81bd1ec102666c881d30d6e026416640eb81d62c8207dd511041e03ec04382152836577c049814d11fa0a041f8841a81db302461089c902264f3c610896928ee03b4380914b2c16543c16591cf14a903b68ab8a55184225a460480ed028e19b4339825719e6571c03d83e3069204520a3ca55184225a4a3b8c0913921f2c076814701fe0bc417b80db1f560a1c04f8151098e054c3a782c10df601c42d083ec82a717fc2cb961682a3427452a4147a97a295208ac66d0ce619e412b81172b8e135c1f194e9069e55a2089c115221103b6076811305e225a4936802722ae506c6108c0913924f3caf38a55181230844e48505022b3fec0d8905881db455c4b48c2101da0f8c8da837104962954889411392d230249638763231e0aec8da40eda8364304076868d13bd03b6a0d82cb239d00860c597a900a6096c2ee89e300421d841de84cf0b96148449d874e80435ea4029818b0d1e177416189e30b9a1d14ae78021277d03a608d818881a708bc114909280371d2c380945301d2543c8a587490e4a051c4b48115022658049e89775010602040a78923254e10a432980d3138248f41468e4513f62304135965301da05442cf895d066e4be48d9801b0915044ea29870112d204540898153061a0fd4b05415392d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c04b5f8223168615445a581ff169a007cb7394531691088ea6d804280d32d2c0348b45291a222c8a88043169e3acc99f81791f462d32034cb4b00861c9c3718b4d0dce2c4c18382e316864cd45768017076a16dc3a48b4e808709e403486e3008501a613c8b4b049e1544a468891112a1fd43b2806916861d245a6919b0c6a4b54154970280d3222c8c58b2500d22bfc12882790e4a1fdc15e8b1280d309e45a5867f0e4a2c94127855111fe23ec1568749169a1b8ca4688931122222c41387f50572466c5a187f716260bfc1d3826316921a4cb738a7d132e01a435c858b0b1a088c27c92f8857309e43a48b4d169618d431b82b884f309e45a742638a421aac10d849320f6112420f876d0cee098c4524279964a005c1d68278857b2d1465780168573124c5a442a582fe005a127c24f0e962d3a127c24f054a093c5a196f3002e5db45928d4916890a965a18b130dce196c5a2424f8e9a092c12780170002165c3ae428b8e9a093a13cc73d1689093e39f87f7044a1ccc00b818b00f2089c6934225918e096a103cb0117522d52032c06514b907de3428e4083eb1d6c9249229241907ce396872f0d7e4572028cea700810036006805082d7288c4b583c5135500f60b593090242555c98092d92b3208fc1408ce32e92021c107803c83a302d407f82c9046e1384a9541c1804e027c8ce820282131d2408480ab15c904263a48017009a0f1c08481c122de297c1268acf0cfe1a5440141c1802e1d24084804d0756234c52f4109838252b40268109002d0706006805101561a540268017078e177c45087c7038228ec00680510316005c1be83bf0e120134127948f282e166c6918d7d1aa615b41028d790302058c6b98859118a232421982e524cd07063a683bf05e2093ca4791b5055e0524bce40ab809a005c56982eb03ea28ec3288a68801b0704055804d15ca005c006818f2f2a056ead7888b2462462c3d18ad2801b084c00640ab801a084c379804d015628ec1e286a30e7222743f293cd031d04264698ace8157013400680ab021219440c740ab81560132006c00d00ca056c02683ab03822e820adc00d009a1bcc34a83ab23c5019653283d10d2a3eb452f400d83822b940e8874d038229a4bc78ae70dc62ec444887f500ca28ec2a489cb11c22374026800d2f062b8430d870f0d2629f44cb85890b0e08942a582e905fe54d2006c1c114d25e3c3718bb111221fd4026824d0d0e074494784932c06063c1e08635058a0bf44a5824b001a186c387817910fa15341b0815b29de3e720e8c04d03ee0eac0e881db03e5074602681f70756070490f81d111162ac4918928b15a507de14881c114ca29a433f96dd07a213cc46385b714ce0bec52a41c38d36478a0e0c74903ee070c2a480a5002e01342e981c114760f0c45682eb031e2b444a08583062a447a0e0c5d30a923dfc0e18549014a0704357872504f21abc23282068383062c00b85d30a9201342de828b0b062b445578a151ef60704827428b8ba616f433f818b009a447c80c8387190e13cc547427988ca4e9c01a42078e4a4e9c249928f1055070e00b81c314761d2c35787490e4a15240268843159e452c96885c9155a07d4254830e83871d2442186ef002e01341e18acf25a20e445568cf702d225040c741c187420e9c190818e83070c54883404d809a0a443a68a9f15421b8c02682910382060c901888b22a22a549a1912a83832a7c0e08aa30d2a2a84375867f0dc6013414894d1246e09e20e0c1f7009b2a7c54c81c3054a2a8414581c11546005c33f82070ba65234449804d05ce0142026c8270d661ab42e28663153a1bb402642a595420a2c0e08aa30ba6119454c8a93057213cc0288f4d0cc62a720e1c1c103850a86492909c840f070455186e3040d0a2e0e08aa3040e2a543718a99002e4ab454f41c1953e19fc4638aa103822a549048a988383070454e86f115320a2c4aa81a283831a5499386f70c8e2a4c94e84f300a21bcc8e581c085172a7c4638aa10d16101479381a5153a4d2c378818f0dce28a20f7c0bd010d060e3a581832f1e1bac0f78a9513de5b220f7c279075605a20c1c1ef030509e613c80170dc652344459231118e2a8c558939f15a509e60f78243831e0e8407342399f7a4b5a106c0f315c107be1d381ef153a08344619792841b083454a874b002e0a445cb8a98841b1d2c331829100a2521c0568a988403101430b88cb0a7d07be372867f03de1eacb3141ef83de1c9418b8a5507420d8418e870104020b741f1933b14c61d2c60183551476059cbce88ee840318dc349903683df1b94bc981ef2f261c241b08319044e4a6437686370dca0c5c8aa87f5275659a430d8519040a15fc2a094ef06a907be31b8a6a83c71acc41396692c62081416e803c836b38fcbbf40f38dd61b8c07981b501565a920dac383074e130c0c1c213031d03ce94c86370cfe1a5437586e322aa1fd4b34965b2892186cb31822508660d8407980ab14f615bc10083a1074e03e40c78975060a4b9c45940f38c6e19fc375867d01570f1c00b406585c21a0c124826b0d322374bc788e115461b8c53e8e3706022ec4570863503da224c3e087c7104e197c35e80f30e0a456c3088ab10cce491c14580ab0c620af43678205136a420415f8ad303060192084c389113a0e9c91591f122ed) (ReplayFast.packedGroup 6 0x17b202fc04b009242e4009941b1be2017cb5a8029013a027c1f08eff215e0b4ca398bcb28be513485b84a1217e42ec35b829480bf064c0249033216a004ca0d8df105ba3f740ca805e8327012481990b50026506c6f8804b217200241c1826103260b4c5e590b7039a3f74090878928de42ec25385ff217a175416c41cd832a07320c9c383009242d46a28013058e4b6c165866b1fba49040e881cc8027012416f819300263f7485a8271134a23d40be804c84e309c4152890e84e301241c390b103620f6c81941df91d60f148a5893283a335140ca82e91be104ce69c8d29032a33c207dc34b0011035e80790f71e82145c852401383260b7c004834b06a6543c009960101ae423c07d821b03a103ee00496010266077c509899901f626ea0efc0470092012c0ef8a9d1342269434d851b0d95077e1e3900521ca06044c241338092012c47a8907121e24cc478891d05fe1b9c28d86f30d3621ea07dc1811d1d03d6024804b1266481448e40d78012004cb00835303260b7c0ef80d7043603d407d800d2a9a3ba207dc0090096059c16d86691b0604cc1c040f583be036406b800905be064c00980fb046a58041a9950f069609c40b394cd010e00b4092827311ee03d411384030e9d09ce00482df03260d2c00980fb07b609c6004960107c60a6405c41df80120b7c0c980132c020746a8880b901fa3eaca6640fbac0203fc1648fab2a22533405ccee90019004e16f800909c202e426984cb0ad2004c694851f01f6245421040fb85be004c004834b1fde07447f380b90ac6406c1a9814b029203ec6e784c1202a106402a80571fb209cc0ef80fd119e408438586b70fe1077e16f81d100263f9c004834b06a6052c0a480fb1b9e3f6413990051a5202e4260950f06a2064c002805907c6066415682e7294d004e00480b90ac61304269834b06a6052c0a480fb03a21384a8783510326004c20d80d908425e2c17282f5070e077c1ed819883bf015402b90ed04e244448688ea903be445217ac05500ae435c87991211c2a428c8928f0504e6077e38587f08027002405c856309820d2c1a9814b029203ec0e8950f06a2064c02b947103be08fc0cc90d700e2418c85180131c29066600485630bfe05ac05b94e8817300241a583530296052407d81d105be012c807911921b6387405c802728e2077c11f80db20da429408081b104e63c1c47340b9809600241a583530296052407d8e1d21ee446416f900f09c2543c0c9828103320d6c2ac80d9226e5e2c8e6913b0e1602e44954199809600241a590f71b0613841a983510ae6147cbe38f410332145c85284210d622452172c04900962a7490289ba83270b7c93482e50e4e0e0c16f80090092012c1758193216a42e47ee903305ce0732175c0fd2d5a036a0c9c2df05ca064c1ec84cb09a60bac820872700120ee41dd82e929ce53bc6f2902d1dd209cc45b42eb85be0b940c9872700120b9c16f82e5176e064c1ec8ee109820bac17a8f0511a90bd61c181cc85d740548108fe70d6e2352173c4cb09a60b9c174cedb2a990b9e4e48ee883270b7c1c180090096403c88c82e905d641b40e6819305ce3d0499a94ee85d703f44bc91fe839b015402b81b103990ba616f830d022e0e7a0e6d1bf0f3a0732173c1952a9a3872172d15705bf309400442ddae92002216cc47713890b3663b888d18390b06445889523161d94992838e855349bc34d889d29a20a1c8e841a9834a171a0bac1a916ee49bc44e828716c105760ae800d0e4e05d42fd8780851b2a7462c8c6b177631820aec5fb0f0239f42fd878102ba1c9c0bac30323f505760c585fb0f0205d40ec810301fa4af40ae83e10e921c541ed8d1121963834814852b0a6e16f43709049060a11aa07cc513193500f64218ae7007a00041468b79059a0b64a4393ff01464cd45df403d859a03e41258ae719b62de40be976d295a20f442182c111b6349433f82dd196e0e648b086b105520a341ec83d50c5e1c1c8f080a1007a0c9a16ec00f07950b3607c824b059a2b9c000828d10862de464183ad16fa0b6644592310ea6336a166cb7915ce062c160c00312d103e61258ae70bf617f41608c83075a28dc51983e107be0f6c86790eb2216443c07c8163087a499a160c3db295a210c5df9161001d0af61d5908085731a2cb1f42a985ea035c48b41ff83fe005a118c7010e8e1d24a76801e83ff1d24034c3852295018e254824b0b2e4d6400b800108262724031403b80d2010c34b8231049e07fc15496dd0de6227c3fa874d04b61b8c2dd867f09de00ea154c67f162a0aa43a689be85531b9c0e494d083ff07fc1278069046216ec33f932712ae00ec12d41ff849e010c0ff824f0462010c96688a1113a1acc3ad92d50c6a5cac4f4424f96b601a4118867f00862d94127932704b61b8ca67424f80862d6c2e885bb16e645d420791388463010c118824f002e2d94b958841112a09e64cd8b7d27fe2c841d68af9266a2cca118c24f00864b3444e875b2e5608c459c42638e9a096a118d2cd113a49244508827103e205433f84e7268a12cc9238aa725ae102420682312b8a1b8c1fb95e10c85093e1e78b5a80d3010c2e7806916b607fe33f920916a101a62a8804309d6450c33f8069259a2d940fa92d510da4c42034c8a1104e504480b404380d21d2400b8043049e)) (q (ReplayFast.packedGroup 6 0x5ec418b8d970da224dc19a84391f7638041b7822f1bf5001e96a845300b616ec02f8f4b1d9e01542488957062a015c012915b03fa090434586532f463c740f486db000e01be353874e800f573c037800680bf016c96a845309c616ec4ab8315004a0154202915b0d16069401a86a900fa150ca1f817700fe0cbc02f407f867e037c16b407d92ae00d435481a500b64b5427185bb062a015c012868b0db6593c0378bc1117a0b5a037c0bf0e8e1d3a02dd15b03fa4b5412084050d16016ca4285470db614940c8845504aa4b742528107012e04140438f790b4e469c767405ba2b607f496a8241026e04e412a808b054d015e4ab84050d161b5402d86730cf2015c0d692dc80af016c36b86d9004a255c20292d5011a01f402b915b0b7607f44ab840525aa1a2c3a7919907d61874229932f00dd01f637486350c7615fc38c8efd1085016e36b86d922b607f420292d500b6095409b940d12a6115438c85bb00bf28ac3a7405b8dae1b5402a840525aa456c345867b0c42016c19d895b0c7616ec38c945080b74b54310805f12ae00d436c833f00b604e4045820a80bf1b5c96a915b0672021202dc5bb00ae1d043a740578e264b52012c0250df60ee4012932700aa4b544ab81a5288e050c202826523790096393805525aa1a2c02b8649004a189c8d88623267a136433d402580aa4b5420283b900b600b40128143026e503447b89530b7605da02dc68b22b6101496a805512ae07f402b83b9060e1c9c12a826507f20dac33d839d0d4e188404a933d094a01742e8853302320c545e088bd1b2d015e183915b03fa4b5412084050ca63de42298449281a017413283f9012a5d5a02ad4db25be1484202915b00aa19d4392805712ae023402d820b062a07942cd9527264e1004398833b084a09b403c8d2080b71c9496f81a50e9d015e02a87250dba4b7c8ad92d50482101402b94e70e9e549c1bd88d080af015439292df1e66456c02a87250dba1c1c96f852125aa0904202930f0a8653bc6e1977f0892015c09a808703c2173202bd4ef0e0e498202ac70725be14848ad92d50482101437087f7187e0c4498b825500aa015c2cd952725da2754a77807b10ba467c95f84cf0e8a173202bd15b0fee4b5412087070a421b8498b8311187e095420280570a864bb4a7780832efe194c20f86230541015e38387f722b64b5412085210dc24c5c1888c3f04aa0154202868b0b3216747bc80870b0202f412e805d0cf61a9caf840558a421014a429187261d012e02a80ed0096015c12d8b2f04ae4f7c3718057165e222c9188b6100b3043c00b404b8e12012a02bc70125f9012e076804a80ab03b48a586af0d5a0154076804328a6012c3a585510cfe224c413971b0dc618dc583809116bd0156a4686e300971d2412d4049824204a42be958306a9004e74b8f910366411a005c9c90742002c00980490496302402a804b0b5a53b44b74055849630241d080ff1d9625bc1ee82f705e2463c06d809d0b7a1a3c1de91a722e2089a025d47723b6473c2de93a70d1e29b40f08cf28093002c1d080490136046c0c383e32eda15aa024c09b02360e8410481868027002c1d09477198e0ff2005c913198e17d400140078f960032002c0090026012405a805f000a4bc49fa933706a20e7c005800707c5002e3378d7d1842077c47a400780920024009800501c6009c070807d043a514c1a8933725e20e7c3b192c727ea01542bf804b000e002c2b491190bfe05aa005c0490012004c00280e3004e038403e821d28a64b1c9fa92f106a24cdc1cf83530ec6017c02a857f016a506c85485731dc218ac0e0819905e9001e024800900260014071802701c201f410e9453258e4fd497881e706a24cdc1cf876300aa15fc02585d500e20664836400580920854002800706b64ff416e800500aa15fc004804906a60854003835b0ae6017c0a5803107d2004c06e81012d6a152403f96410436506c005805724d2079c02c80f505ca0f1c0c08a1280b3373c8058fd108ee1754a75400780be01240048353000a052c2a4807f2c82086c1a880550afe004c02d80590052026c147935b2baa03d417283c7142606047f7859120410016024821b041e00241a982ad00be004c05a941b000e001402c804b2c02027c0148025013610aca668ee921b63d0470e90f71eb6519c06b826b062e48f204fc0092c02004ca0d80dd2d6a01ec9e89269017101fe024821b0026012c88c809f085210ac03f9610813f012410d8013009644641498d7d00120b3c02f80550afe02d4a0d85490ad2147c0588029013e5754a26891505e902c688b801328363854025911900aa15fc00580572d6a1fa488e807108ee53aa02fc0fb00910156024801300120d441a9805500be158c8d089770ec5017e004804b1b0630b437040558012017ca77804900120d2c87f80132836389405a90e300be001c002805500b203247a4819328ce0c7c85594e704d6529c05882ad24fe4bc49fa97550f4e406c9448ec88327004ca0d89372b720f9202fc04900260024025835106960d4c0c9805f0ec6086c1f791a11b0e4eda0c9cd83226e470c14d961680bf158c6c394e88093004c02f93f5009240cc009805f2a1237c402590b900124bc49638763266e3f7485d85490ac6065485e85ff0baa064c8ff89fd030226aa0c9c05500b6) (ReplayFast.packedGroup 6 0x336432683c716c101566178cbb0e923364379805518d6015e5388b6080ab33643a68c2f0dce52b43df8baf0742478c15486a319ba2ea45fc40398e561a1401c404ba7a600e60038c92806b001c59e402b800e326200dc1c5003e590400d4027975e09341609468804b16d4910845d1949001e345915b25aa101402a8025006a009c0fd802b0b76001c29285230322095449280bb0942114c4828f4b10ea0eec0254007806a01540128027005616ec8ad81fb25aa0904202868b0a86001c99381050e32511c05e8145007224fc9b294df0202012c0a187c9006239e4ad4404b801a062c2e48ee88073009c8ad92d5080a00942a180070e3207ec33a825528fe50c4acf4007a5aa10140128543004e00ac2dd915b1ef202140128027005616ec96a84050a86015422a943f22b63de40fd8007009601bc01c404b8b7619d412a84872862050c006801f1dd100e601a8025004e00ac2dd92d500aa454c767840522b6079495f402ba2b607ec4659484804f0094003805522b64b541208405004e16ec4a985470b4a169c7bc85090fe5009e96a863500aa001c01a80390096016c338867522b609041018027204a0094202868b0056151c22a8f79020a015caa694e52aee0b5402e95f70b923a2a02bc203093e24147a5810105aa015c02ec16915722b3c2088a3a80af57dc116402b80560c54a35935d00da1724706960f0781012e01c915b25aa090400382030056009c01a802500aa18d4202868b04160c54afb85c90096100402b954d2aee465403d814d0d122d5c5a58b6117762dba02bc4a11e963ba2025c68b07d61874229979e807300d402a8007080a1a2c793808a806b00e491b8465000e456c96a8241009600d4354807e8097015401c923708ca00948ad92d504821a2c0fd804b0106194c3549215001a015c14e846d233a07a4a1f8e9a80af1b6c36e80568097456c0fd923725aa0904202868b22a601840f480bb2d3500e6232802522b64b5412084050d1610040d281fb007216ac78e81e90db6149412e80bb192a017404f94ad031500e60438061017a5a6a012c00700aa456c96a8241080a1a2c2388025009601f438481a503c20414043820102da14cc01c969b0532421c9e293b5001a01e47e38ff709fe3fd201cc02500fa06948ad92d50482078408282010a6600e49e2818a8073009403e81a522b64b5412081e1020a0804248804b010e04d40b6814f116207ec00394ef08ca0154202809f242a4ed400680790072467436a8096813f12fc26395a91221025e9da8039021a0fd201cc26b052e3fcc7e38f551fd2348401c8439008e5bd45718fde80fb009496a915b0482012c32986a9246e1194003807f242a062c03e40858dfa1d3a03fc1e51bdd01f6003802525aa456c120804b0ca61aa402a923708ca078490a8087276a00340b8801f040201e42998057021a3fea02bd1990e9d012e0129237000e015420292d522b61a2c04184530c9e1924b4d80350276468c08e804a804b04b4003805525aa18d4202915b004a01fc03e808308aa114c2248649040216ec02b91a3023a012c1e981ed010a0eec1ce408580b600343e1828c80970a64144839d001a1d3c00f922f009501f68ad807f03f64b54120840500fa16ec465853f02e207bc34f407da5aa456c12080250ca601fc0fd8055000e1014042807d04aa015c311813b11e63b3c9da800d00ba4afc00f82991ad9021696a915b0482323a03fc055004a001c8ad92d5048201fc042865301171d3c37e86a702bd02168ad92d50482001c12c407fa2b64b541208007004a015412c85bb22b64b5412084050ca601fc8a2817111a101fe2dd915b25aa09041018027080a057c3f988690a164652012c05525aa4c9ca238007004a144402b86fb00fb046c08f81430e4a00342e380791a51015e8ad81fb080a23e4788805c804b001c012805726ba05a41d881a080af4b5499380550c6a015c5d78bb9174a2eec5d54057800e4b5499380550c6a015c02dcc2b185e30ec5dd8c2680af1a1c012915b25aa001ca7382c5264e04b402a81ed0dce015c1b087d70655015e37386870e4e18d48c680570a32214c44e807d13f6016a03ecca5293632ea02dc05b196a1274658405b91064b3467240578dce52fa012d327000e015496a8635004a015c54e8c1918c22e6462c88830dce09d202bd327025a001c02a92d50c6a456c0f680570d0e093402d8c2b185e30ec61386010d3a220c22e914880b71a1c096915b03da1b9c17f921a80af2e345dc8ba517561b9c17f83290faa220a012c3a32311001e02a915b12ae009402b805b0b760234003853306760ccc392874f035235b2003c02512ae016c04685bb062a015496a8635000e069403e4007804a255c02d808d0b760c5402a92d50c6a001c03ec07d199a31cc4948bb480fb210c37193df1122222c3fa9231233632ec0878c60800f016c0128057000e017c8ad92d50482100403f807d055614040b98f1d07b62f0203fc05525aa4c9ca23805b0b76255c0128057000e017caa68725252206a405b8d85195a33fa03ec02500ae001c02f8f29264e016c4ab954d004a02342dd80550e9206a410f896902e9017e8ad81fd080a1a2c79a805d0c960c2c29294790255001e00392d508a6016c2dd805f0a2a03947a5890500aa12444ab83150e361c248ad840508e2))) (q (q (ReplayFast.packedGroup 6 0x8c4015c0bf031a007a013d1610e021abc1ec83d506d249a405082c3184a400200dc02700360f648ab402780360f648fb801b07ba40f2012cd550ab9006e00d94ad07b61d2c9af802522ae0f6c7ea83df0e921d2c02083af003e080c0c7806700a65ea2012c01b07b6582a010c1f52459006e003801b05c21d2c156870100420094a87874728a619cc3a48349295a0c341cb839f03a60a8c1ea812129de27eca73802b27a259ec041807b1246194cad9802705222e2c159848a805727eca2987012a1e1d2c1568253004e50ec9dc402780e20adc1bf8e74804b0ab4003801b0e9202cc01082e10e96009c3a483a107760ee405f803f031e005c78d8a5f172e02b452d85c514b900860108fd506261c041fa40218e02274c3a48021055a0094a2996191f2500963a2874b00d2005a010c0250f0e1c04010960b07260fd2010c7870e963ab43a486b500410096003801b05c21d2c1568701004a1d1427b802b0462461473d829109e60f42015c7010e4e495a012cc092a1e4bc200dc74b055a1c04003801b004a00d401c89830c7e4bc42e293e9014a049c094933d0e924efc00f802a80731d2c01c4041ad825cca01ac0250e9600d401cc3db26be0f7c0774035804a006c15687011bea2584a6192f0804b006c1568025006a0c3490e81d3066d00d63a48701003600e40409533267a1d14012872713921d2c156800700d252b40138375031e0a8c4fd802b046a00d201cc7490e8a006c012872713921d2c1568701000e01a4a5696c1031e009c1ea82a3005648f401aced512fa06dc719402b85220c5427b90dc804f5af464d40258e4e27243a5922f07b64d7c0b3874907be14047ea87c9075e080cb0589730111006e00380172d821d2c2a8867f0e021d24011801f0dc6543c394827f008500662f28122800b001475b40078036015c01c800700b2222c918801915ca05f48f98026800f00d4003802b02f24614012801b1572299435282f8806b009402b874910864f7c3a5801b2ade0a440568ac48057009402b874910864f7c445923100364884015956f158900ae00d80570e92210c9ef888b246253ec55c802580ae001c3a4884327be22543d08765111648c43a587010032006c0be802b0b66071428c81a70bb24cf4096857f003e531ca29904d0049001e02d8041000e00d202dc01b0032015c01c805900b63202003c00700ba224c40f80570032006c0e38a150e963184639936f2ade316202ec0570e5d010600d80190302015c020405b911648c48c587a28083073c02040078d0a001c0cb402b8036015c00c802b04a61cbc660888b24621d4a02bc05b00ae0e9c1d6824280b7015c1d6805a80af015c02e8a9f2d8205bc1d894ad14c9017602b805b80722b9202bc057076a00e4a568bbd2d824d7202bc3a10072320407393b48073006400d805702fa016c02e95ff109a210444a937b03e600e460c405d82fa4e4202dd4ad0036006402b817d00b621349e5405b8032006c02b817d0e66016c2e995ff109a2104937889519ba4ffc5d48b8080b7006c00c805713b2210c0be976d0e9a4d748458c3480af001c0628aad00360064399920923de2ae49e5926f14762b7402b88871741015e1d0801900364584026818b001a4ed41e381811a461fda00cc0190e962ddc00c801b0e9a210c37180570cb62d5a02bc05729b62cba02bcb7700ae010c00c801b0e9a210c37186eb00b62cf434292d7259e224c4458b570d66454429085970b7e5bec383813f27ce15cc5b78b09080e106414196c50d620bcc123929e80b7006402b9237008501669e9802680af015c00d805910862d5c02d977116ed016e3a5801880b31d3400c405780c6006202ac59b1b16317a028c45d075a05fc02895ea80974de4143888b113a48c48bd4035800e068a00cc01b006a0a1c44e804b00aa1cb4445923100ae2ddc775873b24de48040218b6f02f200648eb8e348033012c38185210032141c00b93c5003d015e00d872d111648c402b8b2f2d822c74ab7822308ba16d40bc918515ea10444e6405780361cb4445923100b100d602a80351116015c5bb805b04ae2cba02dd6c103922c7201ad2d70069015e1d0801b24624544900873b02f20e1c8ab8b2e80ab012c00d86e30dce210c58e859b06fa001c3a48ffd167a2ddc7978cdc80972d5c02a8017165e006c4d783ad0095015600d8b57002e01545bb865b03b61b9c1da83f280ab2d5c2a8801b2d822c74003806a8097014445d403984260232013c0071941006e00d8039004e33641c1804b0fee278c5b08acf078e01e4691404b99b2015c6174039959e006c2909495185e1d243a5801f16c259d47c28027a9b631aa00dccbb00362b3cbb68c6b075a009c3a494950e9626344218519199a04f43778583009622444148552804f336400d8acf2eda31ac43c8b60803730bc3738027295a2ebc1d8801b19b200e4445915116c24f2c9378bf91752334a00dc055185e1d2c6668acf00362d82013c055185e32ec635822b074e016c025888b2316009c5fc8dd307862d82013c74b199a30bc3738843074e012c44887f5233618d4388836306ca0d84445918b1126207c2c187010e4a280c50386af2c8208fc249801f19a618e400388a92386324c342887303ee2a3c654937105024274013405b985e31ac1d3822b1976015442186ef0dce) (ReplayFast.packedGroup 6 0x9c0178023156a0c54275910a8043063c010804d002e00343a58a710e0e0e9c78d88910fa616c4445918b0fea224c41386b3115a28ec33f86e705fe00f456988e1274a091c32e852123aa083485989a70b7e2af2010c04d031e0e9c3a48020805300ac3a6802b009a063c17f800d002e00a42e085bf115a28ec01a9795007a2374470964b157a1b9c4d382bd15c25ae4534403594e20132014c00d031e013401a8707005100d600b88ad147500a6006802b0b2e1d2c01485730a4e1b6c28c8575029241d4bc8818b0a5217fc01a92bb009a005c07683c107aa08fc1ab803128ca083c06c82772d560ad2014c00d0b2e17fc01a8101088a00a426083772d46500cb2892c6805300342cb85ff088a052401a810109821fa40708087005202741798211289900d60068597003a062c7b680168057063c026800d002e00ac1d38a711e3622b44458a3b2462462c3d18ad30dfe4e5a015c04d031e009c1d3818b052201340068017004217140118183062a415c0d88ff8804f0a44026818f001a005c1d083c100421714011c0cb0e4a3c6c4568893111628ec40f92312316215c35787a301922ad45548697274e115c9864021802e29c40ad4017802e1d2c0104017800e005c0118027168209e4445923100562d6c9458b648057008c0138b41125e00842e9854900c6010c3a696fb0c1e096a013c0230042001c0139237049d008e01080070046010c031803a804f4b7c0104023804248dc010824b0042098c011802714f25dc459c40278042165c9ac80210b7e0a2c7904023800e00843a6802704b61b8c34a867f005600d490184b705de224c4458b5f0c6a209c8a884930d7a2c0c17096d7004500d6003825b0dc61a5433f83a125ae224c445882722a21ae431a863716be124c2f88b032dae2ca2015c0210e9a096c37186eb004e001c01c890b121e1a5433f84f509e200ac30d89bd267e56b4450889d104e492435d803512e900e62868880806b0ec4ad780228057001c12d86950cfe18d431b86b716be124ca178b03040a1bacad6876f074217c459440279046001a011cb29295a2bc2010c021004e2d94011976d0042009c1098af900562cca011c0270042008c5b98b6516421b9c01c803516b64b3c9938b40806b001c0108027006900e6013802116ca2c84373855116f200e45ad862d259e18d496a8b408073008401c802700462dcc12f84e08073009c0108b6516421b9c021845d007220fc44985b50e5a05e41d0915701d500e60218017004e00845b2845d00462dcc590937b00a2222c5999231295a2ea49068af9161a1b346214023800e009c0108b650c022c8433f9487111648c40118b790072146c37a92210da605e47d18b32807300840138b5b006b2c8401080270dce19fc5b280170686536c59940238aa200840138b21290e224c35986930cfe1b9cb738637075215fc2c18239080e2d6c5a085210e0e06d2010c551000e1d240118035004218dc01c803f162a18b458b403f800e00843a480230aa255bc13480428073008400387490046298c13e40218042010c35681fe8043001c3a480230dc6003ca46888b2462224c413881f006a154433f84a909d61a5c4e390170c6a00e401f845d103212d42da973f0042101c047969704f500fe58b8b5f251e2c0a01cc2e101222c5c8b38af0806b001c3a480230dc6154433f800f006a010c01c803f291a224c41390170c6e2a745af8b07074e2bca01fc3170e92097cb204039862e1d2412f9452806b0c5c3a4825f298d009e013976d006a2ca401c8225000d00e6013976d000e208cbbe81a30086084c0d24035806a095c00b873d1606014c49e4035800e009c947867f244e005c52983ad0b6e1cf45af847516a1009e01a80270072012c5948d05007e2c0a029c67f000d012e0258039004e00d43738fcd2961012e01c8b5e807f012c2494039806a009c0e480390e7a005a01cc6e7007e1ca4445915124de00e432d8b27153a5b34025c0070c8e089201fc6550cae07240254027806a1544a568027008600e43738af10d0e0ec448686f11016001c27589e4804f00d400b937b11164544013803f00a649bc5af405389c2035400f403f806a005c9bd888b22a22d4493791fd0d46202a013c035002e4dec44591512462224c3e383b3295a1c9c37387330cb64804937817924d2455c8ff83d90ce600fc3828513040e172c57786a323c626fc00391fb10be0de413789c9040a0f6c013403fa4de2c1c39a974c807307247754035806a01dc01a8017295a16b201ac551006a028c01f80070d2a570458d86f100722c3ca5691e315d100e601c8016807f2bec003867f127a2c3c01f8b1109e62794a568ae8807f2bec003867f127a2c3ca568cdf10bd00d600b8035161e00e639e8b16806b1baca568ae9006a4bfc57d40358dd62ea40e18b1a805724a400b402784924a9c87282b30192553415f8d93033e3c2200dc6e30dce028a007c0270e921d2c00d8a3b001e53b41eb400f804e006c51d8035000e1d243a5870100560d24a29803f07420eec1c980410072003c5c14039a8a61d1c33f80390e5e2fac44887f506b101065f48253179228745f98bff09563c6a01fc7010e961d24013801b147600acb0540398dc6523444a876509d609a49398b0680571c9c0154035804e1d243a5801b0e021c9c356950f1476)) (q (ReplayFast.packedGroup 6 0x45bc4558a5e805700ac01e802d061a52b401f85690ae21fa499e809d1ee60e7201ec02d057600a2016c043005a0104008402d8096010c00880290bfe585c8ff802d024a00f49f68c688097010c008927d007d010e0219477045a011ebb6800c8087092c014c04b002e25a401d804b0086011c4e48028807700ec023805280af0044084874e80a700343fb80108077012c00b896922ae00bc0258043008e2724a3b8ee905220c548ff92691f4600ec08b812f21dd012e025805187b6455a025c0110086011c4e48ef0808f1c9c36d80110096011c610801680971c9c025404f8b7a104a021c041002200ac02186db008e012e05b8e6d1a51011e95e810b0272150c0258540808700ac02080110086011c95e810b027205cc19f9233129a012e24485bc808f010c01580410022005c1ef836d01fa244ca3b97ad067e1b64919805f0b79010e1ed802a80831c9c00b91ff24d219b4339802b2d1e0db201dc6730cf200ec99b403f861a0e7c01ec6730cf20544130803b822e135a01cc03724ed004e06386b700261c2c89e402f877e00ba01bc92121b100be1dd80108057302400b4029a8ee3ba2013c3b3076a2dea011c42d119d00868848f9f037e3a8a008c18b002100663a580288023005c011801900223084a3b89688023008400885dd08260064a3b80210022177401180170f0e53bc79c801b802e4a0c20e4011803200440118021017e006ca778749002e009ca3b8786804f02fc00b86d50db6431401a859b0af21344447401b8022008405f80190e92172c49a85bd092e549a00cc023004200bc11680190bba009c015801a803300640118969002d00bea778023002e00643c3402b8042008c11685bd0042008c008822d017e1224a938e7c804f006400880230042005c36a86db0e4a380c20980350bba02fc86285bd0b36223c2bc8fb129de4d3200cc023004200643348725082604cc01a84c50bba16f4202969a8033008c010801700323ba4a778c08803300840088003005602fc3a4802700361314aeb80188037008400883d90046270c1ea8dc9045e369c05f80070e120f04135801713d636ac4ae871b1b5a235c21e801b038a167c01d81111b6a22641a882e31cf9009e0108011000600ac05f8749000e1c241ec83d50046005ca778539004e14f41a0863f1cf639741ca801b038a00dc1a3802e806f005c0238f6b1e9e13440bd95d700e500be21e92c88057005c01080230bba0582013cc6f18f65632008c0230022008400b855529de3b143e581550496009c0e2801a804f005c7e38d31037a51dc7354023804600441ed8ffb1ada008400b9109015206f4a778ea328ee3832011c5e900420f7c9af922f003e009c1ed87490056008c098823d146a535c36f885d1cf900ae00880171a4235640618a0e80470044010801f07b60f7c013800700461d2438483e1002e00bc01594ef12264cec3898098805f0044010801f07b60f7c013800700461d24384922f26be0f8400b810328ee14044cf814f1c861fb43c5803909063924696843d045e033406192c91c6200dc5d989b68057005c7038e091be636941d28e05087a058c06680c3259225ec7c289ba804f0f6c010801f245e4d7c1f08011002e009c11e8f4b146a13140b693a9090600bc6db81bf0376395a013c0110042007c00380230e120f841ef8017004e03f448981d9133e053c7ac802b1c12369421e8db7008e0e949648df28077011c8e4402b81fa267ca3b95910daa1b6c2bc90c4804f0044010801f000e008c38483e107be005c16894f3004e0764be1899f029e390c3f6878b01323924696843d005600bcb91860b007208bc9338e311dbd00e67c68fe903723a4a017c3e129e60abc3a4957700ea00d2015c43d055a08cc6d283a529ce08bc645802b1bd1009e1f082d1055e00841ef8011003e001c01182ad0e1201ec07281030466539c01387132676381c7048df31b4a0e946f4843d06463a7c46f8e43191600ae97c87e109be504a013c0110042005c04c94ef0935008e1f0801702ba5eb42af80fd0e360262008c00700420e8400b80110056008c0a98035004e00ba01ac5cd00021742011c02100224ba400b80230e960a140178218804f008400b801100560e840a985dd07fa3b141b394770225008e1d08021002e004401592e902a6295401182850bba0ff4762836728ee53bc3c34023838a32cc68d8fc9004e51d423540118022008401192e8802317a401080110057005c0bd817d0766304a013c3ad0345006e01387490036008400f802b004e0a1400b9453000e0dccb2094c7008100ae0118c66804f008c0108017004e319c5388cd0804f005c60a88791871008e01382850046094c010801702fa001c33f8b7d111648c43a985b318ba1b0c1a140278042005c0e28023031605f401383b300560f6c7fd802f8e92007a015cfd11f8e00a63a480be804f008400b80230052001c0e2817d004e013c5be8c0f111648c43a9956f182100a601187490046008400b8007003e006c95694c725dd008e0108017004607c40034023802e00840be91a9000e008c013c1cf16f9008e33f91a902fa31dc60e8f1b19660714373889503460b341cc87a10afe31940d38521025a3c72010c0070052063c026800d002e0e9c78d88ad111628ec918918b00420a449178a710f462b4c37f93970b8a) (q (ReplayFast.packedGroup 6 0x17740009601031608b479c954d0035000e37d80bf044e178c0c5800303161b5c36a80170f0e27242a04013802e00141ed8022801f004400b8005800a003c39394ad061a5db4009915723fe0024006867304ce007400f83d90e1247ec42f8379000e117c1ed89c90072539c00a8da70f5e46342de947706ba125c4098229035e033c21f92c90d6e0114758401d802600242ee91ff04ce455c002801d07aa005200ec5e9001100560069269176e1c9c0198f388027004c8fd801d2eda00541ef856b001a00141ea824b13fd005600991fb2eda52b400294e306aa0054003824b004200a4012823b004d00a6006872728ee331c9584025a4ee260c01285e50d6e1372013c00d0c3a194cad9808323464ac2010c35507b208dc0774015801a5db4b9994ad2b6a00141ed85e9015d004e00983db0029004e00988970e4e2724006800504964ac2009c0132eda0014393800d003e309444b8146802b04848fb40138242001400787270e9a1efc1ed89c9031200341868727012a2f1c4af40058e4e00ac01094ad061a00147ea91571936099c00991fb0df60de400a802d06b650da009c013003900160098005003b003c3a74005803a47ec44b94ad0772217ca73872723f6117c4e4801d02420de437d8709001a004c1ec830d004200ac0078029231a08ec10b803700724aa400280270c4a4ee201cc5670b9500164ae8d9d0f5e005c19692851c0224dc00280d3249500de61291fa80531c9c8fd845f06f20c34a48829e804f16f4247806c803b003400983b900422edc8ff801d04ce247c00f402187b6326c8ab83df002600ac9af80492841004e015802900260024a6e800d002e003c1ed83df295a045418683972842048401081590792009a014c0130012005c015824b005200dc01c40298026002400b81212eda00ec01481888077004c015800d0012005c1ed824b007600e444b94ef255100ee0048037aa2200ea016d4fd07c50056bba924527a1004ebb6874d295a178c2f28007049617a42e9802b001a00040168013002a53bcbba876907c5005600680150442468c04080ee802b005c23795111d59004ea56802d001a005c01583d907aa00dc01e94e3002a5444ad989830c3a004c012403d82424f4425c807b2b661a2c2514037801a5db400b94ad0056003c0fc801529de4f4469d8083010201ec32993010e0a36548e3923d036e0344bbd8b84802b0034bb6802b29c600540e58d3a802b005c8d18083010201ec3299301069a009400a8e70805b003400b802b0e4e2edc8ff91570cda19cc13383d5005a5a1c11680339392156cbad8786805b47fc336800d00561e54a88801a805745841ed9269001a003c0158035006e17748b0830d005a0f6448b8c250bc651141fa402ba2c20f6c01b916104960f640069269295a1c9c019803b255227240154037801e1d3c9349161001a583c01b94ad26fa47ec1ed94ef112e1e7c9544037a6fa003c00f8035006e172a014c727012a026c014403b8136003407492a8806f1ac437c83d90b36245c0508c2509a20592019c00d2a9a225c015402d801a458493487271392046c0c4809b07b200ae00b800f122e00d401b4029801a00e44e48d96801b001c015800f001a1c943fb8028805700a4023802900565db402b402b8e9a00a4015976d009900ae3a785970052174c00b8549070602ac0c583c7001217a42f2898f11421acc0158a3b06e21c1c94787e705da03cc56f81ab040a35e46a98d331aee236443880f70b2500ae0148383015609441e3898f113a1f9434a856f005630141098a5e805700a41c180ab078e263c44e92490d8a5232014c011295a063c0148f1b11164544016802b002100b60168a3b0d32063c0148f1b1126209c3e08011001e29a41708947056218d40f680330e9a59dc1489713156100ce0168a3b031e00a478d8893104e00440078a690f82197c05389470c6a222c91882270e9e5e0c01980cb111100ceb7d8ad315924a2c15c8ab0805b0044007802d007600a401980cb15622e5400840338cfe063c78d88930022003c57386b103c600ca01dc011001e00b43a68261031e00a478d888b24620c54569803b007a05e41cd830d1ee500f600791f3030a2ac201dcad31cfa2b2495b803a80672ea4570402d8022063c0148f1b11164544015d6dd29b60772014c011001e00ac016802902b100b6a568010805700441d080f88053063c1d88011295a019200ac595106e0052011c18b0039002e0c58009805200b400589c90012007400b824b224606f4760803d07b600aa005c017001600fc054400b803a005c1b680fd005a51dc011857f00120e847658033033a002a019c0110742005c026800d0302500c1d583df25ce297a005c19b001636c2011c01d0052005c2fd8fb9005a27240118029003a17ec004802d002e0f94a3b8ebf037a4482011c029003a17ec00480170e9644840de8ebf007a01341e3964a801300b400e8029002e17ec0ea81d707c2010c1b694770082004418b837106aa3f9c7af901b0012373c7f78157006603c468c94f500464082021c0430022014400e4043805a27249e7803f87b6007201ed26905d5007600e802d8052092c6c4401d802e00744b4402ba79e004200ec017003a2724604401da8ee00b40158029002e165c008801d045a1d2c003804d01561a549e783a1005e) (ReplayFast.packedGroup 3 0x6800f0002000c9e7816d2eda039c0028f8b257a062c00480350b96148428f86690cea013c0a084a2800b003c000976d0bd2002a000d76d00460014bb6800304960004190818b0816005a002c003002e00140088305279e039c3a78023031600d42e58007009e0d9c4c58055027204dc29e824500c2192c00980932a2255340f58030802719d4337888f09b5001e37d93bc8007001c0098019002e0014008830507aa0f6c017800307ea1f9c00a80bf006a172c2b3851f029215b4060891b0cd219bc33a804f0476018426d954d2c7a5a6c29e8f1c802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32910 : (runProg 6 (evenMask 217) (s32910,get4 s32910 0) p32910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h78 h79 h91 h95 h96 h106 h109 h114 h120 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s32910 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R Z7365 u95 95),(R u1 Z5 1)⟩,⟨(R u114 Z908 114),(R Z4629 u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 Z1750 114),(R Z5294 u120 120),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6836 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3859,Z7501,(R u68 Z171 68)⟩,⟨Z1103,(R Z4785 u78 78),Z1103,Z1103⟩,⟨Z1951,(R Z5583 u120 120),Z1951,Z1951⟩,⟨(R u53 Z2756 53),Z6957,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4080 u79 79),(R (R Z7727 u46 46) u47 47),(R u68 Z367 68)⟩,⟨(R u57 Z1244 57),(R Z4928 u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2058,Z6124,Z2058,Z2058⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7085,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z615,Z4278,Z615,Z615⟩,⟨Z1436,(R Z5069 u120 120),Z1436,Z1436⟩,⟨Z2247,(R Z6620 u47 47),Z2247,Z2247⟩,⟨Z3386,Z7227,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7395 u47 47),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4670,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z5356,Z1808,Z1808⟩,⟨Z2644,(R Z6871 u47 47),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R (R Z7535 u46 46) u95 95),(R u65 Z218 65)⟩,⟨Z1123,(R Z4823 u78 78),Z1123,Z1123⟩,⟨Z1973,(R Z5704 u120 120),Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R Z6997 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4106 u79 79) u120 120),(R (R Z7788 u47 47) u95 95),(R u65 Z424 65)⟩,⟨Z1305,(R Z4951 u79 79),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6256,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3098,(R Z7125 u47 47),Z3098,Z3098⟩⟩,⟨⟨Z664,Z4387,Z664,Z664⟩,⟨Z1500,(R Z5134 u120 120),Z1500,Z1500⟩,⟨Z2276,Z6736,Z2276,Z2276⟩,⟨Z3456,(R Z7259 u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,(R Z7431 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4739 u78 78) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),(R Z5414 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2689 u50 50),Z6905,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4004 u78 78),Z7633,(R Z276 u78 78)⟩,⟨Z1154,(R Z4869 u78 78),Z1154,Z1154⟩,⟨Z2010,(R Z5798 u120 120),Z2010,Z2010⟩,⟨(R u57 Z2916 57),(R (R Z7031 u46 46) u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z515,Z4146,Z7835,Z515⟩,⟨(R Z1338 u122 122),(R Z5001 u79 79),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6409,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u128 Z3242 128),(R Z7155 u47 47),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z727 u47 47),(R Z4482 u109 109),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5194,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2433,Z6767,Z2433,Z2433⟩,⟨Z3531,Z7294,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3801,(R (R Z7457 u46 46) u95 95),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R Z4761 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1891 53),(R Z5555 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),(R Z6929 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4047 u78 78),(R Z7678 u46 46),(R Z332 u79 79)⟩,⟨Z1186,(R Z4897 u78 78),Z1186,Z1186⟩,⟨Z2029,Z5851,Z2029,Z2029⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7063,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u4 Z564 4),Z4210,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R (R (R Z5032 u79 79) u109 109) u120 120),Z1394,Z1394⟩,⟨Z2223,Z6545,Z2223,Z2223⟩,⟨Z3333,Z7186,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z843 65),Z4536,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5247,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2484,Z6788,Z2484,Z2484⟩,⟨Z3586,(R Z7334 u95 95),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R Z7373 u46 46),(R u1 Z10 1)⟩,⟨Z940,(R (R Z4636 u109 109) u120 120),Z940,Z940⟩,⟨Z1770,(R Z5307 u120 120),Z1770,Z1770⟩,⟨(R u114 Z2599 114),Z6843,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z175,Z3868,(R Z7508 u46 46),Z175⟩,⟨Z1108,(R (R Z4791 u78 78) u109 109),Z1108,Z1108⟩,⟨Z1961,(R Z5672 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2763 53),Z6971,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4088 u79 79),(R (R Z7738 u47 47) u95 95),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R (R Z4933 u79 79) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2067,(R Z6156 u46 46),Z2067,Z2067⟩,⟨Z3052,(R Z7092 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4293,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1469 u61 61),(R Z5080 u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2252,(R (R Z6692 u46 46) u47 47),Z2252,Z2252⟩,⟨Z3413,(R Z7234 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7405,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z4694 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,Z5370,Z1816,Z1816⟩,⟨Z2649,(R Z6879 u46 46),Z2649,Z2649⟩⟩,⟨⟨Z237,(R Z3958 u120 120),(R Z7554 u47 47),Z237⟩,⟨Z1127,(R (R Z4841 u78 78) u109 109),Z1127,Z1127⟩,⟨Z1977,(R (R Z5728 u109 109) u120 120),Z1977,Z1977⟩,⟨(R u117 Z2844 117),(R Z7003 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4110 u79 79),Z7803,(R u65 Z431 65)⟩,⟨Z1313,(R (R Z4971 u79 79) u109 109),Z1313,Z1313⟩,⟨(R u121 Z2125 121),(R Z6284 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7132,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4394,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1508,Z5160,Z1508,Z1508⟩,⟨(R u106 Z2282 106),Z6740,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3471,(R Z7263 u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3759,Z7439,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4744 u78 78) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),(R Z5524 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 Z2695 114),Z6912,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z281,(R (R Z4019 u78 78) u109 109),(R Z7643 u95 95),Z281⟩,⟨Z1161,(R Z4875 u78 78),Z1161,Z1161⟩,⟨Z2014,(R Z5813 u120 120),Z2014,Z2014⟩,⟨(R u57 Z2921 57),(R Z7044 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4171,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1370 91),(R Z5007 u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2189,Z6469,Z2189,Z2189⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7164 u47 47),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z771,Z4493,Z771,Z771⟩,⟨Z1573,Z5201,Z1573,Z1573⟩,⟨(R (R Z2449 u79 79) u109 109),Z6773,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3545,(R Z7298 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R Z7465 u47 47),(R u4 Z158 4)⟩,⟨Z1070,(R Z4767 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1907 117),(R Z5561 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),Z6935,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4052 u79 79),Z7691,(R u4 Z339 4)⟩,⟨Z1198,(R Z4905 u79 79),Z1198,Z1198⟩,⟨Z2036,Z5914,Z2036,Z2036⟩,⟨Z2999,Z7068,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),Z4226,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5038 u79 79) u120 120),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2230,(R Z6556 u46 46),Z2230,Z2230⟩,⟨Z3351,(R Z7193 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z854 65),(R Z4589 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5261,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2490 128),Z6796,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3595,Z7343,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,Z7381,(R u1 Z14 1)⟩,⟨Z950,(R Z4646 u109 109),Z950,Z950⟩,⟨Z1787,Z5331,Z1787,Z1787⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z6850 u95 95),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z193 1),Z3876,(R Z7518 u46 46),(R u1 Z193 1)⟩,⟨Z1115,(R Z4798 u78 78),Z1115,Z1115⟩,⟨Z1965,Z5679,Z1965,Z1965⟩,⟨Z2806,(R Z6979 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4092 u79 79) u109 109),(R Z7760 u47 47),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4940 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2079 u120 120),Z6176,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3075 u64 64),(R Z7109 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4302,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1473 u61 61),Z5087,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2266 u42 42),Z6719,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3422,Z7242,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7412,(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4719 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),(R Z5394 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2661 u113 113),Z6888,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z249,(R (R Z3976 u78 78) u79 79),(R Z7594 u47 47),Z249⟩,⟨Z1132,(R Z4848 u78 78),Z1132,Z1132⟩,⟨(R Z1998 u47 47),(R Z5743 u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2848 117),(R Z7007 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4118 u79 79),(R Z7819 u46 46),(R Z462 u42 42)⟩,⟨Z1320,(R Z4976 u79 79),Z1320,Z1320⟩,⟨(R u106 Z2167 106),Z6312,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7139 u95 95),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z708,(R Z4407 u120 120),Z708,Z708⟩,⟨(R u62 Z1518 62),(R Z5169 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6745 u47 47),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3495,(R Z7275 u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R Z7444 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4750 u78 78) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z5529,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u114 Z2707 114),Z6917,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z304,(R Z4029 u78 78),(R Z7649 u47 47),Z304⟩,⟨(R Z1176 u95 95),(R (R Z4880 u78 78) u109 109),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2021,(R Z5822 u109 109),Z2021,Z2021⟩,⟨(R u57 Z2928 57),Z7055,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4186,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1381 91),(R (R Z5021 u79 79) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2210 u47 47),Z6496,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3317,Z7176,Z3317,Z3317⟩⟩,⟨⟨(R Z783 u32 32),Z4501,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5223,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6777,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3550,(R Z7304 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,(R Z7475 u46 46),(R u68 Z163 68)⟩,⟨Z1087,(R Z4773 u78 78),Z1087,Z1087⟩,⟨Z1924,Z5567,Z1924,Z1924⟩,⟨(R u117 Z2744 117),Z6941,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4059 u79 79),(R (R Z7701 u46 46) u95 95),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),(R (R Z4913 u79 79) u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2042,(R Z6020 u47 47),Z2042,Z2042⟩,⟨(R u57 Z3010 57),Z7072,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4238 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5048 u79 79),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2235,(R Z6573 u95 95),Z2235,Z2235⟩,⟨Z3357,(R Z7198 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z885,Z4604,Z885,Z885⟩,⟨(R Z1706 u113 113),(R Z5277 u109 109),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u128 Z2494 128),(R Z6815 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3608,(R Z7353 u95 95),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R Z7388 u46 46),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),(R Z4658 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1796,(R Z5336 u120 120),Z1796,Z1796⟩,⟨Z2613,(R Z6860 u47 47),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3880,(R Z7527 u46 46),(R u65 Z208 65)⟩,⟨Z1119,(R (R Z4818 u78 78) u109 109),Z1119,Z1119⟩,⟨Z1969,(R Z5689 u120 120),Z1969,Z1969⟩,⟨(R u53 Z2810 53),(R Z6989 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4096 u79 79),(R (R Z7779 u47 47) u95 95),(R u65 Z415 65)⟩,⟨Z1289,(R Z4945 u79 79),Z1289,Z1289⟩,⟨Z2083,(R Z6224 u47 47),Z2083,Z2083⟩,⟨Z3086,Z7118,Z3086,Z3086⟩⟩,⟨⟨Z657,Z4311,Z657,Z657⟩,⟨(R Z1496 u95 95),(R Z5111 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2270 106),Z6732,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3428,(R Z7248 u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,Z7424,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4733 u78 78) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5402,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,(R Z6897 u46 46),Z2672,Z2672⟩⟩,⟨⟨Z258,(R Z3982 u78 78),(R Z7615 u47 47),Z258⟩,⟨Z1143,(R (R Z4855 u78 78) u120 120),Z1143,Z1143⟩,⟨Z2005,(R Z5791 u109 109),Z2005,Z2005⟩,⟨(R Z2880 u64 64),(R Z7023 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),Z4126,(R (R Z7827 u46 46) u47 47),(R u106 Z482 106)⟩,⟨Z1328,(R (R Z4994 u79 79) u109 109),Z1328,Z1328⟩,⟨(R u106 Z2175 106),(R Z6340 u47 47),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7143 u95 95),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z716,Z4418,Z716,Z716⟩,⟨(R u96 Z1527 96),(R Z5183 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6760 u46 46),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3503,(R Z7284 u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3793,(R Z7450 u47 47),(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),(R Z4756 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R Z5538 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),(R Z6923 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z323,(R Z4039 u78 78),Z7661,Z323⟩,⟨(R Z1180 u95 95),(R Z4886 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2025,(R (R Z5834 u109 109) u120 120),Z2025,Z2025⟩,⟨(R u121 Z2938 121),(R Z7059 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4197,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5026 u79 79),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2219,(R Z6536 u95 95),Z2219,Z2219⟩,⟨Z3323,Z7182,Z3323,Z3323⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4511,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5228,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6783,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3581,(R Z7317 u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R Z7480 u47 47),(R u68 Z167 68)⟩,⟨Z1098,(R Z4779 u78 78),Z1098,Z1098⟩,⟨(R Z1945 u46 46),(R Z5577 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2751 117),Z6947,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4076 u79 79),(R Z7719 u46 46),(R u4 Z353 4)⟩,⟨(R u96 Z1222 96),(R Z4920 u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2050,Z6061,Z2050,Z2050⟩,⟨(R u121 Z3028 121),(R Z7078 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z599,Z4250,Z599,Z599⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5055 u79 79),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2239,(R Z6584 u95 95),Z2239,Z2239⟩,⟨Z3376,(R Z7211 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z895,Z4618,Z895,Z895⟩,⟨(R u106 Z1743 106),(R (R Z5288 u109 109) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2498,(R Z6825 u46 46),Z2498,Z2498⟩,⟨Z3632,(R Z7358 u46 46),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R (R Z7366 u46 46) u95 95),(R u1 Z7 1)⟩,⟨Z911,(R (R Z4633 u109 109) u120 120),Z911,Z911⟩,⟨(R u114 (R u106 Z1752 106) 114),Z5295,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6837,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3860,Z7502,(R u68 Z172 68)⟩,⟨Z1104,(R Z4787 u78 78),Z1104,Z1104⟩,⟨Z1954,Z5585,Z1954,Z1954⟩,⟨(R u53 Z2757 53),Z6964,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4085 u79 79),(R Z7735 u95 95),(R u68 Z371 68)⟩,⟨(R u57 Z1253 57),(R (R Z4929 u79 79) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2060,Z6129,Z2060,Z2060⟩,⟨(R u121 Z3039 121),Z7087,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z618,(R Z4282 u109 109),Z618,Z618⟩,⟨Z1447,Z5070,Z1447,Z1447⟩,⟨Z2248,(R Z6644 u47 47),Z2248,Z2248⟩,⟨Z3388,Z7228,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,Z7399,(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4671,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z5360,Z1813,Z1813⟩,⟨Z2645,(R Z6874 u46 46),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z219 65),Z3885,(R (R Z7536 u47 47) u95 95),(R u65 Z219 65)⟩,⟨Z1124,(R Z4825 u78 78),Z1124,Z1124⟩,⟨Z1974,Z5706,Z1974,Z1974⟩,⟨(R u53 Z2821 53),(R Z6998 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4107 u79 79) u120 120),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u65 Z427 65)⟩,⟨Z1308,(R Z4967 u79 79),Z1308,Z1308⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6260 u95 95),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3102 u122 122),(R Z7128 u95 95),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z666,(R Z4390 u109 109),Z666,Z666⟩,⟨Z1505,Z5135,Z1505,Z1505⟩,⟨Z2278,Z6737,Z2278,Z2278⟩,⟨Z3460,(R Z7260 u95 95),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7434,Z88⟩,⟨(R u68 Z1015 68),(R (R Z4740 u78 78) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z5416,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2690 u50 50),Z6907,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z277,(R Z4014 u78 78),(R Z7634 u95 95),Z277⟩,⟨Z1155,(R Z4871 u78 78),Z1155,Z1155⟩,⟨Z2011,Z5799,Z2011,Z2011⟩,⟨(R u57 Z2917 57),Z7038,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4154,(R (R Z7837 u46 46) u47 47),(R Z517 u27 27)⟩,⟨(R Z1339 u122 122),(R Z5003 u79 79),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6412,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u128 Z3243 128),(R Z7159 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z758,Z4486,Z758,Z758⟩,⟨Z1567,Z5196,Z1567,Z1567⟩,⟨Z2435,Z6768,Z2435,Z2435⟩,⟨Z3534,Z7295,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3803,(R (R Z7458 u47 47) u95 95),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R Z4763 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1893,Z5556,Z1893,Z1893⟩,⟨(R u53 Z2735 53),Z6930,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4048 u78 78),(R Z7679 u47 47),(R Z333 u79 79)⟩,⟨Z1189,(R (R Z4898 u78 78) u120 120),Z1189,Z1189⟩,⟨Z2030,(R Z5863 u120 120),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7064 u46 46),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u4 Z566 4),Z4218,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1409,(R (R Z5033 u79 79) u109 109),Z1409,Z1409⟩,⟨Z2224,Z6549,Z2224,Z2224⟩,⟨Z3335,Z7190,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z845 65),(R Z4538 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5251,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u128 Z2486 128),(R Z6789 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3589,Z7337,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R Z7374 u47 47),(R u1 Z11 1)⟩,⟨(R Z941 u27 27),(R Z4637 u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1771,(R Z5309 u120 120),Z1771,Z1771⟩,⟨(R u114 Z2602 114),(R Z6844 u46 46),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,(R Z7509 u47 47),(R u1 Z176 1)⟩,⟨Z1110,(R Z4792 u78 78),Z1110,Z1110⟩,⟨Z1962,Z5673,Z1962,Z1962⟩,⟨(R u117 (R u114 Z2785 114) 117),Z6972,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4089 u79 79) u109 109),(R Z7755 u46 46),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R Z4934 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R Z6160 u47 47),Z2071,Z2071⟩,⟨Z3072,(R Z7098 u95 95),Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4294,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1470 u61 61),Z5081,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2259,(R Z6704 u47 47),Z2259,Z2259⟩,⟨Z3417,(R Z7235 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R Z7407 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4697,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,(R Z5386 u120 120),Z1817,Z1817⟩,⟨Z2658,Z6884,Z2658,Z2658⟩⟩,⟨⟨Z238,(R (R Z3973 u78 78) u79 79),(R Z7558 u47 47),Z238⟩,⟨Z1128,(R Z4842 u78 78),Z1128,Z1128⟩,⟨Z1978,(R Z5731 u109 109),Z1978,Z1978⟩,⟨(R u117 Z2845 117),(R Z7004 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,(R Z4111 u79 79),(R Z7805 u47 47),Z436⟩,⟨Z1314,(R Z4972 u79 79),Z1314,Z1314⟩,⟨(R u106 Z2163 106),Z6288,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7133 u46 46),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4395,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1509 62),(R Z5161 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u106 Z2284 106),Z6742,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3472,Z7266,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3761,(R Z7440 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z4746 u78 78) u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1857 68),Z5525,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u114 Z2696 114),(R Z6913 u46 46),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z301,(R (R Z4020 u78 78) u109 109),Z7644,Z301⟩,⟨Z1165,(R (R Z4876 u78 78) u109 109),Z1165,Z1165⟩,⟨Z2016,Z5815,Z2016,Z2016⟩,⟨(R u57 Z2922 57),Z7047,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4174 u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1375 91),(R (R Z5008 u79 79) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2191,(R Z6480 u46 46),Z2191,Z2191⟩,⟨(R u128 (R u96 Z3300 96) 128),(R (R Z7167 u46 46) u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z773,Z4494,Z773,Z773⟩,⟨(R (R Z1574 u27 27) u32 32),Z5203,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6774,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3546,Z7301,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R Z7470 u46 46),(R u68 Z160 68)⟩,⟨Z1076,(R Z4768 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1909 117),(R (R Z5562 u109 109) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),Z6936,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4055 u79 79),(R Z7693 u46 46),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R Z4907 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2038,Z5989,Z2038,Z2038⟩,⟨(R u57 Z3000 57),Z7069,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4227,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u27 27),(R Z5039 u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2232,(R Z6557 u47 47),Z2232,Z2232⟩,⟨Z3352,Z7195,Z3352,Z3352⟩⟩,⟨⟨(R Z859 u113 113),Z4594,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1692 65),Z5263,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,(R Z6802 u46 46),Z2491,Z2491⟩,⟨Z3596,(R Z7344 u95 95),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3674,(R Z7384 u46 46),(R u1 Z15 1)⟩,⟨(R u91 Z952 91),(R Z4647 u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1788,(R Z5332 u109 109),Z1788,Z1788⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z6852 u46 46) u95 95),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3877,(R Z7519 u47 47),(R u65 Z202 65)⟩,⟨Z1116,(R Z4814 u78 78),Z1116,Z1116⟩,⟨Z1966,(R (R Z5683 u109 109) u120 120),Z1966,Z1966⟩,⟨(R u53 Z2807 53),Z6982,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4093 u79 79),(R (R Z7763 u46 46) u47 47),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z4941 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),Z6184,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u128 Z3083 128),Z7112,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z653,Z4303,Z653,Z653⟩,⟨Z1479,Z5106,Z1479,Z1479⟩,⟨Z2267,Z6725,Z2267,Z2267⟩,⟨Z3424,(R Z7244 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,(R Z7420 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z4725,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),(R Z5396 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2665 u113 113),Z6889,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z250,(R Z3977 u78 78),(R (R Z7601 u46 46) u95 95),Z250⟩,⟨Z1134,(R Z4850 u78 78),Z1134,Z1134⟩,⟨Z2000,(R Z5747 u120 120),Z2000,Z2000⟩,⟨(R Z2857 u120 120),(R Z7013 u47 47),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4119 u79 79),(R Z7820 u47 47),(R Z464 u42 42)⟩,⟨Z1322,(R Z4978 u79 79),Z1322,Z1322⟩,⟨(R u106 Z2169 106),(R Z6316 u95 95),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3211,(R Z7140 u95 95),Z3211,Z3211⟩⟩,⟨⟨Z710,Z4409,Z710,Z710⟩,⟨(R u62 Z1519 62),(R Z5171 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6746,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3498,(R Z7279 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,Z7447,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4751 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),Z5531,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2717 u120 120),Z6920,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z306,(R (R Z4034 u78 78) u120 120),(R Z7654 u95 95),Z306⟩,⟨(R Z1177 u95 95),(R (R Z4882 u78 78) u109 109),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2022,(R (R Z5828 u109 109) u120 120),Z2022,Z2022⟩,⟨(R (R u57 Z2929 57) u61 61),Z7056,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z551 4),Z4187,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1387 91),(R Z5022 u79 79),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2212 u47 47),(R Z6500 u95 95),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3318,Z7177,Z3318,Z3318⟩⟩,⟨⟨(R Z784 u32 32),Z4502,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1644 96),Z5224,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,Z6780,Z2454,Z2454⟩,⟨Z3566,Z7305,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R Z7476 u47 47),(R u68 Z164 68)⟩,⟨Z1088,(R Z4775 u78 78),Z1088,Z1088⟩,⟨Z1928,(R Z5568 u120 120),Z1928,Z1928⟩,⟨(R u117 Z2745 117),(R Z6942 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4060 u79 79),(R (R Z7702 u47 47) u95 95),(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),(R Z4914 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2044,Z6036,Z2044,Z2044⟩,⟨(R u57 Z3011 57),(R Z7073 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4239 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1424 91),(R Z5050 u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2236,(R Z6576 u95 95),Z2236,Z2236⟩,⟨Z3359,(R Z7199 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R Z887 u50 50),(R Z4606 u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1712,Z5278,Z1712,Z1712⟩,⟨Z2495,Z6819,Z2495,Z2495⟩,⟨Z3609,Z7354,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R Z7389 u47 47),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),(R Z4660 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1802,Z5337,Z1802,Z1802⟩,⟨Z2634,(R Z6865 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),Z3881,(R Z7528 u47 47),(R u65 Z212 65)⟩,⟨Z1120,(R Z4819 u78 78),Z1120,Z1120⟩,⟨Z1970,(R Z5698 u120 120),Z1970,Z1970⟩,⟨(R u53 Z2817 53),Z6990,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4101 u79 79),(R (R Z7783 u46 46) u95 95),(R u65 Z418 65)⟩,⟨Z1299,(R Z4947 u79 79),Z1299,Z1299⟩,⟨(R u57 Z2095 57),Z6236,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3095 128),Z7122,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z658,Z4374,Z658,Z658⟩,⟨(R Z1497 u95 95),Z5112,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2271 106),Z6733,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3430,Z7251,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,(R Z7425 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4734 u78 78) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),(R Z5408 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2673,(R Z6898 u47 47),Z2673,Z2673⟩⟩,⟨⟨Z264,(R Z3984 u78 78),(R Z7620 u47 47),Z264⟩,⟨Z1146,(R Z4856 u78 78),Z1146,Z1146⟩,⟨Z2007,(R (R Z5792 u109 109) u120 120),Z2007,Z2007⟩,⟨(R Z2881 u64 64),(R Z7024 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4134,(R Z7830 u47 47),(R Z487 u78 78)⟩,⟨Z1331,(R Z4995 u79 79),Z1331,Z1331⟩,⟨(R u106 Z2177 106),Z6344,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7146,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z717,Z4419,Z717,Z717⟩,⟨(R u96 Z1528 96),(R Z5187 u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u106 Z2385 106),(R Z6761 u47 47),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3505,(R (R Z7287 u46 46) u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3794,Z7451,(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),(R Z4757 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z5539,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z6926,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4040 u78 78),(R Z7670 u47 47),(R Z328 u79 79)⟩,⟨(R Z1181 u95 95),(R Z4888 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2026,(R Z5836 u109 109),Z2026,Z2026⟩,⟨(R u121 Z2940 121),Z7060,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4198,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1391 91),(R Z5028 u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2220,Z6537,Z2220,Z2220⟩,⟨Z3324,Z7183,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z814 1),Z4520,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5231 u120 120),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6784 u95 95),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3582,(R Z7328 u46 46),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,Z7481,(R u68 Z168 68)⟩,⟨Z1099,(R (R Z4780 u78 78) u120 120),Z1099,Z1099⟩,⟨Z1947,Z5578,Z1947,Z1947⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6948,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4077 u79 79),(R Z7720 u47 47),(R u68 Z361 68)⟩,⟨(R Z1231 u120 120),(R Z4921 u79 79),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2052,Z6077,Z2052,Z2052⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7079 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z602,Z4251,Z602,Z602⟩,⟨(R u91 Z1430 91),Z5057,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2240,(R (R Z6588 u46 46) u95 95),Z2240,Z2240⟩,⟨Z3382,(R Z7212 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u114 Z897 114),(R Z4622 u109 109),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1744 114),(R Z5289 u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u128 Z2499 128),(R Z6826 u47 47),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3633,(R Z7359 u47 47),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R (R Z7367 u47 47) u95 95),(R u1 Z8 1)⟩,⟨Z917,(R (R Z4634 u109 109) u120 120),Z917,Z917⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z5303 u120 120),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6839 u95 95),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3861,(R Z7503 u95 95),(R u68 Z173 68)⟩,⟨Z1105,(R Z4788 u78 78),Z1105,Z1105⟩,⟨Z1957,Z5660,Z1957,Z1957⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6965,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4086 u79 79),(R Z7736 u95 95),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4930 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2061,Z6145,Z2061,Z2061⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7089,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z620,(R Z4283 u109 109),Z620,Z620⟩,⟨Z1449,Z5072,Z1449,Z1449⟩,⟨Z2249,(R Z6664 u47 47),Z2249,Z2249⟩,⟨Z3390,(R Z7229 u95 95),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,Z7400,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z4672,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z5366,Z1814,Z1814⟩,⟨Z2646,(R Z6875 u47 47),Z2646,Z2646⟩⟩,⟨⟨Z225,(R Z3898 u79 79),(R Z7549 u47 47),Z225⟩,⟨Z1125,(R Z4838 u78 78),Z1125,Z1125⟩,⟨Z1975,(R Z5721 u120 120),Z1975,Z1975⟩,⟨(R u53 Z2822 53),(R Z7001 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4108 u79 79) u120 120),(R (R Z7794 u47 47) u95 95),(R u65 Z428 65)⟩,⟨Z1310,(R Z4968 u79 79),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6272,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7129,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z669,(R Z4391 u109 109),Z669,Z669⟩,⟨Z1506,(R Z5144 u120 120),Z1506,Z1506⟩,⟨(R u106 Z2280 106),Z6738,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3469,(R (R Z7261 u46 46) u95 95),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3756,(R Z7435 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4742 u78 78) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),Z5521,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2692 u50 50),(R Z6908 u95 95),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4017 u78 78) u109 109),(R Z7639 u46 46),(R Z279 u78 78)⟩,⟨Z1156,(R (R Z4872 u78 78) u120 120),Z1156,Z1156⟩,⟨Z2012,Z5808,Z2012,Z2012⟩,⟨(R u57 Z2918 57),Z7042,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4158 u109 109),(R (R Z7843 u46 46) u47 47),(R Z518 u27 27)⟩,⟨(R Z1340 u122 122),(R (R Z5004 u79 79) u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6440 u47 47),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u128 Z3245 128),(R Z7160 u47 47),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z762,Z4487,Z762,Z762⟩,⟨Z1568,Z5197,Z1568,Z1568⟩,⟨Z2444,Z6769,Z2444,Z2444⟩,⟨Z3536,Z7296,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3806,(R Z7459 u95 95),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R (R Z4764 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z5558,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6933,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z334,(R Z4050 u79 79),(R (R Z7682 u46 46) u47 47),Z334⟩,⟨Z1192,(R (R Z4900 u78 78) u120 120),Z1192,Z1192⟩,⟨Z2032,(R Z5865 u120 120),Z2032,Z2032⟩,⟨(R u57 Z2950 57),(R Z7065 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4222 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1410,(R (R Z5035 u79 79) u109 109),Z1410,Z1410⟩,⟨Z2226,Z6552,Z2226,Z2226⟩,⟨Z3337,Z7191,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z4541,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5255,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2488 128),(R Z6790 u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3591,(R Z7339 u46 46),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R Z7379 u46 46),(R u1 Z12 1)⟩,⟨(R Z943 u27 27),(R Z4638 u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1776,Z5311,Z1776,Z1776⟩,⟨(R u114 Z2605 114),(R Z6845 u47 47),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,Z7512,(R u1 Z180 1)⟩,⟨Z1113,(R (R Z4795 u78 78) u120 120),Z1113,Z1113⟩,⟨Z1963,(R Z5676 u120 120),Z1963,Z1963⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z6973 u95 95),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4090 u79 79) u109 109),(R Z7756 u47 47),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4936 u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2077 u120 120),Z6164,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3073 u64 64),Z7107,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4298 u120 120),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1471 u61 61),(R Z5084 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2261,Z6715,Z2261,Z2261⟩,⟨Z3418,Z7238,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7408 u47 47),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4705,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z5387,Z1818,Z1818⟩,⟨Z2659,Z6885,Z2659,Z2659⟩⟩,⟨⟨Z243,(R (R Z3974 u78 78) u79 79),(R Z7574 u46 46),Z243⟩,⟨Z1129,(R (R Z4845 u78 78) u120 120),Z1129,Z1129⟩,⟨Z1981,(R Z5734 u120 120),Z1981,Z1981⟩,⟨(R u117 Z2846 117),(R (R Z7005 u46 46) u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,(R Z4112 u79 79),Z7806,Z440⟩,⟨Z1317,(R Z4974 u79 79),Z1317,Z1317⟩,⟨(R u106 Z2164 106),Z6304,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7134 u47 47),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z706,(R Z4405 u120 120),Z706,Z706⟩,⟨(R u62 Z1510 62),Z5162,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2293,Z6743,Z2293,Z2293⟩,⟨Z3489,(R Z7269 u47 47),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3762,(R Z7441 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4747 u78 78) u79 79) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z5527,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2700,(R Z6914 u47 47),Z2700,Z2700⟩⟩,⟨⟨Z302,(R Z4021 u78 78),Z7647,Z302⟩,⟨Z1167,(R (R Z4878 u78 78) u109 109),Z1167,Z1167⟩,⟨Z2018,(R (R Z5819 u109 109) u120 120),Z2018,Z2018⟩,⟨(R u57 Z2926 57),(R Z7050 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4175 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1376 91),(R Z5009 u79 79),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2193,(R Z6484 u47 47),Z2193,Z2193⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7168 u46 46),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4498 u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1575 u27 27) u32 32),Z5205,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6775 u46 46),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3547,Z7302,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,(R Z7471 u47 47),(R u68 Z161 68)⟩,⟨Z1079,(R Z4770 u78 78),Z1079,Z1079⟩,⟨(R u117 Z1913 117),(R Z5563 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),(R Z6937 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4056 u79 79),(R Z7694 u47 47),(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),(R Z4910 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2039,Z5992,Z2039,Z2039⟩,⟨(R u57 Z3001 57),Z7070,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4228,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5041 u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2233,(R Z6560 u47 47),Z2233,Z2233⟩,⟨Z3353,Z7196,Z3353,Z3353⟩⟩,⟨⟨Z864,Z4601,Z864,Z864⟩,⟨(R u65 Z1698 65),Z5265,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2492 128),(R Z6803 u47 47),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3603,(R Z7349 u46 46),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R Z7385 u47 47),(R u1 Z16 1)⟩,⟨(R u91 Z954 91),Z4653,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1789,Z5333,Z1789,Z1789⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z6853 u47 47) u95 95),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R Z7522 u95 95),(R u65 Z206 65)⟩,⟨Z1117,(R Z4815 u78 78),Z1117,Z1117⟩,⟨Z1967,(R Z5684 u109 109),Z1967,Z1967⟩,⟨(R u53 Z2808 53),(R Z6983 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4094 u79 79),(R Z7766 u47 47),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z4943 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),Z6193,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u128 Z3084 128),(R Z7114 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z654,Z4304,Z654,Z654⟩,⟨Z1481,Z5108,Z1481,Z1481⟩,⟨(R Z2268 u42 42),(R Z6727 u46 46),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3425,(R Z7245 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,Z7421,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z4726,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),(R Z5399 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,(R Z6892 u95 95),Z2666,Z2666⟩⟩,⟨⟨Z251,(R Z3978 u78 78),(R (R Z7602 u47 47) u95 95),Z251⟩,⟨Z1135,(R (R Z4851 u78 78) u109 109),Z1135,Z1135⟩,⟨(R Z2001 u47 47),(R Z5749 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2871,(R Z7018 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u106 Z470 106),(R Z4120 u79 79),(R Z7823 u46 46),(R u106 Z470 106)⟩,⟨Z1325,(R Z4991 u79 79),Z1325,Z1325⟩,⟨(R u106 Z2171 106),Z6328,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3229,(R (R Z7141 u46 46) u95 95),Z3229,Z3229⟩⟩,⟨⟨Z711,Z4410,Z711,Z711⟩,⟨(R u62 Z1520 62),(R Z5174 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6749,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3500,(R Z7280 u47 47),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3787,Z7448,(R u4 Z144 4)⟩,⟨(R u53 Z1043 53),(R Z4752 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),Z5535,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),Z6921,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z311,(R (R Z4035 u78 78) u120 120),(R (R Z7656 u46 46) u95 95),Z311⟩,⟨Z1178,(R Z4884 u78 78),Z1178,Z1178⟩,⟨Z2023,(R Z5831 u109 109),Z2023,Z2023⟩,⟨(R u121 Z2935 121),Z7057,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4190,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5024 u79 79),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R Z2215 u47 47),(R Z6524 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3319,Z7178,Z3319,Z3319⟩⟩,⟨⟨(R u96 Z803 96),Z4509,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5226,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2472,Z6781,Z2472,Z2472⟩,⟨Z3568,Z7310,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3831,Z7477,(R u68 Z165 68)⟩,⟨Z1090,(R (R Z4776 u78 78) u109 109),Z1090,Z1090⟩,⟨Z1931,Z5569,Z1931,Z1931⟩,⟨(R u117 Z2749 117),(R Z6943 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4067 u79 79),(R Z7703 u95 95),(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),(R (R Z4917 u79 79) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2046,Z6040,Z2046,Z2046⟩,⟨(R u57 Z3013 57),Z7076,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4241,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5051 u79 79) u120 120),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2237,(R Z6577 u95 95),Z2237,Z2237⟩,⟨Z3373,Z7200,Z3373,Z3373⟩⟩,⟨⟨(R Z888 u50 50),Z4609,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1734 u42 42),Z5282,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u128 Z2496 128),(R Z6820 u95 95),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3613,Z7356,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R (R Z7392 u46 46) u47 47),(R u65 Z22 65)⟩,⟨Z966,Z4662,Z966,Z966⟩,⟨Z1803,Z5339,Z1803,Z1803⟩,⟨Z2635,(R Z6866 u47 47),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3882,(R Z7533 u95 95),(R u65 Z213 65)⟩,⟨Z1121,(R Z4821 u78 78),Z1121,Z1121⟩,⟨Z1971,Z5701,Z1971,Z1971⟩,⟨(R u53 Z2818 53),(R Z6992 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4103 u79 79),(R (R Z7784 u47 47) u95 95),(R u65 Z421 65)⟩,⟨Z1300,(R (R Z4948 u79 79) u120 120),Z1300,Z1300⟩,⟨(R u57 Z2100 57),Z6248,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z3096 128),Z7123,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z660,Z4378,Z660,Z660⟩,⟨Z1498,Z5114,Z1498,Z1498⟩,⟨(R u106 Z2272 106),Z6734,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3441,(R Z7253 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,Z7428,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4735 u78 78) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5409,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2674,Z6901,Z2674,Z2674⟩⟩,⟨⟨Z270,(R Z3994 u78 78),(R Z7624 u47 47),Z270⟩,⟨Z1151,(R Z4858 u78 78),Z1151,Z1151⟩,⟨Z2008,(R Z5793 u109 109),Z2008,Z2008⟩,⟨(R Z2883 u64 64),(R Z7027 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,Z4142,(R Z7833 u46 46),Z493⟩,⟨(R Z1336 u122 122),(R (R Z4998 u79 79) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2180 106),Z6361,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7149 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z719,Z4470,Z719,Z719⟩,⟨Z1531,(R Z5189 u120 120),Z1531,Z1531⟩,⟨(R (R (R Z2398 u78 78) u109 109) u126 126),Z6764,(R (R (R Z2398 u78 78) u109 109) u126 126),(R (R (R Z2398 u78 78) u109 109) u126 126)⟩,⟨Z3506,(R Z7290 u47 47),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3799,(R Z7455 u95 95),(R u4 Z149 4)⟩,⟨(R u117 Z1059 117),(R Z4759 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z5552,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z6927,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4045 u78 78),(R Z7674 u46 46),(R Z329 u79 79)⟩,⟨Z1182,(R (R Z4894 u78 78) u120 120),Z1182,Z1182⟩,⟨Z2027,(R Z5843 u120 120),Z2027,Z2027⟩,⟨(R u121 Z2941 121),Z7061,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4200,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5029 u79 79) u109 109),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2221,Z6540,Z2221,Z2221⟩,⟨Z3325,(R Z7184 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z825 1),Z4526,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5232,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2481,Z6785,Z2481,Z2481⟩,⟨Z3583,(R Z7329 u47 47),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R (R Z7483 u46 46) u47 47),(R u68 Z169 68)⟩,⟨Z1100,(R Z4781 u78 78),Z1100,Z1100⟩,⟨(R Z1948 u46 46),Z5580,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2753,Z6953,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),(R Z4078 u79 79),(R Z7723 u46 46),(R u68 Z365 68)⟩,⟨Z1235,(R Z4923 u79 79),Z1235,Z1235⟩,⟨Z2055,(R Z6088 u46 46),Z2055,Z2055⟩,⟨(R u121 Z3036 121),Z7080,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z603,Z4266,Z603,Z603⟩,⟨(R u96 Z1433 96),Z5059,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2241,(R (R Z6592 u47 47) u95 95),Z2241,Z2241⟩,⟨Z3384,Z7213,Z3384,Z3384⟩⟩,⟨⟨(R u114 Z899 114),(R Z4623 u109 109),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z5291 u109 109),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u128 Z2500 128),Z6829,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3637,Z7360,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R Z7368 u95 95),(R u1 Z9 1)⟩,⟨(R Z938 u27 27),(R (R Z4635 u109 109) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1765,Z5304,Z1765,Z1765⟩,⟨(R u114 Z2598 114),Z6842,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3866,Z7506,(R u68 Z174 68)⟩,⟨Z1107,(R Z4790 u78 78),Z1107,Z1107⟩,⟨Z1959,Z5662,Z1959,Z1959⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6967 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4087 u79 79),(R (R Z7737 u46 46) u95 95),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R Z4932 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2065,Z6148,Z2065,Z2065⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7091 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4286,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1450,Z5074,Z1450,Z1450⟩,⟨Z2250,(R Z6680 u47 47),Z2250,Z2250⟩,⟨Z3412,Z7232,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z7401,(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z4693 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,(R Z5369 u120 120),Z1815,Z1815⟩,⟨Z2647,(R (R Z6878 u46 46) u47 47),Z2647,Z2647⟩⟩,⟨⟨Z228,Z3911,(R Z7553 u46 46),Z228⟩,⟨Z1126,(R Z4840 u78 78),Z1126,Z1126⟩,⟨Z1976,Z5722,Z1976,Z1976⟩,⟨(R u117 Z2843 117),(R Z7002 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4109 u79 79),(R Z7800 u47 47),(R u65 Z430 65)⟩,⟨Z1311,(R Z4970 u79 79),Z1311,Z1311⟩,⟨(R u121 Z2123 121),(R Z6280 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7131,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4392 u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1507 62),Z5145,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u106 Z2281 106),(R Z6739 u95 95),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3470,(R (R Z7262 u47 47) u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3758,Z7438,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R (R Z4743 u78 78) u79 79) u109 109),Z1023,Z1023⟩,⟨(R u68 Z1853 68),Z5523,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 Z2694 114),Z6911,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4018 u78 78) u109 109),(R Z7640 u47 47),(R Z280 u78 78)⟩,⟨Z1158,(R Z4873 u78 78),Z1158,Z1158⟩,⟨Z2013,(R Z5811 u120 120),Z2013,Z2013⟩,⟨(R u57 Z2920 57),Z7043,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4169,(R (R Z7849 u46 46) u47 47),(R u91 Z522 91)⟩,⟨(R u91 Z1369 91),(R Z5005 u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6453,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R Z3263 u95 95),(R Z7163 u46 46),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z767,Z4488,Z767,Z767⟩,⟨Z1569,(R Z5200 u109 109),Z1569,Z1569⟩,⟨(R Z2448 u109 109),(R Z6770 u95 95),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3540,Z7297,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3809,(R Z7464 u46 46),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R Z4765 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R Z5559 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z6934,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4051 u79 79),(R Z7688 u95 95),(R u4 Z335 4)⟩,⟨Z1195,(R Z4902 u78 78),Z1195,Z1195⟩,⟨Z2033,(R Z5870 u120 120),Z2033,Z2033⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7066,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u68 Z577 68),Z4225,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5037 u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2228,(R Z6553 u46 46),Z2228,Z2228⟩,⟨Z3341,Z7192,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),Z4550,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),(R Z5260 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z6791,Z2489,Z2489⟩,⟨Z3593,(R Z7340 u47 47),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3671,(R Z7380 u47 47),(R u1 Z13 1)⟩,⟨(R u91 Z948 91),(R Z4645 u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1782,Z5329,Z1782,Z1782⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z6846,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3875,Z7516,(R u1 Z186 1)⟩,⟨Z1114,(R Z4796 u78 78),Z1114,Z1114⟩,⟨Z1964,Z5677,Z1964,Z1964⟩,⟨(R u117 Z2789 117),(R Z6978 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,(R (R Z4091 u79 79) u109 109),(R Z7759 u46 46),Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4938 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2078,Z6172,Z2078,Z2078⟩,⟨(R Z3074 u64 64),Z7108,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4301,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1472 u61 61),Z5085,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2264 u42 42),Z6716,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3420,(R Z7239 u95 95),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z7411,(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z4718 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),(R (R Z5393 u109 109) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2660 u113 113),Z6886,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z248,(R (R Z3975 u78 78) u79 79),(R Z7575 u47 47),Z248⟩,⟨Z1130,(R Z4846 u78 78),Z1130,Z1130⟩,⟨Z1984,Z5735,Z1984,Z1984⟩,⟨(R u117 Z2847 117),(R (R Z7006 u47 47) u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z461,(R Z4117 u79 79),Z7810,Z461⟩,⟨Z1319,(R (R Z4975 u79 79) u120 120),Z1319,Z1319⟩,⟨(R u106 Z2166 106),Z6309,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7135,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z707,(R Z4406 u120 120),Z707,Z707⟩,⟨Z1517,(R (R Z5168 u109 109) u120 120),Z1517,Z1517⟩,⟨Z2313,(R Z6744 u46 46),Z2313,Z2313⟩,⟨Z3491,Z7272,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,Z7442,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z4748 u78 78) u79 79),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1860 68),(R Z5528 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 Z2706 114),Z6915,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z303,(R Z4022 u78 78),(R Z7648 u46 46),Z303⟩,⟨Z1174,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1174,Z1174⟩,⟨Z2020,(R Z5820 u109 109),Z2020,Z2020⟩,⟨(R u57 Z2927 57),Z7053,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,Z4177,Z546,Z546⟩,⟨(R u91 Z1377 91),(R Z5011 u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2198,Z6493,Z2198,Z2198⟩,⟨(R u128 (R (R Z3311 u120 120) u126 126) 128),Z7173,(R u128 (R (R Z3311 u120 120) u126 126) 128),(R u128 (R (R Z3311 u120 120) u126 126) 128)⟩⟩,⟨⟨Z780,(R Z4499 u120 120),Z780,Z780⟩,⟨(R (R Z1576 u27 27) u32 32),Z5207,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R Z2452 u79 79),(R Z6776 u47 47),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3548,(R Z7303 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,Z7474,(R u68 Z162 68)⟩,⟨Z1084,(R Z4772 u78 78),Z1084,Z1084⟩,⟨(R Z1919 u109 109),(R Z5565 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2743 117),Z6940,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4058 u79 79),(R Z7699 u95 95),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),(R Z4912 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2040,(R Z6016 u46 46),Z2040,Z2040⟩,⟨(R u57 Z3002 57),Z7071,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4233,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),(R (R Z5047 u79 79) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2234,Z6561,Z2234,Z2234⟩,⟨Z3355,Z7197,Z3355,Z3355⟩⟩,⟨⟨Z875,Z4602,Z875,Z875⟩,⟨(R u65 Z1700 65),Z5267,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6804,Z2493,Z2493⟩,⟨Z3606,(R Z7350 u47 47),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3679,Z7386,(R u1 Z18 1)⟩,⟨Z956,Z4656,Z956,Z956⟩,⟨Z1790,Z5335,Z1790,Z1790⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z6854 u95 95),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z207 65),Z3879,Z7525,(R u65 Z207 65)⟩,⟨Z1118,(R Z4817 u78 78),Z1118,Z1118⟩,⟨Z1968,(R Z5686 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2809 53),Z6986,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4095 u79 79),(R (R Z7773 u47 47) u95 95),(R u1 Z404 1)⟩,⟨Z1288,(R (R Z4944 u79 79) u109 109),Z1288,Z1288⟩,⟨(R Z2082 u120 120),(R Z6220 u46 46),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u128 Z3085 128),(R Z7115 u47 47),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z655,Z4310,Z655,Z655⟩,⟨(R Z1495 u95 95),Z5110,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2269 106),(R Z6728 u47 47),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3427,Z7246,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3730,Z7423,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z4727,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z5400,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,Z6895,Z2671,Z2671⟩⟩,⟨⟨Z254,(R Z3979 u78 78),(R Z7609 u47 47),Z254⟩,⟨Z1137,(R Z4852 u78 78),Z1137,Z1137⟩,⟨(R Z2003 u47 47),Z5751,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2878,(R Z7019 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u106 Z476 106),Z4122,(R Z7824 u47 47),(R u106 Z476 106)⟩,⟨Z1326,(R Z4993 u79 79),Z1326,Z1326⟩,⟨(R u106 Z2173 106),(R Z6336 u46 46),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7142 u47 47) u95 95),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z713,Z4417,Z713,Z713⟩,⟨(R Z1521 u32 32),Z5175,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6754,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,(R Z7283 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,(R Z7449 u46 46),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R Z4754 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z5537,Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6922,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z317,(R Z4037 u78 78),(R (R Z7657 u47 47) u95 95),Z317⟩,⟨(R Z1179 u95 95),(R (R Z4885 u78 78) u120 120),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2024,(R (R Z5832 u109 109) u120 120),Z2024,Z2024⟩,⟨(R u121 Z2937 121),Z7058,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4192,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z5025 u79 79) u120 120),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2216,(R Z6533 u95 95),Z2216,Z2216⟩,⟨Z3321,(R Z7179 u95 95),Z3321,Z3321⟩⟩,⟨⟨(R u96 Z804 96),Z4510,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1646 96),(R Z5227 u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6782,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3570,(R Z7316 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3832,(R Z7479 u46 46),(R u68 Z166 68)⟩,⟨Z1093,(R Z4777 u78 78),Z1093,Z1093⟩,⟨Z1937,Z5571,Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z6944,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4068 u79 79),(R Z7715 u47 47),(R u4 Z352 4)⟩,⟨(R u96 Z1219 96),(R Z4918 u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2047,Z6044,Z2047,Z2047⟩,⟨(R u121 Z3027 121),Z7077,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4242,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5053 u79 79) u120 120),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2238,(R Z6580 u95 95),Z2238,Z2238⟩,⟨Z3375,Z7204,Z3375,Z3375⟩⟩,⟨⟨Z892,Z4610,Z892,Z892⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z5285 u109 109),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u128 Z2497 128),Z6823,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3620,Z7357,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7393 u46 46),(R u65 Z23 65)⟩,⟨Z970,Z4664,Z970,Z970⟩,⟨Z1805,Z5352,Z1805,Z1805⟩,⟨Z2639,(R Z6870 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),Z3883,(R Z7534 u95 95),(R u65 Z214 65)⟩,⟨Z1122,(R (R Z4822 u78 78) u120 120),Z1122,Z1122⟩,⟨Z1972,(R Z5702 u120 120),Z1972,Z1972⟩,⟨(R u53 Z2819 53),Z6995,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4104 u79 79),(R (R Z7787 u46 46) u95 95),(R u65 Z422 65)⟩,⟨Z1302,(R Z4949 u79 79),Z1302,Z1302⟩,⟨(R u57 Z2102 57),Z6253,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z3097 128),(R Z7124 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z663,Z4386,Z663,Z663⟩,⟨(R Z1499 u95 95),Z5129,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2275,Z6735,Z2275,Z2275⟩,⟨Z3446,(R Z7254 u47 47),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,(R Z7430 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4737 u78 78) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),(R Z5412 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,Z6902,Z2683,Z2683⟩⟩,⟨⟨(R Z275 u78 78),(R Z4002 u78 78),(R Z7630 u47 47),(R Z275 u78 78)⟩,⟨Z1152,(R (R Z4868 u78 78) u109 109),Z1152,Z1152⟩,⟨Z2009,(R Z5795 u109 109),Z2009,Z2009⟩,⟨(R u57 Z2914 57),(R Z7028 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4143,(R Z7834 u47 47),(R Z514 u27 27)⟩,⟨(R Z1337 u122 122),(R Z4999 u79 79),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6377,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7154 u46 46),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z722,Z4478,Z722,Z722⟩,⟨(R u96 Z1537 96),Z5191,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2432,Z6766,Z2432,Z2432⟩,⟨Z3527,Z7293,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3800,(R Z7456 u95 95),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R (R Z4760 u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),Z5554,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),(R Z6928 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z330,(R Z4046 u78 78),(R Z7675 u47 47),Z330⟩,⟨Z1185,(R Z4895 u78 78),Z1185,Z1185⟩,⟨Z2028,(R Z5847 u120 120),Z2028,Z2028⟩,⟨(R u121 Z2944 121),Z7062,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4206,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5031 u79 79) u109 109),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2222,Z6541,Z2222,Z2222⟩,⟨Z3331,(R Z7185 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),Z4533,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5234,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2483 128),Z6787,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3585,Z7333,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,(R Z7484 u46 46),(R u68 Z170 68)⟩,⟨Z1101,(R Z4783 u78 78),Z1101,Z1101⟩,⟨(R Z1949 u46 46),(R Z5581 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6956 u47 47),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4079 u79 79),(R Z7724 u47 47),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R Z4926 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,(R Z6092 u47 47),Z2056,Z2056⟩,⟨(R u121 Z3037 121),Z7083,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z609,Z4270,Z609,Z609⟩,⟨Z1435,(R Z5065 u109 109),Z1435,Z1435⟩,⟨Z2242,(R Z6593 u95 95),Z2242,Z2242⟩,⟨Z3385,(R Z7224 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u114 Z903 114),(R Z4624 u109 109),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u106 Z1749 106),Z5293,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2502,(R Z6835 u46 46),Z2502,Z2502⟩,⟨Z3639,(R Z7364 u95 95),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32910 ok32910)
