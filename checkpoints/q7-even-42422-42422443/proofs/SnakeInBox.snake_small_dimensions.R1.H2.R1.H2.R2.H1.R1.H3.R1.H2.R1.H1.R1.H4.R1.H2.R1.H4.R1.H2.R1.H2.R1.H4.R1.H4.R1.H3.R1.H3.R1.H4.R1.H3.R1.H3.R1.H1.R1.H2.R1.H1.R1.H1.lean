import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s38666 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195197) (lf 7305766415188206534670) (lf 90117)) (node (lf 88255274414891845003001860) (lf 116557292945492) (lf 972867685640241188) (lf 88255274414891845003001860)) (node (lf 139650796044470) (lf 16643981390) (lf 139650796044470) (lf 139650796044470)) (node (lf 1941707) (lf 1022418281489170468) (lf 1941707) (lf 1941707))) (node (node (lf 2885787659) (lf 3359083) (lf 7969822183543728963604) (lf 2885787659)) (node (lf 90673421238059478307602444) (lf 11543543852) (lf 7969930291925018607676) (lf 90673421238059478307602444)) (node (lf 100344827939107644646129676) (lf 1135023662652096590) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 679987) (lf 103360737542204) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 1144008872278605868) (lf 7305757412386998288406) (lf 1812127763)) (node (lf 33538930286613) (lf 1080983764853276718) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974708232082422267924) (lf 1022395190134030348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16711884985) (lf 8191029985643268849676) (lf 16711884985) (lf 16711884985))) (node (node (lf 12550627467) (lf 13690830853) (lf 999883785980575770) (lf 12550627467)) (node (lf 101717107974313) (lf 131953610063926) (lf 101717107974313) (lf 101717107974313)) (node (lf 69825364451415) (lf 1022421578950361108) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 6789077437138304417806) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3490125) (lf 999877188910809102) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 131950455947350) (lf 972868785151868966) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 16912449622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584194605) (lf 1130507971215212582) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 936830092528189460) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 9150539918246993887276) (lf 8191291221909447508030) (lf 8707709976289488486540)) (node (lf 52232238784527) (lf 1135043453861691470) (lf 52232238784527) (lf 52232238784527)) (node (lf 1728691) (lf 1022431477776384068) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840614172431630340) (lf 131950321729582) (lf 7969885235038023893014) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 112162266251316) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 1130511268005314572) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389369917) (lf 6789140486433576091660) (lf 8389369917) (lf 8389369917))) (node (node (lf 846764701211852940) (lf 14630838362) (lf 792721501521838112) (lf 846764701211852940)) (node (lf 34638576115755) (lf 9298276005921082507318) (lf 34638576115755) (lf 34638576115755)) (node (lf 122060287901856) (lf 1022418280549646358) (lf 122060287901856) (lf 122060287901856)) (node (lf 3522847) (lf 7674539167076483022862) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3359063) (lf 7969687075554907602964) (lf 1105927)) (node (lf 11342766245) (lf 1080990363332509798) (lf 972874282710007856) (lf 11342766245)) (node (lf 126457193447558) (lf 139653412798566) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523751535) (lf 1130512369932877872) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 6936696430122569564182) (lf 81605370723237347941498886)) (node (lf 62125695672337) (lf 12214255662) (lf 999917870841036888) (lf 62125695672337)) (node (lf 12396716465226540220432) (lf 9372081013107238862932) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980549845) (lf 1022439175163199568) (lf 16980549845) (lf 16980549845))) (node (node (lf 100065759912070) (lf 98964972683316) (lf 720660608948895770) (lf 100065759912070)) (node (lf 93696104730989123407855654) (lf 1135006070466002996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048106303450790821912) (lf 792711606386950158) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1148555360443678942) (lf 828739303424589836) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1812127759) (lf 16912523388) (lf 7969849211738563002400) (lf 1812127759)) (node (lf 1548349) (lf 1080966172667134010) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 1130491477735243802) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391789) (lf 6936714440123032567822) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598057) (lf 3490139) (lf 7674584206371291693076) (lf 598057)) (node (lf 3959775267) (lf 7527082324569524437036) (lf 8191291218610912624696) (lf 3959775267)) (node (lf 14698504387) (lf 9150539935839179931724) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 1022435875017654328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956877) (lf 11543814188) (lf 6936768487716607623190) (lf 9731956877)) (node (lf 3691405347) (lf 16643981358) (lf 3691405347) (lf 3691405347)) (node (lf 14295916739) (lf 9298239996915272777818) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 5903624713299868942348) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877015) (lf 100064618528822) (lf 846761398515499034) (lf 14563877015)) (node (lf 7010591510958326464662) (lf 9298194940028278063156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 124804099964942) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 5534689832924518449166) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 1035940073541779532) (lf 7231871364596804927524) (lf 1319065)) (node (lf 34638576148527) (lf 13690847308) (lf 34638576148527) (lf 34638576148527)) (node (lf 136355549855912) (lf 1130506871300915232) (lf 136355549855912) (lf 136355549855912)) (node (lf 3408183) (lf 7674638246268285353998) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 8191210130727875624974) (lf 155659)) (node (lf 6641602578041397330052) (lf 1035944471454072916) (lf 792724800056721446) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 119860995244116) (lf 14161584323) (lf 14161584323)) (node (lf 1958091) (lf 1130507971080994852) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 3506539) (lf 7231970434992514236436) (lf 10403029131)) (node (lf 103915460059277) (lf 138550008840236) (lf 8191327249606954909756) (lf 103915460059277)) (node (lf 130306155323589) (lf 136347495612494) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 1022439173821022268) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1089582) (lf 8191201127926667378710) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 1135043453861691438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530389) (lf 1022401787203895308) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040507) (lf 693631314603229196) (lf 1040507) (lf 1040507))) (node (node (lf 120409073868939) (lf 638981) (lf 7674584212968361459744) (lf 120409073868939)) (node (lf 136901614297241) (lf 8486421108292781178934) (lf 136901614297241) (lf 136901614297241)) (node (lf 8523604059) (lf 1022431474555158548) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 7305586271203111387150) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3457359) (lf 6789077440436839301140) (lf 1335443)) (node (lf 819747502366670982) (lf 119855827943514) (lf 828759094633889840) (lf 819747502366670982)) (node (lf 116561454579844) (lf 131956025983066) (lf 116561454579844) (lf 116561454579844)) (node (lf 8389501005) (lf 1022431475763118118) (lf 8389501005) (lf 8389501005))) (node (node (lf 11610988683) (lf 3473785) (lf 6493947550754970746902) (lf 11610988683)) (node (lf 26941189316623) (lf 1144008871808516140) (lf 891820484533469252) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 1080980466318360660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121131109) (lf 107760394666052) (lf 8121131109) (lf 8121131109))) (node (node (lf 14295408787) (lf 139646903238702) (lf 8191291199919214952470) (lf 14295408787)) (node (lf 6936804533563976614036) (lf 119858847760436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1022435872064864268) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105000128700) (lf 738667310877016076) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 103364428988556) (lf 1106020) (lf 7231952427191074488352) (lf 103364428988556)) (node (lf 94905178115550791936065562) (lf 116560715481146) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14497218720) (lf 855766399216762902) (lf 14497218720) (lf 14497218720)) (node (lf 3277089) (lf 6125039686479826386958) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3490135) (lf 6493974571253223391252) (lf 581639)) (node (lf 11879653541) (lf 1144040758115811430) (lf 8191201146618365050936) (lf 11879653541)) (node (lf 5973286983) (lf 138555109113976) (lf 5973286983) (lf 5973286983)) (node (lf 7449927759) (lf 96763667775536) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597698182) (lf 3539327) (lf 7674566193072293806102) (lf 9597698182)) (node (lf 132503030833321) (lf 12482723886) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432081) (lf 1144034160575987798) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 124809468690524) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 1035926879268028468) (lf 7010555466210603302938) (lf 2214797335)) (node (lf 101717107957927) (lf 954862083760619572) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368537) (lf 846754801915494414) (lf 14564368537) (lf 14564368537)) (node (lf 9408965512754617893054) (lf 7969840193544191967244) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375563279) (lf 17046741118) (lf 7674728328156437577760) (lf 6375563279)) (node (lf 68723570810925) (lf 8043735281518988918842) (lf 68723570810925) (lf 68723570810925)) (node (lf 13208400242012121219110) (lf 1022424877887946778) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408175) (lf 6789149494732342476814) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253511) (lf 3318163) (lf 7674593213570546450452) (lf 1253511)) (node (lf 11611234443) (lf 8043591158634331406380) (lf 7231979464182001549372) (lf 11611234443)) (node (lf 51132458688581) (lf 9150566957436944203852) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177905) (lf 855787289937690684) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805715085) (lf 918828891043889196) (lf 792716003963699222) (lf 10805715085)) (node (lf 12550840499) (lf 1135019264605519918) (lf 12550840499) (lf 12550840499)) (node (lf 981901281160872082) (lf 9372081016405773746266) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458905) (lf 1144014369970962486) (lf 7674701303260138422298) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 837769592020877366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 1022399588717477908) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3514795) (lf 6789068429939049660430) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 116557292929102) (lf 7010555471708161441828) (lf 11208532131)) (node (lf 69823216705583) (lf 13691027532) (lf 69823216705583) (lf 69823216705583)) (node (lf 893003) (lf 1130511269347491872) (lf 893003) (lf 893003)) (node (lf 3522871) (lf 7010591488410552565774) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 882783598464761870) (lf 77978150488493595035746308)) (node (lf 810742502202318980) (lf 1135023663256404052) (lf 7674692302657953431590) (lf 810742502202318980)) (node (lf 8338874188302428700867) (lf 136353669906516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056395) (lf 1022431475628900388) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3441009) (lf 7231979442191768993812) (lf 11476787339)) (node (lf 103915728511117) (lf 918828887755554860) (lf 7969876249829001691198) (lf 103915728511117)) (node (lf 1062963875027697860) (lf 1080983764853276750) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023651) (lf 1130517868430622782) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 116557158711342) (lf 7969849206241004863510) (lf 12013723795)) (node (lf 101716973740197) (lf 8043600170231632674868) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 1022408384273760268) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089211) (lf 6789122472035066576908) (lf 2089211) (lf 2089211))) (node (node (lf 12684894363) (lf 14228168788) (lf 7231871362397781671968) (lf 12684894363)) (node (lf 1116994424628740264) (lf 1135007169977630774) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8523604047) (lf 1022405086409916438) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 8191029986742780477454) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3244369) (lf 7674521155976508391444) (lf 106501)) (node (lf 1035927981061849222) (lf 1135026961791287386) (lf 8191201142220318539824) (lf 1035927981061849222)) (node (lf 47834058006599) (lf 15435874404) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177933) (lf 1130525563401519142) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758505101) (lf 3391869) (lf 7231817313704694988822) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 12080021550) (lf 8191291225207982391364) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 9150566961834990714964) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 1130517868967493702) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295670933) (lf 12080685108) (lf 6493974574551758274586) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 136351522422836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 675618016075104270) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523735103) (lf 7231916387398939181068) (lf 8523735103) (lf 8523735103))) (node (node (lf 4228128795) (lf 16107044869) (lf 8191183119025716002848) (lf 4228128795)) (node (lf 103916399648923) (lf 126456320278586) (lf 103916399648923) (lf 103916399648923)) (node (lf 811075) (lf 1130512368188047382) (lf 811075) (lf 811075)) (node (lf 3195173) (lf 7010483402019495477262) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3227993) (lf 7231844334202947633172) (lf 1630343)) (node (lf 1450153) (lf 1144046255673950320) (lf 7674728341350577111096) (lf 1450153)) (node (lf 1663051) (lf 1080976068271784012) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 846777891659677752) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 3309953) (lf 6789140491931134230550) (lf 3288473615)) (node (lf 1080961228892078224) (lf 13690830894) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728595) (lf 1135039055815114838) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 6493893502061884063756) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410069) (lf 1144013269854748677) (lf 6936804518712649908250) (lf 3825410069)) (node (lf 135802505339063) (lf 1080962874132316212) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 1022424877082640398) (lf 1794139) (lf 1794139)) (node (lf 8389599345) (lf 855760901188861964) (lf 8389599345) (lf 8389599345))) (node (node (lf 6375858199) (lf 112159246368844) (lf 7969885240535582031904) (lf 6375858199)) (node (lf 139100906021045) (lf 1135009369000951866) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870067985174806694) (lf 1022435873004388378) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 7674593210272011567118) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384581) (lf 3424613) (lf 7010555462912068419604) (lf 1384581)) (node (lf 26941055131661) (lf 7527109346167288709164) (lf 8191210156016643063868) (lf 26941055131661)) (node (lf 44535388872717) (lf 1144026463994675276) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 891816086956720188) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 981879285692973100) (lf 7231952421693516349462) (lf 14027071633)) (node (lf 12282388643) (lf 138546787237934) (lf 12282388643) (lf 12282388643)) (node (lf 51132995625029) (lf 9298276032309361573990) (lf 51132995625029) (lf 51132995625029)) (node (lf 8120901689) (lf 6789077436038792790028) (lf 8120901689) (lf 8120901689))) (node (node (lf 1269787) (lf 918836587491065914) (lf 7674728324857902694426) (lf 1269787)) (node (lf 66524279136309) (lf 9371783759039157452854) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 1022407285298987028) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 7674512145478718750734) (lf 3211529) (lf 3211529))) (node (node (lf 12013854883) (lf 9060515918) (lf 7231952429390097743908) (lf 12013854883)) (node (lf 8523341879) (lf 138552156323916) (lf 8523341879) (lf 8523341879)) (node (lf 909355) (lf 1022435873407041568) (lf 909355) (lf 909355)) (node (lf 3309881) (lf 828740402936217614) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 8191246159524894654478) (lf 1597573)) (node (lf 56628540203047) (lf 8926298198) (lf 8191210143922015158310) (lf 56628540203047)) (node (lf 55530505183301) (lf 819286) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941613) (lf 1022413883576811558) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 855765299235373076) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 9150503889449974857772) (lf 891817185998585918) (lf 130304812884109)) (node (lf 1062962225558880396) (lf 131948912345166) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056403) (lf 104460249169982) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 119855693643822) (lf 7674728322658879438870) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 837768491972378676) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098997070630109332) (lf 1022420478901846028) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389566557) (lf 720652912367501324) (lf 8389566557) (lf 8389566557))) (node (node (lf 10805747853) (lf 1089622) (lf 7010555469509138186272) (lf 10805747853)) (node (lf 1531963) (lf 1135007169977696310) (lf 1531963) (lf 1531963)) (node (lf 14967054497) (lf 1130494776001740822) (lf 14967054497) (lf 14967054497)) (node (lf 3211543) (lf 6936669404126758780942) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3391829) (lf 5903651739295679725588) (lf 1155205)) (node (lf 3825541159) (lf 131950321729636) (lf 882802290162434096) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 17046683748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906480301) (lf 1022424879364341808) (lf 15906480301) (lf 15906480301))) (node (node (lf 3154255887) (lf 3506557) (lf 693636812161368086) (lf 3154255887)) (node (lf 1450033) (lf 981883680853491758) (lf 972886377337913414) (lf 1450033)) (node (lf 62127843434569) (lf 9298194957620464107604) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852433461) (lf 138001997594694) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838921751) (lf 98964972617780) (lf 7231844337501482516506) (lf 5838921751)) (node (lf 34638441930775) (lf 9298077846437966217268) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 1022405085873045518) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388959) (lf 6936804511016068513804) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375612439) (lf 16643981317) (lf 8191201133424225517600) (lf 6375612439)) (node (lf 9224227824150620029082) (lf 139650460008506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 124804636835862) (lf 1859747) (lf 1859747)) (node (lf 3211559) (lf 7969714093854136991758) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335889) (lf 3359067) (lf 720657310414012436) (lf 335889)) (node (lf 3959791659) (lf 981879282806931500) (lf 7969885253729721565240) (lf 3959791659)) (node (lf 6107521035) (lf 8043735291414593568844) (lf 6107521035) (lf 6107521035)) (node (lf 139654084813030) (lf 1022424879901212728) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 5435957261) (lf 94566925844524) (lf 7010510428015306260502) (lf 5435957261)) (node (lf 1466419) (lf 14630469678) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1080983764853358682) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 7674485122781442850828) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 12214902838) (lf 8191183115727181119514) (lf 5973155865)) (node (lf 105015642841255) (lf 1080962874132430900) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961242) (lf 1130517865209397262) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 211114689233008) (lf 7969930265536739541004) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 10551960982613844475918) (lf 981896877879017548) (lf 972865486616985632) (lf 10551960982613844475918)) (node (lf 16980091061) (lf 9298239979323086733370) (lf 16980091061) (lf 16980091061)) (node (lf 16712081577) (lf 1022413883174158368) (lf 16712081577) (lf 16712081577)) (node (lf 3375413) (lf 6936768483318561112078) (lf 3375413) (lf 3375413)))) (node (node (node (lf 756688309946728580) (lf 3408231) (lf 8191147083631627206676) (lf 756688309946728580)) (node (lf 33538124849165) (lf 11543363628) (lf 8191237177614407335996) (lf 33538124849165)) (node (lf 59928551661581) (lf 9298276018015710412876) (lf 59928551661581) (lf 59928551661581)) (node (lf 974931) (lf 1130517868296405052) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 1035922481355735084) (lf 828744800982728726) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 119852807929902) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 138001326563388) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 7305586270103599759372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 1080966174076698682) (lf 8191246166121964421146) (lf 6107389979)) (node (lf 11511025036863824265240) (lf 12214517814) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1567320846287716436) (lf 1022418280415428628) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3326217) (lf 5682272792713718054926) (lf 3326217) (lf 3326217))) (node (node (lf 55528357437477) (lf 136348368306254) (lf 7674728330355460833316) (lf 55528357437477)) (node (lf 139650796044470) (lf 14630469710) (lf 139650796044470) (lf 139650796044470)) (node (lf 109412288176133264657432618) (lf 1022439171941974048) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440955) (lf 7674692289463813898254) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3309885) (lf 7674701296663068655630) (lf 90119)) (node (lf 99517145063587) (lf 981901275925528660) (lf 999889283538714660) (lf 99517145063587)) (node (lf 4765294659) (lf 16912449614) (lf 4765294659) (lf 4765294659)) (node (lf 1941675) (lf 846766896543399972) (lf 1941675) (lf 1941675))) (node (node (lf 5033271307) (lf 3391851) (lf 828743701471100948) (lf 5033271307)) (node (lf 97318390292645) (lf 126455380754476) (lf 936852082760745020) (lf 97318390292645)) (node (lf 114912724082885) (lf 119852807929934) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 124807186972732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570224147) (lf 98964972404782) (lf 7674692293861860409366) (lf 5570224147)) (node (lf 31339638464533) (lf 1080990361923141678) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1130481581190922252) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1121531563521802424) (lf 6789095450437302304780) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698111115) (lf 13691297868) (lf 6493992592248802672672) (lf 14698111115)) (node (lf 101717107974297) (lf 136351656640566) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376087639) (lf 1022424877485293588) (lf 6376087639) (lf 6376087639)) (node (lf 3293453) (lf 6936651389728249266190) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3359055) (lf 5682272796012252938260) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 138547525812310) (lf 999890383050342438) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 17046683734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389501029) (lf 1022424878693253158) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797121270128132100) (lf 3375481) (lf 972858889547218964) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 981879282807259180) (lf 972881979291402302) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 1144050653250650190) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224480056518695862450) (lf 1022435875822960708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981059645083369476) (lf 131950455947310) (lf 891795195766030358) (lf 10182981059645083369476)) (node (lf 134702591025301) (lf 12080234548) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587159) (lf 1022425976460066828) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852565098911132447113276) (lf 7010501415318493364236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87971266199692) (lf 819205) (lf 8191147090228696973344) (lf 87971266199692)) (node (lf 94905178124558541550665770) (lf 9372080996614564446262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14899937440) (lf 846759199962005526) (lf 14899937440) (lf 14899937440)) (node (lf 3178785) (lf 7969687072256372719630) (lf 3178785) (lf 3178785)))) (node (node (node (lf 122887) (lf 3408215) (lf 693635712649740308) (lf 122887)) (node (lf 11879653543) (lf 1080990363466727526) (lf 999895880608481328) (lf 11879653543)) (node (lf 15436669062) (lf 136355548954736) (lf 15436669062) (lf 15436669062)) (node (lf 7584211023) (lf 1022431476434206768) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174434898054) (lf 3441023) (lf 7010483406417541988374) (lf 79174434898054)) (node (lf 11215841098488869093392) (lf 918834384642424878) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716465226540187664) (lf 1080983764853276758) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980549813) (lf 1130525566220091472) (lf 16980549813) (lf 16980549813))) (node (node (lf 100065692762246) (lf 98965106901044) (lf 8191075029336124031002) (lf 100065692762246)) (node (lf 93696104730989123407855638) (lf 1144013269854961716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900403601495359512) (lf 1022413881966198798) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1148555360443678910) (lf 7010609501709550452748) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 4228079639) (lf 16912449543) (lf 855771896305139744) (lf 4228079639)) (node (lf 33539064504365) (lf 1116994970222968890) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 1022407285701640218) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 7674584203072756809742) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760605869320014184452) (lf 3539291) (lf 6494001592850987663380) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 810742496161595436) (lf 972878680756518968) (lf 3959775243)) (node (lf 14698504331) (lf 9298113888429124780108) (lf 14698504331) (lf 14698504331)) (node (lf 16175194321) (lf 124806918537272) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805715087) (lf 11543085063) (lf 7010555464011580047382) (lf 10805715087)) (node (lf 3691405331) (lf 16912449582) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 9372026973210245202010) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 6051198665889813790732) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805780629) (lf 981884783385329718) (lf 8191201130125690634266) (lf 10805780629)) (node (lf 9076653869361651925158) (lf 9372026952319524274228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 137998239498254) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 5682263785514463297550) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 1135019265209892940) (lf 7674593222366639472676) (lf 1319057)) (node (lf 4228341815) (lf 116561923440716) (lf 4228341815) (lf 4228341815)) (node (lf 16644964520) (lf 1022421579755667488) (lf 16644964520) (lf 16644964520)) (node (lf 3424567) (lf 792711605917188110) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 7305793436785970806798) (lf 548875)) (node (lf 774711505958748292) (lf 1035944471588290644) (lf 7010591501604692099110) (lf 774711505958748292)) (node (lf 13624729795) (lf 14227898452) (lf 13624729795) (lf 13624729795)) (node (lf 1958059) (lf 1022424878559035428) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 3539307) (lf 7674692292762348781588) (lf 11476770955)) (node (lf 103915728511141) (lf 139649520484396) (lf 999902477678247996) (lf 103915728511141)) (node (lf 114912724033677) (lf 138546787303502) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 1022424880303865918) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 1105966) (lf 7231979443291280621590) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1144052852273938478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 1022405085738827788) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007707) (lf 6051252709085342334988) (lf 1007707) (lf 1007707))) (node (node (lf 981886983751221386) (lf 1089614) (lf 8191093047033168429088) (lf 981886983751221386)) (node (lf 136901614280873) (lf 9298077847537477845046) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825364418639) (lf 1022435872601735188) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 7674521152677973508110) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3490127) (lf 6936651393026784149524) (lf 1597587)) (node (lf 1035920284480454790) (lf 1035947770123173978) (lf 8191183127821809025072) (lf 1035920284480454790)) (node (lf 954875284410613892) (lf 136354072559706) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8389500973) (lf 1022435873809694758) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758472331) (lf 3187075) (lf 6789095455934860443670) (lf 13758472331)) (node (lf 34637904994319) (lf 9150566939844758159404) (lf 8191246189211708604484) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 1117009263874195540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131093) (lf 138001863376964) (lf 8121131093) (lf 8121131093))) (node (node (lf 12147957909) (lf 139647037456430) (lf 972859989058846742) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 12080414772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 124803965747212) (lf 52232641372183) (lf 52232641372183)) (node (lf 139105000063164) (lf 7231871351402665394188) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 103364831641740) (lf 15435874309) (lf 7674674284960909033504) (lf 103364831641740)) (node (lf 94905178124557991190806554) (lf 12482953274) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859683) (lf 1022421579084578838) (lf 1859683) (lf 1859683)) (node (lf 3293473) (lf 6493974567954688507918) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1171591) (lf 3539287) (lf 6789122476433113088020) (lf 1171591)) (node (lf 12416524453) (lf 1144040758250029158) (lf 7674701319752812838968) (lf 12416524453)) (node (lf 5436416069) (lf 139654620758136) (lf 5436416069) (lf 5436416069)) (node (lf 7449927727) (lf 124806381666352) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 3211649) (lf 7969714098252183502870) (lf 1187857)) (node (lf 132503030833297) (lf 102259816349742) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 131948912345174) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 5534662810227242549260) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410071) (lf 1035926879402246196) (lf 7231916395095520575514) (lf 3825410071)) (node (lf 101717107957911) (lf 9150539922645040398388) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026649) (lf 1022420479036063758) (lf 136903762026649) (lf 136903762026649)) (node (lf 8523849849) (lf 846753701934104588) (lf 8523849849) (lf 8523849849))) (node (node (lf 6375858203) (lf 17046683655) (lf 7969876233336327274528) (lf 6375858203)) (node (lf 1423171021246464044) (lf 9150539925943575281722) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 108203214782563297027211302) (lf 1022425977399590938) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 6936723447322287325198) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384583) (lf 3514795) (lf 747678908178284564) (lf 1384583)) (node (lf 12550758563) (lf 8486313016404165951532) (lf 7674701321951836094524) (lf 12550758563)) (node (lf 42336231399437) (lf 9298140910026889052236) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174948529) (lf 1130507972691607612) (lf 16174948529) (lf 16174948529))) (node (node (lf 11879456909) (lf 94567060324396) (lf 8191147084731138834454) (lf 11879456909)) (node (lf 12148170915) (lf 126450682937390) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 1144046255204073572) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7674512144379207122956) (lf 2039929) (lf 2039929))) (node (node (lf 14563942553) (lf 12482723845) (lf 7969849208440028119066) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 8043618185729653817398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 1022401787740766228) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 6936642382528994508814) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 9060401230) (lf 7231916400593078714404) (lf 11476967587)) (node (lf 8523341883) (lf 126457528238156) (lf 8523341883) (lf 8523341883)) (node (lf 892971) (lf 1022425977802244128) (lf 892971) (lf 892971)) (node (lf 3211577) (lf 7305739393590442262542) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 8191237152325639897102) (lf 1138821)) (node (lf 1368103) (lf 1135023663390621780) (lf 7674701309857208188966) (lf 1368103)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 2056363) (lf 1022435873675477028) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 3482023) (lf 7305766418486741418004) (lf 13624270987)) (node (lf 130304812916909) (lf 8043699245025388494892) (lf 882809986743828542) (lf 130304812916909)) (node (lf 936861435992506508) (lf 1117012562409111630) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 972881979761164350) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 116557292929070) (lf 855766398747000854) (lf 14161207443)) (node (lf 101716973740181) (lf 9371765743541136310324) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 1022413881831981068) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056411) (lf 7231844329804901122060) (lf 2056411) (lf 2056411))) (node (node (lf 10403094669) (lf 14227767303) (lf 7674593220167616217120) (lf 10403094669)) (node (lf 1116994424628740248) (lf 9298113876334496874550) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 17114587355) (lf 1130491477466808342) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 5903651735997144842254) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3260753) (lf 7969669061156398088212) (lf 172037)) (node (lf 1384489) (lf 1135026961925505114) (lf 7969849220534656024624) (lf 1384489)) (node (lf 56630687899719) (lf 16107044964) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177901) (lf 1022418282294476848) (lf 16175177901) (lf 16175177901))) (node (node (lf 13758734477) (lf 3416479) (lf 7305604289999667413014) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 98961281417262) (lf 972885277826285636) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 9298140914424935563348) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566517) (lf 1022435875957178438) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 12080021511) (lf 6789122479731647971354) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 138550545711156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 1022399588314824718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523604031) (lf 7674638245168773726220) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375612443) (lf 16107217008) (lf 7010609512704666730528) (lf 6375612443)) (node (lf 105015911276699) (lf 131953878499386) (lf 105015911276699) (lf 105015911276699)) (node (lf 811043) (lf 1022431474689376278) (lf 811043) (lf 811043)) (node (lf 3260709) (lf 7231844330904412749838) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204807) (lf 3277145) (lf 7305631310497920057364) (lf 204807)) (node (lf 1515689) (lf 1144052852743716988) (lf 7969876246530466807864) (lf 1515689)) (node (lf 5302231115) (lf 1135019264605536332) (lf 5302231115) (lf 5302231115)) (node (lf 16175194343) (lf 1022420481854636088) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 3342721) (lf 6936714444521079078934) (lf 5435957263)) (node (lf 131953275011216) (lf 639022) (lf 131953275011216) (lf 131953275011216)) (node (lf 5839167571) (lf 1144046255204073558) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 6789041407241773760524) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 1144013270325116980) (lf 7674674281662374150170) (lf 5972893717)) (node (lf 101717107859607) (lf 1135006070466068532) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189211) (lf 1022425976594284558) (lf 52233044189211) (lf 52233044189211)) (node (lf 1729451534465302640) (lf 7674728317161321299980) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 6375858191) (lf 954875280114745420) (lf 891800693324169248) (lf 6375858191)) (node (lf 12685107373) (lf 1144016568389910586) (lf 12685107373) (lf 12685107373)) (node (lf 16712081639) (lf 124804905271322) (lf 16712081639) (lf 16712081639)) (node (lf 3244337) (lf 747675609643401230) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253521) (lf 3457381) (lf 7231916391796985692180) (lf 1253521)) (node (lf 33538393350181) (lf 7822257251347178405932) (lf 7674728343549600366652) (lf 33538393350181)) (node (lf 59929625501773) (lf 8855473095452583051340) (lf 59929625501773) (lf 59929625501773)) (node (lf 958515) (lf 1022425979681292348) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 981879285827190828) (lf 7305739397988488773654) (lf 14027202705)) (node (lf 12282388627) (lf 139646433083438) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076869) (lf 9298276037806919712880) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872496543863466033208) (lf 6936651388628737638412) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959644179) (lf 102263641718842) (lf 7969876230037792391194) (lf 3959644179)) (node (lf 66524279136297) (lf 112162400469046) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605901) (lf 1022408384810631188) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227913) (lf 7969660050658608447502) (lf 3227913) (lf 3227913))) (node (node (lf 12013887651) (lf 126452897726542) (lf 7674674287159932289060) (lf 12013887651)) (node (lf 8523341871) (lf 139651667968076) (lf 8523341871) (lf 8523341871)) (node (lf 811083) (lf 1130522264463933472) (lf 811083) (lf 811083)) (node (lf 3326265) (lf 8191183109130111352846) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 936826793993306126) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 9060515926) (lf 7674728331454972461094) (lf 88858040197222780681601030)) (node (lf 55531042054213) (lf 15435874390) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584194661) (lf 1022418281623388198) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 3473779) (lf 7674728321559367811092) (lf 1155085)) (node (lf 6936768500368374268044) (lf 94563771990060) (lf 8191246185913173721150) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 1080990361923141710) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056371) (lf 1130525565012131902) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 119855827861550) (lf 7969876227838769135638) (lf 1220629)) (node (lf 103916265447573) (lf 7822257255745224917044) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 1130507969470382092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566525) (lf 8191075021639542636556) (lf 8389566525) (lf 8389566525))) (node (node (lf 12684894357) (lf 1106006) (lf 7231916398394055458848) (lf 12684894357)) (node (lf 33539064487979) (lf 1144014369366655030) (lf 33539064487979) (lf 33539064487979)) (node (lf 14966988961) (lf 1022413882503069718) (lf 14966988961) (lf 14966988961)) (node (lf 3408159) (lf 7010456380421731205134) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1220741) (lf 3424597) (lf 6493947549655459119124) (lf 1220741)) (node (lf 3288670245) (lf 136348368306276) (lf 891809489417191472) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 131956831289446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399170220) (lf 882802292242808880) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 5301739535) (lf 3539325) (lf 8191048005539336503318) (lf 5301739535)) (node (lf 62125695688749) (lf 1035926877187244078) (lf 999907975236386886) (lf 62125695688749)) (node (lf 62127843418185) (lf 9150666041026793046100) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980582645) (lf 1022439174492110918) (lf 16980582645) (lf 16980582645))) (node (node (lf 84023517546404981246148614) (lf 98965106835508) (lf 7305631313796454940698) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 9371864822732938641460) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882073) (lf 1130491476929937422) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204310388927) (lf 7231952416195958210572) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228128783) (lf 16644087928) (lf 7231979448788838760480) (lf 4228128783)) (node (lf 9224227824150619963546) (lf 8855355991966666555450) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13134604257418382426180) (lf 1022439171270885398) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227943) (lf 720654011879129102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598033) (lf 3391835) (lf 8191075026037589147668) (lf 598033)) (node (lf 3154468899) (lf 1080958476085477420) (lf 891813887463702584) (lf 3154468899)) (node (lf 13758980291) (lf 954875277900152908) (lf 13758980291) (lf 13758980291)) (node (lf 1974385) (lf 1022425979412856888) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 810742499852582956) (lf 7674593214670058078230) (lf 3288604689)) (node (lf 3691421747) (lf 819246) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 8855473103149164445786) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 7969633027961332547596) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893333) (lf 12214919222) (lf 7010609509406131847194) (lf 10268893333)) (node (lf 100617327796375) (lf 1116991671688265780) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 1022435872199081998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 211114555015280) (lf 8191291194421656813580) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 10551960982613441822734) (lf 981896878013235276) (lf 999887084515459104) (lf 10551960982613441822734)) (node (lf 16980091053) (lf 9372026955618059157562) (lf 16980091053) (lf 16980091053)) (node (lf 16644964582) (lf 1022418281220735008) (lf 16644964582) (lf 16644964582)) (node (lf 3424565) (lf 7010555459613533536270) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 3424615) (lf 6936804515414115024916) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 116559775957036) (lf 7969885255928744820796) (lf 90671650296583557193433100)) (node (lf 59929625468941) (lf 9372081008709192351820) (lf 59929625468941) (lf 59929625468941)) (node (lf 974899) (lf 972880880249536572) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1080958477495304236) (lf 8191183113528157863958) (lf 1812111379)) (node (lf 1482805) (lf 131948912230446) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 124807724097604) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114393) (lf 7674521151578461880332) (lf 16712114393) (lf 16712114393))) (node (node (lf 50031738707987) (lf 1080966174210916410) (lf 936833391063072794) (lf 50031738707987)) (node (lf 94300641405253634983526424) (lf 119858981978166) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1567320846287667276) (lf 846758100450377748) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3178765) (lf 5903633721598635327502) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 138547391594574) (lf 882795693092667428) (lf 55528894341157)) (node (lf 139650796044470) (lf 819278) (lf 139650796044470) (lf 139650796044470)) (node (lf 1958125) (lf 1130525562998865952) (lf 1958125) (lf 1958125)) (node (lf 3473723) (lf 846754801445732366) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 7969849201842958352398) (lf 155655)) (node (lf 99517413499043) (lf 981901276059746388) (lf 7231916401692590342182) (lf 99517413499043)) (node (lf 13356277955) (lf 17046683726) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 1022420480512458788) (lf 1958115) (lf 1958115))) (node (node (lf 1812062219) (lf 3441003) (lf 8191183112428646236180) (lf 1812062219)) (node (lf 103915728511147) (lf 131952938975276) (lf 8191291220809935880252) (lf 103915728511147)) (node (lf 114912724082829) (lf 126450683002958) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 138001326506044) (lf 2023669) (lf 2023669))) (node (node (lf 3422773267) (lf 100064618266670) (lf 7969840199041750106134) (lf 3422773267)) (node (lf 33538661720085) (lf 1135033558256893998) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400518164) (lf 1022398488668962828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056315) (lf 7231817308207136849932) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 13690830855) (lf 6789140497428692369440) (lf 14698373275)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451407) (lf 1130511268542185492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326221) (lf 7010438366023221690382) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3408207) (lf 5903633724897170210836) (lf 1335435)) (node (lf 100616656707747) (lf 139647037456470) (lf 6936804530807277813808) (lf 100616656707747)) (node (lf 117111747289283) (lf 14630551642) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315693645) (lf 1022425978204897318) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797121270329483268) (lf 3424633) (lf 999880487445692436) (lf 9887797121270329483268)) (node (lf 8707709976289488437388) (lf 1080958476085805100) (lf 999903577189875774) (lf 8707709976289488437388)) (node (lf 52232104534087) (lf 1144052852273938510) (lf 52232104534087) (lf 52232104534087)) (node (lf 2007157) (lf 1130522266879852612) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645284720644) (lf 136348368306222) (lf 8191246163922941165590) (lf 10182981059645284720644)) (node (lf 103915996881045) (lf 116560312827956) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 1130512367516958732) (lf 52232775721031) (lf 52232775721031)) (node (lf 139105000128748) (lf 7231862344203410636812) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 103364831690900) (lf 1089636) (lf 6936804522011184791584) (lf 103364831690900)) (node (lf 94905178124558541550665754) (lf 112162668904506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14899871904) (lf 1022420479572934678) (lf 14899871904) (lf 14899871904)) (node (lf 3211553) (lf 693632414114856974) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3424599) (lf 6051252713483388846100) (lf 188423)) (node (lf 12416524455) (lf 1135033558861054054) (lf 7010609525898806263864) (lf 12416524455)) (node (lf 4899528773) (lf 138554572243056) (lf 4899528773) (lf 4899528773)) (node (lf 7584210991) (lf 1022435874480783408) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174434898054) (lf 3473791) (lf 7231844335302459260950) (lf 79174434898054)) (node (lf 11216124826914795094032) (lf 1116992771199516718) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716465226405969936) (lf 1117012562409111638) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443416757) (lf 124809066020952) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 981883683739484212) (lf 6789194537325686030362) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 954862082821095476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900403601361141784) (lf 1022418280012775438) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1148555360443547838) (lf 7231970430594467725324) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6375563287) (lf 16912539772) (lf 8191210140623480274976) (lf 6375563287)) (node (lf 68723570860085) (lf 1135009369000886330) (lf 68723570860085) (lf 68723570860085)) (node (lf 65427854647335) (lf 846761398985261082) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457325) (lf 8191093037137563779086) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1106053) (lf 3195229) (lf 7010510426915794632724) (lf 1106053)) (node (lf 11611234467) (lf 7822230229749414133804) (lf 8191327247407931654200) (lf 11611234467)) (node (lf 981896882577490058) (lf 8486484170782192386124) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175194289) (lf 1022439173552586808) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456911) (lf 11543830572) (lf 7231916392896497319958) (lf 11879456911)) (node (lf 3959840787) (lf 17046683694) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 9298276025712291807322) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 6493920523659648335884) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393365) (lf 1035927978913873974) (lf 7231979445490303877146) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 102266795671606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 1022439170734014478) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293443) (lf 5903624714399380570126) (lf 3293443) (lf 3293443))) (node (node (lf 2617548835) (lf 1135019265344110668) (lf 6789194542823244169252) (lf 2617548835)) (node (lf 69823216705591) (lf 13690912844) (lf 69823216705591) (lf 69823216705591)) (node (lf 893027) (lf 1130507970812559392) (lf 893027) (lf 893027)) (node (lf 3473719) (lf 8191147080333092323342) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 7674728318260832927758) (lf 286739)) (node (lf 810740302977712260) (lf 1080980467727859796) (lf 7674674288259443916838) (lf 810740302977712260)) (node (lf 14161600707) (lf 126458065109076) (lf 14161600707) (lf 14161600707)) (node (lf 1859787) (lf 1130511269615927332) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 3285391) (lf 7969840197942238478356) (lf 13624254603)) (node (lf 97318390243469) (lf 918828887218683948) (lf 7305793463174249873470) (lf 97318390243469)) (node (lf 130306155323533) (lf 139646433149006) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 1130511271360757822) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 112159246352430) (lf 7305766419586253045782) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 100067638165556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771141) (lf 1130491476795719692) (lf 134704738771141) (lf 134704738771141)) (node (lf 1007675) (lf 6125039685380314759180) (lf 1007675) (lf 1007675))) (node (node (lf 10805797013) (lf 1105998) (lf 6789149504627947126816) (lf 10805797013)) (node (lf 136901614280857) (lf 100061330128950) (lf 136901614280857) (lf 136901614280857)) (node (lf 6376054863) (lf 124804502618132) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 7969669057857863204878) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3178833) (lf 7010438369321756573716) (lf 1597603)) (node (lf 8486322021408760414342) (lf 1080983766262743130) (lf 7010609521500759752752) (lf 8486322021408760414342)) (node (lf 116561924366468) (lf 138553095848026) (lf 116561924366468) (lf 116561924366468)) (node (lf 7315497005) (lf 124805710577702) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835723) (lf 3219847) (lf 6936669408524805292054) (lf 112711552835723)) (node (lf 25841409253391) (lf 9371927868729675431980) (lf 7969930296323065118788) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1135023662652112980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131061) (lf 1022439174357893188) (lf 8121131061) (lf 8121131061))) (node (node (lf 14295441557) (lf 837768495663366196) (lf 8191327228716233981974) (lf 14295441557)) (node (lf 9002857885867424759956) (lf 126455917625396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 1022439170599796748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1139548161054703804) (lf 6789194529629104635916) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214813719) (lf 15436128358) (lf 7969822190140798730272) (lf 2214813719)) (node (lf 105016045559987) (lf 119859250413626) (lf 105016045559987) (lf 105016045559987)) (node (lf 827491) (lf 1022424877619511318) (lf 827491) (lf 827491)) (node (lf 3326241) (lf 6789122473134578204686) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3178841) (lf 6936696429023057936404) (lf 1237127)) (node (lf 1384613) (lf 1135039056419192944) (lf 855785090444673080) (lf 1384613)) (node (lf 5973286981) (lf 139654889193596) (lf 5973286981) (lf 5973286981)) (node (lf 8523735119) (lf 138000521199664) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 3244417) (lf 720658409925640214) (lf 1140973581)) (node (lf 97318323159184) (lf 1080966172666970158) (lf 97318323159184) (lf 97318323159184)) (node (lf 16174948497) (lf 1080990361923141718) (lf 16174948497) (lf 16174948497)) (node (lf 8121147495) (lf 5682236762817187397644) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893719) (lf 1080962875541815348) (lf 7674638252865355120666) (lf 5972893719)) (node (lf 105015777091751) (lf 9298113875234985246772) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711884953) (lf 855762001170251790) (lf 16711884953) (lf 16711884953)) (node (lf 8523849841) (lf 8191201122429109239820) (lf 8523849841) (lf 8523849841))) (node (node (lf 4228046863) (lf 17046757502) (lf 882793494069411872) (lf 4228046863)) (node (lf 103916399665325) (lf 1080966172667199546) (lf 103916399665325) (lf 103916399665325)) (node (lf 16040911015) (lf 1022431474957811738) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 7010510423617259749390) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3375461) (lf 6789194534027151147028) (lf 1187973)) (node (lf 12550758539) (lf 100067101294636) (lf 7969849227131725791292) (lf 12550758539)) (node (lf 51132458688525) (lf 1035940071327170636) (lf 51132458688525) (lf 51132458688525)) (node (lf 1085498367919390896) (lf 882808887701962812) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940557) (lf 954857687928700972) (lf 6936804516513626652694) (lf 14026940557)) (node (lf 12148170899) (lf 131948912164910) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076883) (lf 1144052852273938532) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147481) (lf 666609716838957068) (lf 8121147481) (lf 8121147481))) (node (node (lf 14564139161) (lf 12483338298) (lf 855768597770256410) (lf 14564139161)) (node (lf 1515577) (lf 9150422830154240180278) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1022405086275698708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 7010429358823966933006) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 119855827861582) (lf 792723700545093668) (lf 12013838499)) (node (lf 4228309039) (lf 131955086458956) (lf 4228309039) (lf 4228309039)) (node (lf 909411) (lf 1022431475360464928) (lf 909411) (lf 909411)) (node (lf 3227961) (lf 7674674275065304383502) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 7674737325460087685134) (lf 1204357)) (node (lf 56628003282983) (lf 1144030862511161428) (lf 7969849215037097885734) (lf 56628003282983)) (node (lf 46734412128323) (lf 139652204838996) (lf 46734412128323) (lf 46734412128323)) (node (lf 1663147) (lf 124805576359972) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 3359091) (lf 7674701299961603538964) (lf 11476885643)) (node (lf 103915460010125) (lf 8486421102795223040044) (lf 8191237178713918963774) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1135026961187029070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 1022435875420307518) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 8926183470) (lf 8191210135125922136086) (lf 12013756563)) (node (lf 103915996995733) (lf 102266661453876) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098997070630109380) (lf 1022418279878557708) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056379) (lf 7674566187574735667212) (lf 2056379) (lf 2056379))) (node (node (lf 12684845205) (lf 14228185172) (lf 7969741125347505913888) (lf 12684845205)) (node (lf 1116994424628641944) (lf 1080963973643943990) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 17047478490) (lf 1022407285433204758) (lf 17047478490) (lf 17047478490)) (node (lf 3326229) (lf 6493947546356924235790) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3342673) (lf 675621314140225556) (lf 303109)) (node (lf 2751782949) (lf 126452763508836) (lf 855780692398161968) (lf 2751782949)) (node (lf 47834057990211) (lf 16643981412) (lf 47834057990211) (lf 47834057990211)) (node (lf 16980484301) (lf 846773493613166640) (lf 16980484301) (lf 16980484301))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 7674539171474529533974) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 954862082686615598) (lf 999906875724759108) (lf 91277957943850287122137102)) (node (lf 62127843434573) (lf 1117009263874310228) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564565) (lf 1130522267014070342) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 12080701492) (lf 6936696432321592819738) (lf 1237015)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1130485979371716622) (lf 1777753) (lf 1777753)) (node (lf 69826975227999) (lf 792710506405560332) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2214780943) (lf 16107044871) (lf 7674692299359418548256) (lf 2214780943)) (node (lf 105015911211163) (lf 136351925076026) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 1130517865746268182) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 7305631307199385174030) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204805) (lf 3293529) (lf 7674566191972782178324) (lf 204805)) (node (lf 1400875) (lf 1144052852877934716) (lf 882806688208945208) (lf 1400875)) (node (lf 6107537483) (lf 1144026463994495052) (lf 6107537483) (lf 6107537483)) (node (lf 17114734831) (lf 855785090914435128) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731789) (lf 1105925) (lf 8191093041535610290198) (lf 2214731789)) (node (lf 131953274978448) (lf 14227767342) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107603027) (lf 1144050653250650198) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 7010402336126691033100) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 1144013269854748679) (lf 7969822186842263846938) (lf 3825475609)) (node (lf 135802102669479) (lf 8486484157588052852788) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 1130512367651176462) (lf 52232909905995) (lf 52232909905995)) (node (lf 211114689265784) (lf 7969876222341210996748) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 10551960982613844508694) (lf 954875280248963148) (lf 8191246169420499304480) (lf 10551960982613844508694)) (node (lf 16980091067) (lf 8855419042361449857082) (lf 16980091067) (lf 16980091067)) (node (lf 16175128745) (lf 1022407286104293408) (lf 16175128745) (lf 16175128745)) (node (lf 3260721) (lf 8191102044336818536462) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384593) (lf 3506533) (lf 7674638249566820237332) (lf 1384593)) (node (lf 26941055082509) (lf 837764094462738476) (lf 7969876248729490063420) (lf 26941055082509)) (node (lf 51132727140365) (lf 9298194953222417596492) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007735) (lf 936852083230507068) (lf 1007735) (lf 1007735))) (node (node (lf 7674638256168252850316) (lf 94566926286892) (lf 7674674279463350894614) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 1080980466318344238) (lf 12550824099) (lf 12550824099)) (node (lf 64327672078421) (lf 9372081028500401651824) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130777) (lf 7010438364923710062604) (lf 16712130777) (lf 16712130777))) (node (node (lf 6107127827) (lf 954865384510095418) (lf 882790195534528538) (lf 6107127827)) (node (lf 66524279136281) (lf 12214452278) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556749) (lf 1022413882368851988) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260681) (lf 666610816350584846) (lf 3260681) (lf 3260681))) (node (node (lf 8338730055520019054755) (lf 131950321729614) (lf 7010609514903689986084) (lf 8338730055520019054755)) (node (lf 140200551866551) (lf 14227767374) (lf 140200551866551) (lf 140200551866551)) (node (lf 811051) (lf 124805307924512) (lf 811051) (lf 811051)) (node (lf 3359035) (lf 7010609502809062080526) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 972855591012335630) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 126452897726550) (lf 882796792604295206) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 16107044950) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389533805) (lf 846767996055027750) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887652990688889487364) (lf 3506547) (lf 882786896999645204) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 1080958476085739564) (lf 7969930293024530235454) (lf 8707709976289488486564)) (node (lf 52232238784583) (lf 1135033558256894030) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859795) (lf 1022425980218163268) (lf 1859795) (lf 1859795))) (node (node (lf 10182836929063844724740) (lf 8926298158) (lf 882787996511272982) (lf 10182836929063844724740)) (node (lf 134702859493557) (lf 8855274923874838855732) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098995421161226388) (lf 882782499422896140) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389501021) (lf 6125057699778824273932) (lf 8389501021) (lf 8389501021))) (node (node (lf 12684894349) (lf 14630469637) (lf 7674638256163890004000) (lf 12684894349)) (node (lf 33539064487963) (lf 9298140897932261146678) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564335777) (lf 1130500273559961622) (lf 14564335777) (lf 14564335777)) (node (lf 3473695) (lf 7231817309306648477710) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1351813) (lf 3473749) (lf 7231817312605183361044) (lf 1351813)) (node (lf 3825541157) (lf 139646903238756) (lf 936845485690978352) (lf 3825541157)) (node (lf 13356253318) (lf 136354877866086) (lf 13356253318) (lf 13356253318)) (node (lf 1957999) (lf 1130511270421233712) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 3359103) (lf 6493974572352735019030) (lf 5301723147)) (node (lf 62125695688721) (lf 1080962874132037678) (lf 972891874896052304) (lf 62125695688721)) (node (lf 12396576851988690042896) (lf 9372026969911710318676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712114389) (lf 1022435876628267088) (lf 16712114389) (lf 16712114389))) (node (node (lf 819738705199775878) (lf 954862085975212084) (lf 7674566195271317061658) (lf 819738705199775878)) (node (lf 30239992635415) (lf 981883680853704756) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 1022407284896333838) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310257855) (lf 7674674273965792755724) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375612431) (lf 16644104312) (lf 7305766425083811184672) (lf 6375612431)) (node (lf 9224218816401005428890) (lf 9298077849736501100602) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13134604257418382426148) (lf 1130525562327777302) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309863) (lf 8191075022739054264334) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335897) (lf 3440987) (lf 6493992585651732906004) (lf 335897)) (node (lf 3959808043) (lf 1116987273641312300) (lf 8191246182614638837816) (lf 3959808043)) (node (lf 14698520779) (lf 8486457149184428113996) (lf 14698520779) (lf 14698520779)) (node (lf 7584210993) (lf 1130512370469748792) (lf 7584210993) (lf 7584210993))) (node (node (lf 5436088337) (lf 810742499986800684) (lf 747680007689912342) (lf 5436088337)) (node (lf 3959857203) (lf 15435874350) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 9298194960918998990938) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 639588119074684940) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780631) (lf 918834388602028086) (lf 7305757414586021543962) (lf 10805780631)) (node (lf 105015642742935) (lf 1135006070466183220) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 1130522263255973902) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162371) (lf 972854491500707852) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 112159112331340) (lf 6936723459416915230756) (lf 1318945)) (node (lf 1135011022429913260) (lf 9372062984415078187066) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16108011688) (lf 846764697520144416) (lf 16108011688) (lf 16108011688)) (node (lf 3473717) (lf 7231916388498450808846) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1006739467) (lf 3457383) (lf 7231952420594004721684) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 11543429164) (lf 891816086486958140) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 1080980466318344270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811091) (lf 1022435875286089788) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 1116987274514333740) (lf 7010609507207108591638) (lf 3422724115)) (node (lf 33538930286643) (lf 136347495612462) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632900) (lf 124807858315334) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114361) (lf 7969669056758351577100) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627475) (lf 1135009369605242938) (lf 972862188082102298) (lf 12550627475)) (node (lf 11511308765289750265880) (lf 12214632502) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826911) (lf 1022420479438716948) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 6124994650483552600078) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 138547525812302) (lf 891802892347424804) (lf 88253503491431971867082756)) (node (lf 17047216314) (lf 15435874382) (lf 17047216314) (lf 17047216314)) (node (lf 1941731) (lf 1022408385884373028) (lf 1941731) (lf 1941731)) (node (lf 3506491) (lf 8191201123528620867598) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 855762000700489742) (lf 548871)) (node (lf 99517413531813) (lf 116557158842452) (lf 7674638259462424887334) (lf 99517413531813)) (node (lf 13624713411) (lf 14227783764) (lf 13624713411) (lf 13624713411)) (node (lf 2056431) (lf 1130506871569350692) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 3457387) (lf 7010609506107596963860) (lf 9597722763)) (node (lf 103915460059301) (lf 136350985551916) (lf 972880879779774524) (lf 103915460059301)) (node (lf 112713566560397) (lf 131948912230478) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 999902478013808700) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 376837) (lf 846759199492243478) (lf 10134659219)) (node (lf 64324987297813) (lf 1135039055815114798) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 1022399588180606988) (lf 119311307530437) (lf 119311307530437)) (node (lf 1024123) (lf 7674539165976971395084) (lf 1024123) (lf 1024123))) (node (node (lf 120409073868947) (lf 13691314252) (lf 6936714450018637217824) (lf 120409073868947)) (node (lf 136901614297257) (lf 139650191573046) (lf 136901614297257) (lf 136901614297257)) (node (lf 6376087631) (lf 1022425976996937748) (lf 6376087631) (lf 6376087631)) (node (lf 3162383) (lf 7231799294908138962958) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3440975) (lf 6051207677487115059220) (lf 1597579)) (node (lf 127005875298467) (lf 119855693725786) (lf 7231952435987167510576) (lf 127005875298467)) (node (lf 112163408068740) (lf 126458467762266) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315693613) (lf 1130512369261789222) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731940491) (lf 3449251) (lf 5903651740395191353366) (lf 9731940491)) (node (lf 34637904994343) (lf 1135001672419557420) (lf 7674737355146901635140) (lf 34637904994343)) (node (lf 52232104501263) (lf 981901273039814740) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389599349) (lf 124807723843652) (lf 8389599349) (lf 8389599349))) (node (node (lf 12147925139) (lf 138547525812270) (lf 936831192039817238) (lf 12147925139)) (node (lf 134702322458773) (lf 12080300084) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775720983) (lf 1022431474018287628) (lf 52232775720983) (lf 52232775720983)) (node (lf 1139548161054703804) (lf 7674584201973245181964) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103364831690892) (lf 819207) (lf 7010591498306157215776) (lf 103364831690892)) (node (lf 94905178124558541550600218) (lf 12482887738) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122060287901856) (lf 1130506870629826582) (lf 122060287901856) (lf 122060287901856)) (node (lf 3244321) (lf 8191048001141289992206) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3473751) (lf 6125039689778361270292) (lf 319495)) (node (lf 1384615) (lf 1135033558995271782) (lf 7674692312553558081592) (lf 1384615)) (node (lf 5436416071) (lf 139654083887216) (lf 5436416071) (lf 5436416071)) (node (lf 8523735143) (lf 1130522265537675312) (lf 8523735143) (lf 8523735143))) (node (node (lf 9664848006) (lf 3506559) (lf 7305631311597431685142) (lf 9664848006)) (node (lf 11216124826914660876304) (lf 1135007169977434158) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948557) (lf 1135026961187029078) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982617780) (lf 1022439175700070488) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1677910037) (lf 98964972798004) (lf 6936768489915630878746) (lf 1677910037)) (node (lf 105015777091763) (lf 8043735278220454035508) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885013) (lf 1130504671069667342) (lf 16711885013) (lf 16711885013)) (node (lf 1148555359906676926) (lf 7674692288364302270476) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 4228079631) (lf 17046683653) (lf 7305793446681575456800) (lf 4228079631)) (node (lf 68723570860077) (lf 954865381355978810) (lf 68723570860077) (lf 68723570860077)) (node (lf 13208400242012121219142) (lf 1022420479841370138) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522861) (lf 6494001589552452780046) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187975) (lf 3342685) (lf 7231871355800711905300) (lf 1187975)) (node (lf 12550774955) (lf 810742496698466348) (lf 999900278654992440) (lf 12550774955)) (node (lf 1679437) (lf 8855419052257054507084) (lf 1679437) (lf 1679437)) (node (lf 16175177937) (lf 1130525564609478712) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940559) (lf 918828890909671468) (lf 7674638250666331865110) (lf 14026940559)) (node (lf 12282405043) (lf 1080976068271767598) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 9372063002007264231514) (lf 14698569875) (lf 14698569875)) (node (lf 17114783927) (lf 6789068428839538032652) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563877013) (lf 1135007170716205110) (lf 7305766421785276301338) (lf 14563877013)) (node (lf 9076626847213796245654) (lf 837769591484006454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868826) (lf 1130525561790906382) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3416479) (lf 6493920524759159963662) (lf 3416479) (lf 3416479))) (node (node (lf 3422855203) (lf 1144026464464650316) (lf 6936768495413189017636) (lf 3422855203)) (node (lf 4228341807) (lf 119860458373196) (lf 4228341807) (lf 4228341807)) (node (lf 1007725) (lf 1022424878290599968) (lf 1007725) (lf 1007725)) (node (lf 3506487) (lf 6936804512115580141582) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 7969876223440722624526) (lf 548883)) (node (lf 810742502000967812) (lf 1117009264746889300) (lf 828753597075750950) (lf 810742502000967812)) (node (lf 14161633475) (lf 131955623329876) (lf 14161633475) (lf 14161633475)) (node (lf 1859755) (lf 1022425978070679588) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 3408241) (lf 846758099980615700) (lf 10403045515)) (node (lf 130304007577765) (lf 7822338316140471222316) (lf 7674728344649111994430) (lf 130304007577765)) (node (lf 130305886822541) (lf 1035947767908483150) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 1022425979815510078) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 9060335662) (lf 7674701301061115166742) (lf 10403111059)) (node (lf 93091568025198314593222676) (lf 7527091336166825705524) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 1022407284762116108) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072827) (lf 6493974566855176880140) (lf 2072827) (lf 2072827))) (node (node (lf 10805797005) (lf 14227767301) (lf 7010510433512864399392) (lf 10805797005)) (node (lf 833265998702641304) (lf 1116992771199713334) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8523604055) (lf 1022401787874983958) (lf 8523604055) (lf 8523604055)) (node (lf 3227925) (lf 675618015605342222) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7231799298206673846292) (lf 7158066364012550996100)) (node (lf 1035927981128999046) (lf 1117012563281772634) (lf 7674692308155511570480) (lf 1035927981128999046)) (node (lf 1630279) (lf 139652607492186) (lf 1630279) (lf 1630279)) (node (lf 16980517101) (lf 1022439172344627238) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611021453) (lf 3375485) (lf 7010456384819777716246) (lf 11611021453)) (node (lf 34637770711055) (lf 8855473077860397006892) (lf 936856480807256132) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 981901273710936148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566565) (lf 1022431477910601798) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136316053) (lf 12080021509) (lf 999881586957320214) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 131953475846196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 1022398488803180558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 7010555458514021908492) (lf 2089087) (lf 2089087))) (node (node (lf 2214813711) (lf 15436144742) (lf 828750298540867616) (lf 2214813711)) (node (lf 105016045559963) (lf 12483067962) (lf 105016045559963) (lf 105016045559963)) (node (lf 843875) (lf 1022425977131155478) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 6936696425724523053070) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3211609) (lf 7010483405318030360596) (lf 1368199)) (node (lf 12416589993) (lf 1144046255204073477) (lf 8191210153817619808312) (lf 12416589993)) (node (lf 5973352521) (lf 954875276826361932) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 1130525564072607792) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 3277185) (lf 8191075027137100775446) (lf 2214731791)) (node (lf 131953275011240) (lf 1116994970222805038) (lf 131953275011240) (lf 131953275011240)) (node (lf 131955422757008) (lf 1135033558256894038) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147479) (lf 5903597691702104670220) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797333) (lf 1116991672560844852) (lf 792718202986954778) (lf 2214797333)) (node (lf 105015777091735) (lf 9371900851529957670964) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354006204568) (lf 882783598934523918) (lf 136354006204568) (lf 136354006204568)) (node (lf 8523817073) (lf 7231979437793722482700) (lf 8523817073) (lf 8523817073))) (node (node (lf 6375530511) (lf 112159112151116) (lf 7674737335355692335136) (lf 6375530511)) (node (lf 12685107381) (lf 1116994970223034426) (lf 12685107381) (lf 12685107381)) (node (lf 15503777959) (lf 1130517866014703642) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 7305658328797149446158) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253509) (lf 3391845) (lf 6936768486617095995412) (lf 1253509)) (node (lf 1417261) (lf 102266124582956) (lf 855787289467928636) (lf 1417261)) (node (lf 51132727140421) (lf 1080976068271964236) (lf 51132727140421) (lf 51132727140421)) (node (lf 958563) (lf 1022424880169648188) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 94567060389932) (lf 7010591492808599076886) (lf 11879587985)) (node (lf 12550856883) (lf 136347495546926) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369429) (lf 9298240003512342544486) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131065) (lf 6493929530858903093260) (lf 8121131065) (lf 8121131065))) (node (node (lf 7969822190145161576596) (lf 12483354682) (lf 8191210137324945391642) (lf 7969822190145161576596)) (node (lf 31339772813353) (lf 9297996782744185028662) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294605) (lf 1130491477332590612) (lf 51133398294605) (lf 51133398294605)) (node (lf 3178761) (lf 7231790287708884205582) (lf 3178761) (lf 3178761))) (node (node (lf 11476983971) (lf 8926298190) (lf 6936804524210208047140) (lf 11476983971)) (node (lf 69823216672815) (lf 136353133035596) (lf 69823216672815) (lf 69823216672815)) (node (lf 909387) (lf 1130517866417356832) (lf 909387) (lf 909387)) (node (lf 3277113) (lf 7969822180245194080270) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 891790797719519246) (lf 1335429)) (node (lf 56628540153895) (lf 119855827861590) (lf 855775194840023078) (lf 56628540153895)) (node (lf 46734412161093) (lf 14630469718) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023323630321834) (lf 1022439172210409508) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 3391859) (lf 7969849205141493235732) (lf 13624369291)) (node (lf 130304812884133) (lf 8855355984270085161004) (lf 7674737351848366751806) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 1144034160575987790) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056419) (lf 1130522266477199422) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 9060401198) (lf 7305793441184017317910) (lf 14161240211)) (node (lf 99517816152213) (lf 7527109350565335220276) (lf 99517816152213) (lf 99517816152213)) (node (lf 972894631594852500) (lf 846753702403866636) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2072701) (lf 7969714092754625363980) (lf 2072701) (lf 2072701))) (node (node (lf 12684845197) (lf 704517) (lf 6789194540624220913696) (lf 12684845197)) (node (lf 1116994424494424216) (lf 1116992771199778870) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14967054545) (lf 1022408384944848918) (lf 14967054545) (lf 14967054545)) (node (lf 3162391) (lf 6789095451536813932558) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3375445) (lf 8191029990041315360788) (lf 565253)) (node (lf 3288670247) (lf 126452897726564) (lf 7674728336952530599984) (lf 3288670247)) (node (lf 56630687948871) (lf 16912449636) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484269) (lf 1130507971886301232) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 3473789) (lf 7969687076654419230742) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 98961818288174) (lf 936857580318883910) (lf 91277957943849737030778894)) (node (lf 44535523155985) (lf 8855473099850629562452) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852564533) (lf 124807858061382) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838659603) (lf 918833288956182580) (lf 7010483408616565243930) (lf 5838659603)) (node (lf 34638441930791) (lf 8855355988668131672116) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603593) (lf 1022401787338113038) (lf 48934106603593) (lf 48934106603593)) (node (lf 115457101795695841518534718) (lf 8191147079233580695564) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4228128791) (lf 16107233392) (lf 846764697050382368) (lf 4228128791)) (node (lf 9224227824150620029098) (lf 138550948364346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 1022435872735952918) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 7674566188674247294990) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3342681) (lf 7969714097152671875092) (lf 204817)) (node (lf 3154485291) (lf 11543101484) (lf 7674737348549831868472) (lf 3154485291)) (node (lf 6107553867) (lf 954875276960628812) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 1130507972423172152) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 139647037456389) (lf 6789149499130388987926) (lf 3288473613)) (node (lf 1080961228892078224) (lf 704558) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5704933395) (lf 1144052852273938518) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 7305550241306580729868) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972959257) (lf 12214255621) (lf 828747000005984282) (lf 5972959257)) (node (lf 135802102669463) (lf 9298140896832749518900) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961290) (lf 1022431474152505358) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 211114689265776) (lf 8191237151226128269324) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 10551960982613844508686) (lf 112159246434380) (lf 936836689597956128) (lf 10551960982613844508686)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 16711999657) (lf 1022408385615937568) (lf 16711999657) (lf 16711999657)) (node (lf 3309873) (lf 6789194530728616263694) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384601) (lf 3539301) (lf 792714904452071444) (lf 1384601)) (node (lf 33538393350157) (lf 112161729380396) (lf 882808887232200764) (lf 33538393350157)) (node (lf 51132458639373) (lf 9298239989218691383372) (lf 51132458639373) (lf 51132458639373)) (node (lf 974947) (lf 1022431477239513148) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1035922481221517356) (lf 7969822184643240591382) (lf 1204243)) (node (lf 12550824083) (lf 1117009263874179118) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076821) (lf 9372081032898448162936) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130745) (lf 7231799293808627335180) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107127819) (lf 102263641784378) (lf 8191237158922709663770) (lf 6107127819)) (node (lf 66524279119897) (lf 116560447045686) (lf 66524279119897) (lf 66524279119897)) (node (lf 1567303803656110156) (lf 1130500273425743892) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3293449) (lf 8191020979543525720078) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 131950455947342) (lf 7674692301558441803812) (lf 1351717)) (node (lf 12819316918) (lf 704590) (lf 12819316918) (lf 12819316918)) (node (lf 614443) (lf 137999447457824) (lf 614443) (lf 614443)) (node (lf 3391803) (lf 7305757407988951777294) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 8191327224318187470862) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 131950321729622) (lf 7674737338654227218470) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 16643981398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194637) (lf 1022421580158320678) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797105876965343236) (lf 3539315) (lf 7969930269934786052116) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 954857684774584364) (lf 936853182272372798) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 1135039055815114830) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859763) (lf 936856481277018180) (lf 1859763) (lf 1859763))) (node (node (lf 10182981044251920580612) (lf 126452897726510) (lf 8191237156723686408214) (lf 10182981044251920580612)) (node (lf 101716973625493) (lf 9371783757939645825076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070629994644) (lf 1022424876948422668) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8389500989) (lf 6493992581253686394892) (lf 8389500989) (lf 8389500989))) (node (node (lf 12684796045) (lf 14630821978) (lf 7969786161343779700768) (lf 12684796045)) (node (lf 33539064422427) (lf 1135007169977810998) (lf 33539064422427) (lf 33539064422427)) (node (lf 14899937488) (lf 828744801452490774) (lf 14899937488) (lf 14899937488)) (node (lf 3490079) (lf 7305604285601620901902) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1613957) (lf 3490133) (lf 7674539170375017906196) (lf 1613957)) (node (lf 3825606697) (lf 139647037456484) (lf 8191291214212866113584) (lf 3825606697)) (node (lf 126457193447558) (lf 138553901154406) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584211047) (lf 1022425978875985968) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3383707) (lf 6789122477532624715798) (lf 5301985295)) (node (lf 62125695672361) (lf 1144013269854748718) (lf 999913472794525776) (lf 62125695672361)) (node (lf 101553901283135817486237712) (lf 9298276022413756923988) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712114357) (lf 124808529150032) (lf 16712114357) (lf 16712114357))) (node (node (lf 83573018345606) (lf 954862086109429812) (lf 7969714100451206758426) (lf 83573018345606)) (node (lf 34638307581975) (lf 1080962874132250676) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691760790363645214744) (lf 1130494775464869902) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140203773386943) (lf 7969822179145682452492) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858209) (lf 16912449541) (lf 7674701306558673305632) (lf 6375858209)) (node (lf 9224227823600260169882) (lf 954865381221711930) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13134568224772871192612) (lf 1022405086678351898) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375405) (lf 6789140487533087719438) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598041) (lf 3473755) (lf 7231862348601457147924) (lf 598041)) (node (lf 3154468875) (lf 98967589650476) (lf 936849883737489464) (lf 3154468875)) (node (lf 13758980235) (lf 8855392030659290234956) (lf 13758980235) (lf 13758980235)) (node (lf 7583965233) (lf 1022431476971077688) (lf 7583965233) (lf 7583965233))) (node (node (lf 5436219409) (lf 11543085061) (lf 6789194535126662774806) (lf 5436219409)) (node (lf 3959873587) (lf 16107044910) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 9150666044325327929434) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 8190993956846249820172) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393367) (lf 100064618463286) (lf 7674692296060883664922) (lf 12416393367)) (node (lf 135801968320663) (lf 1144013269855141940) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825607806998102042) (lf 78071970103310) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195139) (lf 999876089399181324) (lf 3195139) (lf 3195139))) (node (node (lf 158331889188880) (lf 1035940073407561804) (lf 7010510435711887654948) (lf 158331889188880)) (node (lf 1564735) (lf 9372080998813587701818) (lf 1564735) (lf 1564735)) (node (lf 16644882600) (lf 1022420480244023328) (lf 16644882600) (lf 16644882600)) (node (lf 3522869) (lf 7305703364793423233038) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1812045835) (lf 3506535) (lf 7674674278363839266836) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 119858310889516) (lf 8191246184813662093372) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 1117009263874179150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811059) (lf 1130522266342981692) (lf 811059) (lf 811059))) (node (node (lf 5570207763) (lf 1135001673023848492) (lf 7231970436092025864214) (lf 5570207763)) (node (lf 33538930286629) (lf 138546787303470) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632852) (lf 124808529403984) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641107641) (lf 675616916093714444) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698111123) (lf 1135009369739460666) (lf 8191327230915257237530) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 126456051843126) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232909938767) (lf 855765299705135124) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 6493929531958414721038) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 139647037456462) (lf 936838888621211684) (lf 88255274378863047984037892)) (node (lf 17047216310) (lf 16107044942) (lf 17047216310) (lf 17047216310)) (node (lf 2056429) (lf 1022413883442593828) (lf 2056429) (lf 2056429)) (node (lf 3522875) (lf 7231979438893234110478) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p38666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac42b8866d05962b6c9eb83e90e461f3c39b4d1b8e2230e262dc7110c0e094c2e9870118b6346c0ee93ef0cda35dc61c4e47843238226bbc2b927de1c1438a89a5175e30c42d38caf0c8e1b4c2be82cb15b60f7412e83e9070a4ce410c8b7c9a37346c62d82530c0e1c549f783dd0cda0e143888715134a4fdc65780ef1c99346e62d82530c0e4fbc33682cb27e1316e62d87010ba6094c38887150cb601a40a2838d02d20e241ee826f1a364fdc6bb8e471c9b0fe46f24e4781b60b1c3eb81df10d21eaa704c7110e2a0fe49fa4d1b84de1c4438a866b05220a2c1fc822f27ee3a5c71080471d22346c704844f006203640f2806303fe38de3d887709aef1c541c4871127ee35da62dc253186e1c44303871527da19b49f7838927ee316c11b8d7787f238da62dc25327de059438083c118b608ec2e9836d0e221c545d78c3918624c042d786470da61acc16e83090b924ef43ee4c5b8e261a643438d771c8e146472684f718b54fde3888715175e30e41f28b7ca7eb08bc71053ef934a133465753ed8e02174c12987110e2a19ac9f783dd070a0e349f68c38a7e74b643f053ed8572269465780ef27d94fbe15c82cb27de4fc64d28caea7df1c440b4838918724fb63828715175e30c45be8adb0b4e191c36983e5042e09742be9338995f26a403c477580c61dd44294c5b995e15cc2638c5aa7d34fa43b953eb889e055c2a284c510a24fa64508830a7cf0b2c03c53e5947a28fc03c53e38e221c541fe53e181ce01e29efc4cd00f14f7646293bd275d4f6e0b68078a7b3161464553d7986e18ac54053d584b20f1c1d353d3874e4f2c2af53d186d60d8c087815f027d147e11d81fc8a2f145c345851ea79f10342028514a5a70f4c96953cd85ee0bd49b153cb8ffe201c43153c98e221b9432b8742a7631b749d853418e264d029e3c70f26814e469c88742908b229c42253c590d620aa9e1c0f300f14f0640387fea77f1f949dec89310f94d1e38683e5268d4eee38682df07c60e8a9dcd2ed115d4ede9ae8616904722fc411534f8b5e4d3a9dac0e501894ece306869d0ad54ec609c8344a75f10dc2e353ad884a00ba9d5c3d50e2a1caa9d4c62f0e4d4e9e1278396a74b04e488953a385de0ffa9d0c45d09be15aa9b3c715258a0ef496382f505ee4d9a974c7150e521cac34692e8a73f1ea49cec77500c54b1638a861504d609b4962539b8f4e4e6645087eca72f09342f0485590aa1fc643487f0a72b136429753938b9e177a9c8c695076d4e3e44385f8a71b19543a0538b8e521a2c2b253658e2a1a8417a82f726ca15b2458c7151162159a9c4c715030a15a42b3861511631a841df47678ece22c29bad37510894e1e34686a10a314e0e31c9382a70b099c1e9938381660a829c0c8bf10b14dfe3608728a6fb0f5438a92dea6f719543a35379821e050a9bbc4e109c600ba169c25105990b3e1698075059d4dd645388c28b9716bc2e553738b6a16e4115537190b222042ab867d0bf11db63b688810bf14dbe391936d8bf222bc45f888090c3090c16647698ed221829b5c0b305454da6459885aa6cf118c9b2c461005d4d8e22f845b005d4bae975885aa6c3025c2078117005d4d7e9a988c2a6bb16dc2dc802e903f224c40f535b8c724c529acc1390a654d5e26a856f0aad4cee0f882ef04611f3e99d88bc8ed71dac3e753558b921f2e3e59353914e21ea9a8c25705760ac21c9c3930bf14d3e21b85caa69b21f44498846a69703ac16a53398e6e4ce415853498bf2217c4498886a68f0b7c1d1534584ba0b7c1d5534382c204f29a0c6c10e494cfe2ab847f1037216445f881aa67b216499dc8bf115d1f3644987cca6731f3444988c4a66f0324063802300e604fa99ac10702654cce0278228a6630df403187ef0eeb22343ba532f880a10fa2e6c04f0b9a08aa199c03d048207a4106432986521a34199532d821a042c351532b85d20eda994c2e706c94c9e2cd866ca64b045c283856109d14c8e01d816500f14c860f4820aa63f09342ef531780a24c5a98ec04f04ca08aa98dc5b7084d473e12182410539471e8e38447088a47228e3d1cf0896471a98ccdeb088e37b298bc40b08794c5638a82670c2d0006005800109f2107a989c04f048a01e2988c23f06f14c3e0c9819720994c362b18616a617014403c53098b6a1c4437286a2a60f0e541c786bf06614c160c6819106614c0e0cc819d06611ec645687b0a5ff090497f5301871a2caa97fc04f03d208b297ec04f048608ba40ac8ab102919ce38386710ab60e9442c867325f71db445787228ce31c1c3fa87fd0eda1da445788610ab2156c33885e90e454be61f380bf03ad4bde38486d707e21cda97ad2f30e4622bc3b687f5112a0e8c2fa8682a5e717942f5868307464bc644c88a70ff14bbe2a385a2a5db22fc3fa52eb8ece2302961d2c30ad94b562d686b70c4e4b52974c603076d4b9e1748330a5cb1c3c31b83db0d761c9a971c71308ba15aa970c13103494b7e31a872aa5bb05e41d552db91824b6645987f6a5af0b741d152d583f61702969c26707754b460bc825d0ab21a041d548838bf223041c9c8b311050e461c9807707214b3e38584d50ae2155a966c70b02f20e9a965c8bf11791cb6360872ca5931da446352c78ad61a841de52c58ad64b0e27284e7005d297612e825914b9) (ReplayFast.packedGroup 6 0x11d45f1857117cd130610a897f0aaa1f3c303866d0bb235742608d031ab215340da81af1b6a373c087813e8fdb191c2e344c181ba08544bf85550c0e19b43e784a31aba351c0aa87110e2a196c37583fd0a8e077c3d387a90f56228444688690fda20cc46884c309821d64030844b08ce0df421683f11d1936762ca85a49abb128c343868f0bb2181c2aa866d042a25fc3e787110e2a196c3818d9d019603946de8db1106622343d48de91aba06ec1fe8e969bd3055c0ef4dbd8c0e155433682150bb225fc3e784a30d1e1a1c3818d9d01ca1c4438a8d5903760ff47484d9d80f236f40af8db51b3a06dc7484dbd80f2051432d80dd1b6220cc44687a903bd36c626184c1089e111c22584671d6a3a9420284269b3b0e24388871507f11dce450877300c5359e2618d63a7d2018a6a3c5d90e02153403c80e51a8e1c4438a81bb1cad35560318e3703f9349643888a7116924160af8078894725fc10a87cf0946174c22145a79aee241438144a3842a25fc2aa87cf0c0e19b42ec87130e221a3c34384a30b4e1c0c4828d25093a35542ca8dfa8f2f22ac3cb4d558d1e1a1c3818d25093a127c38987111aaa03942ca8d669aab1a3c343870300f2057c1c487130e221c542ca83fb1b7a06dc74d4d25920a1c4c38887151bde349403c815f071236d40db81b90b2a0fec74d4d258e261c4469245a78ba617642d387130e22153403c8d2581ca356425385951d85340e0728caf8a9a01e22d3c49f0c22153403c80eb01ca340c6b1849708ea2f9421b8bea894708544bf85550f9e181c33685d30bb216b438986111d62169c29a854d00f203ac0728d251aaa128c2508eb9092e11d45f28beb17ce13644f245a78bb2181c2aa866d042a25fc3e7868f0d0e1c0c48287130e2216542d3490582d232ba19ec6490db64ebc43c833d112f22cc44b86828f9f174c48287ce9adf127c4af47cf809a1a3c34d804f06ce1f3c4d749058d5e188c2e98d9c8aab08544bf86af0c46174c2ec85ad0d1e1a1c4828703099a35bc2aa868f0d0e1c0c34c93230a31364e6c98a6f078a297a6c9c3c707922c526b7c9050ba617646d8868f0d0e1c0c35786230b5a155434786870e061bac03c9323028a05a40af8d6f098e10b26b7cd6f1b2603e40198df31c4e37a26d8c68f0d0e2414381866b0d5e174c2ec87130e0a1c5432d86eb098e10b46d88079264605141c683891c7a393c6138bb1181a2cb45bf857109aa0b741e283e50dae4bd2727c6af0e261c1438a86d31c9e30245f18ba9164a2ddc2b982dd078a0f9497a84d9180d393e36986af0e261c1438a8e4f083a2c845b98be7174a0b6c1e283e50ae2135497a4e4f9d4a361427b8eaa9c7b1c443ac8c1517e6234420e88691c7a1eac720c0db03bd38c601b8e2789f2366408f8e09909e1e36456878c9b631abc3118d9d8b5a1556027855490a3151442888a11a69366622685449a7f1df43b84d358f4e077a482c4cd0e0219ac2ec854d0b2e4e7c985804d009634fc4828d9d1b7a34d46d882a9094e243a482c04b120a35546cc8d66920b34fc026868f0d36013c1b38e091b32399c4828e4e9b3314ac6cc4e09809a1a3c34d804f06ce39044828e5c9b331c4c38889eb144a161450b4d3f809e012c0268d3f1b32389c718852b094e27aa4d3c41b2661241619d82a9120925fe2ec82150e261c4434786070d0e25fc3368e090e06269c9cf47d3a7321f4a9cfc54d27bd382670487110e2a2edc99ccc4d07d22b8a980c8a70fc538262e985d92672382498053398c0e25fc62d4e798d6e226645388990d05382603483891c11391e45088509c0f22ac3c3497f8ba6176410a868f0e2a1a1c4bf87031cf2381c03483891c8e38267048c3f15c608645c24e47976e0f945c24e078bb2174c34786870e0639e438a8e07070a2edc4e28ae3187e2e141f48e469c0f381c980c9c500f1381e38a82cb04222edc38a83dd15122ccc1e18e069cf31c446264e0783f6381a4f2c6d90a5a4d342e3497f8e223134380866b0ba6176410a85ad0e2615342a38e21184225fc73c8c2c92ff1b543828715009e25fc52389e50c8e1cdc9ee89fc9cf3184403c80eb092e10b473c4e7f905e1df6456877c9caf0ff472b4e7998262fc420e856f1d5539ae1fe83629c4338842c093d89c43331c2c58c949aef05ac657c0ef00f1279634d868f07be0f941f48363158d269e5198a550042131c2cb854713ca109c4fe8a13083a16142b792b48aab26bc38889cd0da6191c38989a10e2a25bc382890b07d209743e78385126a0f1416e83a30ff61fe43ff8893114e201c4438899119217e434185550e6d1f3e38889cd0e2a25bc48583e907f2256c10c8e20842b17646bb87cf260230dc38a93d71cd6174c3358e7f1cf2113c15c87110e0a1c544d28c39175e269c4d18caf1862032c16580ef0b4e191c3698a811bc22b6c2be825902ae0fa499c81df042a4e7a9ebd3f105964f5a980cd770c0e4c029ebcbaf078e2a02980d3ef0cd93a1607880789cd71c4c6128547181615c47424e4d815e0a826bbc7cf186e35dc1c487110e2a0fe49fb8e6b26020f145d74d778d1e1a1c2a687029a37104c27e4c5b899a19b2514ca29144e01e23e7c6870d1e316c2e985d90e0630dc1e087130e0a181c38a8d1b134a30945d78c310a8e153432386d31832302c9f78caf0b02)) (q (ReplayFast.packedGroup 6 0x24404986169bef311457182bb1511110622085b7081a1a8a6f7c60f1bdd37ce0a98e309bdf183404c935c9bd300ac01184649bcb103c232802309d137860d581a5011202d2415c7090c9a12ac39b92c91055373e0738dc1812603125ebc70b0e1a2f5a6dec5910b1e322a6dac62703f609f26d8c70b0e1233a26c2c6bd0a961c0a69dc3891a75357613383d3031e0a82260c6bd0981356665785a89a8f05840af87029a7f1af426f86a29a770e1c03c4d21987e10dc6104d0da0aa3d9424f9052948b3db484a849f2125284680492a1093e4a6a501d1bd1f62127c8df49d3809a013c1b549499f6643140e091389273450486681c11f7524b62d7864b0db608642e448bd82a24cc23fac03b007e1fd2443c5ad10da16f243ec6df0c0d1fde3fc86dd0fc704e445387e306851f1644987c48feb151c28b4229807200fc263849a80cb2704383803b007a08a434485b50d3e01943fa89a5121225b44d687f71262188c357887b06620cbc4ac83c106da0f8416f82190db61c8c1a0930111691fd603282291382085435986910e0e2694484896d0c460f143fb8723115e22fc3fa8a3d07be0fa450847f78c1a1a74344803b007200fc24c851d130615d44c8470588ae4b3a032c06500e208a49b985b500da00e401e8909135a1c14498887b12720f344ac82cd11c2086470c8d1104ea37f2382c2290b6a26b4484806500e24dcc037803b007a0bec3828959071e086470d8d73060637f2382c21504521a4451889c9134a16d44e08705117908a601d803d042a08a4443892d134a24244b689310b5a193c12e83e910f625642e986d705be26b410c85c910f221f445988930fee1f949a3834107820db41944941879e24e601d803d0d7e4b9a443c887148a24b601d803d12621afc4e948878dc621ec4a9938d1462174c009806d00ca030c4818949125a005400980650032164c4a2818b0882250449c8179017e10dc7cf4229910e174c501806f05f601c41c78065002e08a401d803d121225644d683ef0432343490590650606477a686c72f07fd280e0388887007e01b401c80130032085450189c90dbe4e3432a8607264e164c2cd82cd0936119498a83f69407221c10a8a03148b272436f83f70c0d28f612e92d6940708544e486df0c0e00ec01c8a4513f70ebc0d14887842a1b8c4fd8d0d140628f44d289c10c4616b43598707007200fc484896d0c9e0fa41e2825d05ba0e8c3fa87fb117e224c45788870e4617e42288499130611b423483fd1e9d28f650189c10e0a174c4d288bd8d6622f2501c2150dc627ec6868a03147934360368071271a19545188d0d059a4c9a501c2fb138201b40098065002e00f403882151406348416683dd0ba608ac47083c903f647748f389090552030c7e04d21842a27ec50186e31392343601d8039002a004c00c803f271a19542c9859b264e062c24d81a908ca294e142861694071b8c51889c893f7269437189c105f608544fd85d314060f74522c03b007206aa501c6b31462272445ec8e103f624241f986230e0e26b436989090c9e16b42de886d117e22f4501873694630fd43034a118c0e2722501c591131527ee4e086230b5a1b8c3598707007200fc10a89fb0c0e2724484864f140625b41e2825d05ba0fa41d187f50ff622fc44988af110e1c8c2fc84510932260c23684691e9d282626c85810ab120a6449882894070bbc13383d3076d27ee2e989ad07be270431185ad0d661c1c01c803f0e0a25b448483c504ba0b741d1864b0fea1fec45f889310da22bc44385bb0e4617e423484510932260a43dc6bf10f5278e386825d07c20e8a382c039007a1c124efc03b007a274e17483cf066121ce18487dd90e6224c3ee49cfa5224a34294910a92ff09f44bec871114e1f0a4bac60b0cd925c63e687fa91034bc4341487b807600f4173887a856b192c36d821926aa0ad243dc385065d1f3e0fd8e048f0f34fc031470584ce0f4c15146078caa1d0a2aac4df0a39128e43d88a7104d08562518039007a085430985550cd60a7c263803b007e174c2d687130e221c1434c87150d0e1e1c31286071462294c4be8a4511fe115412c86470bf2221c449885f098227ec508858526ad181e312803b007e16b438987110e0a1a6438a86870d5e181c3e74859912621ca3c3c03b007e16b44f389df12e2278c47389d90c8e096431186af078e13044e787870b0a115c2b892fb26e115562518039007e174c10a8611092a15544e047cf89821e1e4ba88ed13a628545048a03078e096432384550ae64dba303c6af0c4600ec01c803d007e16b4382869b0d0e10742ba85bb1a4236147068871114e22d439183c104f20c1419888da8aab1abc311803b007e16b438987110e0a1a6438a8687133e27244b689ad1306191c22a85730982264420e84d50b7621b443888bf114e216444088b50aba17e41cf87228983151c28d44a38982128c2ec8555042a25fc3e786870d1e181c33685a70e221c543c380e500f24f8c6f28d0d17720f8c2a68b8707121c0a686c68f0e2a1a1c2a687030712340e1f583f116c91e1e303866d0d0e1a3c2d38def0e221c5432d86eb1a76034c6818db107fa20b44198de5115622343c388cf0eb2351c03e80851a1a37040cb8df70e4237826a3c04307e60302681c54d00f203ac2a38d0d1bde1c4c3088df7092e) (q (ReplayFast.packedGroup 6 0x1f4e3e982c6a8570ba419653d587a64f5214bc2970c2d50a60ae813ca7c7134c9f1542788ba502aa12c25905ba0ea2a11c63728430f6c393541f89a613f26b1c2e90d4512fe6b184bea83b0244064541b84ce3972a0cc26b282f09b49bb541582d201e2a09c45d0ac95046204842aa81f1b9432b8740a81b05c41df540b8c7202cc24b54098d7222629bad3750a5d501e42c85baa80b137c28a5403830a4d9aa00c45d030a15aa9ffc42f0ba14ff6202843ca75b04c417593ad0a394fee424888aa7f31aa426c853925bd4fde32b86e50ba2091c2f153f58cfe22ca9f8c1e30b514fbe0bc83a4a7db091c99953eb82ca0e3a9f4c41f1026018a9f1c5390a594f7638483eb05ba1cdc44b88c0a5bf107496f53d9817e40629ebc2530bb94f5613383bca7a70f3c1de53d1849e0e3a9dac45709b221e443f9369278a21242af84af038214ca9d9d369259d4ebe34286930a314ea626c8539259e14b4422885ca7434dec2ad47ff87d61ffc849539185ba0e929c7c1fb110d4e3604780c8a7171dc43eb82c4a5a3189496852df8ade4b7c442538591824dfe9b48884a6f74cf439153798c561c8a9b9c6bf06594dc609d87970ec54dbe0478fb2a6d7023c06253578aca4d563008724a6a31b7c3a047ed8db223149de87eca68b137c2b2534385ba0eaa99fc5bb267713f499bc83f10e94cd607380c6a5f7115c97d92cea65f20a442f532b8c6a1c92990c4d90ae64c6e22a8556a61f18243a052fb90be20a425552f5847e4cc2979c4d525e3115c2ab52df89fa4b7641d885ca5af043c09e52d384a21772968c41d0b754b263118722a58f09741d54827904e211429652c381ca031a950c2571125221622a8884910f1adc443433d8b5e0cf294dc70d27a54a36385933ea3bf0f9c96851dd8e0e4bd2713c2591c4d030e02580c293cb16bc4f24d3f93a64f4251ec7132585179e2f392f2856b16bc15a4a3181ba4faa504c6d9275d234e389938a91a31c449c848bf8e2a4b1a459c70d25b922b63898d3e91571c4451848a78e1a28f23f6c5af0fd922963848a0891431c349ea451f806a147a44fc64526a122760269336913718e49b5488d87c24d12442c70b26ad0006226800090df063c98743a78e1a0e9a2ddc5ad0b750476019811c8b8f16bc2e341ff806a07fa100c035040107f601a81fc884300dc210441f806e107a211c0370845028601880a0814700c4051409d8062027204fc031013d029601880a48277011409d412180660482060c04301810876023821c843f011c10f421b808e086a111c0470445049601981248443011c11041238066048a08fc033023d10ee024843a8873012421c45c98b5e17223e0c8b30f8120e6459883890d722cc4374841917e2212419c8bf108100464468010901f223440747b3911a1eca3c0c88d0f011f5644687d4902f2234419476191421d82406c8a110191eee45087ba8f1f22843c748079142205a3f4c8070fd11f7e40387de8f8f201c3e347a1900e1e82424c86b109120fe435883e904321ac410479f90d61e7a449c893271d21c645388a48fb7229c3ed483b914e20ea433c8a710e120164028866902720144094857900a215a41ac805106921a640288d29033201440c480390d2200a3ebc8690fad1ef643487bc8f6b21a43da489590d223423afc8ad0ebd21964568864901722b44054801915a20023aec8ab0eb91ede45587b68d07227c341488b913a1a0a444c89b0d05221644a86828bf3222c2fc4779911217e23bbc8850bf1018e3bc80628ee31ddc031476f8ee2018a3b1c76f00c500463b180108ecb1d9400847618ec200423afc75f002146f620e86250d6a120404d82a3227307dc2e047ff8ffe201c84ac8c90e6d424e2c483eb02f20e943408709074e17dc33d85f10e6e4196460885b9166216c2af43a38e1a0e8a1d5c70d07550e9638683a487531c341d447238e0e1c8a39bc7090e6d156e385855a8abf1c2c2af45578e16155a2acc70b0ab11576385855c8b7b16b42de45bf8b5a16fa2e0c5ad0b8137060258dc0a0a701349a1487d8e2221f2303c7110c0d3ece02593b49e9f18e49c242298c6208a210ac70f04293b0e38a92d29d731c449bd4eb58e1e4ea2758c71127193aae027933a8b9b090c2e64ea584824cca396c70f0e593a6e387937e9d2f00ec99a4e9180a24cba746c04d26f1399e38792de9cbb1c549954e5784824c82115c04f045508b6027822c8463013c118443f80a210fa21ec0510879110e02884428e8b1c443a247438e221d0a3a3c7110e8d1d0638887408e931c443a4422f809e08ba105c03d041515a638985688acf1c4c2b343bf8e2a0efa2b6c7130ad9159638985648ad71c4c2b547298e1e1ca20fac5b903e910462db84108193012c06445d18b6a174209fc04d027d050e0268142828301340a040c78096031a062c04b018902d601c80b4826700ec099413d809a04f2104c03d0411084601e8210841b00f4106420f807a083a213c03f084d10ae01f842a885300fc214442d807e10b21dbc715076d0ee638a83b887771c541dd43bd8e2a0ef2395c70f0e551c9e38787268e4b1c3c3924dcf8096373a5ebc70717ad36c63838db09c9f1c4c9d04e3d8e264eca71bc04f26e538c601f931a9c4f0f1c0bc867125991d763ae80109c1b25c415b4dfb95be086461d40c38186) (ReplayFast.packedGroup 6 0xc146bc5603819e355ab00c2a32bda0a82affcd6d02a637c2afec987083a26a2afdc30102a20472afcc11926b957de18294ceabeb055c0a78d8aabe700f401c82a2abe30354af7c07f013957b62dc94f6abd7037c0688d56abd357a46be82ff1ae157a618083031c0953661c894d90729579e01b80351c1535560f28d54abc7578c3b755e581aa037469355118f1a5442af1c78d0249578604380c4abbf19ac9eb55dd81f637caaedc65b27ad576644987fb0751575e03a8073072d36066c084f91d1557562da95d384a6177aae8c5b92b69573e97687d8ab9b05b41cb55cb809201146d755c98bee1572ae3c5b92b8b093410655c3849a0a7a99fc625083a4cfaae0c2cb0cd956fe2db84292b4638c2adec5b50b6e10faaddc8c125b20e92adcc5b52b6f01ac2ee55b584960832ad9cddb1baa0c0c6b64dbb9d763b1c2948dbaab63090c11555af84a60e3aad6c0770bb956ae3448724ab53218c9e083a4ab4f060c0bf802e8eeb1dd429f55a582c2153a9c9c2472725214e40788529d2f056c74b420983d20822ad1c6c12655568617a826b076d567e9f685d0a89f18e415141898312513aacec6a90b75566e071936aab3311742b453658d424d9251ec61504d609b451e559789b2157aacac41d2af1564e125821087a318bc1e89498a8c34c842b99460941316bc5044eb58d763ad2ac8c1cd1f5d563e0ae813eab1b1a842b092c5077d562e16d86dd108156260af8140ab0f164ca3953658ada118c9b253678ac24d9a69ac7731a69561620985baab070924166558185da4cb4198557f85de0edaabec893111155ee42c885eaaf316ec23e9577904221d2abac5930e8155ce1268210aae31384213556f905212a2ab6c7110dce55ae17386a2aad309641d155678dd21a8aa0bc6a12a96505c1de5565849a1772ab1c2ed024e0cb2ab0c2a505420814134802eaabf137ca1b555d8262145a994c6e3070a4ca289cc4132271556eaab946caab317640328078aaaf044408995558df61bd43515553855e086aaa8c30303f9553e08981110d45553607180c4a8db058409f449b8bba51b42f1449389361804249554b85ea09ac1de5549823a551e1bc95458fe21e4aaa1c003013d550601880d90ec554fe2448426aa7b54243b7553b8c06185424b553982d2038ca7640018002027aa9bc6670cc6185aa9ac31f026554ce3188426aa63195c3a4552f883e204c3c254af80ee52baa96c25105a954ae2fd8609092d54a638085e0aa4f0924151552585ce53ba246c6e70e890da6242848d0c2d0d861b4869506c1548e12987010bc55486283850d0d45547e0108078aa3b4ef444454e981c253a2a8dc1150d45546607380c4aa2f03e408f55158dea178c26384cd084e0084a76551383da0832a88c11d00120272a87c35706961a8aa86d4b1023d542e07d811eaa131e3408f550784021ebe10f87b70f5d1ed63da8792aa0b0cec0f2821eaa0701f406055018a1a10a2a7fc08729fb038406254fb8d3e1a441b354f984ce4f541e982e905ea0a8415194f784920832a7ac6c5026253ce196833129e3092c10554ef8dc60d8aa76c03f00f153ae6c98b3315120f0c5db54e9810e02d25a5c6b50d6e1aa45a554e7950e0f1c5da54e589b2134c65954e39102229aa70c6d10d9e2e62a6fc0d1019e4672a6ec0dd01a63eaaa6dc033006e00d482f4221846e088225fc235097d53660b28330a9af13dc08f54d5869e0502a69c119005d534612e82b2a99f07940fe54cd851a082aa65c0e50599532601f80390929531e0ae8140a98b038c06354c387e653063278736a97f07047d854bd8c060ef2a5dc2db28a952e61818f10a96f0bbc1b254658d625192a5ac4d328c54de63589378a9670bbc1fa94a129450eee1dc83bb0d2a182c3a154858c4a5212a58c7810f2152be03982d4a95b115424054918dc65242a55c10f027d52a616d8342a94f095ca245373870a4dcaa52c26707a60edaa51c6e707ea1d0aa50c60b077d527e1fb8742a9231afca48549d83f61adc2de467b8cf61cdaa4dc3c5114d4dce1739372a9331b0c393480390061d92a4bc6bb0e055256178822aa9270f9c12e88b2a9230e14381548f8bd61c8aa46c2e7070a0caaa45c0d5014952260bc83a8a8b718a4a2d548789aa1562a42c41d0b81514e1ff9452a9070f3c72e5453879e514aa19c131286552063b38722a8ff092416a547d88ae1944257547b8cae1742a3cc21927611a0e3f48682a8ef02fc22982b70ed71dac2fc54758be6155aa2bc6b30c56515aa39c6df0e8951c6043802ea8df02fc15a546d8dc21742a35c64728aa230c97b546981ba077aa33c64d25ed51963148722a8c704e4297c5390a5d5186314937aa8bf04e421b8532a8bb056c09e45ed8dae21743b48899118e17b497b545b8c562a5aa2cc6db277f086449693bf0681515e1e48722a8ab16bc36d8898a8a70ba41dc545187c62f6a950c6512541513e13683baa89b115c22a8c50a89709641e393baa89302fc32882b2a88f06b40d89110a88b0b7c9d853fba7f614ba9cac1392729510e30a82a0a883136426a8ca8a87f04e436e9394a87b115c05f8651095550ee16f83a4a87305840a047df8fbe1a0a9dbc245045d061e0c48187076a4edaa1bc6c502621462a1ac4270a2d50ce362832ca86305a41ca542f8a524aeaa16c4250a29)))) (q (q (ReplayFast.packedGroup 6 0x1f343f256df82be04fa048d38d019202441de56dd85be05e426c888128755b6e0fb96d8830f11743188186adb3188c35785bcadaf18cc26380b31136125c1029362adab5b44ad385670ad2139c231802eada7089c0fa56d189ca11842b256cf88ba02cc31c8498a6b711749ad54d9a9b20caab66c02d081a5ab2b65c20503e95b262da8a0b26b95b1e17493d4a273131c059953b092644e444d56c5899201e23b5c4570ed65122b61c63304ce0a72b60d54b27aa082aaecc25d0c961c34aec56bf84a6178ab5ec2571b695aeea51860b2afd5ae636f8742a39f099c31991ceacd7193c2c880bf2cd61cdaa7bc639289e53dc15053a188aa15cc9d056b78e561ca42fd86850e854ffe3128627151d234e395860111a512b641487cd0c8a02fca2482b70cbe084c9ff84acaad30b741e19568ad6b1adc3fd88590b7951de32894768a270bbc289561d829e58720c3c715030d5aae30896aaa9af00fca6b4853889a214aa84c1532a115886222962086270594189554982a255229dac58727694ea636793a8a8c71b74a3145ed8e1217b2a35c70928d511060288440a51b115494651df8e1a477aa0fc6b1283d559e71b9566a96b1b74a5a47ff8b121ffa96fc6b525bd5abe16f96aead5b195cb56568d82a25a32742c04d1d090a060a882808143034c05055f7846a57dab59c14f023d54e61299538aaa308f4aa8552984a654a2a4cc3d9293158ce0ad9632ad6309342f154cf846a533aacec61b2b3958062fe9600aa6b0594a9a5525870a5492504c6491411540e0669502a99b0924a6654df81a6537aa6ec0df29b953560af94d4a8b71874a2d54678b22519a446c70d11194c96204932491571b9c45555318dca54c210ac5ff04293a960f48ea49caf00f472b56af84b20f941d156ad8dca567ab55d51b012e062ab54c1b503723fcaabfc3f52afd5a161769684a79b4d8c9e6817d077958460a99610a87b161ca1e56a787b61caab52c6df1d615a8e9e583a8ad434bac39b569f8dd21742b4ec18d032603d29edc24f27b55a6612885e2ad2b225c3f083408ec7113c06f87628a274f54166450b8a16144c351568f808a05343b9568983ca07faa8fc0e726d5535e26384cd2a3e10aa87fc0fb02a6535a6d3c1590ee5001e01b880d0ee6001c20f405f80be43fc225844d220644146d390ad0b3a165c86091092d1e017c87f844b22061134882859d2182165c88480e72d115a3618181249b4f017c87f844d220a112c6d350e1a7ee176a02fc05f215a4ff48808449220a111c6d3d1030b3a165c86081b322110c9e010842880bf36946d393fd2202112488284472206438481581090a1e059c099832721a6064c779859d2182017c02d842d08ce5a34a8ac77d2c690c9e0b3850f049a10a418b83272a2a102435150e1a7fa44042239103089244142ce90c100be016c0309695011203b4245966304de5a6487081df0f521f54163865b099d5a6e2fd860b05395a669fe9101088e440cb4a848b01da5a5e33584cead2b4ff4880844722061124882859d023606aab49c7d50f515a36052826f04ea5a34870566381da598a9e1c25127855a4604b80950c2d5a3e0de936b1f055a3607982510cd60b42b06c0e72c195a2e8849689837a3e0ab43c24704555a16175802ead0700b41054405880a109a742c15d1d095a0622584f308de214e429841e9ac71c546b1567f8be24ef42e3567da7aa4c54b3dc18102fa4d72a0fc575283d11f6229847c99931aec9954c978d161a4c3814c8d992e32342c38cc8992f16342c18c96acf318bc9e342b38c8a0aca33ac6770cea17e2b3bc5af0c7e1db2b3ac7290d761b0c598567387e602fc7b65671817e3f6ab37c5b7085159aeb3581d6acdb0574b0794ab0ad559ae3cf88c6acd318c4128866b29da1242b33c43713c910e62258403093a10e2a8bc1472a2d59960af834f0279598e24580b49fb307247ec551b822e546ab30c4752cbf01f4066809e8437079410d565d806e112c9ce565b803a00540b38078acb31be437f932cacaf037469a5655821e0682b29c02b084d5516aa2837eaca3122c213564f8996109a152c02301890a6e14d8603054959360b580f12c55592e0f0816eac931ba42ef4d9982d63662ab3c029266608ac179956690a7214c29f564782da0e52b22c16d0e02153aa84c5412a12213ab21c0d908e2027ab20c07f013d58fe1298078ac7b137c2b5563b8dce1d0ab1cc245071d58deaa7813eac6b1e940ef44398a5610e2b19c107027d0d1e1a883470d4558c6126930aac5f137c2b3562d84a60e5ab15c015003a01e2190c013003601e2188c32106221a8aa88c77d2a2158a6aa28124ac4f11dc04f5625aa9e51b2b11c407084d5886024840327d10c4e099831306461a8ab0fc14f2a15022e045808d0c2d587601981df0f4a1e9c3c68773000a047a2bdc7210af508261208208aa7b00cca9e561b85260b3a050c07d08e20282ae0c6332b8158660b094aa9b3300e40748078890b03b4242808d0169215602b80590de20df442a8d98850303ec181811c84f709ec2f58280ac2f1dc43f88378ac2b00b4214561381f6054c27b9611823e382429f560f822604fab06c0910189582e01b844d2739508631b8689284158264358878ac0f023c9ae56018c1e5802b02c3852ba157a6026804f29f5394eaf48e011ca6) (q (ReplayFast.packedGroup 6 0xdc4a54537fa72a160c9bf8842b083099c166583f84ba60eac12d2ed114d5d56c128724a72b1b4429c85832729572616f870b02f2603cbaa95c8b07b04440a1581984ba6062c1dd3b9074560e61e3944b27734ee43915837b01e5dbac1ac583302560ce300856a89cf050c74684e6b0630994ae2582f8fb60c22ba4c6ab2e9160663149818b05b0fb4c0cc5af303160ae4219462b05302fc7fa5827807e00e424c4417882e34d2c12c68b0ac9608e3428606b0430f94bfd581f8b1e52d2bf1c4572fc551d645a88af11324e04a3a581daa9e050ab73d6e7108d606e96c8767291e0e8ac0cc21928ed5726ae483aab02f1c3412c971b88a65c6ac0ac6ab25a108be123822eb0270f8c16f870d09aa05e4c07855f302317dc2f988811165603e1f182df02f25d02c06c3e7114d602e72b8366b013186c15d949d300f25f46da580585ba0c32c01c13f06c11f760fd949d0fba0c32ae7c2dd04b207ec1d495cf061960061f59568afff0fac2c797b111821cdabfec589270a530abe4c3d52f915fee31397f6aff321742ab52dd89fe4b742ab57f7aad207ecb5a57f58c5e5262bf9c62f0e555fc636183d90e515d4e0bc870d29265d043fc97530abd507e42f82b9105219b4258943ca66f10749689337283d5fbe32884530ed95f4e1e397d326f15fb6bc3885eafd705e42b892cd0ffa4f043b488bb2fd55e1e22b9786afd71c8c2f496f2802300443d457e98c160a82bf3c633053d5f9631982a0aec316bcbb057e3886e4ea2bf0c61b11255f7e9769488afbb06940d58089031557662d795d8afb706149ea575f85e25d7abecc1852d8d5f5e30a846108c657cc01757d58c5e1c92be9d3b911414c3e2b385690d264c3abe8c2df2f9f52d426997cdaf62210a9b6c5af0c924db2be5d2d92f320e4abe4c7290d161a340c283bd0c2a15aabe3c03d00760cc28ccd19921c606d47ed5747903e21642d686252e8e46f2be2ceb10afa221442f885925a15f0e1279430af83161497957b18e1a4b64bd857bfa5d64bc2265c4cb26255ef62be940eaf7718d4a4c57b987be181abdbc6890e4d5ed60c292c4af6702c416657b1af32225ab8ed71d28915ebe8039113036a470a9e6c3d705d2099cb3e889b040a4f32bd6c17103495eae0bc9708aeb30b9c095838306595d4626a9750a6771aac20e933b2eb1030e07180c2a5bf135496f44e789ce4b8aba4c4d32e915ea6269852eaf4f131cbd2c6312f47117424b57a187fe5292bcfc42909315e7630686a2af0b0b7c3589784af371ac438384d32e9d5e662fa867f07455e162699784af2f15fc38257958ae2521ab79c5712de54f4e17493d2af271a2c2b55791883a11f26c0cd811d295e3e05982ceaf1b114c449578b83824082bc4c43720015e1e3288892af0b1b748ee5783809e01442e857818c2a0a7abbfc5712efb161c979447f88aa11fa44fc219113d5dee73f84bcaef30f4ca01577783d208aa2e4c63f0d9a1722bbac3cf28055dce07d811caee300cc01b8502aedf05e4b8756e98db216bc22b857f086e5ba43bc574f8b5e5d3a3b2c7bd0ec95db625a847ca91b1afca46576ba77a2822bb4c4f923b15d9e31385baaecb0f5c059953b270555deabb94acaec713f441f888aaec319243b654ad8ade52b2bafc2f3005d5d762ae975b8bee0e9abacc41d2b393cf679e846f1e755c0630d84d50d56115420e97012b3a05c443a8821107e1204281809b023606a2b51d6a32e115d5ea7481a2aeab1fe42ae97538be62262ba8d7412e115d3e36c8898ae9b0ac43e585c8ae97219c3bb573b81665bd4b9d56cb85d65b2aba4c53909fd5d1e12a8892ae8b0424099574392e25122ba0c70d10ba218c44c93c10bea0eaab9fd26703923fc2b84c56f2e115cf60bc929aae2710dc9da8a08adeb0f5c0f0812b2e214206b8990812de95c8638681790ade1154b90573b8c72182ca95944f2be6081cb6256cb84ca5b2ab9cc6010c2a0a8ab9bc17908ae4a6ab9ad4ff034d5bb6b76818aae6700f401c829aae63062c08481aaae5f164cacc452f8d9e14bab96c02b03155caea8d818a9e83497c2388f40ae1716bcb855729a3423f8c0da90e8ae4f01dc03982ccae4b114c240572381d602d2b90d3492e115c7e29c8cd6ae3b4da43e4571b8c5a224ab8cc24f05995c5e10282a2a3733ebc86081cf23715c560879664880f101c2325713adea13dc27d9252ad533eec86681cf23b55a2eb4581b9036a3ff28d8d6a92361420683e84f3210146c68d890bf039e3eb2b54d6a921f606f47c05711816606aa82dd02520b6073c7b2541b879a506ab87c4d50b0e115c2af570d8b0e22129b2c07500e60e5251eca3d26ca0ef284bc4fb212d123e243848f0c2d5c2e10c9694ae13135422a855cae0315bcb805707908221b2b82c5fb0c121242b81c24f07295c0635a861b09aa107422a85bb2af61572b7fc1ab01d637828dbcffb236e06d488356fd880e10aab7dc3ff077148ce91a907109ee48cab7cc16702654996122822aa4b3499487b852b24b15bde04b8089092d5bd6931908309f24952b79c4d50ab9339e20784e8916322c430a85689947339c651857f19a95bc635083b10ad55bbe2498497007e4d8a2e5c649086e4ed42e556ed804e13a2b75ca3d26ca0efab74c8490a655b9e9de85caadcb490483b84f924715b8e319866cadc3) (ReplayFast.packedGroup 6 0x320a297d463227214bc3868399066a0fdc9e48af917ce2b645fc97cd3032309a68dd46322721d4429786ab0da20cd45f689b7136615d460e84d31a36164cb6a80290272050c897858d17fd518e89c852f0d56040c36882df0e1a2fcc2ba8c2309a614e4bb1513995f2518cba1982f185a164c1cc9138b06f18242b2582fa8c62be46169743184214e42698593281e311461f8c030c7e10dc2c689e4ae87040c626946395f2222cbf8946307320cd4ba1859331064d5e342869326ad5d0e1f19742af9b0f8456c5743b05e2ca2b53c3711669518e08197f1166a222cc445139866a320e1fb8eb895f314bc35586d105be0f8c0bc98352ea22f92445c6372d4d14be89c888b078a14bc35584eb0da21bac16f870d28c6195431884c7312619b42be8593057217941f197cd19062be412e97432935179626a857128ea1c8c2f285e9113221749675463a2721d4429786ab0da20e6419a988d28c630a2c17cc25305e29fa89cd1390a5e0e6419a983728c630b2c1bc52f07320cd431a8e670e4a0f0434298830afa14bc1cc833528c65f3460b57d1a5b2278a89cd7d1227260dabe8c52f0d561b441cc833526561a14be89882b11b13542b895c88a5f14bc3a8888b078a1c5c1b882fb02061bac1cc83350722311c26383fb07c649141ee9427249a1f9e2b88c2e8a5f222c1b8810305be62341f186d119ae134c09c8ca5068616343f388490a5d62364458e6707b662261f18103187260bc5455885898e60ae24b849308b610a2c09c4c70cd95f3e390987cacd321744318899278217d41d44ce98b2633a2445d66911160e6419a94632f9e2ca2be8c57d30255f3e44586ab0da260d4593566991166232a09c6312cd219b2674ceb10d26504a445cce911155f361f186ab0da25f42674d7bb0d5613ac36886eb05be0e6419a8ce90ae21d4439097cd28c660dc61484d307c6624cbd8857d30555f3667487210ea25eec35584eb02061b4437582df188e0f8cc4998370afa5f3a674d7bb07320cd4674988928c644e4616546388ba164cc428564a2731aac368983499d35eec0818c4c911744e43a88ce91116623c26986ab09d61b443758b2f3126164cae48b28a27333a4445988f09a61aac36882df07320cd45998e6726560f0434298830afa0f8cbe6946299d36234445d88f19d262443a8853909a61aac368888b0afa164c68d989507c660e4a31978514fe211c1e0871f10b244e4612589589a6572268dd5c91851222e3a886ab09d61b4437582df0e1a503cc498c3b0b5e60e4ae4888b150a30a441f8d1b2d9d6246c48988eb127131cc24859f03c2153ac48d8932f760f8c09c8399066a30b427383f7222533a6c4784d319d21d443558103188e131cc488c2f284e60e45454ce9af76040c1cc8335312633a427383e302720fec889589389a6624635586d12b91623ec448b26b11b040c59a588b849a0ca2c44d7bb306f1aac08186d118421d4461189991336307432a84c70c6219b412898890b262fdcc1b8c16b113131cc248d770b3d60e63159838b10f164ca0958858d26620e1fb8744b10330bc2b8856f189a5eec5f9587f80e200f401d806f072a0ca2c3ec0bf200d61ee3008726b0f301cc26758778ff20ea2c3ad1c1036a4012c39c25903820eaac38cb2f15620aec52f586f86e22ac2ae4c3e32b91278e16f89e2aec730e4bb18bf2b06f1354c1b586d97ea59e45ff581fa5b24da4c0f412f8d8a04bc28c586b884e14722e0c6230b815e36314978cb0d316b43129860b0cf05c472758658c121262c30c70d0c9e0974449582f8d520b7c1b881fb2ad20f0cbfbd82f0ff15eb638682590c42224a081d7f70e96040c1f286d105be5eb2c0fc55f0bee22cabd6cc2d2d5e230496c949315c5040e3a597f707ca1cbc1cc83350206078c1fd97ad1826137cc0f84df0dd60cd42cc8c21298e50dc09c8b3307220dc4877581f980615946e0984515c55eb63a597f71806519c4618845303e3082081c6d107ca1d2cbfb8c0328ce230496c88c3108a4c0408182df184204e4c0f834318260dc45998ae302625eb44465385a70a1cdabdfd8570b0a5efa097c12f00f15ffe209851cafef1d3c08183e50e561ca436186190c5e18dc5978c332fee2a121a0d7ff1665040e1a08102b0bb4f0446487fd0ed213642c087370bde157ab57cc0330ae30b21a0c74b30ba0f041a096af2fff0f5c54443418e9661749e088c930c1040e3a5985d2ffe0f043688b3306e21ab460189c3137e0f9416f9467118623043ed930125b25ec4185830906860d049a381032a2e0794131878b0eba136c610585f8e4a18bc619585d8e9e5ffcc2f83db05f65ffc1f2985d2cf229ecbfd8c0ab0bf617cc31c3d9165d617eb3c83d916495ffebff86ab0e961b441e083e530be2304c30d4671805617e16f97b109a63082c2ec74f165e0f0454296af30b230cabffc3d907b60f04bff585b8b16305abffc6ab0da20b7cc2d96af268e29f42f884d32ffd616e9e088c928ce2fec5918a7930b307ec31396b4b0af19342c28736a6ab159c2b4868b26a96156326858b0e6d614e06f876eb09f193cc275851b0a205b42d158518a9e168a147c283051e185ac27c64d15e1613618f81aab0970424b7c5849898e1692bb1c5ad083a5d8aa53c2bb294d611e055845f092d611605f85912011610e05f947ca953))) (q (ReplayFast.packedGroup 6 0x11f43428eb10afa181c1ef86552aea1afc3ce88ab18560f3c9d48cb10c4616b435f86c50d1a300422b8cab02e20ef412a8c112e831c1c382885f2f0e2b82655ccab10c61e840eb81d5017e2bf409c8ac499571c142af84d919555c4e20e8f868f3b1a1423e86552aea1afc615847d0d0a3ac42be93a91962188c2d686bf0d8a1e7426c8bb5180205e422b855f10c61e8497c8ae08f3b32245e78afd02f21e7497c482dae82157a3cec79b26d21e7438387052f0e09745e542e1898e16a2082c0bf02721b742c184d50e1616b496f943f108e210c425882926d2225c3d0943d28fa5c3c08282e103b20374223843502ee1d7441684c4adcf1b74c1a56a189aa10742b78502aaef18ccb4d866c8cf71c24326845311261fec462867b07454feec628884a3bf1074abb948499e71ecc3f74cdfadce14ca65dc70905be22049a3447d996211f435f8c618e9a310a23ec6bf1802337c35f8bb5318211f46588cbb2752188c38385ad0d7e1b1434589bd13763044c438c2b2efe115c42f92a118c22a1a66fc6bf0d8a30449d48cb11976097431187070b5a337c672d7ed2efd337e23e98c10d7e1a2cc438c2a99771afc5704cb18d7e1b0c6244c7f8e1a0b7c09c86dd27f531e636c971298c30f34bf1447d8d7e1b0c23e8b090d861afc23e8cf331821b0c35f86c5197e31e465084b515ee60dc6724af7ad425c3223ed8c10d7e1b1423e8c6115ee60dc6584c6981e6133a57bc6c50d7e32ec2b9845518fe190c25a8af70b0e4ea431187070b5a1afc36286a50d1a50f4412936925b21d9c1c9855b23be1c8c12a817117960f041de481d8b064c8223ed8c931821afc23e8575306e31a223eccdf31924ea431186bf319a324c63484b5083a11f440e886725a16336c1b98c099bf6324c6086bf306e337ac64d3a90d7e632442f885931974b445f758c98d7e5dfc60058c7ae12631642f98c390b24b42c60c6bf189562e62ba92d11a4a1c8ac59d76b10bd523e96c8767291e0e9a9d4c6bf186a4ea43628c0aa75362cc3a593a8afc718e4c5c53a98d0a62cc9d497e2b17f19a430b571dae3a5dfac5ec5872efe02fcc5dc85f105251f29d4c751187230cc32b93c9281e55d41ef857d15b62fec60c8c250ca2115c38280bf2752217c42e842f0f9a21142e8939504262df415b88ab04ba2ebabf1d8b32fc61d2c61c58b9ae764f32bf1d8b318625f8c32a875118655f8e34298b9184a1d042be8bfb2fc63062c5cc6852ae962de0598639310962d632a9574b06f1a2c3428593306e55d2b50d32f287922962c096a1114962ce3618c3695e7190c3228af2b163151cc57c6bd0e0562b67c89335258644a432f90eab1571954c54c6df2ae9629e19a83f6b14b4b2cbe658a383f655ee442957b290962862639426b13f104c28a4e4d8c663932b95d6912e55627607782d6a96352c4a8b589b811e062ac4cc4c70925625e2a385a8b12b0ae433641f383e60be2c49c2db0d72225abdac1ef26655d8e41484ae9aab08d46aa57018c5e5bc635d8724adaf00fc02580e527b55a9e07582d6a9f34b4420e95769cab08646204189831231343f18bb907aa30e44e489cd117e30bc9be8e9b0e562fcc60a862f0ade5c0462348bfaf6a22fa0c4c7e31772395461781850dd60cd4a2983912d4e39546178c050fc62ee45728185066a02fc1f6976307fe3fa4136809303125bc41df4e55980a53e45f984530c521c1c3f18bb90dd60cd42b996d707225a9c59a8ae507da5d8c1ff81811d86395454592a1116e515ab6bd4f917e630143f18bb9066a5b5c17484530c521c1c57297a11516624c95056d7a9f22fcc2b98c0510be5b5c26c8c22adaf161c97854f998721f8c5dc87070d4e3014a7c8a8b0c561d44623833513922734b6b8c2f098e624c22b863115ca095c32883930eda21e4436892d1882194c33682512ece0b3420980eb0925624e2d68c38aec70cd457283ff019202fc1f68fe8adaf500c22e81852de24b141ff83bea9f31f8c5dc8335139a2724bb180b30c7253e40be83d304ce4e0c44d82492dae544cbd05813879e04c4362942aaec71d44623524589b215fc97847878f0e57c23f1c103248a2cd43569763189a6064b5386d115ca09741f087e318454efe2bf9460a48b14bc0818c1505be1c3436886c50262623462686a7248a2a2c1e38ae513c630e42d687fb0ff2216444c976709a25ffa970c63130251f8e16f87e3074549162978103182a623462686a702621b144e689c907ae30e43118ae5248a0db4194832d03ee081c35085bd286e21b42a492ed00f222340f1817125c14916081852f182a62346268751188e2b941f0833507320fe41eb82df0da21bac9df8c410baa624c92287212499624e1eb813128620e54c48d7110a92623ec4494368fc71f8c3fc588d87b23a6ac44d5710a2d61ee07c953cb0ab1154449582f951607ec59a5819878a2cd2be6c6d530a9521635a9484a5a31ad496856d385e25b4aa4ec627293954e60259538917f0f540c283bd0d1a61ec45f53ad8d1a4eb2bb1c52f02060b7c60a872d1d360f041ec8c392d4e2cd44398a8aae8701d42f148738c4e52740fd88728e5b0f6c31b872ca8c7096452b51398b26346c39297550d0a1824aba4d1b8b2617ec3008c83aaea1a4c2b24c678aea5e1257cc5710aea319a297c399066a518c68d852f0b26) (q (ReplayFast.packedGroup 6 0x1a1445583f51852164c3a2410583ce1a1423e81050e0e1d4433c882111462fe4c5a8bfe9147233c09c809103ce11f4342858d2f52211c9de89c3114630a456f9575125a195c61d48a383ce1a1446780910b1a11f409c97a910961e8442393bd0f9a4ea42d68655316a181c56c83df017e194449681db02e25b1c4518a7e9387024423e852f03ce1a145d998b51759228e12b971b289220e6c62898490430414048857108fa19e49d48623119e1a949ca8847108620cc42c88390ece228cba4872302360f04410899386da5b6c194482188fa233c36780910a721a94379467988fa04143a893a90c46079c34280910b5a2e0432a98b51d6215f4410895b16ea25645bd8ac127f619e45b982570c624f34536482183ce1a1423e81050ea2264c5c0410583ce1a1404888cf09a611f429c93a90d861a944e189bf180620845c298c307da04e405f858d0ca25ea4b338847109630fc3e687a10cae076caba8171185a5b1c08294a71511264e1fb8606930b079c4c28c64919f1b0c610868503ce11f404893a90b5a2b5c31187510d8a30745fb8eb1316a15f460b867927f6095c5f298b714f922a65c0852f176520865db852f1709200e0238d548f37188c2d686ec8f2f195caba46ed8e1a1bb2343c41b0b7514160bc94890d02156212dc4d902f2157a048c79727521414311809103ce11f42d686c50d0a2ea412d8c0915aa1c1c3a88c0f1d6215f4343425b8d8a14140f3847d0d0a62d412d47978d8a2fd235fc6bf0abd1bb62c3868782f2115cba087fb10be0b8ea4986810abd097e0bc845725f21e6c9b492d90abe1a0496340918d0e02440f386c50d0a62d460740918122141423e86c504b71d446074091a752141431183cf03ce0e6423e85ad0d8a0bec352868d0d0a19543a18741115615f446780910e0e30244c7899315aa301c5bb8bf50d9e136409c865108ae02fc7c1872125e2217c42e882911265e1c44c84af04b6097c1e582e3086a200a35fc8630f42076a343c47d0ea2141636186c51825079e362935b182a1a1c282857503ce4d6c6024687a6b611f428286a50d8a4ea43a88c4717e61a1c1e08631310a188c3458197180a4b8cb608c2e8d0f4d6c28289cd13924ea431185ad0d0e2a2c35f8ae52eea301412b8679185d1afe23e850526b61a1c5458751188e2fcc3628631310a2ee41e383fd15ca3014a7f83e730511a1e9ad847d0a0a2fcc3a88acf188d19e63838ce48a7b0f1c545451f817e5df42c398ba8a0b4d6c3618c4c89df117424844d78d9e4f8a240c45d0c62131c248432397be14bc5d1431d81ca2182188c12b0355079e35293a908fa079c33c86ed267d079e9d4841d08ce1b14345862525a221d44109791085a3aa4229848101b22164454883f10da11f42d682fb0d4a1a24343868506464cfc281853d0de2495418e831124ee47ec13c884101fa04743c887810f66079c04e851f00f601f491c8fb320210c8e23e86bf0d8a0bec35284d309ae0c8c28286f32566054408e878b0f1a1e5c3d281df239a166495a849d255256949c9911d243a0cec09d432388fa1bc4277925506464272c64d8c9130b1a1432b98cf319a632c4c2940f0afa2e949d486230e0e16b40bc979510be2f84ba08ad0b1971b0c5f849858d862fc4c6493c907ea6344c6698cb08fa4ea43528be5130a26045b98ad10a721d440828be0b1a31a1432b98cfaaea2f9ac66c6c517c5632e1ef93c931932fcc9adc47d0e964d6c2c898c18d86300abd9c5890b1e329abc3c2572f0e302213ec27f01ae09f2b57d885316e5eca9adc47d0d8663043a78c4531825abc3618bb708fa630436586c326b62314a618ae2a6b763043618ae3318211f43618c0331921b2c34494c311862304422936931962fc4c678a892d8e05c4b878c2d184263349ad58cf97e21b2ca6188c3108a0fcc3e6825728920ae461092e1319b4f8c3298d20b197216496893a8959719343278acab1871b0c571576782aa077c9cd8378ad5f11f43a583eb0d4a1b0c9d4847d3192630cc6586cb0e1216b4544862704b2633443692d12ece2fc42098631098e1244228845d18065abc3268882b19b4b2cc278736b18711f436198c13186632e3a78c44b187630423e98c90d964ea436186c507d662dc5f88c030c9a1cdcc6188c4b1931b1436198c11825631615c92e0b1831d2c23e583587e62b52ba3c0eb05a51e761f383a688fb1afc3ce847d18955b062c38caa959f1b14c5b447d88fa1afc5708c0107e65f3460f4ac5958a0f945674cb187d65f3223ec8c126d232c423e86bf0d8a5b043909835316e08a4ba389bd150e0f1c5da977518565f0460058358d7e1b1460888c510b24ea435f98caad831d9c96c93a91962188c35f86a50e465b04c1a97470aea2fbac1ac47d04521b14c5b86bf0d1626f45438c2b2eea4b8c5da817104b25fb61f583a6ae8f1afc3628c10ae830974bc3479d8d7e30043ce86c50d7e4ea423e8cb10d0a3ac42be86230b5a5d1c6088a8715c2095cba057478d7e11f434286552aea30aab60c6c50d7e32c42b88c10919f3a34a6a81412c6601dcb6083288f3b1a9436286bf275211f465886850caa55d4758857d0f3a30ac60086330e5e188c32d8c1119561d641e088cf102e2b84382885f105215c422b8707017e194497d80dd2e8e12bc22384c499571c142b8937a8f3b) (ReplayFast.packedGroup 6 0x381634e860f0d3e17f42dc85b7053e067c054819729a5144e59a8c4d0e0e30e435789c90b6a3104c75831d10aa0f04af4860f0bfa144c14f80b307a62fcc5dc933105ba30bc5678c2328ee22d2289cb35139230e4c758513063a2154af487e70c0a17f41ee8a8b2cf607ec6ea8dc3035e34f499a866c90ab1a7c344832b1872639c626431db1d657a4307869f0bfa1a24c70831d065630e462689c9166a394c083935d10aa38140fd8a8b01520a8a42acb3513921814306869f0bfa60641e48bb92cfa2a2a18ec31d07a61f9cc71831db1d657a4348869f0d1221541ee8189065e0654093819f1bde0c747354e2f848638da42ac86131c2144caf4885504a20b34a6580eb1bde041c0d1486180e201b41664855abd21a4434f83af2cf60d8c03688608a2716d42dc88552b62215407795e90d221814306860f0d3e17f41b182510a260ff416695f32cf9144e07781910a260ff242ad8eb2bd21f9c19a86910c0a183434e869f0bfa16dc33698f301e20d9c0ae859d0b364b84aac8565191a109c6728e2f1d8e3b247328ead2bce08cc02384f30de22152c7ad67b077963ce34885b50d1263cc123816b0e06177ac79c6050bfa16d433680f1048e55642ef58f19c96385413a8d2ab1df08f411f8dfeb1db18142fe866c9ed7115c7b558ebb1d6093467258ebb1d61f9c01e95e90d2218142fe85b90d12176446795c10cda01e46a398e0b1d763ac34886890e0563ae3f3803d2bd217649cf58e9847e036c16358e78c1e17f414e8b350f9f1f3c54553e78b7200f412493e704156396287966eb1c71a4434f82c91c6e39aa3e7c3c90f9d593e01f85b72c9e34eac70c5b50b7256c4a7d58df833206346f757b78bfa5edac6ec3032a91636601a823d1a69355630685fd1aa9633e126963109354cc62dc85b7319d21560ac844d10aa4cc2ad5c5fd2b551f9ec6c87e6b1b727344e486050c1a1a7c2fe967cb1b316d49eb53379aea13e471c49a78bfa1a240ce87268fcf0cd4c6885b50bb617f4b7885b50b6e176c34886890e0662c421487e7134e14d430685fd092230e46268c1518462fcc3579336934f16d42ed86910d121c0c2ee824d0b6e62c421495e704661bac306869d0b3a165c2b28c391396313460a8c2f0ae2398c6fa8ea701b605544d347e78b6e10a4306869d31b2165c7258565189a1f9c60a58d99c7218342fe8e430922392c2378bf2b1af091c71b58d58b6a634e03a85dcb1a316d496958cfab4e38f2c66cae505762a2ac65c1950252067c6f7428b8b720a2cc64c24904155ba626c96e88f0f379c68f8dc901aa053c3c358c580125acab03c10f2c0d630e2da82470bb963062da85b7017e10dc21f8d52b013095cc0458bb989a311c3a88c4a98c31d2c630585d88aa115c5f0582781de5c62c0fcad9057629fabfbc74d13655f862ec8078af3b4afc810849f25755e5e32b86e52f055e1e5d98bb70ea22ed2b18c03d2c610486090800d04015d6e5ff858d18395d261f594c325b64b1ab35c3f32cd55b8637188acadb726444ca8078ad5f0cec10f545d820e5172b4fc6150c06609ab3ad3b12dc20adab33c15f2955569693b908f09f24a1aa44cc65118951de26c974ea88b5d6c33942b18c960ac2a04c6d530b94f8e9c0867d25e14f661f29784a753163409c9124a72b16349ec539387c651129adc5932da917c622b9245265e12ba1d5c58109b26174c0f83ab118217c439b534f85ba1accc1d52f98daa163c39b47778db21dda2b6c7132f3a15b2959c3c1078659d2954c6d30e6d089e32b82272d3d49d6ab4921da5b65f328d9c4d528113dae2c3855a9d5316b4bf0497184ba51244b892cc9aab02ac24c46758cea615a3cec25d0f3933962da85de88ff18a42b9847e98eb22dc632c85929392f7e9e4822a959f189435789c38ae61c8a4c9d3170ba10ac61f089e3043225c4158498585ba526c1e286b32fed233e126820a91470bd413583be90e340ac0da8f6a90733fd48d981b521f920860488331065a092ca18479b9fce06d487647778c924d3a379c24706c11b16044802e8d870fac2c887368cf319242d7877726a628220c4c091007a00ec197410583122e1a048c1050cf2630433c809088fb423427d927483cf3ee40e690ca812311f404888cf0a72134c0f386c30d8a16343cd46c5985a164ca078c3e820b19e40f381050d0a024446784d308fa14e49d486c30d8a1bcc32a8eb10afa4fec410879b10721b0cc648c7490734b8431882512d5d2086361867918051bce601858309a614e43cd8c3f0cae1bcca51885f2ede2eda3cdc6492ccd1bce22b870b0cae528c62285ad0c36190c4498ae304ba2eda33cc10508fa1d4433c93a90c46079c04886a50de62ffc56f96c10f360f04b5d8bb28de74ea423e81050ea219e404888cf0b064fec2b881e70d0a1b14352860711560f7c3798be1174e389cc5b8a788de715c431186cf0a725e5cb60885f10ba0f0442c883b10e25d2408d89930de519e633c93a90c461c1c0f386850122233c269847d0d9e14e42d686c510421954c5a86071d622eb456c8bf907be15f412e80bf0ca2599c6138839108e4f8c21785d52d3e084ca3b898525c218c4b57483988fa19449d48091119e14e426981e70d0a3ac42be966704ba181c1ef98b50caa1c1c2d687cd2f1a20e4a68482183ce60dc614467983ce))))) (q (q (q (ReplayFast.packedGroup 6 0x38e406d80d11bce35440258087031e57e2162c2c50f33094c3808ce4858b1a4434f86970b6a1a243cc8ea28443388c09d8dad028e01640238033058a08823ccc44931010b16065876f0586039c07898fa858716d44278ea08443388c09d8dad028e01640238033044238e406b87d1260e3ab40e281b91b92379c0c88e6f04ee0b0a110c13b18c636b209dc7890f323a2c09d82211c720b1412795e6858b16d42db80e501e603ac6a88ea11a3e540c24f93368443088406580d701a2639a110c7991d16088412995e68443388c11b813b0fa2635432d82c48277057c09d8e23008e00cc2da82211c7208dc1548d51027a008c06280cb01c6039c6f38ea1029e1dbc427c44f1d461c04ae9479987be1e6442783f3042d213e34886050e851e6671187d1044238e411b87991d42037c32f82c48f33388c1108e39046e1f442da93351aa20344aed82c48443093c0af813b1c46011c019838f072a577c75082210e023a8c0a9844f00b21dba110c69f0b721a2406e80d91bce347ca6693028277388c348860502760d3c745969d0442053c0a98de70b323a8a110c03300b20882219c0c71aa10886110834f1d16057c02683350f72094c2198e0b03ca554c6a88321018910ce129803d00f101662dc8059046a08dc7058e39051653344278d1e8443057c02685b5044208d411b8e0b1c724f9c9eb422181960d3c7458335008e1ee42da876f2ba658143808e0b1d46079422795531d42039c6a8413b866a388c02387b90f3200cc348869f0d2e16d43448dad028e03e409d8c631c7208dcc298ead260e032cc7c84410ede354474e82a908660882983d8f7260e63ee6a881b51bcd63e6348869f0d2e16d434480cb01ce1104c7c876eb1ef4c1c6f381ad26d63722c29c5b50b6e14ac99b53078b32166c7518ea1089e614a631d3070236183434e85fd0b6e1a240da81cf0382379c7568dc90322063cad585990b3639bc24a8ea730d63a8c27b87cf0e42318a427c11b1cde213c12787a5013617f4344872703be379c0b480ef31ee57449d396011c160b5c13c830511ba5562c7bc38512fd4c1e9618d50909f093c42787a50d3e077c6f3816901de4c1cb81963131ee1bac3808e9d1d46150c29481411b5963de2dc824b041618142da95df27ae5704750963131ed35be6b783350676531c6d64d6f84a21a443448d6f00de01a42d38ce49adf0db42da92d331f619ac02580512bd23a846a88d6f1d3963ee12880ef0bfa16d43448ce525a61c94aac58f99d4263de2238e9cb1eb021c06580c4b1e756f474e58f18d3e1a24145832d2bd960be0c68107305d63ae19a833b285236b2c73cd512bc2347ac71c19d1cdd637e30685fd31b71244a7458b98b6a176c4bf865b058a38e23a4c3df0e9162062208e9cb05f01346f7569d9d5a1d263a48733042d59f661281fb14fd599606780db1a85596e01d98deabe7091c6724e55836a34da70fce1f063b06b40d78d32842f2b9418e83ed042d0c7618e8b86842f0c745c3821715c908b62da85b9048608b270fcd91038234e2524c03b0b7216dc0478109005d28fe16f8259307524ae2da85b90461085e18e85b50b7208c410b83f9147e387a10bc31d0c1e1a7c4958217077a0a2c2da85b9046230e472a8dfd079e4f54c17492b8b6a16e418e823112560ffc70f492b863a16d44958219149259ea10bc31d0b6a28fc4e489cd0b6a16e418e82311c32085c34886050d3e17f42db86891872365caf9802f31b62a2ca64866d0e06233c2ec8dfd03f609d459a8d11065e03b40b38320abe70c746cb85b5188230e42dc82311c32085c34886050d3e17f43448703125a21e443598db15165324467949d0cda17646fe8b3504ea0cbc68880ed2cb50c8e1918cc0a99363346235477849e183434e85fd0d12125c28c80eb26454cde21f8e9c92d3347c69484f91a0924ae4b48a4b043224aa6cbc105189533f6167969c947f395457242178b6a085c9eb48d78d6a51da3a9d3371c890cf6307869f31e9085eaea87010dd616d418e85b904a608b432d8d972bbe532418e85b5009a012c02888d712d228fc52589ff144a10dc67e8eaf1c4a354c7598daf089e085c06985232d1e0cf446686af0ea553266cb95df2baa1c042da831d0b72094c11686910d1257cca6485a70b515326714860d0bfa00fc01c94c913ce388c2388d10abe72b9418e96649cab39545c34d97abaa1c042da831d0b72094c11686050d3a17f42db866d25c2133421395bd1b2e4c8c26095f315ca5996b328219170d59962da8c40abe738ac7118d7309f230526cbc31d0b6a01344b48a4b125608645128e2b1b2e14a471255df8b6a577aaf3c15f2c565992a69cbb907c22e1a763c2530d2216d434493d70b4e63b262dc7c704fd25fe1288ce48fcf16e4c6447cf9a3e11d4750431dab5616d418e82530bbe1f3c1e08c4d1872188c4e489cd063a1f9c30285fd070a0e24bf08b3518b60ae41658a8b15ca07eca4e825712fd1f3e4e48c4d139a30e418e87e729a658141c283892fc22cd476382cb0f9d3b1e18e94d3139227343f383891d8e5f82a69c5b52ba60c72a65cd191cde11c473b54778c4662e2763c6050bfa316a42acd0b1bb209d46ea45138552375a18ed8eb063a2154af4869f0d122724289832f07ae04c40cf8a8b182a4cc4c4098f09cd7363c69b81b51b7d) (ReplayFast.packedGroup 6 0x1d24219400d9d460b146f38157000a360c02c8195032635447378d1f019e003403e9515013910ce2d482c59d4e00146c1860d0d3a183c34f85fd033206340cd856b0932372473797b7077a0b143e7872118d605e45de42c58d221814219859b1d161d041fe42c3abe21df43d280d503bd08861a6874283fb012ca38413b820e4d7207fc10728d901660258a48801b09bc13c82771c161f9c71c4005800a016472c811b047e08f471c98f11c15001607f8ea100b239640a880051b5a03e409d8d1f03fa04743c8800d0f66037c1108e391c46638411641fd80b239642dc82fb06060c047058e6f052a083a09dc0051b5a03e407f8ea100b239640a880d9001a047417d82c2801b011475080591cb2054401985b50b6e1e449ce8447266d001607f8ea100b239640a88033009a04ec16287910f0e00146a880430ede1df40fe8e0b06060a0408e8dc901ee0034362c5b90b6e00e436241fd81fe3a843c380330276016472c8151000a3544021876f0efa0b143c8804d0b7216dc01e95c705f6047407b80fb005e3724044800d9a3e213cb2f4005858a1e4402680591cb205440028e0b007a581c6e480fb023a0becae34005858a1e443c98e3901fe3a843c3813b009a016472c815100660c0c140811d1b92001400696070ede00e43d88d1f04ea07f23c9c0591cb2046cc788e0b05024dbc6e447878196034c06c98e6858b03fc75087b3058a037c1108e391c5e388a162c03301fe3a8409d80591cb205449ce804931e504ee22398f281ff016472c815102361a7c2da8689027603fc6e480fb058a0bec197811d31e21e443c98e390faa1fc43c38d5101a255241bf83350dd64bfc71182a931711e1e07380ff1b9203ec02c8e59058a0bec08d869f0d120cbc09d85b52a920cd497f8e230f0e379c15298ea8f0f03fc6e480fb00b2396416282fb02361a7c344832f02a204743c687a531e2390471c42c581fe37241628de70e9306bc99a8d50858b016472c85b50b720b146b795b11c450b16ae38e0b01fe372407d80591cb20544162811d0f221e0471c87491a3e1a1e13a86868e9338e4ae38e0b01fe372407d80591cb20544162811d0f261fc43c887b30e9209ccc71474980b239640a894cf1c464c4419a892a8d0f01fc06b809c858b016472c82c38606571c70540ff80b2396407f8de705860c040c88e6e8587016408d860d0d3a1a7c2fe85b90b6e1a241618d1f0d0e382c19782c51cde580413c88dd11b6569c753851d093229a4532856f14c11a1e07f8de70586016408d860f0bfa16e4c788687041e0644150468780b21a7c08d8689065a0b1607f82c4858703fc0c78de681ff03fc067951f1aa104ee2da8233047e38e433585dc81ff016472c815103be016472c8151023633ec2d585b50f4e4e6407e8e0b31e238e411f95c705f60dfc375931e81fb1e9c9cc87a50f621e340a88033047a0c0cb46811d06fe0de4002800d01fe03f436886ab0ee607f410088410c4e21b434340598e9201643c340b980fa027202cc7491bce0b0cad5814f027602e402c878d02361a7430785fd0d12165c753851d1d4613dc08f81251322304c4ca80f705f61c84b3d935d2ba239bc044829f07b91e1e3cc85a28e930b0c71c813b017201643be80f10322063c7378d1f04ee035c04e807b00fa03146a844338d2218142cd87491d590b160c88de68587577c05c413b817201643be8dc90276347c16195df1c710b0e06b82c52bdd04ee6e4813b058638e421998e301f601643c6811d05f60c14ae88e0a886705a405c80ed007201643d881471b5a4c4c7428e230496382c0ce8e6f04e657da161c0b9007203ec02c878d049e0b0c08e81471d0a36b2161c5b9299a382c18298e28277379c6e494ff035e354205cc0590f6200cc05c8e23008e088409d8e39046e10cc6f3814f18c60aa46a894ff1d3a10cc05c8e23027638e411b8047058600cc68f82c50f0d3a7609d8e390172388c019804700b21ec411082370866379c0a78c6305524e346a84c639d42197c161938a8fa311d40524433827638e402c87b10172388c1108ea10efa18142fe84331a3e269c0ce8e6f1d4e19b432f8721188910ce04d82c5109e0292162c5b904de09d4a788e0a827701643d880b91c4608843be813b1aa210cc68f807d0fa2379c04e826f0fce0b1470547d1827635440dd8e8b18c606bc6d697151b9110ce12780eb08660a4416644338b72533470580b91c4601643d8878d1cde0c14afb826f086602246e480fb023a053cc138de6886718342fe84912e4504ee02c87b10172388c110878d009610cc705813b1bce053c3e88039010e4d7407b8e9d1cde0c1408e4e9d8c1a17f414898da8fa302e471180590f620884219813b1bce1df468f87d104de522c427c7cf1d4d1f4607297188867012c12780590efa16e401e95d10416533417d826f1a3e5444af781471b92581c6d6413b80b21ec405c8e231c1604ec68f82c5858a39bc13c95f6858b347c02c87b10172388c110877d0322372475387cf2c8104ee0ce98df027639ba110cea10b72037c06980d901ba38e46a88d1f1bce0674a6698df1cde382c09dc26f2bed016602c80b9848a38da02cc2211c4604ec6d6814700b200cc02382c50ede032c05c84328443088468f80391c4604ec6d6814700b200cc02382c50ede046c34e869f18c6)) (q (ReplayFast.packedGroup 6 0x10a434485190252119c096803f0b72132c026813d005e01ec04f877d0f4a1e0c25e81de8f0716d49eb964f2ba9132e002803f0b6e109c34e86890852146409694372b8e17f43068497099621540068577100a0c9423384eb0b6a1fc474888dd1b6e384c13a80a50f061f5c4bf8e6131d2196c0da81ad31aa356c9b58dd092ff16d49eb865b058d132e2bb85b5046663bc11d82370bba38042658dfc91bb572c46e82751b2a1dd470748ddaa2a029242ac0050bfa16dc213860d092e1a74214943710aa34a23bac4490ee921562bb8d132b8e343c11d8325001a055c0028577100a16d47488d230092112469a480581b6035468947f182ae05246db47758a521dd23ddc1dd0b511e3ea2983fa8f0b01240238e248e93264475b457b80d602da25ec15702aa3982192c0350062343a10dc0dd2c05030601980351ae102de01f869d0bfa16dc344966f084e1464c23812926b900360068005016e34e406087cf1a1600c42db842708ce59bc2758df501ce012c34e85b50d1215dc6ec80d7043612f46f8851900b236fcaf7877f0f0a20142bd8ddf1d2237ac02483251baa08ec58c8ddb0a83094c9914325864a571a25ec7cf0aee086c6858dd901ae16dc21384672cde13acc7287991ada376c0a880a50efe1e3c09282fb2b8e56ca10dc5b904de233c42a40c1809600fc30685fd0b6a16e42db8ded08521f9c06084272b7e13ac2a5870131ca3a446ed8d6d092e37ac98c815101c2021c024955900f200bc969823301ee376406f953c818316dc21387e70852012c34886050bfa16d4344870327ae51dc33640b7800a02dc0608cfb1c6102de00285b7084e33ec306869d0bfa16dc34480b6818359bc2a387e6816f59bc21385190332125a006c0050b6e030410d8429000a02dc631869d0d1214642da8e91001a16643a440b78d3a1a245de80050f9e02dc01f982f000a63942da8e91016e166c362899b0fe1086e2da8e911bd6127c6f685b7084e119c3e78d0b2cbe1dfc3c7966f09d61a74344821b1ada14640d195172c32364210dce470f9e342c06680312cde13ac01f98e51be2112410d8d910a525a3c0a682330a821bac672421b826204a409687bb016e16e402698cb1bde580496b820f066a37542bb98d71bb2375c11d82a90435030600285b5018212f47488dea897b00142db88dd0f9e59bc2138467097a348c27580b70d3a1a244bf8daf009a1fc45de497facbe1dfc3c781c12a2e372c0c68d8691bb00142da8e91000a18342db84270c1e1a7c2dc868918c6502c46e8d87119e063c0ce89a71c1e4c0c73983bd12fd12f62da8e908183001425e80c11491318e0cc88dc977b167428c4a65828e61ea3c4c18d0a31030606080cd01a22ef43e781238aee344a060c5b7084e119c060877f2cbe3442060c78f0b6e10a4275869d0c1e17f42dc868918c60304004807d010a2ef43e78d09031a064428c8d0505421e6409188cf1ca5030653285b7084e119c06087890efa027c688cbbd19f71a442da8689098e16742ed93d70e052ef62db84271a4e1834307869f0b721a24a05818f134e06740cc88cf1779318e2db84270c1a183c34f85b90d1215dc46e940b031e269c0ce8199299a2ef61de83311cee36244bf8e1094cb16dc21398d714ca38a41548e4304a218342fe849701d2502c1664a65b1ae1f3c2bb8a65006234441548d128aef16d42bb4a6594ca635c2db8427008638645de8e1b047e2c642ce8e2a977b18142da92e127ad29963c785b7084e0aa42638a64963311246d34a658b6e10a427586910b6a1a242ee85db27ae4b4c1268e331bfe5a346ba98e50e0529262da85b71bda1f3c2138d0b08ce01f4066809f0ef6381c06098d71bae0aa46ec85778cd64b4a25ec4bd1bea12f42bb800493233b142948db88a07134c281457789622374306860f0d3e16e4344818f134e06740cc83bd1d063634718940b29e616e4107897f1c2912f630684b1088e0014307869f0b7212f42bb88dd031e269c0ce8199077a371c6b58e31281659bca7a820f1b8625fe1828b1916820f1c53148dd8c1a17f42db8497084d1fc6094965a8aef36fc2bb87f0909f196c2ee47f181a6342c03e84752ef6027a2bbc4b101a6010c01f85fd0b6e1a240c982c5032e35b46c88727028e03e42bb89fd0b5259bc21384eb0a9202c4a9e823300f115de0cb87211bbd12f625e85b708ce109a25ec69d0c1a05c42b584470c1e1a7c0e384bd07820ef45d3817917f112f60698085097a0724417877d013e070443288310f1e02dc25885770fe2369473e90ff2c6635f23f8c60d0d3a17f42db86890fe2342c24b842b033614623f8c19d1be243fc0cf8d6c8aef18342fe85b731ca59bc21384eb092e15dc0ba884f033a387c6f18d6d023e53543f8484f9bbe166474447f182a2376a3f3c6050bfa16d42ed897f0cd91f3e2db96508f273b2475b852b1b711e1e00687499d82127c75d46c59b761b1429285271b5d1b16759852b1b6d10ce0ae94aa858b013408786c4801b12842538eae800b00146c184331b9200340c68de6801b003475682c5037a3542006c4331b920b146a8800d0b3258646f381b51b5910ce1628d51001a10cc2cc81af1bcd10ce1628d5103923ab2162c4331b5a012c0028d8314920b12219c0051b0603fc00642c59b920b140d68de6801b0b146f3800d1b92) (q (ReplayFast.packedGroup 6 0x39c2674281aaa21ed4140457b95ca15b61f58ac88aa7503c22144cb9d2e142428886a2883f12c42cf431dae965272116c6252b29048e09192b1093e4aaa091c4a709424a9a02dc00d0d3a1a7c091805b1b2206640c7811903fa34cc02d80d301a236cc2bb8d9a84372ccc3a58b3080b7048c00680cb00b6066410d8ded01a6578469c421b8aee048c02d800d033208b202dc123001a016c0c7821b045b376406894ff1a71086e006821b0459016e091800d0d3a1a7c08c81fd083e1a7434f811900b6048c18e80d30b3a154a18ec69f0c1e06741de869d0c1a15ac00284130d1214740fe85b91a5e0c74a668d430b3a57aa18ec00503fa358427d819d1a96269c01c869f0b7216dc34493030af634f202dc12300720014209860d0d3a183c34f85b90b6e1a2428d805b299a086c18e8119099606744d393030ad60ef42b68d5b1a5e35846a58d3d09f215ee182893f16362d1c5a6802f078e15cc05480ab151d15b6091805b04360c7406985770aa707046e644cb801a107e70f8dbe863b00340c7822d9a72034c2bb8dec8437048c065869d0d3e07f49b5811880b7003402d8df11ada03e4ade8deb0a5208b202dc1230d3a1a7c0c7811903fa016c18e8d5b0a52086a18ec0d11c8a56f42948e3e843756f46a9405b80b6086c0688d2f01f208b46ad41fd807216e42db81fc845b016c00284f92c21086e00284131c8a35d43a980f92c21048e09180d7001a086c116859d083d08b606b80cd01b2355c9618e428437048c06b800d000a104c34e86892b7a0c742658553043636442cd86c5045a36e22a9c5771c89132e0028413097b18342fe84988437035c066800d0436107e2bb8dd88437001420986910c0a183434e86890b361b143a085650a2a085c10d8ec91ac20014bd9841f09f201646c6441f800a0714bd984f31ba50c76ade812301b20014209860d0bfa12546d98eaf1d7a14a475e800508261a743448ebf045b145410dc47709e6315a091c1232b7a348a091cd070246032c0e281cf1a124dac6804123824600142018d07001a342c02b84131a5a086c69385991a5625a4694846f0a52214a10dcd2d001a166c68541239a0e003468581230a5614a410d8d2c824700142018d070246349c0698d0100b2342411681c51a5908b60068d0b00ae001469596810437166469441238436340406881228437003468586910d3a1a7c34480591a12166c696856d000a104c34e86891a5616742a98d290a2a13cc653400d801a03540678d01266a5792006c00d31ea086a006c5770019030636b82df075502de005841e801b5994a7f8804800b0034002831d0f9e0304402822d029e02dcb1a800d000a0304402822d029e38c4233966f09d61e3425e81251a2a0bec18195c71a1d02de3cc80b6897b1df43c698c5013d0c7605b8799063a00142da857b0bba08cc1268e91097a0034116814f000a59bc27581df2c3a1e94223878d099512f618e822d0b5633fc72f8e1101fa12f22bdc0c131d9132e11680052cde13ac707968d1cb512f618e800d045a053c0ef431d8182003406e80db1c8508b600285b51d22001405b98e51c62119c00680c11aea036c6c3822d1b12111c25e84c5106a1eb42fe860d092e077c0a48d69058a0c7225ec0c1000a02dcc72865f1ae908b600680c1000a02dcc728d7501b638c423385b90f9e34143cc8d7902aa077c3d2877d014a09bc13a88cf1ae103060028e310c1a17f40608577092d0306060819701d600143e780b731ca003401f869d0d3e08b410d804b010e4d742658118845b03040cb8005016e6394006822d063b35aca7f81af1a5d08b607595e10182065c07585b9299a00143e780b7001a00fc11693db063a12f40d78d8f000a02dc075803f0997058425fc25100f112f6006814f000a59bc2758d451a6e355c69e823d2b7a354c024844709790c760068135063908b6006804d045a0c7618e8e54845b003469981af1b1d030607585b9299a00143e780b731ca003401f869f0d120cc406084bf2dae4f6c10d804d00a2132c1168daf1a6636546d2849f060a24ea116c00d029e0014b3784eb045a545a265c00d1aae06d46d944bf800a003407587cf097e578410d44bf800a02dcb3784eb018200340a785b9299a63947298125045b1e34b1a40c1800a02dcc7285b9299a030407587cf001a00fc6c480dd045a01340b095bd27b601e46c38d790466012422381551a6908b60068005016e63943e78d8901ba16e4a668d711ad212fcc708e531af208b411e8d7306765d9a25fc00d000a02dcc7296d7036a34ba25ec0fb2a790c9612994ec8277013409d413d8d6e1f7205bc00d000a00fc34e85b50b6e1a24214842709d61464a1b812d08ce571c09e87cf032602c42bd80b719ca1774985804d0096010402786eb0cb61fc410d83251d7a384c7598d5b1c56111c01a849f097d0c965188dcd035a36ca09ec69d0b6e001421494372b8e1a2428c8129025a109c006860d0bfa125c1928577100a215425e8e451bfe055c265892b027a08d470c44cb800a17f42db84270c1a125c2da84cb098e4f5a09ec5771c8a16dc21484eb0b6a24ac09e8e191b36011c74887751c7d132e00285fd0b6e109c30684970aee003440284290252119c01f85b92bd200bc03d9515013d12f642a800d000a17f42db84270c1a125c2bb88050d3a) (ReplayFast.packedGroup 6 0x5c00a89c1130600e447083c908d900e60368071002e0b5401c803d0c725a7c14f4123936600543a889c0807f17ec3a140198d660f14c1f4013931624242aa88e1060e01b400b80710aaa0b4423384cf11ce004c0628019007e095ca07843f024611e405f8039007a3b647e182751fc111e631684531262005c00a84b508de293452087070d660f249b68722860f155418388e71262005c00a84b5149a23ec35983c90b26287c9df8a2c860f15f405f806d002e01c42aa82d10ca2114c23384cf002603144988015007600e401e803f201a3b647e18f7111ee3f84255847904ea0c141838825290223fa2aac65108a601b400b8467099e004c0628931002a00ec01c803d007e23f405f900d1db23f0c7b888f708f20c1418183071fda15542be84ab104a1d9c39189c08aab239c48086e70aaa1d02480c06f00e20e3a2aac5fb0aa923f605f8901002e005425a8a4d0c5224c435987070ca2004c03680c5007e23f44bc82dd078a0974a4d983b0ff611bc6a7978c920312d400b8015149a194447383df017e4f244808a410afa164c50f8a2d086e15cc2f8490180da005c23384cf11ce004c0628039003200fca98843f024611c476f849d1dad23f6036801700e20b541e9973291ef00e401f900d08ee3b6247ac2bb2d79239e23589c8917706ec0e690bc80cb0c0c8c14017926211ac4e480650fea269403885df117625b43728655002e006445588f491771b9448483c52f72526c9e088bb281e08a42c98983159e267a3fac0151381019600a89c10fea269447b801500ca18cc037806d00e2239cb6d48f7802a34244c148f5887a567a2aac06d007200f4038860b0caa15523dfc25d056111b648489a512622384c0489b2802b23d4b8080148247048c8069013093a402a00ac46b002a24a4528864511fa23d466489e70c4a1fd447b86bb00da00e401f80710e4a1ca431b83c112020b4412b82bb24723cc471d846d0f7e5fc44a9401591ea1fd435d807122721b7c2ee8015002e006432b93c909d210f4984959f06b2174247ec8f519921fd4235806f00da01c49f2891d140e277489c8a2713de23f451c8903896a2bda47ed70111e923de23589e7083a285247ac9a52fe224c4235806f00da01c435b89c92272267c47a97d52cf208a434296db2f8a260a47ac0710bc5236631387be88d711ac4e088d9136623dc46c89a511162384313890904ae16b44d9862f0e1201bc03680712cf25b6c4c5841d2fde21b496a9499126123b61ed8eb491b3242423589c111da5fc446c48ed8cb601b403882d491b31d3c46c88e107b65cca46cc2bb00de01b401e803f00e226944dd89310fea33240fd96db130610748f548b58d761ca2430c475246d17e604892e688d71d34235455585aa0a7a235c86108d628343fa8c6088d72184037806d00e25b6c490846b11ea00fc01d80910982155435097c7134a267c4cc83c10d5e3402235c74b1242246423588b50bf2240c46c892507921af42aa8914916b1c5c319806511e917e63a585f90fea253a2fcc74b0bf21fd447e45f98c9e1d2c384806f00da01c412b83c908d228ec35e8555143234045144469879218a42d6846888d71d2c490862910c21c5c3848911127a283c3278065140e18cc2d688ed04ae0f24234c1fb116a4b542349457116e1f14235889288d311a423b8c5b0bf122d61e4862910da21dc433876d0f8e22d413f846d28ad11ae235827e92331abc3598946922b2454680891892435fdc47bc229130523c6358858519552186bfb886112b223c447ac74b137523c643d89310e2e01944d286310c66260c473cd0f11c1236e1f4949a90c35fdc46d8071002e0cd49998717007200f401f874b121226ec24085d300ca260c4d289ad0c66107410c886111c2478479582752409236e4a0871700de01b4038874b11b628b44a28a2f00ca28a4318863313b2343c47848db8e96250436b871711b60b6c481894d129e019431897fd126d236e26a874b12821b5c35887170e12239c481894d129e193c03289470c3218c431985ad126e236c22a82572af9239e2b884d50e961b5c3588a3513f2239c49083ef2f7e27d2473c57128ae13540388017066a4ccc36b86b10e2e1c2401d803f00ca186431886330e46239c46c88f711ea10741f782192e160c0483349f98dae24941f797bf13f128d636b8709116a51d4a2a8ca70b0a27d44fc85d31469250651f874b128226ea51fc6b10e2e3454bfb8065133e18643198571147e238268ac1031375344e16d8ca69a2315c4358862926f62212687c41d0aea341a65dc6d7197534263188064928325044b64a3f87ca0f1c51f4d07a8ae349496a4cbb84b232ea532c04514c923de47d85d311ed3416326957c8aab00ec01f85549a031604a304cff808a4dc2653c5ad1cf1318e31493a0977b07240e090ce968f3ef40e28f7a8f9f1f3cc3f4b1ba30a0c148d24a8f807600fc048818914931a8428e4a318d0a1a4c28e49a7a26e52fc861499182f225fead4855892d34734bb49058927f18e414f48dd8b2e124a42acf5908ee4ab23dfc5ad0eda1efc6da48538d6a4cfa402d49d0786601a3ebc2dd0d7215d431487d68fe315d4be947dd883a4b523ebc3c527720e923e7c09105ce5f1a3dac04f009a1a84349836a8f5b163c2c889ea8f0716242c889ec8eeb597c24f977a8ea7)))) (q (q (ReplayFast.packedGroup 6 0x1c1c6b782dd0fbd14064d589970d621fb44b588df0ff214044ab89e3120d14064cb84d3135600dc01994910a6a140441e93bd1412262246fc4d30d621c1c01b803310761f6cba785011ade0b7c29a892f2922255a3f6c9970db223540c2940113125cbc4828649086e16344e383df0fda1cda45fc437272916fe4df89b90b7e4b9446f45bf806200d4b8088bf1362263c3108e9b0782268c2df88770f8e09fc12c83d512d522feb808cc90d7600c401a88d51362260431089b3133a1ca44d183c1290a21dc3e388bf04fe09644b549b3806200d44d989a28b7f186c2df49e58c8e10dc2c589e49ae3163c09c93751ae136562c998a91b1f18249a24d89886e4ea26c1d32d2df135de21b858d203135d616d9458945b0fbc5164d73918a1b0a6b8c58f25ed35be01a8033078a60122dfc035006e16fa6b5c4d90daa5efa6b4c031006e5c92413c6b10ae21354bb8883d103e00c401b862929591ece5d283c5164112a6afb83050f661e4401c413b8db210dc324857f08ae136441384a88027004c09d4d6380264f826adc0132cf50cf6009833c9ab3004c7024d5380263b1a6a8c0132661353e00997e09a8b004c9ad4d4380265f8a45fc013117d04be009812e947b004c51e4d3d80265d7a69dc0132ef134de00997749a67004c9e64d2f80265bfa696c0132d8934a600996d4830f004c0c34d2580265b22691c01327bd347e0098e849a2b004cb424d0f8026500a684c0132b1932be00995609957004ca0c4c798026505a62dc01326cd2c6600993ac95ef004c6f04af380264d82567c0131ab12b160098d3a951f004c65745a78026169a528c0131aed2936009939e9483004c9624a3f80264d8a51dc01326ed28e6009930a805f004c0174079802601e243cc18d10f1218651c8861247a11c491c486188ee218251ccf351e6611bc7984a3593822a4a514c4711dfd21e60f181910026024443c97e1071a05ac196892d8d2a1c0a43cc01f26e63ad42e985d907be05c41fb83ff0bf20614b5281f7119e15f43198d5d057228bc43c890f12be27c44f9892d2c125b6243cc879143a2584a37891690f301a443c89651456247c09c845709b202fc35f48799412270443c8a2910d65b62517ca33144627f44e08a46945b08641e64a2784ee09cc7934a1f8caa0ffa50ccac507de0fa45b64a15812e119248ac69d2ffe001237cc6af25910f363bb935f2f990d4600983cd067a506c1748715012204c448a98130bf2146435186f904960d44b23422b8cae08aa2f2c7070bc9283e32496e8941b1c2c8d94a0787da51e2234c70708d1006616e801893f3012458c45f18afe17c24fac3c5269d0eae36a83aa92e30f9c4b8425f87ce097a401c035100527be312979093cf05540ef49df8d625b02452c6d511492776385974093b31ac4655413d8c4e04f21cac4b5072915b61f9856c900b096440249938c12264a361c64d0d85272635a96a09383192463c49bb8c4a53e24d9c62523bd26b62c1943e926f0f0c49b49a5aae250424cfc091260900e60a38038860f0ba418349998c822bca4c5c0912eb1260e048942a92f302446b1496d8122558a4acc0912ad90cae048832a86630244198432d81220cb2363c0910d8d254e04895c4929f1c34b6e476b8e161daa4a6c3e72ea5251e3189884928b1ac4bf549418e0e5e32439c6b710e524f61f99844926f1adcae749318c025f5a494c3d72e75249630696aa924300dcb10491d812256022e7c61f2ed9047600982511aed00e607c811c800711c4003877f013e000c00580388883173c220491981220cca48ac0132d8e0f34048813103024b9c102937692231364299947d1052211a484c36b06c6044cb6f490580260614ac696ea8beb17dc2fa870b09aa46ccbfc4901a2fa40740e0912a91ff1aec39348fd835e3e3a47dc06700360f6c05a48f78376073486448e79e32475c23891cc8177114c25b80bb0955238677b8475223121ee0dd81b71f211fd62d481990a2d1f3e19b8ac085030794140432f81220cba3b2c0132c7d0876023876504390de60a8830306f11e2628796448b8f0e1ca7745558d9e190c21b84a38b8e128c25445058026325c1299414897f137c3c4962e88f30d84a4a836488db4a64803849f253d11ae35e851888bf00cc0188ee0872b114c32184a885570aac1549216854f3f8c7e982a7200d0c1e04883cd065502b631c8269015a0a7a114c0132d8a502a0c4c013097d048e00993c280e356c41b3406f80260134482406d8d6215c49bd96f2807b50f4997970e8077009c22f979e807300dc238844b27d100562fd860b0545004e00a8013121225b401c818905b21a54173803d07c2256201cc0391376048c23589c900e201bc01c83950dce004c3e783c1002a25b4484825d0fea2694357862300761c8c457938125da62d4758899f0afa141201dc46b139200ec3fa403d8072004c3e783c1002a25b4484825d137611ac4e487f5134a1abc311983b0ea226cc01dd8b50452267c2b9898280730054009846b10f600e44e4890912b21b7c16f83e100760db4a2c89ad0cae527a01dc0391212004c43d895907c20b7c12e846b13921fd44d286af0c4601bc036803b007a01c419483c113c660ec3fd93bd151e24b4b6d89ad0ae2195cc54899e807300544b6401787ee4f2200ac0130122277a009c0131262) (q (ReplayFast.packedGroup 6 0x4c1e96293050e0204c428b93030d420e34129930725ca0c92985c3d7035602cc4d2530783560cc40588e9ca2334b149828701311a196c2d4907507ae446287fc0ed21fd4c1632d96bf25894c0e962865b2a4650da2ffc5ff0c22125a962d1350a8e4b1297fd3c90bb54b16962988d07ae196c6fb875125df2a1c15d8ae09ee3415481881b51ee14b9ec5d8c610e9e3122962d1350262196c9628328a5cb242c15d88e4a59340a482581b51ed14b162a396b0a26b196c0988091275e50dc38186a12d620cba81cc14f2269408e0a8962906fd3d8e7b19039036a408a955c0d11f6d4aa609894370d425ac41984d9b9b3629dc25a8a789b37196c15d8d9b13454a9e2f0979700f14a6619d8fc2a51b3e8491cc1b5216948de1258330a40b14a4b08517d809e45f2052c275014947860218f88a3bf034406b8ecea39b4ff421e840d0a3946ce54082bb15b545f668a802f03d20cc281bc1bd036a40da89ac153028e432a898c14902ae40ca816c1b5037640b288ccdf70e9a532287fc3212cc541d609881ab286e145c27096509edb06dc7b6503f8e9a2eda805cd0315c93f0e0a89547024912562fe860d09293ea604883170d453c4602380431f513c3678682391e210da61b480b49f5f0554c6c4d718daa35c27a3c4552e793cd67d791350382430277cd0af226e06d47cd4ecb9d96071c0d881c31ef53b2e4d381af035a3e125decb47177a06b40d98f90968f3b2c5de8b469d973e4c85381cf228526c677c849f1d95003e6f984f90012003c4d84ef788ea11c4808422183c61b7c35d87250bf61d042cc8703044205a41298a391ded3cc6a58809c9e570544a9e4f27a0fe422c8308daf20e9088635d86df0e06094c0b487252fe217ec110838e9def1aec36f870304a65f543928eef8bf6126a76fcf71207e07048184ed788223452001c44b00053b1e212802e9d4708642c684371d453ad609c90d88dd302442da86e92ad503060bc80c09d5b168c2cf88b982d203c43b2455989b2160c2ac46f98b1215c43a58ead1d6a1da445c88c70df22604618874d1866174c61a4eb58b123ab43a684d50ae21d2c35892f30aae17a439188af259626045ff8c010ba62ff2756c58907e615c475688af27024bcc1f98ad29d5b1be456d4ea78ae25e5499e937899071854305859319053a8e05f8651276259d43f285f72ec5358e0258d629d431a3435085148243054418181209d3b5a0c2134e9181e65a5a745c1e90b9a013c72b828f147e588a28dc43d27fa138428d4e89aa9e563a742c52901f2542273cc50508d52ef60d78bbc9cdf1f34a534e619f2a44c40da90a89cbf134c36e945e9cb359fc33c4e5585ba21049c74e39804a38e2723c135127206b40da8fa49c8b472423b8f149c8705440aa902496270b7416f8b12962f4d04300963c961f2c3c16f8b169c7f039403c4e3b809a013c1b04e3980460be2718c04f048e01e20f6c1ed041d38969658736944f289c7124aeb8c8a190c31f8aea9c57136426a8a9e96bf1ad435c8b5e9c5302fc4154e25a3ee09d47a34e23886e17c270dd2fd03e922f611e88bc8f071e0c6464e198d6e0b7431292d1083a21b4abc92ed0bee0e8a709d0bb036a3e9a58fcb7105b62c7a708c41309a21452706c8cf0655382e0c28a41077d381e2308463005d2836506885c992f151c28194371a9e0e3464b48b38432192c1f6825d05be38344594e058192031c0128075266537fe1fa848c9bfb08fc69a4def84ba0fa41d34de78d46145420980049bc70fd443e4de1aade217a6ebc073071d37561738385065d374677781b51da1372e394872b0d1a52f26e4c6df0c0e4f242ee4dc3849a094c1974dbfa9222e1a5adc2dd194d2d2e5a58b5b0d7232d26ddcdb3181236de2b98be29b6715c42ba8be69b5f09cc17f8a5e9b5b1024214410dac7a15ac08681329b4f093c125829a9adf03ecc6e49bf933a0cac1759332937303e4afd49b38cbe037c2624271936644e456c827115a2186c3858ad308ae190cbdd8ab11cce16b49be83db1592295c12c831c84e32b6c30d870b0b5a1154138856f0ae62b54571988d0e5a3a6c1ea8ab114ae2b24a4e825910da1db43218ad284e309c43a88ae284e32b6c4dc8ad50c36196c35493c70c6e295c16789bf0afa09c46b78d9b896a2b4a6b7c6c108aa55e4209851509a2155c42f8859311a527455842718afa115430d870b0b5a165c56b84d90aae2b4c42f8643096a5c6c91e8271251926fe22a8ad70e9e2b94a078ad315ba15fc25a85549373115430d86a909aa4fec20e933b0afa55e429a841e93671d3c57249b1ac8611c4a9749ab84b25eb43fd83a693472fb415d8ad0933b0b9c195499787d253024c7c24906552626c4988c0874b1a041d249818c8e4aa24b5c5fb0e81255ebde858717f9241e173838507b20d9c195890584825dda46fc2bb1009022e04580b491ab1c2cc2a483d92fa09fa25fc4bf1356265c4e089888fdb1af42a385bf8dbe1c0a280c0ed099d12fe4dc85010b7e267425f85930fda1d344e347ed8a8e137c235812d11aa26c42818d4e8fbf092c1c744bf8d7a151c25f45c188c658f2281c4cd27e112fe25f92ee8a0326e42df8501131e265c3588035006e00cc281883d10b217044d14501935616bc390898f133a1ac42ba8981132e1b6426987ed12d61f7c280892e8fbf) (ReplayFast.packedGroup 6 0x3f840e790e6a327090c4df51898bfa183c15051838e2204fca1c86e72a9d445eaeb895926c93c3e300944295d717ecbf4429795d63c3a143c287052d2b6ea90849294d72cac88b8b2094c7298c5434a6784e22b6a531ca6d0fc629ba09dca6714d629a409d8a62a2cb300425a8beea29b58ac190818aa0df0f2453b4fe5a3ce4894181906e95770fd4a5b4ab7a29a3f947f049ab82f226aa559cabb15722acc09d8ab6a2930f24536514796fe2dec5bc813b16e9451630097809fb348c47ec9146a22f2ccc5918b2725ce2ca283fc61d0c3630da830cad3057629e2826c6b70b7660944364fd7a45645140e48fd6a09730c460c8bfb02763092822c6c10a393c9e6908c0296372c6c822904b05fe41325b0cb611e4e422c18191f6a0ab0c0c92f4fc383460a440d24b5396a64152032d04900ca465a5b0cf2706020bfc8304b5786063f0a5a9d1ab060646225a0cb4116c22d5c09d8b529e4f47cc83f8305248d3c56024804700863f3a71bc0251e4d0d261a48e370d45146e28d8f14a1b706dc0da9002a16301248f0507d835a4592839c4470896445a787cf0f204a052c8254a65a32e460c85e919b209208f4532400788ee001a28dc0db0a353c5628d80df01ae3c52771c033006a00c47715067804e5cb282fc3b30d4540c64d18a7685f307c41ac82f8922b1a2448a433f867e492c887833b24250cfe19f90f5066e436a19fc339067e483277cc339067e483a4d3cef9134d29263468a489e4f00a40c5400b801646748c48273236936be3738478897712ec79342c1897641cc6d7907c857b0b0415e8a5694cb112c53245c38f4a1e343d187b70f5213acba192a70466093425d85db0b863df482f965d20d24184818950520fd417e83e902f20ce541482f44bbaa2e452225cc4bb09722f823b9c1970326466c8cb844b0ee53df60228f7c9f3b3e740da90b0a23306f47bc48f79f1623dc8874f93806e037488c4ecb894e495a448c0db1121269e4d38ecb1f2607348535047a08e22428c8c1ad036e06e48b75149a16e0492575c14f15d544d60b6962ca08f037c9554e43815e01e2437c251254d1dce3b99025216e390c788477382962994822886f1006411a005d0c920aa46d48c484a92325001e0039135006e1dcc3bf84772c4e002c9f451358efe550a107d691005d07b60f6820f0b721a8a88cc44b1a6936be82f8daf211143ae11e8303204538e671c818a9efb011c0218f7ca1c71ec410050c5809e090c03c50b7a16e434418290ec9e1752e47854b1b96360c04181918690df21bc82582ff208942de180830321a542a67f481b71f0141e614882cea0771364ae44f679ece45240e690a89ecf071c0e090e29ecb412481d81af1ecd3d8e7b28f629e23299478680431ef53c3601995e288bf42dc0db916a816f3b3c22f8f11016e409482a904b20a2411c0a5833b089608e4b0b40b79e1e04943c88f0d016e464c86491ab04724a62786d0c52352464407c833b0472552205bc80f0f02112cb2e80b71e193c3e0a8814f028e42fa6e8cdd11e1d41d622584229c7f012c71f40b788e202dcb214f659eca06bc0d68f609ecb40940e08f649df33b2c77c81bb036e3de21bfd39b06fd41c687481c1229d3f960e090e69e67092412783289db32564c41451b8a36035406e8f328a373c3c06c919c819b146c7d580cd1e1d3b3e76c8ecf20e13db67f28f6ca05b40b47db4ecf81b2034c76750719e2a03347db4ed981aa03740678ed8a0c72ef47b1502d91ee46fa7f2c1b503723f927b6cf7f037a43aa73cc65b059d2bae0aa81492051038602580e100f1297681d8f67039241e2448d4df29ba3f82447d02d1eda3d823e7c131246e50ca3cecfab217a073c8d14661917606d4871451b81aa033c76842b1a0c641b48388a5d0f9d005e32d82b1002e151c1eb81310a3606aca1b93af0d42370c88c854b81de54b228dc3d70262024405980af0a361c042a583292866093435080790a3a0084213451b8262623a00bc65b056244d412983850e02005c098988d01224aa400f851b07c327143a689cc802f0ac40989135070a0e3438094370a2e557cc4682531cf2168c2d4857d096241d487f83c1079e068c0b883e1002e19846018ae3176e25c4616466195d6187433093191122223c9a992d90f3a36fe5d88ba714122eaa1f0c171078213441f089a5138a34b21f0c74d139a2b946df8c2f177234b412e83e130ba4a6a4a7c6dd129d44d6158854722694b9e35793bea55307840f180788563196c15883d72552548c98142b18562196cb5f42b18262196c04896b1065e0b9c973806b05d64c0c1ec83c1302639e498293071a8a4c641588751261730846018c3f138230b252ed063055e3d9a158cb83176a29741588c3ca5cf04c4048865b0bc25ac419782eb05ce4c0c9739307a39a5ab2973c65b07b24b9a982c65b25cd4c0e09892c5ad620ca273cc65b05724b1412993050dee1c0488c8e788a37177428d96aca2330f5c09894370a2e138427184270bba02cc9c186390c165e0c6574e79a2324b14982870102624b940f18e78a2334c0c96293050e0204c428b930b258a4c1438081310a2e446498184e10d3a1a64aaf86f7071a094c0489307079e16a49898657266f4c64998c2bb264729fc53e8a83138229e298ccad915ae2b744e08ad2a62754fc87f972b0345))) (q (ReplayFast.packedGroup 6 0x22f43309055036e3dfa02dc6fb0b3206ac36f96b90b320a14b0c82970a9a151c2cb85930e22196c1d79067087a0a1c77182930d3e0014b3795cb00b66354c6898c32b72356424d832f26d608cc1688dcd1bda35b494684fb016d0b460028d351f2611147574293850a164cb5c83af0dbe1c44a8d972b0cb60a4c16782d0924b3b3c14b9323120e24940ef87a50f561e3444a87551b7628d425a8bf91d4e2fd251acf710072449a492c0b7124a2fe47538c02924b12d468691d709f64722483cbe318ae4a62168c547050a164c8338597031648ac21585992d72626c00d83df0dbe58642be85350cb603d454785d707ee18ec48382d0917b0a5c6e68b53238e466c82484fb1e210be654a8a8d146a2a42168cc5926324684430904b303e0aec98942938e221b7c14285472d720ebca8d906d2aaa0b642c990670b2e062c915842b2c3210f4c4d90b12e56186432d854d050e0f042cc82970dd605c429a888b07ae0a4c71c82f9066a174424d82331d9e3b8c535931905a246844308b53209622f41548d3508324032168c2d117490a1e492824d229a63541438e570935017e3cd805f06fa06d419d8fcaa0db1584b76505d8dbe1bec388951b07660fd4aaa8f2dad9a13a2768d25f21d647fa6d7c0d901be034c76846f3a7921bcc6d7433f867e451a751c3ed1d450b465f38beb15a26174aec42858cb60a142c985990b2e41740b3963320da1cf416885db241e124ca7f924a85a31c442a3923105a253fc37d91b51b050b462a38711246258cc32d8f2d0df609446c191b501d60b428dad32d0926069c18a86a30813102427446ff8a8e1bfcb2c83131b0613a41c58021151d41b682e963302ce165c2cc828520da41e4a7f84932193143c2a742d181660b4283cd633134d41b62cb85992d724784a954b5380ca197c5a9505da19241b4a7f85970b320a1432d80b3016241748a796a71e5a51b40b0962aa0bb069432d95a3002e417483c8f2ca19315341428cc90a8e165c2cc90c928da50e4b07802b085247cc4ac905ca1930a14836865b01660b3c2cc8597219241b2247d66f091d41b62cc81a28bcb1ac42f2505dac6650e4a5992069cd746d483682ff20b9387e70f8e6a8a27144c69c51df81b6477a90dd0a10cbe41da903d2070349483631c82a0a40f068c05983dca0d318e4132829ea08f17ecc3248919122411a45ecfd1243e481c8f1921b241a41a422280d111790a161429303267a16640d28f8b82ce153a69ecd3d1f1606bc91c4f8b9f4206b47c551e7a3ce42d47d081cd22d1479e99f91e71f154cfe0e381c1221d4cf6142865b0b32165c0d281a72c6653fc796933b8a9a44f2989d2df14f5452e7ee914b03824392981c2850b320694b1981a729fe059c32d85470b2e492e8af8f2ca2cb45943a88bf0a2bf03ac437513d81d64d2c0358188a17b062403582d4a0e31cfc30b4fe3a2063fe40e0915e9f0f13644a64f65a0e23f8a62ec0eb03110a1662e82850cb65a6262ec65b050a31742f18075018d31762cc859718ba58cc7964c5d8cb631742cc8f649b9b3e1c8eb4c5d8b2e3172532c65f14c931762cc82850cb644f4a36802b063710f487042858cb60c6c14283d7059d0a166e6871102ce0c6c2a396330b32164c0998de918ba1cfc32d961b059e0a14c68861698bb059c2a3813300463ecc4d34c5996422fa45d297fb14ed0c6e2cb8dcd2c661b7c38885470b26166418d8c5918ba3e766dd8c1317e215bc6164c5da496475a18dc6df0e220c6c62cd5ab1f390c6e38886df2c66067c21691a10cb64c0c04883d7024e0c541e7831b18b21a8c98498c3189e2f9c5f894fb0ae24a6262cd3072179315e6dd8bf0989f31646278c5713823172983c4e9004e0322981d63302ce04cc01180c92179468632f88609f3b1aec1ec8d829f0f197c8d0494992923e740d781ad1f0d4a3638095730cbe01926e6c5990cb637347b2d079034537362cb85990e22068ca7f913d28da50e4015843d1eca555c6ab8ded035e37327b2c5990e224a3439f835d0cbe4c0c78a865b1eca053caab849b000a08cc7c95303aaae197c6ec528d8e225ae491ac6052aad44f60d190c9a9fe3cb685e8d3d1e5a4a3285ec65f1cc13cb67968e46a0ab197c7ed4fb7a3fe41548504f2d835e06b432f8f8a9cc33984723ce47035e06b47bf4e479f56070485e4d3da1923edc0e0913c932313644c84939958a34f4718836691fb3cb472388fd1271479e0e190028557175c03c42a785560a9c8f39234a5cf46040d6912ea55706dc0dd8f8295b7245456d529996e62fc453b8ba50d6260e292bc6a106cd3eee86681cd1f75492e8bd81ad224d46fe8df90c9038644f2779c4751de548fe58a8b25161a14bc5985179a2f206e48595237811202d26eac3cf07ee3754173980aa46359bc8f9522b8926009c21442b1a36a0ac276bcd510ac63b5a912d32d062e082c3519213805a13a2907d3fd27ed47de2e896ad03e24c228f9c5fd0c1a12428f3c2af2411479668a832ca3c353fc4d351b59fca0c1418091e49daf060c2b08ed70d4542c602290b0a35301cc2a7519d8bc2453e03b854e9e5b391c85c4f1fada2419a140d07723da453c9148281241108ae0f4822a9dcb3b9478f83031e59294e1498a52a30705848c14e3f84a238fa8cbc34d26c9439eb6983f685570aac1534fe1a47e) (q (ReplayFast.packedGroup 6 0x418c5de8b471292053c8bc84fb12411d562b890e8816f4d4430494730dbe02da160c00b0b4a04ee17c865b0ee602cc167813b0016224209dc00b281e196c2ed82f9033a1dcc733818f00165664059859d281e14d4a7f87552ae60b045b0813b15660aec7f042c18cbe0b047ec8f650e422cca3b9c00b0ee62246a07865b2a511dce32d82f901d21dcc0b5830722bd1dce44882f90b3a063c0ce800b281e14d432d94ff233a4e5c96284eb1d3658bc3b98b611dbe3f8c5a087510e423b42448c2f901d205ac0c7800b281e1b7ca3993510442151c2a994c50c1215a445e83f7085a38c41b386a105e60bc444848bd85f2002c0c793510c1215a430594c50aa6151c110819d281e0ef4aa586a105ee10b4448c411031e3e7498c8891005e02a49988f649123261c4d0898d12062652437c0ed0b491dce3b9865f05822c8a17cc00b05f20ac6a0782b08c7718ec3a248018dce0fda3cec00b0b491dce25a91648c771d1c34a94a085f31c0400582f90c761d569b989830cc30fdca39463b8dbe002c9a8860505f20244330863a8de713544bf46618e22589231dc2f900160f3ca39863b070a0fda31dc2f900160f5ca3986df1ba9170e64e845719b90be600593510b860be418b81aa8b87002c9a882f9208e002c9a8854705f20c5ca3981a3075e3c7c21440cda3be033218bc59d2a550be6005831705f24d4430585fb0cb60f2c07782d5059e0644a9343cb98d216921d8d32326320aec19fcf6d0f390be618b800b26a20be4a39860b0bf6503c32d96f103560ebc1ee9565053d0be62a386df062e002c9a887010b3a05aca39961902e2182430585fb281e196c0c881e3054210b42ee957300d602dc17c8861234246ccc0f8a27318e29ea05bc183030a159427280b685f3196c17c89a305822c8218bc6fb062d0c6e253901a862f068c32d800b28e6151c0f1830703524d4430485690c0a460ca62859d0442182c2fd940f07be10b418b831b266e2ada18dc3d3053e0934954896f145e18746dd9319003224d218bd1a10cbe29747b2914b09f6313a183c54d21790a16ae1807880170a140058193060e002c0b383170a9e143c46e4317860e0a14005810902ce151c09986df0b26165c249922b24624c944bc818a860f0c1c00581670a9e164c32d8307062e56f487043178cb60c1c18b86e50bb50c5e00585090a22196c18382850e221a8c97f83b320ce0c6a183c2850016064c142938d062e16e400582850212059c2a38133032a0c1c34f87011c190c5e183828500161b7c388865b0b26165c18b8cfd0dfd0c5e00582850a8e1c4436f833f0b260c1c39f810902ce04cc04881950762196c1e5832b0d4218ec18b44bb888a3eba247c47508de3c4a1e5c091049a4892183c00b050a065432d830731a24622183c285067e002c2a3865b0e021c4436f85930e7e04240b3813301220654183906d20ce1a8c21e805b0536464c2e892d2860f4174ab28306867f002c142810902ce151c09981950e221b7c1d896190a6a196c9e487432652182c3028e5d0796164c2cb8e3720ce41b416793ed08560c4c19f91a1120d0f2e36f87430c1617ec57582a3049237221d8c19511690c5e35183b32e55045618f959280b70c5c126951280170454a7f865b00b6002c14942c19cd63f92005c65b050a016c2cc81152c3213ac1d885db032e02cc05880170b2e152490792a71c6255cca91823310de0a5ca6d8f7d1122002c0ef8d350f4a1e34160844b0975002e532800a8763196c02d96990cb6016c142811501120ec4ba180b48763196c02d85970b3222442758285022a58641378197015e15249538e3104660934129969b052e0ac437285d127fa170c0ef800b0cbe1dca158c65b0bb50a1e60987511821045614281150b26419c21e805b050d0a4e8a785e2850f196c87041158b32196c02d828503560ebc97f405f8e7a417a02dc2852c32164c02d805f20ce1c4436f80890316045408b801d0a9a196caaa860531aa5ae405bc93907ed017e380859700b653fc2cc865b0a9a44f444882852c3202dc2c9854724621c440588e311efa065cb888983052e1bac39782870e7e0ed482e848f097e110c98c95730bba08cc15881df1a6a1e943d387ab0f1a4e6444a875500be1c8490d933105250ac6448800b0cbe22f2143c98319921b7c55d85470a6a4f24ad0833f26320a9cae2865f05622c945998571165102de05b82850b26016c2cb81970cb6151c99d96190a6a182c32b873f076e3aac14340b78b2e196c2c9805b0a8e15342cc8285032e4cec29a857d116a02dc6e694ff1122586414b81df0f4a20048db83992d720ec457b98d520ba634a1d8c65b04de02bc1e58e31319e2d8432f8e6a852748a44dc90e8850f260c45a86df15765ae4ad0833f0bf6182cae294ff053a4c646cd82a7056236ec59940b798ae36ec6098c2d25be30da02dc7010b320a142c980b703560f042a3859700b654ac833842b271a195c22185fb2de21cfc2a686eb2c3205c42be872f0cb60a1c1ee82cf05f64ca407a8e3112490a1e2a3805b050a164c05b859903561cfc30286df2c321c441eb86fb0de6546c71c906d2aa902de2cc81ab050a0ec4b0c86df157616642cb805b271a3b3c32b84430e7e18142a385930e2214d432d86fb2aaa546c99284e907a600b41679687119e0cfc6e482330cbe) (ReplayFast.packedGroup 6 0xb741d5509585ba1ab4844c70d2cd1379e3488de6a0db1c4c26f86e890d71abc435989f0b754196269951c9b37366c3364b198dba0b7c44c48a787d22c644534defaf9a4b6c6f74cbb8b5a1ad465d42f584d60bd40fa4faba49e445419d92189ecf3d9c7d591c4a0c73eec89b81d1214d417e473903920ad41760488f3d30391256002841309293426684856aa0ab045c836504ba3123ea414d504984960d826f3c6890d3e1a746f34fb59f6a46fa80ecc2117560f145934e6b9cd6304a22fc45f227e47040e190caa01340247f181c31f2140362bd8fe2a01707acc644f9f9f3e47047cf913f038e3ee2804c1c71fc53f960dd81c722813d9e7d58f669fc740248b781c1222921be8c0912f038621ba7f0c6e31e793f660a6815302b240a2513ca2724793cde173832c99ab335495141e79e6e079a7e5c3eb17493eae7d59191217606fc8574fc58dfa1bdc3514fbb838a072c8614fb59f6a06c40d6910e9f6b45a40db90b49f5706c40d691149f4706bc0d68f8288bf511c22f4f9f9f3e45ac0d790049f3f06c40dd8fa29eef40dc7bb4f97a01244540da91c488fb11f4ad24cc5998a3eecbd7447d88fa13cc27b90889f2b425c9484f8da23606d48074f71829a3dc27c4c02902653dc60ac90be9edb05540a490f69ecf450c0e190ce9ecb3f1486a81b523153d6e34985149d8f18e47879383093209a41328ec69eaf3d5c7ad446b89be11aa7add45117013d5e1f88b8081071b8c23c4081810602044494f3d812255aa79bc1b703763e3266ad01d037647625cdcb9b0a5e3352789c0ed246d3c460a590ca8407080c1954b138c562c4a771d12b036a4072191c32319ed3b7e2d6870d05ba5c1c96a4ed19502107453b4b5b8e1a2d6a755c3fb1d4f0b9c1c2948d0dc6602a74ec13315ed39ae53d83c71751391635e9404968f0e345a34e3984ca00ba709c6bd28593836a5793d09c0f03b40454dd588ae4194c2b483d8c4e09640fd883d25a937367de81cd219d22a64548c429b93310c5c08371165d040e6cb8bad16f6040c6154d9b8ca6177a6b1c30304ea29826acc00508ee11bc6934d43800a104c05984bc915322a46074d338caa5b8a686d12f2f1646021b4c0ed06d1083e71b9067021e083a45dc631308e22ea67ed0ab1f2e06d48994cc5998a06dc0da9006998b444c0dd8f8e9947036c06a8f36993b2dd41b88b229913303c619841d17d9315e71f8d630cd9313e26a92dc977b0b241658078928b0f7c4a24b618c0218243364b5387d62eda5a3c38b00f12d065ff83eb15752b3656683e915bd2c7e31189d8916702fc459401987ce006258cd2db132d2c4e3118a80959b0fcc5664abb8c9a18b412c95690cf64f0433b9094864f0c9c6a74ab790b24b523b9d6a90ee644bc0da9020956703540678ed48f3b3d9c3ce4a959a06534c80544038806111421d4a91951a3ed486381c122752a365468f9f036a42ca546c1af035a3e2252eca5d168e384c0dc91188de7395c1eb8332815705e4379400381b2000a01dc0ab0075242635089088eeb111c3ba4a6b87ae350a532d68b2371283e3858a0e8fa303643e84307a76e0c1a052c0d7014929760b88bbc81830f940604a3596262c7a4b5c587308524e6077958286f308f41bc45cb8db2172a492c2352a09097e2c3825e92431b9c55d49078e0244d2473c14f226123761268e9c917b08d4b44422b848208aa3b5c6510ed522ee3508b1889471924251477581b21dd2448c6391a6521be889916d038a4a923cecfdb1efe070c7ca4789a33222ec7bf81b71f551dce0dc81bd1f1d15ee2bd856d07ce2ee21edc3db29d10ce631c914509310cde19c833721b91bfe37a854e87630ec495f8f5f08e24ad2247cca30917122c2c285811911122e649858b19890c6e18d88e687973cf423a847724a10ec61d88f5708de3d6a1d8c47508ee4ac218dc48f1c890a1607a8284860f3a9411882eb06550be60a790828583381cb1e42b18c361884540413b82764b9c0d981b9217104ee8a090cd038a476a05bc7290e561a144b5400b816e002c15840b78cb602dc99d813a857b0c6c95b413b8cb6002c05b813b26a218242fd83cb092e1324183413b81de0c1a05bc0b700164d4409d819929fe58cc304940f0cb6064c437879d0ad2133c05983b0827702dcb19800b26a2182430585fb0dbe503c0b382bd05f24e340ca82a10f3a0b0482384c90f1238c41d881850276159217cc2bd016e58cc00593510c0a18242fd86df02ce1c442b48547034e0b0424b84c90dfe1bec7188d83062a0f3c1b3988285830af4005940f0cb61694c6984ce857b02dc0c6800b26a202dcb1986050c12182c36f81670e2215a42a381e30dfe1bec7188d8327a63b6409dd257310502de05b813b05f2196cbc740b785f204ec05b8161009a04fcb0c80232e4604747e1413b8cb6002ca0785db027602dc0b0800b0e221b7c9a8813f2c3217ec302802b2a9e5bc404886bd08525c142ce94391bfe481a09dc2f90cb6140400585a5016e50e4373800b28da1d0417c940f004604ec32d80e9033a02d49cb969a827702dc0b0800b0e224d4491a813e816f196c09d82f92f1e02da09dc0b70276002c32d83ca816f002c158813b05f2002ca0794ff08860b042a6833f0cb603b4267848b0166119ca7f940f057a4b9469682330ee602dc99b477391fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f42fe86890e4e1c04306869d0b6a16dc2a3843f0516165c2b28f9d1bea144c725428b8c0a17f42da83210cda0a2c2ee95b9318609346a887851f3a0b4207ec005082603f4495829085a337d470a8faf1cc50a4607e8119032a059c17c8e3f0c1e0a4430680990026387a145c005088a112c75740fd85f2245407e8577246103f655a865b02320be4148854d1c7e16d42db843f12260a2c3758005006e1c042bb8d0b1d9e275c0ef82d10f4a1ea43d580610efa205c44a875b0e0e03f46ac84c51a4e597c6ab4ab5b1a20be2148c54d0522317400d97229257067c25e4513800a16d42db843f1d6e1114024800d0dd600dc3808e6302aa4bd419a892b1c5a50e419d8db885f3046417c85970bfa5bc42a38513032a38f400284130c1a2ad40cf84991f392ad66fa8ec90366374a50dcc5f15f231da2d5c005006e00340a78d348a27181408c82f90b2e4d442fe96f10c1a1a742b28db10a8e1c0475e80fd0a264b847ce45139d7a380434f832f0b6a16dc21f8005082616e4adc98d531861e142678d55005e546407b85ab1ada56cc28984fb156916ae00689d7000a00dc69a81df088a1e946c3878d09f65aca17cc5a5000a104c8f986050bfa19b408c85472b7235442ca800b191103f62d58df51cc6363470a82f9001a03f40ef49d7829e05546bc49139c5e1e121fccd43119d0e3e6be8e7d01f236921c5c4f309f6362a190c00d1bda037c6ec41198d221a24381838f023217f40ca8193000a104c30685a9093201642da8165246a0e1434b8de725ae56f447f838b0212168c9eb84cd1a460c840fe874907f207f42da8a2f122615d42b889da87f306142c983f90af63a546d585291d1d0e3e30785a90aee17f450d81ab1d7a0a7c12985b527ae13342d195ab0d3a001420984c102320e3c1ee838d070a2d1c4eb914c871f487c1c74a1b8b52094c2da93d7099a01bc2bb85fd2b7a131c08c85a32a3e56ac34e80050826130430780891e26065c14e95c72c0a0e345a3962b03fa275c517874912261c8423e49139a4a27a4c60891293af001420981850b260fe42bd8d81132907f600289d71402107450d41198d221a2438185a9023205942da825327ae1334691806f2449046634886890e06068c2d480ed0d3a1a7c129806f023207f470f4d399d660012685c005082637b4685831b1bd61dd469c4d19800a104ca658e771a32352c3ba8e72a46b042434b8de70265371e6ef8dc7035a369273ec6eb000a39f46f98d7ca44b012c70f4e3392de24d41e289c49c0338ccc77823b1c013af62dc95c707ae233a6adc0050896113475e438f879e356c0358069071d487e348869f1ab60ebc4e94cb9abea57fa007c6eb000a3b1475f8d8d001e34aa659c44b001d32066598c8119722704656521b849a0caa90ccead0e0538cec778e329acb1be45fc47878f0e16446b2428d851a560a6d0c06b19c936466d08ddb029636426d0c14902aa3682332c665317d47464a4844d088a2a348e8520f947614628ffc713261941c638a83b520e133f667e91ff1f5a070485f51ff835e06b47c050a7a14e0d928f7d8232fa946b675083669a7b23f44a4846f1a79469633286692d211e6e3cd91a49f335e4c3924f71a15a06d47cc4f6d8d0a1a4cc1987249d6711142268eb29ac711c46b14f119ee23db478891aca3cf08fc11d91ee8f3b1e7432f91e6a3bf0a6cc1882a0941b16b450649b3906a26ca865cb971b2d41668e38b208a871bc42a1502598922ccc1b88b849df362ec63090ca8a27144c6ec4ee79dce4cca4bac60312e93b9e2ea8230890f121c20343379df20cdc87c42f99dce055417c4ee7a35e054482c48e7806600c4773429991ce4092144c2890532185a8ebd2ef1885417e95e90a109f24aba81ccac130de2b8215ec2bd093a128480b5025a072417c0a690249ee3055c7b851c5974e30043f18b749c37386c14f4f0ba8424712770cf0b1dc147265da837116c9471e5f7837116e5327664e8c00a38b099c31b8aeb1e1e185a8e0c4df0a3146fe944852922110d86373836106ca07c45ef4dd780ea375a815c153205546e68af885ca36b07ec313827e9c7701ac03483971c7546ce12c870d2ec1283650692f2a343301421b8c409ddb0c0c776519db03e30a28cdc5250a5644128ccc6dd1a265fe28c9c74f17dd462e26c84d5180d46265928c1106e22dda8c1cbf9096a2f9a1f7c3ef15a10aee15d8ad4a2f345e42c28581190d45e6648858b198545bec2d8bf8a2d720ec4e443ef97e60fbc5b951698b5e192c46a516596522dec1b88c2a972f1b545cb515f8dba344a8a5cc290ea230aa72cc4371cb1451e57183ef1709450e31592a0a283131c3188496972f1b5c5cb51338c8244ca89fcb7b181214bc615513d94ce2b7a89dc2bb15ad299e5338ae094b7096412e8a5aa26f1d3c6085135ab765f32899c6d50b024e12898d4af0245448e173832ea2332f8c2978b72868b0b7ca1d93f306892e5e3658b96a22b1d3460e51018e9630aa875c70d05ba1ae4a7150e1b14a22ba86ec74b176943563a58bee9bdf0fa46f750cf8e963002866d27f24f6149c88050cba60a3112863c74d1851102e2058a14a17b149c2929122874b0e94bae50b989b215fcc5992f089b716c426d8898a11342242af50b588ae4d2492250b389c250b2853d26506d5425e21b84a28757) (ReplayFast.packedGroup 6 0x147c5f5468385b61a0a159c0bf0f9a20a4a1e865f0565355642e931a9aa71b44a5445f782f21ac416e83c50e4601b445785f72fbd35464818c048d071b7434140938126185a6a5cba522322fba6a1cba7096a2eca2f6c2db0bd9220e32794c304ae220a69cd137181d34d612e94930cfe2352695c6511281349e866919b237d349609c8b849a331b6484b4d0b87e638a23e9c23f0fa60df2684c58f0b222fda67dcc230b1a301267bc36702de38c2339c1790ce53396997924499bf45fc3789158800300048ff4cc1800241c265cc0012a6d19960008664996700048d240c38002030a144c0010511317e0008fc498bb00047d44c5780023f8257cc00120b92bbe0008e06956b000479e420f8002083a1b4c00106d1294e0009636942700045294a078002445a4ebc0011db127560008e8892f30004745408b8002022a4acc0011b050a3e000828e929f0004a8744cb8002132a4a5c0012dc1250e000972a92770004b48450b8002142a496c00112f124ae0009624923b0004a8d434780020d1a189c00106252456000954e9227000448e491180022562484c0012ab523fe000955491630004a9048ad800222b2418c001265920be00093148c2f000430b46a380021a8a3f3c3ed170d1e6612e93428d0716bc3418a0688bf3e7c44e845e8f270dc46ba478780b24d345044785886e25aa28fc4370a3d1e0e36b946729862bba2a2c44f0a8a3824a8b474988ae1552393c6e50cae47da362cce30b06334a34fc74d185d1a7634081208d2f06ec8774691800218cc98a899327da00b401284648d13136435f460f9fd23f3419d8f8480bf0004388805e8c1b2de45bd89c116fd135e42484d68c0b31245c287e3176d12b612e84ac8bfb1b6472c45b9962208645aa45b7984630bc40e8bf28b6b45f4b6545ab9eee416a2bbc1391de9144e89d8a7c83673d9c0d99063232242ba25ed2f51cc112ee0df9062892b33dcb8f8cc0891f3d0c843926924da32cc93544878d1a24b220dcc1307f31d34607438f97e60e2e5f8874d17d900162258004869305c4804433d9a1222c2190c6b71dbd0be63359130836706cc7dd42d189c2384a162c69312110236046848685070a0c80542918e263b5a10bc245069107f62bf891082431b6466f40fd87c6253a02cc58d1cbd004e11e8120801f1124742400d847a35ba000c00f1b4207f434b8de7000203f46a8800f0b6a1a242ed97d51f3900060fe8000800b11c406c96431cfe1312000c0051d8a1134006800f0b6a176c02c865b1d7e004c695847101b21314418882f101a1df40004013801e0014762800d0332063c6c68dd301f637ccaea801281fb001420991f3098e03f20fec00f001a16743f340018002590c6c6807f031a374a02cc00f0b6a176c00686910c1a1a742cd88b91d621594764848f00273b143788e62801b003c6d095ab0c0a004c02c86910b2e1d0410b860d0d3a1594007800d03fa37e2006c059001e57cc00995bd0f0a339412686050f321a442cb8741042e183434e856503fa00340028ebb1c2e12ec73241fd9c421d2c2474059801e1f9a009c6971bce16a46a880fd098e004cb198f9d1bea36e40d681b51ba601646b040138b52354407e84c72b7a1a5c6f38f9d1aa234e40028ec51b1a13e4009833d034a06acbee82c501ee1d24b0840139d8a00146c684f9002504662ca85a2802732e469c800f0aee5754af98ebd1c021e140098df11ada376cad986f1204503f600785b50bb501061fe8cc48027001401b800d1a69003e02080130b3a001420991f3001e012c0208051009a004c302860d0d3a151c2cc81fd0aca4d443c98783042e3b043c3846f13a10106009869d0d1200142098515001e014402680410b3633ec07e4041802617f4b78869d0d1200142098515001e0144025804d0b6a47cc0fe8749023201040c681991c7a34643908a2e8083001420991f3001e0134028869d0d1214540fe8749023217f4b78838f00821c84509411980261a74344800508261454007819b033a01046ac89d481fb1b140fe400f802603f42ce800e81fb003c08c8012801f3544002841323e6003c2fe88ff067a004c168816b0c1e1a7c2a381e3031203f4148832b053a53ac7ce8e8285a31a4434480fd0e050a2e5a68b39083a2d7207ecd530025003e009800f0b3a003c009800508261a7c2fe8701023a0a448f996f1033606746a8832f122a3e7407e400f8026003c08cc6910d1222e438140fd8c1e17f414f8005082647cc7258e631c2a3afc6958d631b1901061c58004801f004c6ad80050826183434e85fd0d1206440cd819d0a2a124471e96f11f3a003a009c0fd002616e4168869f00820caca668577092a0a2c034806704a2046400285472bfa5b6a020c28b0232007402085472df1010600995ed05a203f4729828b00260b442bb893b0b6a252caf6804d1b2201440208005128610dc72d8eaf1c1e37ac11e8f928517004c34482d104a215dc08c98d101fa17f439386050d3e16d42db854d087e315c9f38bbd18ba0cac68c833d29d5004e07e869f05160b44009832b0b720fe2009c0fd05a20a2c0028413097a17f447f860f0d3e571c14e8e0105f2064c1de8d5529d6004c6e342f9800a2454729893512662ccc5958b25067a364c20d8ddf0b5635f2168c70102310a4630285fd0b6a19b4ab2428b8232)) (q (ReplayFast.packedGroup 6 0x1334ae04059803202ac07e96a50afa0c9c688830500b22eba182c88510ba20ecabd830513910166b52857d110a217442f881f10b2344422a85710d62378c6b685d300b10c9eb52857d003e0c9c5f08b1f17d10c9e32a86df0ae21ecc1e48de314ee1a4428f412191fa0ebc8db40fd803e2fcc00c84550ae2007c07e83c11ac20f242db8a8b10be18cc1338859103e46f461c40fd9b163442055c01f078a0b740558c8d1b0d02ae2b886df0c0e5a941ef857d0155006600f8c2f01fa36cc5f38bad0c52006207ecde30ba6305cb52857d0d621c1c26980fd16f6309c3418ad881fb2ae42dc8b3d16aa2c44328843702720482070c6db1af1007e2d380fd003e1a4c37a84c705c2063c2cf92e30b29007e00f85a701fa131c31885a90b3e03a40f0818f0b2a1174277963d064d007e07e84c70c6215342a3801f09de02c4193401f81fa176400f86fb042a245407080b1151d03862d38cc91b6203f42ec854d01c2151c29a801f0ba60854010801d145e13a42ca8c8d11fe0b644248879031e172243ccc8d13fe257c4f689e91b2227aa2e4cd0d0e3a1c8438c85c9144a285c4788a008b9317245258a0b145636444b245c99382172450248498b2a61222d3c65525c203f42ec80eb178d03f600f85d9098e174c66489470d7a151c17091412f4a54ec2cf8b610afa2d0436f86070fda169c517816927a204c4a1b8879035213449e983c1109227c44af89ed12e627ac2d686af01f921264cd89af0c921b644248a09086e4ed44b148498db6282421b887f10924d625a0c4c7128e151c2cf97a50b29007e00f8b410bb2131c31892a905c2151cc15401f96821b8c26385d31992007c0338bc90e020e14ada91410b3e5e94249953b16c2104c51785951156181cb8c83df11360f044d4890b12de24d4311904c97932d0437198b1128d2d0637184c70c62332410a8bc91ba60134010801d009e02cc17098490a8e591437d842906ce124417782e712b20f745a04dd39792176426380b1159d2f262ec92a917924b8426380211ba6151c21497049ba706640348bc925c2195407484c72e0a167c193846b0b292f2607485d9178f02cc1664bbf97622f1c5e489c1177d0a36075828c9b8f095c50747759f223c048928775225114fe27b853e800713e40014db580f2094cc454daba2063bcc8834d798c960864ba64d598272354a6a3c6dd207532ee2c18f86922b24548294cb182f2136442dd44908ae216c3e442e382f2161c22b82e2913f1ac444f4c65827202fc0fe4a658ee61c845324b41afba158c0d242a184860a824f7d18d1f9206d486b49bf9a8e294a4dac7072285227e22b8571189d21ce48a814290370fb475a472da7aa4e8c76146b5903627ba1eccbe50d6a134c1ec86d50e122fbc355874f17da5fccbf8888b07aa2fa45908a77174a16b416e8c6511111ad65f1967917da464c1eccbe507b22dcc35a8be317d25c045f6801716421cb453b88b507aa60845d246b596e61aec26988b528460f041ea8be914ee32ec5d243d997ca1f641ec970117d90f665d286e307b22f8c396801714ee2c841e182dd31622fa41b6887287b32e9436a870909a61aec45a942307b22fa41588a77164216b435a8e548fb30f5445a47cb828604446bc4093a83a024c06445c98b5e1b648328a08883308642e487cb113d0c261758d5885433a944df4271977a18cc13383d32d860a841268e4282f71b04a1196790a8e568cc4687290e4a0f54300817b09be4d14b1e91390afa06548228413078209c4c318bed17662a145a08c4684e3186420c827118962a1c5988c1f186a3004a448cb084e30c2438685ad0e9e56745f98a8b180a21b412c84530c861db20bdc6c10e520f54ad194232cf2151c275817b001609c420ccbb50e9e2ee2138c4eb0a8e59e436094232b461ca41ea817b00161c9430c988d0e1a09c46258a8716622fbc60f8c2b186a190412c82dd08aa1b5426c85ad1b5509c627585472cf21b04a1195a30e520f540bd800b311a09c43a78b3484e313ac2a396790d82508cad1872907aa05ec005827106131d3c61c427189d6151cb3c86c12846568c39483d502f6002c138874f151509c627585472cf21b04a1195a30e520f540bd83c1301209c20bdc7250c321ca41e08c4330c62fb45d9985f150a30a460e89b505ba1ab438685ad04b207ec26c86cf06422d6c42084190f861fe43ec8db504fa0ea4184830d047e05ec7954db9868e0e426d5c6b72af936965718ae50e9a2b7a6adc179281112266ad8ad484d309a471c44838912120c30b45278a52149c92e4da19b2614f629e8bb89b271d2c86e83c7150d2f6e65e8bdb0bee2d8a362d1790d89334e88a8cd29b23134c4d68d71108617bc9d94d8d80fa0012684c6e30122294c75343638d1a0d8a25dc6e30122294c99441b39ece12ec0d94cfb9a1233ea646cd8d191918363068b749b1b45bc6c5c5891919361e6178d1117e5360e1e28b289b031924abe4d7d812253626bcd45d2b120cb2417c633105d35d6b9398c92e060caa6b7c3c516c935b61e091490c66099c8de8b7c80b3211426a8d6d164e2cb402c8b229adb1c1ca5d8c1b22be30c26b1c74b18213586c0c8bb8952718ac3148a929ab72b24560852f15c13566102832a95770f0c55d401995b200645944ce599ca50f26abd6e716e9147e5f28be115a2) (q (ReplayFast.packedGroup 6 0x2a4438e87210e322d5415a8a1713d6245c3768976856b10dc15a946113a10b5ebcb88f305ae291c4fe8a23091e172a16bd79711d627845f288e913a20b5c486862b1b8d23ae314857311d623bc47c890f13d645a442f881c91f316bc2b986290e16192485a891b305a2582477c70b009601344f98a1d12ca247c09c8651017e34c485a48eb91d623bc47c8257123d23ae487825711d523be2b9891b04ae42e4477491b8ae642e448b48f3946628ac47989ed13b62a4c4b1891b0e0e095cc16496780d2153a4aed7972b6e5e5c03597010bbd249e03397011992133a47dc067099d1ed6028804f00d65bc4b3c8eee85af2f9409c895c856b28ac21b89ec855b0ab415a89b707c2019c035888b05ae0f844458021139a1d3c4de8cc9116a261c47d842725ca2182247c48f124d178673788c4856b0ab415a448f948e08644b342b5856a01acbcb85e0856b263415a979713ee164c2478a21143a25dc50b85af0f6a1bb430c861d2de2288a247c01b056a00744fb85930316019c028804b009a01ac24787b5086e02fc546901505aa26847ef825f0cbe25ea4fbc48f13361ed405f892380a2012c6bb47b5922e248c00589c11236164c2cf42b594065e5c15a8a4312460864bcb8a4300a2013c02589f7017e3f3c21b8a20856b242c50187b52f2e013c02589af131a086405f82b50cbe3f42501c95b13a71b9c1fa89d28f6b29541ef8a031a122d043da89111c7534261ef86df13a62d061f6895a94ab245c1ef8a031246243cbcb891f00ce012c02689c112360614a96879c9407242c1f3896e891f5e5c4d742ad931a0ab42478a03138a18bc52a4a37886e02fc8004a039a8e21f45e4448f93360ab451b80510042012c026858d1a121bac2e989af086e351c508910d200216540da81c1003e2d04501916708da10ac2cc818d0322063c390848e9a8f27341f9890a9a1333fc51bd7971a1228da688c573217134262c98eb8855b26341568d09316a15543738185314e256a684d797146f26844d789c1133519ce2b9867291db16b42d78a36855b23b44c683df1a12273400f864d0ba626bc4c3899b0b5e0f34229858b2f9a10dc4628829128212bc156890a9a1323b467fc9cd0e9626f2476c069009e013403588ed179227143179499072e4eac39286850d1a0d9c1fd4a55a93224d44d493ab111625bcbfd88e491db23b42e9898d07be5c045238a5514465f34bb588c491db19544e2862f0cda019c03588ed05992f2603597970bbd2f1e05f890a96ab28ac2b989e0968300842a384271c89274e17789d28c1f02fc1f6860e95230144025804d15212cf636f9496857b0af4bce4b2d834e612c0d54b1fa1aa2fca588c74b186928966b18c14940303b405a49e989aa47724c0cb2716f20dc460f45558b264c3a223c97f13022fc45008c451c6627a46a285932da240740058c030b1a155462486df088d155622984b50aaa30fca98843d044d280650089e8930325fc71994eb0782628451289809573193c97c4a0b8b1a34624f4c97f13030ff44f4497f941635844c083c512fe28045d9497f9c6626041e28a0b1ac2196c4bf9786944b28941328d448957190c22984b509552896059942709924e0ca3f944e941726041e28a0b0e9a2eca505cba70e5e38cc56483fd144a282a4f4c981176e4ce4a7583c114960b745718c030b224074be686d5118a5d240b889e929fe2ae24f4c9c515c6282c2c889e9140a166ca134a0b9a5200945054a2587822894a7f938d157353140d34a258af626045128a4b9ac23132512d4eb314215f4512901d2f9a1b544f488c4944b0f14be78ac893d32edc5f88ae308a602fc4f44a0b819224f2502d079034927a6803882b1a9a11ccc30498193020b9459489e9166a28062c998b513ff200475c49e9964626041728b2916662c54a7583eb31421ecc4f488c52f9a2c9a4f4c9e9156127c648c86a293d3114c58a9869165526064c08b2e93730d1c3814227844e0fda4c0c2e516522ccc49a87510e9a2cc459a897f80161b7c2c98447b06e4862172cb1516662c8c0bc87211ed6217c43187cd10521e849e0897f165e111c1728ab092ff2c8c58a817916661c847b58769118e161c4dc981904360fac4c0897e937353ac3198b3316461c7c3908b150e2219545588093017e357c376497f8ba62cb2223c58308ae05e4acb885f156209741f382b285cb161c0bc825d07ce097c328943d017e51244b59493111a036c22382b703b60b9411b8149125e33fa4b9c17909b20b7c1f18d470e3625fa4afce4911a924560aa88f781b637f2478c1cb038a43f244dd151038a43b243cd02d21b623da36dd6c70d230f3c4c587151a111a0e8f081a2807f00fc39245f387be50322e4c5f32b2d16e608794288b6f59142d445a78d0a3d6a0acc44f02b21dc2104c31f04110c0618095451371149e28486a2862b0c54351451faa1a5982277c02d2b89127e18082391e190c9e1938ff324c2127c92e4327864e3fac24e8fec864f128476543058a4e49620bec17d07a603f47a780b3060a0c9cb8881332c2a124c26394ae864f0c14c5b81e307a6099c44d947f1e9d0c161e9826711363d3c12492a907a6099c44d8f4f049202ccb88812d1a5a124c28785a882fb0f4c059826729ed03f617b817d27a901662ba94648033006402c85d3164e2cb44e08b228157) (ReplayFast.packedGroup 6 0x4eac1e08b35151620f45dc44c38bee130a30dc09d128e0afa261c4c31669168604e98b7057d130e6268d0715150afe26182bf013a05f45dc44c3813a130c6648b351516305416794c90b4217de2b88c4c8b4307ecab991ec807700ec4e944c39df20afc04e863527562ee215fcb3505ba0afc54583c304b25f7c436949c857f222c1cc8c15057e305467a86230ae22f6a15fc88b0b5a186c15f8b0b0dda329215fc61b0b5a15c42fb8abf0dda2d0a12dc5710bed08462c1825a83f30f4cb61409d982a02745f940d998ea515a04ec09d0ade135435b93fb10a6115411684b10a6a15f42cf409d967625544a88b4f08aa10742b78b5f09aa24dc2be89bb25a2214c11680d910da21d429a844f09624e0441f9709139228ec03f97730f22205c3c0939d013a08cc13781f904220afcb8684c2857f09bc119865b057e1684c4e842d23d528ee26a856f083a27240a984fc926f4fec5a7455d89aa096416e893707521fec3fe88590ed24b5427d855c9467301489c8bf890e7288c4394a2f8272437a515d19317e5288ea1c945d275d0146aa582e900a1288651083d52fe6303a510c88b13b7302c60497f10c3616b43858a7b15aa191412b8b251442602443683c10eda399c4ed42bb857629ea510ca7b293a2c92355c6ab0d5a1aa45a44a1d9bae56bc26781690b51285ebee891d0349280ec44851893ff5fc459849fdac6650e40a196530a2d27ae1eb81310c66024426392e101665c44c23811d13d6261a4fbc077093527ce1f58bb493db0e642bd49eb84ca5c5a054c027004602a447649e1869a26722add4870ab6276e22a8be293a75cc40d349d1906224740d04241848241224e6d31d120a0a8a4e2c2e7012258cc5298357065926f61c0820713391f8e5bb8ba90fc630424dbc831026526bec3c85a8935305e416e83c52b52565a4d0c8b912e924a6494817c81af4e3407a406580ca035406d8ee480cb019406b8ee09337328c8d180d71e3526561ac81f11dcd26362aa98370b4606348e0401b803636d20bec01b02f909a600d826884e3006c13848b9803622e24c3c01b241d0aae00d82aa85f3006c17c433d80360cf24bdc01b168d25de00d8ec6841f006c10748bb803622ea4b7c01b17790b0600d82c0850b006c142496780365bba4b2c01b23c90a4600d829092c7006c954496180363ab24aec01b1c15256e00d8c96864b006c1924505803614121a8c01b06a108a600d8228823b006c08e4189803606223b2c01b0ec9150600d8540926b006c6a7493180363512494c01b14d504be00d812e924f006ca094923803628f248fc01b1261246e00d8d3a922f006c69b490f803634b2486c01b1251242e00d8d2891f7006c69148f980363452479c01b1b3123be00d8d0e8247006c09148ed803632ba475c01b195523a600d8c7891cb006c62d4891803653b2415c01b15e51ed600d8ace8f5b006c562448f80362a3a1cbc01b14a10b5e00d8a4c85ab006c52042ad803628fa0c3c01b147500be00d802e80f3006c03c404f879e013c034406b9f1a472a034c65525c1013e00f82e90caa528c027954b00a35b1c6ba404f8036013c17480910c62195438883b51276061c30b845b00a21b949848993123a13a4098917c80a3006c32a82e929462244b939703065609242ef404f85d21954a51887d283656846ba404d839a42ea025c1b91f61008632a8616803b15bc3b9401b93360144010872f055a013c4c6804b0b362a442ca8437135e00747b6801b0c6a264c7cc401d8e5e00742e982d480970144025804d14ba00844c6858b055a167416b805100d2012c026806b1a1a0e5c4ca801d29ae123c279912d203e07048bf448f809601348bb90130382447a1cbc2d7132a0ab403497f100d6249c1cb80510b3a00844c6858b137a012c026853919be44b40e0901e803b27143a689b680370b5c02882ad00d2007400d97f1111604cc1f0ca0103450b5e15683e1098e0b5c010872f096226344c3845313361b542c582d50ba6425c4d743e1891e0b5eb3c87b5004226f43a789b680cf06548e0405180a2008439782ad00ce271416b89a10ae60f8216bc02105ae23944ca899b0daa0ab42588185268a25bc228898d0f5a0fac5e3882a91cb019c4e2805100421cbc156857507c3261c26383e1136d0b5e033857d05ae2394247c48f136d239601082ad0962131c2e9898d130e266c4d784530daa425a247c0210e5e0f8216bc06700421cbc16a406782e20ab4033859b2fe2222c16b893511ca26a44b782b58786096416e98590751019e15682b500ce168c0c897f31cce133a232d025231215c48b242d780d2019c00e83d52fe2222c9be8e9b1d39014602882ad0b36008439782d7030a012c026804085af0144010872f0b290146025804d0ee60084156859d13360144026858f225e4aec29492c085ab33fc4e242b5924e05ec4b34021939a008415a806700d60b544e99797055a013c02589af136e256c485821911f63d3c4c692e5017e3f1a15ac95d00425e5c4e289af136e25bc485898d0b5e187405f86ed1342266c2c9892280430ad40108593316a06144ff4021856a195415684c712ba007400d802108ca062c41788ab05ad0ad632a82ad098e257400d8021056a22ac2aa8465105e0b5a15acbc9055a131c4ae979700960134c5596a511da15f42cd8a2f11fa)))) (q (q (ReplayFast.packedGroup 6 0x3eca01ac00728ba00240a1809b2ca90026077815d00b9001e0038e1d0012057c1a78e69006a39b40238233046e38d444880ef01ca03dc6ee4047814635ec0198009000e387402380551cf60cd402985b30b5e087c3db87bd01ba092c07d8e3501fe39d422795410ee2345c069814881ff03cc03740fb8012037412583350b6616bc0038e1d043e1edc0518d7b00660d3c734804700aa39ec02987631cea347c0378ddd01ce03de0dd8d4881bb0cd42d985af000e387410f87b90f6200d4736800902be015473d85ad1c0622f413780dd089e39d409182531c6a43fc13a8d1681bb0cd42d985af000e387410f800901461ef46bd8033006a39b40af804700a61dc40658324814700d4736800906ae0d2c0038e1d066a33e42d985af0b5a041c2858e972a6a0bec70182352a0d00d6004834f1cd2057c0038e1d00aa39ec19a85b30b6216bc2d6844d014635ec0838035046a08dc7018e352a6a13ac21188110f7a088c1578e3f1a91028e02a8e7b089a00241a78e69000e387419a80530b6616bc27c80cf1022204c3de8795043e088c11b82af1c6a3524072936b01ed00260038e1d00aa39ec19a85b30b5e394411c821f0f72202c06e8d7b001239b422680ce801339440038e1d04720cd42d985af043e1ee43d880dd1af603ec7018f370f1a1df402995732b8a09bc0168429084e13ac23380b3023e345c00480a281f716cc2d683030401037672883350b6616bc0038e1d0472087c3db87a30f721df40ad80351cda03746ee818d0332371468b803101f609441268e350d0e380a07dc3350b6616bc0038e1d0472087c3de804700aa39ec03c8d1f0196056473a40dd80a639040ef8e35019601761288890806b0cd42d985af000e387410f87b91016015473d85b10b5a004e226842309e63a02003ccf906be004c0ad80071232294a003c0551cf60d4c728803509d60d6c1af8cf90026142c736844d02b60d747348e03047a001c02e8ddc800f014c0cc8e811a2e001c0658e30802700d41a98e51066a35ec79b80130fd60ccc1bc8e02802735ec2758e510b5a1e343d880130249033e2d885ad09f2108a01ac3531ca20d7c1ad833519f216cc2d680fb019e0d7c1ad8cf90d16037401a8e3501f6091c1a98e51022639d406f80fe8227347c6ee80db01ff03fc6d68e6c806b03ec1a98e5106be0d6c19a8cf90b6616b401a80cf8d462ad448c8e971c0635ec18182010f621fac1bc403586be0d6c67c868b0226033c01a80dd888239c2067c35f19f2033c73a80dd13aa3772067c2471a3e377406a80cf1a2e0526a7f8d48806b015473d8449009203ec1a98e5100a633e42d985ad01fe39b44bc899d1c063a5c01a8d7b0ede0c0c87140ff80aa39ec2248049066a014c2d885af0b5a00dcb0580630fde2064409843b084614e427c837b1af60bec74b40fb86a6394467c8149047a08fc0898e031c6a07a42e68e57051e247c673405581fe03ec02a8e1d06a6394479b823d024b0ccc701405581f6015411c96451ca103ee07d80ff2c32069207dc3350b6616bc0928e1d043e1ee402380ff1af600cc2d884331b8a03ec3af807b010a55346a4412580aa058419a805306a60d747288e69024a37740a7854f1c6a16642ce86eb1d0e39d41be87330cbe1fcc434875882a313ec740414f84860e5a092c16106ba39a402ec1b12956371202ac0ff1af60cd467c85b30b5e13ac02a8ddd00ba1434283894f1ca23cdc0a7405d9cda01744838e6d024a017402a8ddd09d603fc6bd83350b6616bc728814f8292053c70e821f0f721e34b0f96191b89053e19a833316ae380a0a4ccf9047208f470e8e0306b60d7c4f84125822651b202ec4eb01fe35ec19a80530b6616c42d785ad05f63cdc1a98e1d024a1e2c3c887b7101e087c030842280ab058467c89c509d603fc6bd833500a633e42d985ad023a38d40a4881300aa39b4286850700ba253c70191e71ca20c0c1008cf32621052627580ff1af61e540a484331b890526029950a81ef542c6e2405d823a5714ab9824d005a07ac479920d084d015e11b811d1c6901562d885ad20ea20fa029ccf90b6616bc02e80531bba053c0ab8155029235ec73d8e511b46015419a834b06a60d5c2658e1d0f5e054202ac0531bba05246d1814f28ba35ea029c0f700a616e46d18147031a35ea029cdc500a635ec0a38da302a639ec07b943880a703dc02b805500a616cc2d881991d02345c03f945d1b4605340808e7b0eba1dec04f8475107f167473a41518b6616b417d831f02a103de19a805500a601742d985b10b5e03dc6d181471af6214c70e821f0f72063441f485381ee368c0a58e51028e35ec1a68e69031a070c6e2483f9b8a04043af807f107b066468b482d831a37120a8c2011c0503de19a805500a601742d985b10b5e20b46a4958f01ee043c0838dc51af602140a8875f1ca21ee41a9821f1c3920b607182a52b1d205e93890fd039e3fd23c0c88f209d1bb67f181c98dda07240e28f848ddb3e6c0e790ae8d6f63a4b498e40858305c416046b5925a2ad41fd469d9d4604e42c684370d39186e2b786b52f810bfe09c8e8d216e40a417f90268bef0fac55d45a187ce115c2c381790dda19f433786770cfe20b2261c5a1013a0afc30d84c3098e18c424880b105a62d82261c09d0c36026c2d082bf0c62305420984c31cce) (q (ReplayFast.packedGroup 6 0xf72145c91b07f9088e11d85a282df090c266816f12f608ec2d1857d003e13ac2169589266a091c2ca83ff04460fbc132c27d09e6087a111d7010aea0ffc27589a704460994c27827d09e613c4145841d1d262e7c147c7090dae262497b427da2163ffc0da91ba84cb2e8c66b8ca519da2c2c09c80bf2e25091e2759701003e164c7ce416f8dd6174c25f82430886133449a822f003e3a443318487047613ac2169701266a3c540b798a91f3905be2d1859507fe257454a816f17ca15d4610416f82de58cc74690812466117c29b84f709e62454828416f82de269c4e78195025613cc223926c848716a411dc5d912c508d628189348447061454a421fb0ea444210bcb731ae22fca104c01f17c108060f585a50a9a07fe0f1893483d715340f4c4cd126906ee2a6896f1a66165cb5241b7987230bc60a92df17e506c64e287ca834306842c4858f1545068655685831551027e13e809f04fd058637889ac82bb38c4192836682b709444b182e082b32b8c60186e702b6181c1ef857d02b22fc422a8bb70caa30842d0861904ba05e426c8211283e216a0adc57d02b22fc422a815b02ba327c5788bc50c3e1914108885f10c64f0469a415d95c62fc42be8159188a187c2d08bb682b733446458aff17a2187c2d0415997e2115437394b31156528c1fa82ef02e234fc32b821302b2217cacb8c2082b320a4601815b19a2056457f415ba77a20a43bb8cef160a056605f84aa82a358cca5581a0829f10f42e841499a661652092c8672939047e77f81b5035a3b74a8f8f0882272dec09c8c16821f24144e680eb0539041e04883471e6d04062298d1881ff484491782a91ff103ee272841081ef18a422a86728007054c00140f18e1a2c62072c5131839038e09a830481bf0cd46e440dd8836305206dd1011859033ec57842c819702cc4bb40a985da22ea052c3d70151028e38b897e81431c5478540878d562d2a03ec2f30052043c853407b84ca386a030c62310d5015e048829080ab0d5410b40538e1642d2024c92d13ad011e3188490808b09741f4867a80130cdc0044039823a048c2cf40378d0a0d8a01ac0352212458c0e19270806b23c48ad81d1215900ce0e881d31f05004e0b390c88013485c19b911306764932003c009000e368c0438ddd0b363a1c0e781c500f500267408037006a00cc6ee80071b464dbc71a80091cf6004c73681b91d0e4c940228d171cea014c23a80391af6143c08496f91c82002473d80131cda143c0b38cf90f4a1df40528e030dfe317201cc0331bba345c73a8475000e368c02994690f4a1df43c687d1014a00e41378e0305f655ca022c035006e023ca7e40378066377400380cb1b4500d60198ddd000e01546d14033801239ec0198dc50b32001c6d181c51d0d00ce01980071b463a1c0e7959b1a9100ce00485991cf500260038da3006a377400480f9020220b46bd4009806a37740198e75089e001c6d180450b6616c401b80091af601246e280611a92011c426875d00fa015a030ce75006a377401b80492b363712024c0091af6113c05140098066113c0098e6d000e368c029818d1b8a07046a48009109a150c0244033806600c441e8d7a80af063c68b4049aa72394201ace75089e01246bd803300a6015c42b80370069012673a844f000e368c0d681b51b8a35249b78e811c6a064c68b803108ea26cc02b4037802639b40038da30a524ff47384013806e39ec2d685b10092004a01bc0371cea036c01b80871ce900de2d885ad009200dc6bd815120e901560d68dc4806f059c01b805500c239d40918e350142394406780db8b3a3772067c0071b46011402988f68143018473a85b10b5a012402a842102ce1d940768e8108ee345a030c5ad0b62012402a842108de3a0202ac1670b6616b4030844b088a39d473881231c6a021c6ee805501e21ee4b1887b11c0607fc13a883c810f001c6d181ad036a01ee6e2951f1a91012601b80071b46204440487bd009237740438061089a112c73d8e7500f635ec05080e7019706d46a4407b800e368c02285b30b6203e43ae81b500f654646a440a1800e368c2d985af02ce15047188e512d5e3872043c0491bba204c01b8057800e368c0228053035a06d40db8dc51a9239a49b78e3501b6018c11f82370476394470e8e0303d20d349f64049901200dc02480571cf613e40048d7a80af20443de8055101a1dfc4098809006e001c6d1804500a616cc2d8859d1cea021c06580ef01c603a40318e351a92345c02b823f0476028403e8e1d1ca2380c137875d041203e46bd40878b3a39d40b588110f7a01544048815006e001c6d180871ce210e42cc8e86810f204c0038da3008a014c51c823300c6034c06f8d491c7e38d202ac0071b4616bc226844b088a39ec73a8e7102d603c471888b92c62387472889251c0501264098795000e368c02495171af5012640480370013001c6d180450b6616c40cc818d1a2e371403f81010eb9001e00394c71bba001c043800728ba35ec0048e6d089a13e406788130f2a587c02a4009800e531c0039439000e51746bd8ddd0066002471a80531cf64ff473880492b123942051d6131d01021ea1c8e7a8093036c02484491bf901567468dc4808f014c01ac53f1d0100260048ddd006a3524023810f035e3712023c007028500d601a8d17010e) (ReplayFast.packedGroup 6 0x9b40178131085a10420f4c1e906ae0ba419886e5263d0e0e1ab86e70f960de417483b9077a1cf4b068a5c86f30d5c37381e905d220840c683bd06f2268490d896286af1c5404882e90d460d5c270835f009e0e0c47488eb142a0084a99955c86af1c5404882e90d460d5c1c1c8e51d610d5e3338356823f047c78c43578122013c38a82e90d46195475886071bca166c6608021105e09b41ab437b831a267c125832c86f30ba4079824f308107a60f48365871a04ac4c143639d4e082c1ff95a086bf0ba41af832d066205b412588fa86bf059c47d82e906b7094c90d43579402069a127c24f131d0d561c0838300f10d4ead686e11b090d3e03787ec869725bcb71433b85b65a5219bc63508ba5fccbd381971f310cce250849d20010c9e67184c319d50c96245874f22f10c1605f8ae0853b0a7405f8ae50e962b8a14ecc050e96300a11dcc05219e300a10bc5870b12301206dc0db185d07260e481d103a6072c7bc41ff83a607447c741698d765f54c6940e9853a2ffa050d2a5039e401a018d07720d60aa47ba400d84ce07fc1de96c705de00340b495ae801b08ecb4d81f903fe099c1de888b0d2a085c11d969b03fe099c1de82f700623d3c44582ef2852066449180e90d2a1d04243816b0a8e38c41828f9d191a480c8c090a501420032182cf9d191a499a176d165064e2fe2123c5711b6d085e3a08ef883ff063c01841b7993a161c8b240a1a25e488c19d9266806300c40c289228063085c123826701424834bf281ff191a548c0188547071e10b41d840318a6a16743a9899b0a8e3e740db842d23b6499c9218f5f20424ad40aa80dd071608fc0188043082d0b5e07c851e855f1d3459a429d98061d346024291985a1a7c614428b8aea15cc60442478536168c11dc24d12c508d6b7c85110a4d085e13381ff2fca028477c4209983a2ffc6148201938230ea0ffc1ff04ce1b9436f97e50bb507fe575874083e70c7c9f541b9a0b640dc7b081b90b5507be44d924880431c4401041eb97ca163462a41c3963e2fc20a2c88b17da5c04bf997d52cf25fd41e083d50d0a051204ec09d18e105165f28be309aa15442ca860707be051454c8a7114c21b3c0bc9094828b2c8443193c12ad22e92007d2bd20be449c95b800f214101be037816903fd03468479287220e49f423e800e80df16a426681450bb201bc06881a3010653fc47e40d18b5213343d6801f028a1bf450186630cce1bdc2d1897b042a24ec48e81c3031641540688c5e838706142ca86071982379402f417f9ea2070c784416fa2f6070c94f414582ca08d207dc6330545020e11d808300ae151c35e801f0b5213342a08a028107015c2a398b1275e1764041812d11f5020e02b823b312d015e2e9808300ae5c0460940d182fe06140f980008107015c00f8be30ae6302404198ab182a2fd46038b77181a28b456a408381a21b8c02b801f17c615cc60498ab042a17644b185a90e021bec4df808307be0ff41778367042630545fa8c07079a3032068c33500ae007c5f18573181262ac37584bf2e02085426687ad088617642168e910cce24d433182d712c605142439491266a034448d895d030a2bbc14580cd2c660a42068c3fd29de084c60a8bf5180e30342bd83cc80e316b42d78c6c80af08ec03880d101f607ac2ec85d30dea1bec2d2897516c2007c275842d2e0208547ce844302de15ac3518197030a015ca8997e707b905beb80801f09d63e74c5580d100e203ec0f586fb042a1bd44df85d90ba659142d28b610ac207bc23c83fd12360f3c0b741efae02007c2758f9d01a207ac2d285610d4262ac37d82150dea26fc2e9842d07fe25747da857b03de46ec83e910a83df007c237820917ca2dcc3c38bea82df16942a6801f021a5d5c15740fb81a207bc03886330ba6110c00f84eb085a5c047ce816f034e2cb4787817f01f623b20f7c071003e13ac068842d0a9a5c047ce98ab11de05bc1fe857b034e0544596938d1d4e1e2413e88391da21c8413b8b850aee30820b7d4ff003e13ac068842d315623bc1fe857b140a58640c9816f04f901c603880d10a9a25bc00f84eb085a14d4b808f9d31564b0c477857b07fa33ec0f7961903065c8c08e827d1f2e2cb427885971d4e21e42378be515a22fcc327821683df4b0c08e8a0480e34b0c0688215121203442a680712e0225bc1ee81ef053a1b8c12383af04020abe00f84eb085a08542cc894909f63d8c37d8958853b03442a680712e0225bc1ee81ef07fe091e10085990b2a06144d341ef848e5a92038c0d10a9a007c275842d042a02441e7829d0dbe62ac303865514a60fdc2e982e718ae0e14038866906ce07bc6f28616853b0f3c2a683fd0af612eca1c82230b3206443764223934e09f40ca816f89f61e02068c16f01a20e2411a4101a4da13dc84340d1844605bca4886e3066a5c0400f86eb0cb6121c06785d9047616a474888fb028a040430383652c661654840895d088e11f41ee826f266a15ec91986b70fa603447d84101847616a400f84b10ba6088c2be816f29225c0414e85950e5e00640ac8c6b192a33740808cc6853b176411d85a911f605142e98443003e3a443338663099a1bac25f816f0dc6033ca4883352e020854c559335051658cc1fe88ef030a067c0668291a162474425e8cfc85170a2c5778af713f6))) (q (ReplayFast.packedGroup 6 0x23049b4976e87570fac0bc83aa8a1f0fcc2f08ab889e3096433c44d785b61ab438586d1027213646a987e126d2172444b448b84b226ac33e929a857f1b3c15f444d8282050c03b802b00524ccc0a7435f87ce28da143c3e7050d0afe35682dd19750ad62c9835e85631a4cc4341e9a2421bc487941cb83d2113415882bf03960ad4445913909160f5474d80b713b615f4533890327f62fea245c2b103d2113415f81cb056a1154445861f14ce1264245886d09ae13c4537949d175d13c62d083e714f25fec5fd44d7962a1684591448b8c8a1c2c3b6866f0915126612b825d14dd122e322870b2cee1db44ab85ad0cfa19dc33f894d175d0ad644591390c3e196c53f8b290d5a59f461285bd10da20cc15a8bad11be44f215ad13907aa3a6c05b96bb181215f45bd94b5182d072e226874f03d2072c4458a8a83970afc226874f166a0ac40f48c39293a21b4411848b185e5f245dc82b52ff6072c0e384ab1809122e2d68b350c3e1c2c22a84c31d360f545dc8259100a19743b642bfafe207a2158c1e92fe207a4445844d0e9e196c1588a2b166a2a2c61c932b2b464df415f868b177230bc971817105690ac6445865b05620f549be96bb1b9629dc1c8905916e6268c1678e8d145e2f92158c88b0562135c24584990782399cb5b83df18b1122e89c8b231652122c58a44d7a2722fec612848b175d126632d913d2272222c158980914f229fc2d08a6e89171684533444d83d211344458a86889b07a44ff81e9089a30ac600845709162fbc2c38499176a0f5474d8c353146304224cc44d1856300422b870b0c86096420f8c348917568c9be97bb1cce30445da8b31078230d40bc855c889b300432181e92f922ed4bf8870d04b24acc5988c3505ba107c228845317de18d47338f9902e2065c1d484990ff6104c55b441f8b5a188418e434984220b8e97592f883d307a43a88c0103d21d4460f865b1df2002c1a48b8302721634171914b0b26168c57094c7017e62b2171c1e90ea2307c2c68349170604e436e82e30cb63be426c8457083e30f49e486e50cae0f7c57080bf03fa1afc21781710ba25ab470280292a960f4c0a191d70a1d107e22b84d90c3a1c1c21b85fd108e14ca1a4c2e303d21d4432d8ef90dce37fc1fa94b305de300460f8593279234fc2788c3d0426172a171c1e90c3a1d4432d8ef915c2300424580bf0b26503c61e8555271a3c7c60f843f1aed0ace2c186dd0e0e25cc38c83e2850f0acc3fd885f05c507a632d8c211df20a1c9e4940f07be164c2788c0308ae07a4bc3821110be2b8c159c25d056507a632d8ef9281e164c27893c907ea07a2143c65b1df20a1c2c9930a850f196c6108ef9001631241a48c03187e3c9c4c6858d14120a1c26b887e869330fc32d8ef90016107c1a441e9980631245718b8507da196c610858309b253840f485511df202fc22b844d03fa1afc3728657085e05c42e896ad1c0a00a4aa583d3028637dc287c2cf1efd0056a3f801489e3196c8a58c2c89cb00ac0948428899725a427984fb20ad12fe8dd8fff037a4a5225ec4830a2d12ee059893e87c70b7c1f184d93022084426c980e89432ed429c8ba8893b005c594448b98562ed42d08c0088f35cd4502446795da2c0c22fc457086e15fc6f09596869331246018349185911366108ae3180634840fe8c2c869330842bf8748809b0d24376804d1f4d112e1e7818d0875038e071925921f614948794445a15206d434b4441859e21841d8919d0b06039220bc2cf07223f5c6fb9031082e15cc2ba919d2c5e0aec607443b85d2208221cc2cf1fae4674072858322b23fcc0e090fa88473fc493381cf21f110861c8877323624594812841b8ae64162046c08d0511105eb9f9156882358cc0d143ef9bf62e0218ac09106290fa61f987e687a309642d6870906390f3604d91b4872f0424189438d817e2f021c2c5ad083a1154312825909aa1c343ee81fb064221b4abd87350ed90e0e70c97fb15310de665a97fb15410d8e0bc96a284070bac101435f8016168a146d40b01664512141c32b04a635f20a8c35702a216a2138c075049e370a0a8c151026209c2127c0790a82486a0a8c35702a225d472e82710e2a093cb5d810709be3672127c24f05d20cb46e1964684e3093c17483571f1616dc196424f86ae05444ba82e9077a024438a824f2dc60d7c37a870111fe24741959433119e0614909424f86ae05444ba8e5d049e524450f424f86ae25d417483bd0caa17643808983065604ac138961906c50546146813105d20d5c0a8828307790546146824f06ae0ba4095819302a20de41388ea707fe3974141c2830b6e0caa1bcc28d049e061408480910e2a19549a8887d00be0ed4274840f0cc9093e1bc818106be0d5c2d2828d06f204241c2802d049e142447284e8849f0a341af82e901220d5c2d28379049e0e0c72e805f11de16521c2c2e9049e0e0c72e8091021200bc1c284611056017c2ca438585d2093c1c187150cc90e0ec20837b826246a21bcc2e9049e0ef4c2080eb034d038612b80e0851b0ba4198828d03550d7e2d4835786ae0d7c38a85a303c206c4027835f06ae168c4778c8d07a20ba4263896306f61f3c1de8f9d283a34321abc04f122e16520f4cd251841013e1bc83570dca1a4c027835f070607a408485a30e7a110c72e95a10c2a) (q (ReplayFast.packedGroup 6 0xe6bf8870f0d76332401c817b1d3659e49e38a030bf618043018637013a16a408681950252067c091959300ab1bdcad7876527ae039cb698099005e061c9e780550ba1048e01c8cc902f61aec501809d0b5259e4c5786e102d2133a086c16506a502760cd8e9a80d762bcac285a68073332400097f100d602745908be911161f6453b8039174901aebf880010e16154422a806500d628845928c0b1752222cb808a7b181e0964320841e80d70004bf8806b1656222c45a87d915020f045d7825905ba0d8a035c0012fe20194000858927f501962618c38808305e42c490932796156a000c001008230ac0328c2f0e9e30a431793ab07f90196032888b000230bc5d683eb2fe229fc033cc252ff62ca2032c3d525d1010600087d92fe2222c6178c2516522eb453f8039b0b26002000d7f10b72222c2e480670c5e59e4b8097f300024d54baa81952ae600dca8f81230b465864c2881b923620c0c67d8f64806f16942cf8b6102d600e2000c0672fe618bc2dc888b021a00040cb84851f310006086859b0b2e0cdcb3c842d07b25f24b8085c91116000401b806513e60ff499a804100d6057c208406b83da09f2032c59b0b2e15f4b3c865b0446010499a94d500d611dc78b8edb036a3bf2020d3351f3e599c0f3821e806f0004086859b0b2e0cdcb3c83d92f9215f4b80865b0b92222c01b822323b2010499a8cd480834cd4a6a8ee2806f5f242be8040800304342cb83372cf20f64be4857d2e02196c2e4888b000200dc9318223008316ac0ef4037afe2222cb3c97012f920cdc1ec810d085a165c000866b0afa196c2e4803704460194ab980408447077c250853907d661b493a8a7a80cb27cc03281ed89e60de45e540659e76489c13a8a86808347c423b8f20806f494c23b8f3e800304342cd8597066e59e425897f32f920f04b8085c911165fc43319573000200dc96197270822010201bc65b006e27cc6088c3507062ed201bc6f106ee47649008f5d248209d435b4001821a166c2cb84cd066e59e421683d92fe65f242be83c12faa1a34342862f2e02196c2e4888b2fe21c5c3879573006e07b40ef82230346592c0328171000204d412a823d0996279c3d588950eb65ea4423884310b24b6496897ed175d088ebf88e97032a3e646e783fd134d07b6718809308220d9c1fd8d0304ca462201bd2c32e4e43141fe856d006e05041119188821b0cdc1ec862f2e0259e42e4888b021a16a48a78d9b23520b32086d7f32e0259e431797f103c206440cd819d0b323e64b7e8b612ae64e9c2e6810d1f6e07b4238909d060647ea0f6ceed1e510436086846f08ea3ba41818f24821b043423b91f90606426a086cf071eb23bac7a986f12bb9019e2dc810d00cd048e9aa819111a5043619b83d92f92222c2e48123032222d4469857d0219048e19b83d903c65f2444585c926aa15f42cc81230e4a18042b585050219077e5fb8bab0bee29f2091c6bb021b072c2ed40678b72019c19b888b0e1e04340918f6d03460f64a7f81df0b5210b469e946d1256008c35d91a90169077e08681a3066e1402091c5b9021a019cbe4833711161724091857d07b2077c0f6842d0b2e132c11ecba917ea17dc53d41ed8b5210b4149831b032e22d20efc5b9066e222c2e497c900ce04340c181230ac21784bf883d9097e52ac38785790b5210b414986bb116a065c0ef82cf10c2197cab996451f6d077e06486eb1d9e185c1fd83350dc60d1c35181ed052e0f2c1ac81df0f4e4e641be8239047a3c7423a91e28c2f21e46a1846f07d609f22bcc5b9066e222c2e497c900ce043409185610bc212fca5587170e1e10b4a8f8f130b2e06ac14c8c69019a072c35d81df0f4a219430b85791989185e2a183fa8af315e41fe856d0445185603a84ce8bc30f642be85db950a2ecc2fb8bfe8b9b0f2c7a09254897f01dc03998790f6a072c6078c43191230cc5428bb3183a134c36583208247019cbe483372da210ac2d185a5024615340e583fd0ada547c25f41238b4a048ca8f83372da2019c21597c907fa15b425fcc89097d048e2d283372da2019c215935711a6242cbe4888b2fe21c3c0e586bb2de2048c52986010c061594350957303ea547c3b9833f1c62634cb6990e71a06088c15d410d80ce5fc474b83370e1e1734ba281331eda043441896fd0d7617846e781cb0bb51786b7e85a92352072c6e085db991225222e6c167135d172644583372fe22c8452f8b2b0c5a16b4be48b1507d609642e68b2f2fe60f042e445cdafe25f2458a82590b5a18b43a792b30b932c9c2c7867b16450cde19b97c91116399c66485c903962a145d98bff183a2b3493a45c98396618a2dec1cb188d16e6bf8888b2f92019c60a85b9166a2ee45458c3914661f7438682590c4e16b443697ef15c916e661c97f100ce30542dc8b3b1992399c31a845d1f32065c4a381cb16c5019e0bd8e9b0d82019c58b45b9af92222c5f98bb91516332431a845d05ba09641e18c4b18463e6426986cf02e22d6cc3b45b78d521ab45ac45b380e6575cc0145b189b2160c84445ab950e2ed44f9927518011046a5584108aff115c59144cb899625a48e584f720a115de5128c1280ff01fc002455da07e2ee22a1c6e3137114fe44693cb2b2d14de35c93dc8a67096422b87092ad25f2c9e088c10ce9149e1f5973c8a4b) (ReplayFast.packedGroup 6 0xd1e00083dc866f000459943338002314a193c00118ed0c960008ae886430004635430580022e2a17bc00116710b560008aa6857f00045ae429d800232fa149c001172509f60008c1284f70004656427980022d3213ac0010d8d09ce1398275252613dc848427589f213cc84c42739f2a4a8a132c2d511460cf41df846108c60bdc0174241a5024a1c23a8f48829b05348828147211905360a6902a847b00042ae8bb284470004616422180023122104c1cb0411087e16780ef0029080e01b93448403000406e80570aed06ce44e938d036507b635881ed00022e0cb7380da83db2e0c16f80010396310c2bd83fb170604e40f698a10402070c2238c6683db2e0c2bd82030e4207b46cb42039b425e12100c00131420f5c0e187cb0aea444a0f6ca190daa1ac426997b111825f345c7858f0f05079e3a58d970a5e072c5c082010b26134c36781e7247e503c29781ed07820f1c1838a6d2d9624c2100c6cf0d62134c89f8583129a12220f3c74b1b2e079c1e286cf09a61ac40e5913f115215c42f2865523ba15f41ef874683cf14bc36784d30396079c1e28b8103db164ca0786b1316a33a475c869307be47742f385750aaa15945618b8902e21144aec41e78e96365a0efc3811e6e2674b198241040624c447783fc825f01cc03b84df0a9204ba0ebc65504a24b820dcc1a7035641541cb4121824233120bdc45728ae22dc45793e3136905ae000829d060905a699a94c50b51059642f886310521e84a1e81d709621eea0afd51f2b3616a20a2c1850aa9048e0008e6a822b000429e8c4c821b00042bb40ed81da043479782731e45043613c827723d103b68fa922d04ea3d0a073cb9b17a5035e1249512816f4684611409f94220ccc80184a7252d02762ea807880cf1b8c389809100ab26fc994403f888a42fc7d681cd234d0006000913911165fc401f809d2cf25fcc8f783c107be0154604809f00ce2a045518aab14d216b426986cf21d62962033c09f00aa000404e91ef07be5fc489c8066813f000489c809d00aa18bc9d58bac80ab015405b809d00025f543428eb10afa5fcc1e0862f27561954b3c803f013e2ed45d48baf17564fe40fd8ba5128e4b8404d82b904f625f4a4e409f80aa027431793ab2fe22c5202ac0b7013a0004bea86851d6215f48f783df2fe60f04b3c80552fe21cbc38b80d704b24b343fd87c502f21d5c8c588cb1e8e4a6c3be85e908ae116404f81fb17f5035e0bc825901ae15fc94d40d789aa13645a240b7afe2222c52f800111160274bea868523de0f7cbf983c1007e59e431793ab150e2a04758857d0caa02dc53a8a7327f229c44a380b105a64b8205bc2dd27de38ac3fc87fd16b61da43678a9f2ede2a6a04ec05511162a14000913911165fc402a803f188602dc2fd93ab18521cac1e093c70cae16dc04e80d730e2039c58e40d784ae1c2c6198bb3181e2ffc61d862705ba135422b8164816f015400091391852000401f913901ae0f5474d805526fa02dc2be8dcb02e22884a518b8118865134a20855f028a4dfc9fd8cca81af000402a803f18865fc489c809d01ae2eca073c971167d035e5978c29057e307204ec001007e44f202ac001039600fe073800b01ce153400086df2de217ec3a08597116a5c04110888b227200fc0cb8bff1852307410082ab059e035a01fc88b2fe2000435d8cc90dbe5c043ec803f07be0274387805501ce2564b7885fb0e82165c21689bf116a08840d183db1a79039eb7885fb00021aec36f803f2e023324bf8870f167a28749eb8543069a053c20685d080ab5bc430186010bf622d4b8080010dbe088466486bb2fe2222c387817b140662bcc4b810d032a067c08a883100a9027659b8bbb18de5fec54b406581da00e68d485a88003027403297f10002222c09183d50072039c53d8c0b164a2f8c9ff8ba908aa5fec39883d081cf222c00097f100ca048c01c83d507821624073888510c64f0484993fb175d039e5d28be9164229dc7e597fa80730004bf8803901ce019404e812302be15444a3819d1b39057e1ea81cb1116021c3858c43165e30cc5428c0f17661b2c2d6862709aa0b74bfd838504b20c843988bed2afa104c31a84510921048e01c81cb013a019400085511cce5fcc1928123181d027674d83d501ce05ec2cf857d278e18dc74d83c10b52568c360967900ca00e400081cb150a02745f68bb30a32115412c84d10a4d019601c97f100020194b3c85bc81cf0004bf880e70d820194000855101ce1b040af8a2100720f549be97f30b12048a0afc88b01ce1b04bf8800100ca039c36084b10002057c0b48ba9175e2ecc2638ba50c362e9a0b4c0390395057e01c81cb02d2057cbf8800130da2ffc2638bfb17c20e14591416994f2057e07386c1007200040af8a87150212c453d874f0c362a142638a7682bf039c36080392fe200040af8b310d9605a45a485250d8505a601c97f102be2cc436582590c9a000422b870b0b5a189c4498d7282bf000401c83eb078619342c2956902be4f0431388c90e6e1b2c61a41658b5e1b346c0415f8c9a14ca073c0e72faa00e40af8d391829057ebf8803901ce1c9431b87292faa4cac000855109aa072c1938c430d960f546448c3317662cbc1908a848247072c5f693fb1865039e995817b14061ca40cd817b0b46000404cc5510b29))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac0a2803f0dce1cf401a85a328721b7c0b198490b4a4cd4210404f818e01d42ef4035841200fc39e873b00a21b9c37286df0d261a54342821f028a013ca62803481c70b4c4ba4035806a078c0f094c7088600dc49380e3079e05dc1c8827081c74f541de81a904da02d201ac0350b3d013e10f8145041200fc37394c70e7a014437286df0d261a54342859d266a110c02d82ed0336013c69383910e42186c07142eda98e1674221805b098e4f540bb83bd035209b45004177879e06740bb421f807e566c37394c70e7a014437286df0d261a140a2844b031a063c1c88177043e16742218271857a3274211421f8886016a0bbc391298e05dc28c84650886038a0bbd4c70b3a110c1c882ed0b0605dc09c860c82ef44a478084750ee900fe02886e70dca1b7c34a803f0c76087c0bb826b839606220bbc3bf0c16180c0bb9326843f0824373803f0d2a0efc133826d0c1603144d3945d028250e4b9385a925c20f82104c6df0396014437386e5031107be5c083810706027c1a9409388b214e404983d0807f00fc36f81cb00a21b9c3728391079e112c0a8818883db0f6c1ee83d9013e129a01fc1450dce3a3434a80c50dbe072c02886e503123ae4306803f25fa4c640f4c81b0c1e08645fe403f8dca1b9c02886df0396062422181451d1a1a540628739007e4b840f6813903422b745708ad3086e07a20f6c53916fe2dd45bd8d1116e506861f6813922223e1487780bf0de230020c4cb8115be30ec04f8bfe807f1ce40a286e71d1a1a5406286df0396014437285990b2e331401f8189046206845c08adf07de206a0d0c1450dce1b7c0b192e10c36106c8b24189805a09acad09483032a37242328a312a6619b20bbc0ef294a0b4a0b1c3cf02a103b686c94392b124854378920a8127027c292405180a21b9c37286df0e2203b439d873d14fa079c3198093045e2b5c5bc8c1b17ee086405f8fd50b0e305cbec839113023f22085cc8504322e32076c05114fa1a54a5240c5a83a4e341df40518dce1b9436f8b791836307c56b83ed0832307406283cf02a20d5c22593d300a225d2062cc1f16f21e4c59340c38c36365c3a68dc8813f0864325869c80b7016c89590bd225d016e02d92c10a564ae202dd0bd285d015e8938a29223901260f18199006a123c2a381630336012434586990d421a4c13889b6809358cc0cd80350a8e06342cc81630ace015c346869b0d2a042c0c489b7062638c402d804918ae1ad4496904b0af603b40d08fab14d9015e2cc80350a8e06342b3819b0b3a030c02b809f00164d4410f831715d610b422085e0813f151c02b85990ace167400080dd0ade0e3c249953b24564ff41de80c507fa15ec04f80e88187166401a818d0ace58cc2ce8163126a030ca628c8d1a19030e0058553298a0af40f64035833200d40b181310a9d00d60cd818d00261674249859902c600d40bb863512c607bc10480c3001a4f5431b821f0d2a1d02061c18d2d76002c0b181330a22142419396330b3205dc1dc8695023a030a1dcceb11b92531421c40c3831a0eecb5d87150b3a166411a83bd0e76180c4ba80c31b92105a193c715072236e417783b8841316742cc8493041107be2ce84930b32170c6d382090b8616742498599001618dc19385cd03de3722193c7b3064d18de32a834a8c6b04a42a74035806a0634009859d092616640b1817703de08260e18c8d076107bea0786e71d6208220bbd62f1f12242a01ac1cb031a004c2ce859928ba00d40bb88ef0aaa0fea0bbc39103de26048b2858324f2458c7a6928502ee0012200c47508ee49ca191c53922922c32148c8ef088d0a3e2378f4483db324464385831a19079e0e58c1c8097073c02540e785f6164c2be84eb051e2a541918a3501ce07b40f38b71296a04e442587e91aa5079e27581e683db13ac19181ed17b90a3e2c98401051e164c3a585e4851f2a542be828f0c6a1792147cb970e1215f45648b6d179e2b2ca6182db0272134c4618d71051e3a646d4945d052118d65cb83c5114e07b457e416d82da01e2317c8b90e0518961e7892286330c64c26429189ee13d42768d7f11310006000829081b7000406d455d80021572210c0010841105e00084168477000411d40e9800203a21c7c001071d070e00081c288cb000423241598002056230fc0011495111e000844685cb0004172461b8002409230bc001228d18160008da48c0300046de45f780022d4a2f3c00126151256000849481bb000406e45e5800218122f0c0011435176e0008c80871700041c545d580024ce22e4c00120390c8e00083228b870004a7545bd8002170a2dcc0011f3916de00092068b57000483f421b8002086a2c4c0011df10d0600083408aff0004a724579800237da2bbc00117ad15b60008db08acb000461b455b80022a2229ec00117e114e60008b848a6700045b7452f80022e72293c001173114960008ae28a0b000457f44c380022f1225fc0011915129e0008ca0892300045e844858002331a230c00119b911660008c3e888b0004563440d80022e421eec00119e10f6e0008ba087b3000458443d580022eda1e8c00118050f2e0008cce8787000466b4397800230821c2c00119a10e0e0008c9e87030004583437d800231321bcc00118f50dde0008c4486c700045ec4359800233821a9c00119dd) (ReplayFast.packedGroup 6 0x3b410c85bd08c205e429f4015a586037c00a89a6805f1c846624015801e03140688b81091a164c8338e370dce4f2403e802f0112037c85382e705b210fc0b8857d2c76182c2fd94af059e038408883c103560054ba2807501e6043cc4b85b282234b0c15c8cc502222b245768b0115f60e0455e8457135104460888bb1071a2f04bc48bcc822309741d387fb0f9a512464d8c8719220e0c36c87191975038656f83e71765037e06f94af2955037eb198fc3059d034600793c9066a014a062c0350c0e000a007c65b001a072cb5c860b0bf6561ca3986df0cb6002c0b48711018a078c0f0859b2a5a003c067879d298e563c088960f15f200a4068969b033a0a7a068c22b0b8e0832067c18f03222baa062c00b0b52072cb5c860b2b0e196c9e492d3001e634c2ee84cf049a12ea01ec01515d5003e00593c902d2003a018c6d91975003e007803107a200f4292405189b25cda01ec0bf1fb60f9c1ea40318c3a00c456b8c1717ee16845d54031839600c45d38ad314f22fe41f382b3078e48b45ba9491068d00c62bb8031175a2b641f396708063187422b80311592295c2788adc8063115c30e84990b4219e45d8400f81ca607c83089c117620a1c56e400d828a0144001800b001a0fd417796bb296612349e494a5018a0f040cb8191059e15f42d481cb03de2484090878907120e1c38c8513233a243ca309030801b000c0e5800d0286050401580292b5a10f4b56400d806a000c005800d028a0144018800f0b5212c40b485a30afa1874388803d233a418432182bb0ae2277c97d8cc511fa02fc39f83b50302295c1b48277023d003e005801702ee56b4007403d8006002c0068035028a014401885a9096205a42d182cf0e221e247308e4707be1cfc1d783b503020da40d5803d019e04b4007403d81a2305c56b803d17ed034607080d11582037c56c40e196ea2fe406fc1390ea9034605f803d02263dfa067cc0917ea301c0b28ad480630b3c00594c703c60784a6281cb001e00c40678b7717ea301c56a80bf02723dfa067c2ab0c1a4c6422183ed019e306c0708a7c819f033c2b88b7b17f2309c04f8ad8819f48ec8748529248100c630e87070a26467483082bb2efe115c42f865f105217f4a1e82ab15b9003e00b95af3161003600181cb07a624a407e8003001600d406f800d0b521854c3c850103560a6c0f987ed0e060244099400d806a000c00581751252037c37580fd02860f4c0a281e303c25314006859b031a063c14d8ea50556033c3ef892d002e110c4d285b9001e4c6432f80312dca43a492081530a89033e7be86eb00161fb406785b90886034400793190972197c6d780312dca48a4920920902a6127a0bac3d327aa5b1c13540df98d24fc4a964003806a051400180df07ea0bbca598d3f042630745ff8c290b9630ea06fc00300a7062460e400380a200d40a28657281e528c5c082090006014c2e8842f01be2b7c5ff98bd1851037e6548c0918fa2bd436e8c6480a72e042be8e0501be24a460e8adf17fe30a45978c0f17da36ec36e8651017e0b6c2fa86291abe014a06fc57d181e2b7c5ff8c29165e2a142b8817a80070824136865729462e0401a940f089a4f24028814509d6087c1d683af0006381412287ed1886037c0f38cfd027216642cd819b033a43dc8558f8121ea43e47789029229614ec0ba851e80072e0432b844d281e1c442e8814f27fa009cb6680c90d461af41c880df03ce178c67e8139046616642cd819b033a43dc87a90f11de2000c814426d8cae528c01a8ea509de053a10fc2090cae528c5c08035281e15f49e483df00a205141368271048a087c0f181e11c61087e0d28171043d09166eb8391048a123c0bb421f8fda087c62142719702503c32b844d0ba2053c9fe80272d9a145c06484c10b32548c06f8cfd0f36307417f8b2e84db082432b94a3170200d4a07857d27920f7c2268051028a04b413885d1029e56bc9fe80270fda032406f826d19fa166c0cc85cd09262fb2138c12d0412195ca518b81281e15f49e483df00a20514b1c87ed04da552c9f6426d988605c410fd14b03ce135c59742098cae528c01a81450e220f3c49696cd029e3a9448985f902623cb20bbc6570e2262c435e8dd72b5e094c2a08a1d239a07844fb87b52f6a12f2028c21f07be082401a814500a23a349c6839704da0b3c2bc8177062604e47bf83d1017e1492136c397043e01441048171028a24a41e885250b1a0f7c05f826d17020d6409c944d0d1109b61ef800b0446059605f858d09b2115c0b2855e80a3087c1ef820900a200d40a2827127aa0b3c2bc826d02d205dc1698bf7090a141417682d486271034222852f14da0bb605f862104ae35043b542d3859e15e413681690126195c2268e6103c60784155417797020e0c1c2838102ee04e405f8657089a3dfa138c21f0412014417483ad04d609b6005837684d7121c6eb95af0a8207840d2421f8412014401a93c90e8605dc305800b02d2087c1df8ec3307a121c16789a711721e7210fc209279205dc005816900a23a3410f826b294a0b3c2bc878884d74f5c243421f806a1d0c30594830e8a18242fd859b0322063c24b83b7143a121a104c3f505de5aeca5993c9294a03140cb8191059e15e43c481efab5a10420bbc1ef070901460e58376806b1b7c37286e700a2)) (q (ReplayFast.packedGroup 6 0x29605281710aaa0a9c61440a5854e30a4072800307be13ac1bb89310b2600b4012940f087e0324089842b03ea1f5c3f880a504fe02fc59f96cb07ae08144f0830684ff0ddc2ba9011204210742c68c9883eb314445f8c72822724c401280c90b26503c016843f1906346c12e800307be13ac1bb845d310e044c350863d055a029431583c711421fec3e287cd0562084c0fa81f704fe026cbcf42b184ba0f7c15b80bf17fd0ab622e802d0571039600682a700060f7c275837719862f3449885550b2600b40b8940f1a362bec6668c870c9602fc156857517ca117408982b10ff61f34a6880e5057302ccbcf42b186ee22843cc8aa5121a2d42156c003054e330c2c9800d179a2bec64380bf281e33342d7825d0c9624c401280c9005a10fc2aa817107be0ddc3588707202e408425282ad04260adc3e4948f0e3e0e4a156c00d179a0ddc00183df054e330c2aa81712fa62a942c98afb190e02fca078931005a10fc01280c9202e33342d796cb1fa62d442e283c521d61f5c268988717c9062601a810b18521e5c0c442a7983a00341bb85710aa2000c1ef84eb0b060a7c0bc825b1c4e156442f886327822b7c5ff8b2f150a4b1c12e825f0ca20f5c33f894103ba00ec5f6405581221c4c1fe805484b705e412d83c505ba17ac2f483a927965bca14fc00d17650a3e0c2833c84ef31841bb42718c220ab4ab3899284db151c0488131079e514c1ff95a10302261a135c3df000506cea6281b2848b1b2c36a8c1e84633fb487a81b5235508be2d28f13165908ae1b882db1ab204e43f08d9f112d087e8c38fc1036a434a10ccb1b0f3621c418190b7036a3f02108c4f710a10826a7382208407168429241fd81220156371805483d30cdc2ad81fb0ac9052e200828e80af07a402b41478296051c84241eb8b1e07aa0f9c2bd0b2216342ba83c283df094c4b141e991c211dc2378efa83430f5486e8bb882f71ecc29e41778a36547c0664175aabe16742cc820282cb011c249899301d643142a487f482a71c0403741358dba2222089c2b12ae904460c28264821f61844628996802b096400a410b87ea000a076c15506fe51a2070cf351f463dc2050c0a12225037e4b085be81a3277c2f58619312a5c72067c995116103166f1800c814b2a7455788bf154902261fb800280fb151c1a7407782c6112ca29406b86ae038a029c2cb1c99014609881e13121006e3198131012225bcbb280a500a261ac02980af0035014e83381a8807718e4059803a80a304c427084e30b6a061a027c2e5165100fe26986d50b1e14da018c54700d500561f2921d268d003e84983eb1ab500262d0871f00a1000e9e4800f00121b9c24686070b26000c1c1838507020d4c1ac8457017e1b6421b85cb0f0a07f41098825026a0dac9b482ef04220d8a001c009091a164c3738607001e4f2401f80c50006419c00a843f00a5000e00486e70c0e003c001401580121b9c9e480c500fa181c24685932c7617ec00787111c6e062c04480150e321c7401884b12dee013a018c63d02e201dc0708571009e411c2d0803118fa0b6416e8d3f0a162cfc4829265224501de5d88bc108be2f32018c5a1193600c46434015818a002424685930dce4f2403e818b0112419c21f8e3702e200fc303963b0c7a005400780d1019e037c2d484b101c20a9c5ef807708223312070c46715f5037eb0c8cc4819f17ec2cd8433019e5bdc85380e128b6296c173846d13ea2cfa062c03f00121b9c303848d0b2658ec31e800f279252cc06f80c501a205e4070916c818b4f2400780092c76123437386070b2600fca59863d018a166c06f87210e3a013c221952b01da2b245d8838d17822f3421b819d1fed03b6027952b02f203b45818aed15f6067421b915c81db05e41f3804f22b60674a9540df8886014a062c0c501be2f545808c9107ce61f206fc0d102f245b47f28fa481a32b245d8838d1782388c5e640c58afa1c64390871d0886014c0628ac917620e345e08bcd134e10dc36c813503f903164d38179026a03145818aed15f610dc22b86d909b2283c8b383a1211103162d08bfe80a72f546618b0119220d7c66d404f8ae62b9c5d285a118a100fe00486e727921c44a7f889d271a032406394c502d20094011807500e6429c1b086a105ce00fc2a395d6807f068c0d38315026500269e4800f00a64f2443e804f002a181c01f86930d0a3ae42c9865525c221f438880090282050c51180772ace16e415384888013002406293c91d72164c303803f134e38dc11880ed263207a430640c5a79221f4ae9400990fa3ae406293c9045e1664a6394c50c0e00fc3648593001103161299430802b003c9e48015018a034406f887d1d72181c2c986c92f861664a6392fd258600262bb80ed0126183400481a10e322b241f18ad881db2b5c5bc860f17ed037e00a80d12792003c02940d181de1b9c303952c802b003c06293c9002a21f432a8eb92c76164c98c92fd25860ae406880df04ba0f9c30680ed017e512480387c90e425f42076c3e701da321408587bf0e42485a076c3e7056604e46498c8f043203b206fcbb101be2da45b589c116cd037e1f68219231e3f340da80bf01da2f0a068c0d1176214cc261809f092103462be825d07ce0344293840d196214ba068c0d1090a0f2c45984be81a30f9c2be81ed0272) (q (ReplayFast.packedGroup 6 0x256c00442ff8a06002217ec93500110bce240800885e362dc00442eda5c20022172d57700110b86170800885ab62d400442d3928e0022167d1cf00110b2e47d8008859354cc00442c18cb64b4a15ec87d0011085610a800885773ac400442b9a64e002215bc5d300110ac63358008855b19a400442a78cce0022152c65500110a7e3298008852318cc00441f58c6200220ecc5d9001106ce32d865882cb0b2c0044161898e0022073c4cd0011030e16480088103327481c89810c361c1c0b28d9707fe0fa45cb81610366039c061808101924e342e04081888e02fc7fa834704de6284319808081cf4624073923e810302fc7fa900709d627f47c280812c7a269c304932703c607842cc819b00ba145a040c0bf1fea353410288c50ca205c40ca81971bde59acb398ed5174a2acc23d80811e6106ce0b283ff02210596001814507ed05860d9893c823b0f0414840d18d4e0a7a067c9810b06033c598821b161a24bc49981611b2e0dcc1ba8139108e212c00188290f4240e41ef8c9d12d650f405f84312cae0762067c9810b06072c00487150c361acca3091c7098e047401a80030caa01a40eb903907be327406891890bbe0594212814f019e050208ec1cb001226042c1861b0d6651848e384c709b215446cb874b17060b6ca358c3d0ca6165442492e1023a167a0dbc61b0e42260426c8583036e0584421936925e232720dbc5830c361c6c0fa84d9054a05f482c881d036e365c3a585ed17050a9630d83c9150e0dc419141b78c3615cc2a8872f0c52000c1ef8089001a32740db90391302194499080bf10be21742f8881f105235a405d82a50c3621144c084d90cb61c1c0b082fd054e1d645c188cd06de27e44d642a7a6021b3c6ac8ca716f90586598816116190a9630d94610dde0a7e3598b3083eb186c17283c52391079e60f8d970e960e5a0a0c15b25c103ceaa68d9c81cb05040a180730549027e2a5952d01e616a2004c00901c902660bc81f48013026400486bd0a8e000c388809f0a86138421e87ed069a094c4b0873f0935027e60e809f06ee2e04159829f0131002604c81e7053e027c2c183770132000c1ef8adf17fe0974004427f8b0a375213bc5911a1509b61f58348809f111c02741d18b3a18ba025c1d1009501461eb805084cb192422f42638ac6285211ec1850c4908761e78364840b0fcc55c416d84a605b20fac671074e17aca224189839240320b9c6290ce505566c3837c8227055435b40a5921a27aa051c58313510266623837718c2028c052872f01ba151c37186bd0e06258404c809e8147044c5c083f1013e1cbc1bb80a313fa30745f681390ae60ffc88940a39702028c04f8bb301823072051cc1d06ee30cc2d68929150a028c5c0809f0e0e13640b986b303f6562c443417386ee3184397826d165d04d616f813481472c4c1bb409f81460ddc04f914a8147027c2c480e501460cd410e85930dca288c2218c1d17fe362461d40e5814a303a04fc0e5014a06240518ca9014a037405298a918fa027c57a40e581ca062405183351b2a05cc1ff826482e706240c280e581ca028c0c486df014a08140b981f51b2a0622102c0e503121b7c052821d15e907d663e98a9013f027c1024173814a087465440e581460cd47ab81890e2602941bb83fb01ba08f435e85471c8a21cc07493fd19a60b7c1bb87070dba04e4888910d222636a421a8521086e1c8438c8899112e1fe446187e1277650ec4f186c327260d0c130826302e6293c07241898002330c0fa818917a907d60528c090fda0db400183df0a8e330c05181390dba1af41bb870705be0d0c3f287e110b233642d686230d5e16ec7088896814730a40fa80a3172a0ddc13b8cd2814707d45c0827706ee311c5ff80a305de252c63040a389be1c4c1bb8bb3159a31844a58c5705b20bcc17880a3058244d213bc6e7043b164c6c7957483eb044c0fa42058cae32da0fac0a5197a32a42c9940f18fa2bd465b858d017e10dc2aa96d1271a10fc80c4113814a0fe41bb40e584720872052c377014a311c072811309a61b540fa8b8107e2431c2b897bf17fd07d607280a5188e0ddc86380a506ee07d462381130daa1be459783c907562a145d9817d15be5ff41c541f58226029407286c5188e0ddc0fa90c70daa134c35885710df20f04a4893730a6a046cb198c4f09fe4ca42f7883707be38920fac0a504ee311a072cadf014a03a40fa80a5188e0394089837707e62ae446092d9293623143e688c309a6097432786b1017e0adc109839906ee0ff459782051702139c09c8da901e10816a928c6083eb029462380e50732044c1bb83f31572231412e864f07fa2ffc1c585751d322502089c0a5188e44541bb40e5814a311c1bb9115014a03940c2823c81cb029462383f3157223043b388c30fb623143e688590c9e1c4c1bb86b101ca0e2c971868b0d421a4c089891711de246c13283c107fe2a1412b937917fe2cbc63080bf137e0adc109836706da30cc0fd92d509f60c3a089c0a5047903961bb8059078223bc5d940a5854e003407280a517aa5d6c49885550b2600b4a07843f17622f0421b938d15920e3480c40a581ca0a9c3888377014a2c0449885550b2660dc0168025281e10fc0648b0315da10dc2c692bb203215d43908ae724fe621c0c886930b46475449581b52249) (ReplayFast.packedGroup 6 0xc07f8346812f07e400181670212025c03e813320aa03fe48883f6812f06f40c9819513a6025c1af90670e220a9449d842705220424c4d9619087a0d4c0b381f90b2e000c39e83df037a0a9407a854f1c6204c42e885c318b24c648db814b01fd07e60ad808883e307c40fc84f7223a45d40e0901083f3446c80781c122e507c67b7902f038240f20ebc90109f240d47ba81c1208502061c8808119f90726372814e80f743dc7f781c122a9012e025807a837f301c5f28c1911ae0e5a0dec2d5000600d440041b382560cb20bec1e105f9056e37382ba81df0bbca1c4069948a08ea01cc069007208340ad403983ae01a43888161003e0b3407580ef007216a42ef835f06d61b94283850d1162264c0f88270807303bc01c404b837e012c7c281bd218501360e4804c82a306142dc40fb87a212d429e407b80f63e5a067d51926d6057c06591a88043044c840401d803a5b1c1e9826700420034abf80ce80430074b6397d904ce0f4c72e80fd0e2a072c0a8835700ee24a41a8818f031a070c0838c8d0b2a10241d8401d8396007401081b30e59007600e891b00421652069c16b0475007613383d30396014c063801d27aa297417794390b4500760e5826707a6014c063817d0042070c48d80db0b46034c0fc820d021a586400e40d381fa51b41e981cb0042246c1338053018e034c06d826f236203ec061833f047605ac10b81131f7903ee1e981cb04ce014c06380fa841b152418940fb8042246c1e981cb01b6099c029817d047605ac10b8079204215242dc40d384965732010c1cb006a0aec13383d32afe0e440408053018e03f40a1802119fa07842cd83728043099c1e9957f01fa072c0a1803505760e44040829100a6031c010891b054a23440be871504de06041d9840b142a101c016840f06921a8c07d89ef041a1e6c2d480d3046a254c7c08f6909523efa106c26707a6072c1488021123605f401a8a15081e00b4152871511a20ecc351895303960ac40fc40d38f3616a4118823512a6034c14b92c9041a434483990b7100508360da84a9230903ee14882b9031e030c10680fa83670a446ae80c312c504a6689856481af3ee48ca82a9233d032e2a3854901ae032c094834b06260b9414f931e8253151c0e540d78b3215242a380d70a92151cb1e860903960d2a06bc1cb06960a44189860b271a0a12065c1970a92151c26f963d25c6118c0e58609062e0d2cb91407b90f6373201ec03d00f6072c05980cb00060c0c17c833d0582124c1a693fd28f500f603d803d0396035c2eb81290de6083401680cb087a51ea094c17d0d7a02cc19c893f20d20a3405684250c2609a40c38129123a14642db85d72c99035e0e586bd0166093419c893f20d202b42128269030e04a42a3851880f7072c37086df0dc61a5434780b30c72151c9d782d10b4e04a413480d7036601ec241896681af1b84126403d839600f4065c2af066d00f615f80cb00160b4436f871102fa1af4059863901de00f406b81a92382250a06bc0b301de18e4096812904d20a8c12480788197002c16886df0e2205f435e80b30c72069c4e880cb04d20a8ca7b80d7004a22b40c54377a2564a1c91092010952428a0e9c8392556074a0ffc035001a0aea050c0a103fe40840e6912e8067205c0199109039a3ff20e9d591218106fe02581bf03a63dea126c24d109d00ae015958e860b43b48a881c11fcd0c0e36f800b315d0bde2c983fc85b72eb42b88ba8857f18e405991de826b061439640cf8896058a00cc00307be02041b687ed0032002c00685bf0cc21a942be85930aee033c60482230c3a2eb46128b7b182e360c2d684d32f0a31fc09a84f3280d033e040836d001616fc352800d019e14e413e83972dce0f52067c081001a19842be836d001616fc35283df0c3a033c15f8b25164e5b9c58a42bf85b606dc12d857117562ebc5d386dd141906de5fa8c071752115c05140cf96ee2c346b789df16e9006604086df06da1fb4397808305aa033c0db80190e162fd4603918b164a2ddc60591b9248906de067870b01021b7c15d857d0106007c1b687ed036e0afcc2e918b0aca46641cb42bf8afa0a4c2068b7d060a5df4abd885d060645aa0dbc2bf05ee4fec13c40cf81021b7c16a836d0fda1cbc604801904450206067808082eb18a44e140cf8c3626040db80cf02ea365c86581a10e96086c2c08375914e2b820bac1b7019e0222040c08122c9003632d800c813f196c04f400982ea00220a0c1410011054e0a98008807b196c01e40e381c60022035c06b00110dce31b8008808f011c004416382c60022029c053001101de03b80088037006c004409d813a00220ebc1d70011000632d8000806f00dc00441bb83760022041c08300110d5e1ab800880fb01f400440e98cb603a21b8c65b071d0086010800880df01bc0044243848600220a8c151001103ee07d800886970d2c004406980d200220a4c14900110dbebd3800886d76264004415b82b60022052c0a5001107e60fc800886d3196c50e4365b142002200fc01f0011006600c8008815702ac00443638cb618121b0c65b1a850d7e8a0800881bb196c06e4359997200221a9ccb300110d3e4ba800886933b9c0044343afca002219ec65b1c190c9e32d838a862f2d8400440a981520022189c96f00110c3eb718008860f)))) (q (q (ReplayFast.packedGroup 6 0x88a013c10b054a031c70280c900ea009c0e485de806b46bc01a8ff1271a03948ab81ad21f100d60d781b522ae3a3487c402b800600840ff810b037a0a940f194c7298a16642cd817d02820074071803900ba00641c88035210643e492f9263005603e4227818f00c64ff402f925b09d6481202ec3cf087500d60de802103c6000c0ff859902fa042c152814103c2166c00e80e300725314a63857d006a0f7c3888019072201740b88191031e018c02f84eb00ca01cc3908c1f013a07b2032c14d20f63ce403290ec80e71c841118397066e135c191405f84ea504402f405d872200741ef805d04ea021c03981a9060a02d439080270856420460480cd04f609e4149870b09b21b3c1154073833a0eb4351941100c74204046405d80f602ac2278fd901c64e1c28b83bd27fa067447390b1112201741198daf1ace018c41a84c508ea3c0c76981c1136100e60ff8599298a042ca6381e1006a1c440cd818d27a60ef400c83910d1a1a8418289b70a2a4ff4393802b0e42179a015d0f91fe207048ab402180060a9401081e103c600acb1980490332066c0c6817d00720fdc0b486e702b60214039859b0262170c148830f018602744e6805d274e46b201cc021005606640458039037a02545f283970ae6305a04ac02b0042066404581310092066cb19800307ee078c0be800307be06f40ad859b012a15dc068809718562f9c5d68c2515b2360c59486cf048236ac16e949b0b5a148c44040978ae661745d280a31641022e0de82d30b7102160249633037a1c44373815b0b3605a413a8831136e2444204808b000a404480d807f1db9001604281c1224e3bfc002911c811745d47848fa51b1a45ea039d10722c207047fd402b8042078c0f08003037a0a94388802b03f215f42cc873d02fa4b0c044814100e613ac13a8a530116025c14898271272448c1a385c3085a11f204bc4eb085a250c037408b800607e439e802103c21c440f1859902fa0a940de802b0afa022403984eb04ea294c0a084eb0b3210b404b40738282078c0f08073013a017428b808a80e7078c0be81e107be035c04e805d0a2e01cc60440d7a586035cc1389392246170a06bc291013a017428b827518122efc4a1817926322fd405f8fa4819b2f8c145829c8157454c7f681c121e9023628b85cd17c5019692382d71fcd00ae01081e303c2000c1528065011a4ebc3a082b900560fda046c2a505da06f42dc808c812f05a404b847d032207c427d84f31ee640cc0e09040812f1c8404ac1590445023601081e303c201940be82a505da000c1ef81bd0e2207e42be873d05720a4404e808902d200ac13a842d14a60234037819120aa11f408385c2811b30240918073977e02642ed406f83ae07c2015d3870a2e0b24015815c80cb000c2cc815b07ed00860fc806f012a06941e081a329fe000c39e857d07be06f41528711012e0bb4032826f05120a54187808d08a237a42cb8517262e01cca6a814306ba174405582810bce00845f18c0902e62ea2010c021099502ae28b85b88117302412385da80e706f40d282a503461c4404683d711fa3d8c4a48083010213ec604824702b1019638882a5000607e40378095012e068ca7f81a50e7a06f41a38091011601d403980a714a623f404180650bbe4734a3d8227232e1bcc0c391230e4d022e04882ed016a022c0138025054e109c46785a9125605b447e832f149216e204bc1a31f865d1a04ac06f2c66025c47e808301560ac42d48167012a153a055c1f900de58cc04b88fd010606f415282ed1cc216e40968131010258b419a8cfd01d603840cf8347019a09bc055830f013a044c718859726323c4406b86f10fa503ae2e18721015602742f3409783f2000c037873d037a1c44a7f92c3266a069c0a48347062a04c40939306812b04b409883130b860d1c070407d80320e443cd406f83f201f417081bd0b52057c17f80030e7a0a9438882a71286083c03785a920ce098c1ac809503160424213943517c6132c048868d056205ec23e8197012e5ca4041827480df000c0fc873d0e2206f4152807d0b520a9c4a182e120ce098c1ac80950316042421394351c6e254c04886a50d1a083c21e82ff02e215f40758197140209bc1fb8cf700de0d342e885e701ea03dc23e8c63181103de1e2804e81eb2efc23e85750b9212841bb40eb800607e439e8711037a0a9403e85a9054e250c170906704c60d6404a818b0212109ca1a80910d1a083c21e815f05fe15f41ef81ab07820fdc67b834d0ba203ac2658c09177e03dc2ed40eb8b520ac404b97291ba211dc7ee81b521c9025e2d4906704c60d6404a818b02120a6472087a90faa1e943be85a9056205dc833826306b202540c58109286a0d1c13783f719ee0d342dc82c7023e08dc05c8fd280fb06f400181f90e7a0a94388807d20ce5404164894280fb025c0fc807d035606f483385971c6e000c39e82a50e220dac50a80eb0292233c07a834681ff2e9416e8b0e81eb024448e989b01ea05b489183f681d7284c1a382ad0122250a03ec07d012e07e4001873d037a1c440cb97dd142e045c04881bd0b2e586471b895301fe03ac12880790a9209d207fd4ff037a065c15282ed029248dc50385c3236e086410f81e9164215cc594407d812e000c0fc873d037a1c4403e86fb142d01f603e90550376) (q (ReplayFast.packedGroup 6 0x30542ba806f0782047447781cb00aa2e1c2bd83fb0f964e92037c03f180a016445b882900dd018603480250afa137c01f874d00ae072c01f8073104a151c35e8061187101ce602806f895602fc572405d8e9a00fe01f85ad0ac900fe0378073044601f408e833707a201741be83970c8200fc48d807b0ab500fe1ea85f705ba00fc89a986704f901be1e8805d06fa0e5c36a806e80fb01cc11183d100ba0df41cb86d5039601f42ad807f00df015c07d845300dd01fe22e94272dea021426482ab012501ce02e81cb00fe020403983cf05d20e5c26c837d0daa1a4430b96fb02e209fc1e8408180fe005c13e839700ba0df4320808107aa17dc060826d2266114402b8539010b0f5c4c589bd04510206b63941b125205c40a883df114901fe1cb84d900ba0df403886d50c821c2419b83ab07aa01fc494805708aa0204177853925ee04a44614081a7aa52940b883df05c6565a03fc55b00fb01741be839707a201ee287852480eb279422c407387a20f54143852480bb00342d5805c80e315f42c08025044501be13b852480cb4fd446a405d80d20f541e882030445015e02e805706f201a400c8321001a2e94032832480c7151c17f817d00660462008c6dd05ba50ec1a287f90ffa1f6c26d80f10f3e0c2c18684dd03aa076c4f381e5017a004202bc05d17e6015c5d2806301ee2c8416e806f17ce000c5f283df0b06025c4c8406f80ba2fcc034c5930049018e03181cb00c6005c0348b7300ba2fcc005949080d32f8c031805d17e60cd40348be700560ad2034cb730d62015c5d296e717c9018e02e801917e5015e02e805717e5017602e872f15a2070c0348a77064e018c29e872f01062f9410288c10ece515c59086db28a5017639781c300c60604064805d03c601ba02ec72f00c60c9c0388083030a01a40b1805d023258648db4071810606141e081910242586408c406f864e05f2034c32700c614f439783d304ce04d40298035018e1cb408c96190b2a2992031c069174a14f439783fd15a21d3403181c3042a2f940fe86d501ee229c59040638afa00940318be680d301a429e874d17ca020c03780ff174a2dcc5f083e52f9a230407b8b210d66606a037cb730e5e0c9c0378307038501be1938ba507ca0b7c36b853d0e122f8c3588d4b17ca134c15b807117d6225c32388c10e6e15f42c0802517cd01a639781c280cb0a1c19940638b022f9202fc22f0b450176590906f0a79015e0068018809b07d424b404b8e7e000a01cd6190b5100d60f1817d003900160048004806707642a3846b1c8a0bfc0968890805700ac0c28025005615840c6959b000a16642cd85930e26072c019837101d203749fe84b5032200d41fd8c57088e4a0484584f7250500d62bd8a4508da13dc94e402b800a00942cc859b0b2600e4019819b03c200e400280250b32166c2c9837101d2037425a802a80670dc407480dd096a417c019909f09f64ab2019c4f709e6426a015c1cb004a164c477802b24e64a04279928280571c4c223857b292206c43c7910f02de4a3c279929c800b001401988ef004a16642cd82430b26258c01c802b04a20c5a015c1c3021a066cb3694c50069001601285990b36090c2c9810d005606640129633006600e42cc859b0486164c0cd804b0072068411d81c30e1a114c0028575009a11bc23a84731a3a3c147aa839f073a13b427a8495048a3412026c8550aea114c38684ed09ea13cc24a91711d3e3d4c122864d073e0e7423d957c800b015c00283fd02dd001602b804d22ea0014a629010809b11c41fe817e8097070c120804b22c24a0c7a5807f24ed012e0a584f324e500ae0128033007216642c983fd005500e6b7e94110ad500d60f8806f08de13cc27d909e80670614012818d0b32166c12185930066043417b802a80674ff4012818d2b3616642cd82430b260bdc2bd8069021a08ec069846d09ee4012015c57b04e5009602f805d005600d401c890b004a553401496d12b1e00cc215804b07fa15ec0c4818d04e60432025d6d100be00cc215804d005600d401c890b004a55342ce843d006e15a40c7823b0386012c08640338072242c014958f009a4d14019859d006d017e026803906de063cacc403380ba00ac01c890b004a5534aaf962f088e0644019405d809a00ac01c890b03c2246c9c48185047a15a401b82cb07fe55cc11282f4809b00d40e5402b805600d601c804d0032051400586610dce60dc01a404d8072242c014958f12160174477803900be111c012954d2da207bc4b28309031a3aac026405f80ba23bc01c890b004a5534019c3fd0065017601c890b004a55340148191033a58bcacc85670ad2563c345869300be0744a08806300ba015c0e781c51d9a3bdc7d04063a8220ec41b8405f83a200da025c1f3076100e601c890b004a1694a8c8a5d0096061402f81bd07f9017e2d1890b004a1694a8c803914ba0614025800b07f901760f58be48073242c014946d0b4500d60e8859e8057072c00c4027a16602cc25d80ad067241a413484e5130d008e0bc848a8043365c5c1874b0a710066010810b0056058c00c80230106054c01a40238042042c0158163003200741c88035004e00e4a1c945d1d1a050c2d482e10346008c500403982c6042c00181ff0afa0f7c0de808102e20ebc03e87210a720e5c110833709ae) (ReplayFast.packedGroup 6 0x6408c400d8a8e000400682bd191a165404192a5003a03bcb0c83bf230250740e39020803b32342ca80a110de547c04780f2801b1bac0018001003e00640418595191a0034897801d075e4a2c011816300bd008e4b181ef009208cc93390a5028e0c0200ec54d0002020c09d801183c60bf2006c7151211002e1ac85a88007000400e80030032020c01a826700020f4c02980fd0286031c1ff8cc48007000400e80c5006a046400e826707a6014c3d682ef0dc603f4247946d059e0d9a000c00100060034021800b007e23bc1e0845d051e0f7c3a68b3500222a2c5728c05294e1f243e088f51871002e001800d00150006001800d0046245c0004011800624a40214003807e1d3401380030022012c08a81cb0af60ff473c98cd00ce0d1c916404b8096000c0088043004e11740428b35007e1accb6784130c3a30e42dd886d15ca15ec976949a8023009c012857d0006301461189cb138e010c025803f0e0e15ec5c3810509ce0fec09c91131b521c8438c90fd00aa2a2ca1396cf01660f5c2cb859b27fa3bd459a9111218644340ab80d505861124108801080ab009c001857b07f6010c2738c23170e04e401f91130e4243f438c8da90dba012c16f870704de512c1a387f9002e22642698c14804f000c005c0230001000e0258023008600fc03481cb00060f7c0058c1700b629fc02a80f71652009cc068ad8804f008c02181cb007e000c1ef800b182e009c604805b14fe015459482dd17f2163436f87fb0ff25e6c6138657095a2b6202dc05b16520244a4885bf16f60db416f87f72895009e011849d004e29fc02dd7fb1849009e181836d0d7a008c24e800b008600fc56c809f130a07dc013404b80462eb4034855c8047010c01f87070046016c025805d1772018400b800b162a072c5d584d900060f7c5d387ed05a20db44b089c10e7e2ec40e48213069a2ebc5b285ad0dba0cea030c02300b6010c02e8bb9174e115c3218551007e18743838ba905b6072c0058bab248a277c42f83c1175e3aa412a80892922027c9c185c280b70034021803f0e0e266402e8c0508ae24a4545805b166a0f2457298cd04ae236461c405b8086003402e8929180a115c2a88c8d007e005c60a85710e0a1da4030404b807e1ac43598ba9002e2c5201eca7901b22fea011c02300b6012c021803f0e0e00f459180030d660b741ef817904b64e445fa81cb0ff2002c35e82d10fda2fdc06f84d905665d3c39f8b7517fa0d340e4403d8046016c02583990c86115c01e826f068e001c00183df135500f60328457007e18742d08023007a012c01f800307be028c56b403d808600f452f406580b600fc30e85a113be2b52011c05b009600fc30e801700ca01b401189df14f5008e01f804b00b6005c032806d08ae190c2c3826b004501b653c8bf504b225140014065809615440e5804300ab0f5c02a405b80960e642a88043007e0f0407b81cb00aa012c01f839901ee005c0e5871b078e29ec0058a7d29225b9c53640558c7202cc36f80910e220e64005890d00aa250c2df9739063e06a202ac399000602141fb404b807e1d3401f8399180a012c30f8017182a015442f977e80ab30e42d6803f180a18744ee8ae4809700fc30e8c050396277c06e8179002e010c025803d05ba1acc2a386bd08ae154461185950b62167c2d186c903a1012e4cc803f0732187402e8a8b022a301422b804b13be3052025c259007e1c1c00b8b35083e30e2021c03f00ae016c0068043002e012c2b9805501ee019400183df164e160c04c406582f215cc3598175115e4e04976826b0749015602b803f009615cc02d800d15922eac5d3836119c9012e02a91830086005c02d87110006002c60b81cb0dbe1af43f6807b01be0da41a68c270096150c270814e8087016c006800b00060f7c02a803f00e6072c0218c09180e06dc592949105662dda021c03f00aa16e402b86b100862fe48c18453045a3092021c03f0d62016c02a800d001601cc0e586df00de000c1ef85b90e22015c30e845502f201b407b809129221c0cc4180431aae2fda021c57d2f56218c9e087a110be20a440f861d08aa05e403683c12fa6209c32184b50b9e02ec97d839500ca11fc20a8043017a02e4130809b0efe06e4403876103ba100c09b81d480e7016c006805500ae2b245d48bad12062e9a037c05500ae01bc60b8bf7180e240c56b406f80e618fc2d7805b00060f7c02b803f0c3a1b6403d817900de09945fa407b80aa015c5fc8453141501be358845502f201bcb9040738c7e16bc02d800d00060f7c02a8057007e187425a836123062fd45fb817908aa1ac4b9086d900df01b41cd975080b700fc3a6805700aa30bc0378c1500b600fc2b98a8b002e2cd4a2b88b7007e15cc545861d15ca39e4c66864504ae257a02dc06f00aa015c01f861d00b601746178c15177215cc00b80f7166a1acc39188af27024bb45dc81790af60e9202dc06f007e016c00b874d1829016e00e806f00aa017460a805b0dc6151cc58859512c1016e02e8b8700ae00fc02a8c2f0ae630e459a806f182a007438397a10a8e3a849c384051846517426c805b22be15f46aa4061807e1d34030836280df0154000803f00ae0d8c3a68d5080c3191401f861d0e0e39e454598cd04ae39243bc4055807e015c030874d004a15f4034803f1846))) (q (ReplayFast.packedGroup 6 0x46c2098dc306d6011c05980b1059a0c5a00bc00105ce058400f8131019a370c2a48079006602c4308964915b5003e00080230aa2001c00f83cf02c6531405080c700be3ff2003c017006a02b4003801d0d4e003c02b8017017500760078057000e005c01a8061185634043578c34801f00d460f80070e96016a003c39700a601c402b80170446115401a82210d96008c039800f018200ec1e7855b000e18b44418524802f000c01a80570046245c06080a3003a014c1cb85f70c9a5f3446288c125b25e64c0b855b0682005c01e401d80ae00d405184530046245c060870d0c5200fc12283eb0c9a1d2c36188c10ece5f2c02c825901560074543403f80ae18a401a80a308a6008c48b80c10e1a00942be807d00c2016c367803f015641b4aaf801d00de02dc29a80430b5e192412c98170ef21fec42393c50a5a14c42578681039a61ca01fc059116e2164c0a803e806b000402b8023060e010402980350c5201644578045122e017402a84530096010c8d982b700dd01160008023060e010401a807b0129010602680010046015c022804f060e020c1ea80410445013e0008011843a00440b1404d8002015c0228023060e01346b28bf4809b0004022804d00460c1c041804f181235ac603404f8df201648708c16809b000410a8023060e0f7cc1a83f103fa1be45bd40458002008c1838917008a2eac5d483d5174e016445792cb00fe5f32022c0230096024c1f580010046245c041806500ce3a640228539072e0f4400a855a808b00040118307010618a40228b7517ea4f645fb4045808a518c33d404b8002245c04183d70079008e00080030096013400080030046012c19b8057009e018c5938b2500b21d9c46082051561013e001821b0095008e00180010096047402780230435013600f821a807b01fc032926e80670004058804c806313642ab4003800200cc018800305f655cc02881530106007c0ec82b712c6015c221806d007a1b4c229809711c629f421b858b0946496c8e991fd096612dc7d74097a8ae036445b976b183100f60008051010600cc018803c80db2a0c06c8c3080a300cc0188b1300061d2c35980a3183e2a1c588949d10da4b2cbe683df00a202b408889f280a3527443685ad0c9a1c2422b806d0eda09640604033872e014400183d10c9a00c42ad86d50b1600cc111811107be1cdc4628859293a1592019c00307a20144018855b00660884356856500db136422b858b0daa193438485ad293a189c436938125961db442095972f9a095416c85f28067000401940518062156c1e8800307aa0e5c2fb92748067020c15b90b908b100c601883970062000c019822300a202e2019c003006201441ea82fb023a18041cb86d5114e1492018c00100a2000c17d86b30e9600c46008ba7003e03dc5fb805717f6340446b8bf900662fd2018c0030e961acc03688b710b2026404b8c1f0002054c00f8c19037e188c0184099800201b445792ed270222dc9de88590006282404c8083003e0adc92280571b7e30c4613845330d24b440198ad481331d2c06088db15c101b6001874b00da026400086b305f6020c00f82b700ae18a4391811d078a2eb485c8bb081331d2c036858b0daa0bec06080f706e901b600086b300da015c31480970e46020c60f409785f61722036c001003e307a001c2fb0006017416e809b008600fc02e8097019e02643fd80530c4616b402e805500da034405f406d8b4201b2068c00100a60d9402b8d2b00d9026604c83a2819f0974036409b8006017416e82fb012e014c137862b04b20d1c01f81fb024a04f4b5a87c3023650948da8171013606a2001c05300aa0bec00180bf023a246c021806d0ca2095c01f8001293a11a443b80570f8e0f341b7400380a6154400180430c56015422b870700da00fc32882570b5a0c72066c00102c2017c2cf40bb80f6518205cc3ab07a901de000807680a3246c001403b85d25f6c0014023804e008a015c5510afe135413d401ba9fe065c0e94017800200ac00d81e1002e00ec1788056807700ac00d81e100a2005e001800107ae005a00dc02b003600ec2dc40518002020c056856f017500ee00183d70075006e001800107ae014400bc017003500ae0158001010500ae00e80cd0056015c012857d2fb20f5c05d80c1014615d4044845300ca02e423c8183019e35341cb805304421494367827708e6043a066c00106c9007600e955e802f014409883d7002e0b2c10382530651032e0438573011d032602883d7002e058400d401d804a165c065401980320072031c01900c5008600c8020818f006406940c58032079a060c019034102fe00c8c2e80ef006403b40bd8032045205dc019040102de00c80b6817300640b540ad8032036a055c0190219028e00c823a8143006410b409f80321f8a04cc01913d9025e00c861e812b00640aa4093803233ea047c0190bc9023600c91c481170064865408980321752043c0190205021600c8a628103006454a407f803215ea03ec0191b2d01ee00c8c8c80e700642b6406f80323102036c01915c901a600c83fa80cb00641fe40618032312a02fc0190b29017600c8bb880b70064611405580323012029c01906f9012e00c8b3480870064545403f803230e201ac01918290036477800c8033000400c402783c605f2011c00d0002) (q (ReplayFast.packedGroup 5 0x2e0008007078200141a783430046002c17480bd05ce0bac00480111b26023a008c00100060d3c1a180570dd6020c183815303b210b44b185cd0416218418d823f022603b4513400b8002001c1e08005069e0d0c18b802306b60044183821502a6258c005896d0656082c47f85a5005a13a42b081a68023008c00383c106b60014008896300260dec0d5401386b601e40b681b28023008c00383c106b6258c2d44005800e0f040118005131600444de80af00f100460008011014e008c00383c1000a262c17382fd013a0d6c2ef40118002002401180b503c6058c0328009140202d40f185a9004653a40028011024e064ca3689a68023008c1738009000e0f040488f370662237472b9645058a1472002c0010046004c0088013000e0f0401180690f9600040418009004653fc66280050031004e01180770026021c03e808b011e002402b80cb018a002402b84550e9616040188bb50ed2231c4cb8ae0802700040118077011e002400383c1000a53fc03487cb005d002600080070046007c004807d00ee023c00980b31b25004e000800903ea0584c23801f000e0f04011835f0926116c47c835b0506258c18c94330851002600080230012005c1698023000e0f044c582e70162003e12780148013000401180070782262c1b782f303be02c4448400780020024029800703ea058400f802307a2003c00997a306be124c2ff8223006e0c5c128896302c60b840478535264a005c3748397005601d2009c001001e0024003801f004602c40cb818f0326058c00a808e801f001c007800102c2007c1af8493062e09444b182e10026068a007c0010012014c1e8864d001e088c003801f04421b2c01180b30162006c3ff83d4803700041e7806b27a5003e0008009000e008c048891706de0f541e894ff00ca0224292801d30510026000800702c2007c011800f0012008405680ab122e00941b794ff00ca006c5028599033200f403f81008037063c01c801a80430004007800702c2007c0fa8021032e5e8c88080be8043000401183cf003e024403280ad003b0004389836f25c6067c0ce86930d0624ac170401586aa3cda004c001000e058401180a9003e029400a94f5015a00a448b800906de393c097813f00ca006a00ac001003e008c1e78015002e021a00ac00106de065c727400f8002003c0118551000e007c060801d00fa022c01082df07ca00cc04f80c9010a023400a80c480671ac42b889e8803b000401182e7000e007c00780c10aa2058405180170156161c4ec862b003a14d42d4814103ba243412f8a56803b000422b8587259e217441d84d50ae21ac40b0889f09fa) (ReplayFast.packedGroup 3 0x2c0048e91001600042d4825112c5000600080030016008c00383c10012003c0098131000a00443758083001a591402481a700723a9c04080690542485c92691c3253e08e407640118046001c1e080090016003c00880139e66258c6974011804604c4095854e801f0004005802302ca030c007812b00f1003e000800b0186001c1e0800512c606aa005c001000a001c1e080230016003c14d82070596258c188400f8002001c1e0800b000a003c008802703550046000802301ce04ac17e400f8002001c1e0802300160d5c10480bd001e1d2c047400f8002001c1e080230016039c173898b001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38666 : (runProg 6 (evenMask 217) (s38666,get4 s38666 0) p38666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h100 h103 h107 h110 h112 h114 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38666 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3599,Z7002,(R u1 Z4 1)⟩,⟨Z888,(R Z4556 u107 107),(R Z7557 u110 110),Z888⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R (R Z5605 u32 32) u96 96) u103 103),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u117 Z2740 117),Z6358,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3801,Z7123,(R u1 Z181 1)⟩,⟨Z1102,(R (R (R Z5121 u32 32) u96 96) u114 114),Z7754,Z1102⟩,⟨Z1949,(R Z5715 u103 103),Z1949,Z1949⟩,⟨(R u57 Z2928 57),(R Z6553 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4186,Z7250,(R u1 Z398 1)⟩,⟨Z1300,(R Z5288 u87 87),Z1300,Z1300⟩,⟨Z2160,Z5954,Z2160,Z2160⟩,⟨(R u116 Z3098 116),Z6761,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4421 u32 32) u96 96),(R Z7392 u110 110),(R u78 Z633 78)⟩,⟨Z1422,(R (R Z5439 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2413,Z6134,Z2413,Z2413⟩,⟨Z3376,Z6906,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R Z7031 u110 110),(R u65 Z27 65)⟩,⟨Z942,(R Z4608 u107 107),(R Z7623 u110 110),Z942⟩,⟨Z1735,(R (R (R Z5623 u32 32) u96 96) u107 107),Z1735,Z1735⟩,⟨(R u53 Z2757 53),Z6416,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z251,Z3854,(R Z7159 u110 110),Z251⟩,⟨Z1126,Z5154,Z7784,Z1126⟩,⟨Z1986,(R Z5750 u103 103),Z1986,Z1986⟩,⟨(R u121 Z2944 121),Z6606,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z464,(R Z4238 u87 87),Z7273,Z464⟩,⟨Z1329,(R (R Z5340 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2191,Z6000,Z2191,Z2191⟩,⟨(R u64 Z3174 64),Z6795,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4440 u32 32) u96 96),(R Z7430 u110 110),(R u78 Z699 78)⟩,⟨Z1458,Z5506,Z1458,Z1458⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6190,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3467,Z6926,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7063,Z88⟩,⟨(R u68 Z999 68),Z4694,(R Z7678 u110 110),(R u68 Z999 68)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5646 u32 32) u96 96),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u53 Z2808 53),Z6468,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z304,Z3882,Z7192,Z304⟩,⟨Z1198,(R (R (R Z5209 u32 32) u87 87) u96 96),(R Z7843 u110 110),Z1198⟩,⟨(R Z2054 u48 48),Z5788,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2978 121),Z6662,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4278 u107 107),(R Z7303 u110 110),(R (R Z544 u79 79) u107 107)⟩,⟨Z1363,(R Z5371 u103 103),Z1363,Z1363⟩,⟨Z2266,Z6053,Z2266,Z2266⟩,⟨(R Z3258 u128 128),(R Z6835 u110 110),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4462 u32 32) u96 96),Z7456,(R u15 Z716 15)⟩,⟨Z1500,(R Z5538 u103 103),Z1500,Z1500⟩,⟨Z2585,Z6236,Z2585,Z2585⟩,⟨Z3528,Z6949,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3739,Z7089,(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),Z5076,Z7720,(R u53 Z1041 53)⟩,⟨(R u117 Z1914 117),Z5669,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2882 u52 52),Z6514,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4138 u32 32) u96 96),Z7228,(R u68 Z361 68)⟩,⟨(R u57 Z1250 57),(R (R (R Z5244 u32 32) u87 87) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2117 121),Z5833,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3027 121),Z6733,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4336 u107 107),(R Z7358 u110 110),(R u68 Z581 68)⟩,⟨Z1388,Z5410,Z1388,Z1388⟩,⟨Z2334,(R Z6086 u110 110),Z2334,Z2334⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4496,Z7493,(R u112 (R u78 Z797 78) 112)⟩,⟨Z1564,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1564,Z1564⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6312,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,⟨Z3574,Z6976,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,Z7006,(R u1 Z12 1)⟩,⟨Z911,Z4570,(R Z7574 u110 110),Z911⟩,⟨(R u65 Z1694 65),(R (R Z5609 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2744 117),Z6368,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3808,Z7129,(R u65 Z206 65)⟩,⟨Z1110,(R (R Z5125 u32 32) u96 96),Z7760,Z1110⟩,⟨Z1962,(R (R Z5722 u103 103) u107 107),Z1962,Z1962⟩,⟨(R u121 Z2932 121),Z6558,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4202 u32 32) u87 87) u96 96),Z7254,(R u65 Z418 65)⟩,⟨Z1310,(R Z5310 u87 87),Z1310,Z1310⟩,⟨Z2166,Z5966,Z2166,Z2166⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6775 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z645,(R (R (R Z4425 u32 32) u96 96) u103 103),Z7405,Z645⟩,⟨Z1430,Z5449,Z1430,Z1430⟩,⟨(R u15 Z2417 15),Z6146,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3384,Z6910,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z7042,(R u65 Z31 65)⟩,⟨(R Z964 u87 87),(R Z4628 u114 114),(R Z7639 u110 110),(R Z964 u87 87)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5628 u32 32) u96 96),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u53 Z2761 53),Z6426,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3862,Z7176,(R u78 Z262 78)⟩,⟨Z1135,(R Z5164 u107 107),(R Z7799 u110 110),Z1135⟩,⟨Z1998,(R Z5757 u107 107),Z1998,Z1998⟩,⟨(R u57 Z2948 57),(R Z6615 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4250 u87 87),Z7280,(R u78 Z473 78)⟩,⟨Z1335,(R (R Z5344 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2198,Z6010,Z2198,Z2198⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z6802 u110 110),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z4448 u32 32) u96 96) u114 114),Z7436,(R (R u78 Z703 78) u110 110)⟩,⟨Z1472,(R (R Z5511 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z6197,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,⟨Z3472,Z6933,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3722,Z7070,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),Z4706,Z7694,(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R (R Z5650 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2818 53),(R Z6477 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3886,Z7196,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1221,(R (R (R Z5222 u32 32) u87 87) u96 96),Z1221,Z1221⟩,⟨(R u112 Z2071 112),(R Z5795 u107 107),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,(R Z6690 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),Z4294,Z7334,(R u4 Z551 4)⟩,⟨Z1369,(R Z5376 u114 114),Z1369,Z1369⟩,⟨(R u112 Z2281 112),Z6061,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3263,Z6843,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4466 u32 32) u96 96),Z7462,(R u15 Z720 15)⟩,⟨Z1518,Z5543,Z1518,Z1518⟩,⟨(R Z2635 u52 52),Z6262,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3538,Z6960,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,Z7101,(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),Z5080,Z7733,(R u117 Z1059 117)⟩,⟨Z1929,Z5684,Z1929,Z1929⟩,⟨(R u116 Z2898 116),Z6533,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u68 Z371 68),Z4144,(R Z7234 u110 110),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R Z5256 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u107 107),Z5837,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3040 121),Z6740,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4368,Z7364,(R u68 Z589 68)⟩,⟨Z1392,(R Z5422 u107 107),Z1392,Z1392⟩,⟨(R Z2345 u110 110),Z6102,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3337,Z6890,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),(R Z4516 u103 103),Z7503,(R u65 Z840 65)⟩,⟨Z1568,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1568,Z1568⟩,⟨(R u53 Z2724 53),Z6320,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3579,Z6983,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7012 u110 110),(R u1 Z18 1)⟩,⟨(R Z916 u114 114),Z4582,Z7591,(R Z916 u114 114)⟩,⟨Z1706,(R (R Z5614 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u117 Z2749 117),Z6378,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3828,Z7137,(R u65 Z213 65)⟩,⟨Z1116,(R Z5129 u107 107),Z7771,Z1116⟩,⟨(R Z1971 u110 110),(R Z5728 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2936 121),Z6580,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4214 u87 87),Z7260,(R u65 Z427 65)⟩,⟨Z1316,Z5319,Z1316,Z1316⟩,⟨Z2178,Z5978,Z2178,Z2178⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6782,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4430 u32 32) u96 96),Z7415,(R u78 Z681 78)⟩,⟨(R Z1442 u96 96),(R Z5462 u103 103),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u15 Z2421 15),Z6174,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3417,Z6914,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3691,Z7047,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u87 87),Z4642,Z7649,(R Z969 u87 87)⟩,⟨Z1770,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1770,Z1770⟩,⟨(R u117 Z2782 117),Z6440,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3874,Z7180,(R u78 Z269 78)⟩,⟨Z1151,(R (R (R Z5195 u32 32) u87 87) u96 96),Z7805,Z1151⟩,⟨Z2030,Z5765,Z2030,Z2030⟩,⟨(R u57 Z2952 57),Z6632,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4262 u32 32) u96 96),Z7295,(R u78 Z485 78)⟩,⟨Z1339,(R (R Z5349 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2214,Z6033,Z2214,Z2214⟩,⟨(R u64 Z3220 64),Z6821,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4453 u32 32) u96 96),Z7441,(R u15 Z708 15)⟩,⟨Z1479,(R (R Z5516 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6208,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3489,Z6937,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3727,Z7074,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4718,Z7706,(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1871,(R Z5659 u103 103),Z1871,Z1871⟩,⟨(R u53 Z2822 53),Z6493,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3891,Z7204,(R u4 Z340 4)⟩,⟨(R Z1231 u87 87),(R (R (R Z5235 u32 32) u87 87) u96 96),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2083,(R Z5812 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3003 57),Z6719,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4309,Z7343,(R u4 Z560 4)⟩,⟨Z1374,(R Z5386 u107 107),Z1374,Z1374⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨(R u64 Z3275 64),(R Z6852 u110 110),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4472 u103 103),Z7469,(R u15 Z724 15)⟩,⟨Z1533,(R Z5557 u107 107),Z1533,Z1533⟩,⟨Z2665,Z6274,Z2665,Z2665⟩,⟨Z3546,Z6965,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3778,Z7109,(R u68 Z166 68)⟩,⟨Z1079,Z5103,Z7738,Z1079⟩,⟨Z1937,(R Z5697 u114 114),Z1937,Z1937⟩,⟨(R u57 Z2917 57),Z6541,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4158,Z7240,(R u68 Z378 68)⟩,⟨(R u121 Z1276 121),(R (R Z5266 u87 87) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2141,Z5866,Z2141,Z2141⟩,⟨(R u64 Z3071 64),Z6753,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z599,Z4374,Z7371,Z599⟩,⟨Z1398,Z5430,Z1398,Z1398⟩,⟨Z2354,Z6114,Z2354,Z2354⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4532 u103 103) u114 114),Z7514,(R u65 Z851 65)⟩,⟨(R u15 Z1572 15),(R (R Z5596 u32 32) u96 96),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2729 53),Z6330,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3586,(R Z6988 u110 110),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7019,(R u65 Z23 65)⟩,⟨Z935,(R (R Z4598 u107 107) u114 114),Z7602,Z935⟩,⟨Z1724,(R (R (R (R Z5619 u32 32) u96 96) u107 107) u114 114),Z1724,Z1724⟩,⟨Z2753,Z6402,Z2753,Z2753⟩⟩,⟨⟨Z225,Z3837,(R Z7141 u110 110),Z225⟩,⟨Z1122,Z5135,(R Z7778 u110 110),Z1122⟩,⟨(R Z1975 u110 110),(R (R Z5739 u103 103) u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2940 121),(R Z6585 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R Z4222 u87 87),Z7266,Z436⟩,⟨Z1325,(R Z5329 u103 103),Z1325,Z1325⟩,⟨(R Z2185 u110 110),Z5990,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u64 Z3170 64),(R Z6789 u110 110),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4434 u32 32) u96 96) u107 107),Z7425,(R u78 Z689 78)⟩,⟨Z1447,(R Z5479 u107 107),Z1447,Z1447⟩,⟨(R u112 Z2487 112),Z6184,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3424,Z6922,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3708,Z7053,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R Z4678 u114 114),(R Z7663 u110 110),(R u4 Z978 4)⟩,⟨Z1787,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1787,Z1787⟩,⟨(R u117 Z2789 117),Z6462,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3878,(R Z7184 u110 110),(R u15 Z289 15)⟩,⟨Z1182,(R Z5200 u87 87),(R Z7823 u110 110),Z1182⟩,⟨Z2036,Z5781,Z2036,Z2036⟩,⟨(R u57 Z2956 57),(R Z6640 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4270 u103 103),Z7299,(R u15 Z512 15)⟩,⟨Z1347,Z5361,Z1347,Z1347⟩,⟨Z2245,Z6042,Z2245,Z2245⟩,⟨Z3254,Z6829,Z3254,Z3254⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4457 u32 32) u96 96),Z7450,(R u15 Z712 15)⟩,⟨Z1496,(R (R Z5520 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6218 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3500,Z6941,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3733,(R Z7078 u110 110),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z5065 u87 87),Z7713,(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),Z5664,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2857 u87 87) u103 103),Z6502,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4122 u87 87),Z7218,(R u4 Z347 4)⟩,⟨Z1235,(R (R (R Z5239 u32 32) u87 87) u96 96),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z5824 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3013 57),Z6725,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4318 u32 32) u96 96),Z7350,(R u4 Z566 4)⟩,⟨Z1378,(R Z5404 u114 114),Z1378,Z1378⟩,⟨Z2318,Z6080,Z2318,Z2318⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z6869,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u15 Z730 15),Z4482,(R Z7479 u110 110),(R u15 Z730 15)⟩,⟨(R u78 Z1545 78),Z5582,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u116 Z2710 116),Z6302,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3563,Z6972,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3786,Z7115,(R (R u68 Z174 68) u100 100)⟩,⟨Z1093,(R (R (R Z5116 u32 32) u96 96) u103 103),Z7745,Z1093⟩,⟨Z1943,Z5705,Z1943,Z1943⟩,⟨(R u57 Z2921 57),Z6548,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4172,(R Z7244 u110 110),(R u1 Z389 1)⟩,⟨Z1282,(R (R Z5277 u87 87) u107 107),Z1282,Z1282⟩,⟨Z2151,Z5914,Z2151,Z2151⟩,⟨Z3088,Z6757,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z615 15),Z4406,Z7380,(R u15 Z615 15)⟩,⟨(R Z1415 u32 32),(R (R (R Z5434 u32 32) u96 96) u107 107),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2371 u14 14) u48 48),Z6126,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3359,Z6901,Z3359,Z3359⟩⟩,⟨⟨Z877,(R Z4542 u103 103),Z7540,Z877⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R (R Z5600 u32 32) u96 96) u103 103),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u53 Z2736 53),Z6338,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3593,Z6995,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3603,Z7003,(R u1 Z8 1)⟩,⟨Z892,Z4558,(R Z7561 u110 110),Z892⟩,⟨(R u1 Z1663 1),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2741 117),Z6361,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3803,(R Z7124 u110 110),(R u1 Z182 1)⟩,⟨Z1103,(R (R Z5122 u32 32) u96 96),(R Z7755 u110 110),Z1103⟩,⟨Z1951,(R (R Z5717 u103 103) u107 107),Z1951,Z1951⟩,⟨(R u57 Z2929 57),(R Z6554 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4190 u87 87),Z7251,(R u1 Z402 1)⟩,⟨Z1302,(R Z5303 u87 87),Z1302,Z1302⟩,⟨Z2161,Z5956,Z2161,Z2161⟩,⟨(R Z3101 u128 128),Z6768,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4422 u32 32) u96 96),Z7399,(R u78 Z634 78)⟩,⟨Z1423,(R (R Z5440 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u15 Z2414 15),Z6138,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3378,Z6907,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,Z7037,(R u65 Z28 65)⟩,⟨Z943,(R Z4616 u107 107),(R Z7627 u110 110),Z943⟩,⟨Z1736,(R (R (R Z5624 u32 32) u96 96) u107 107),Z1736,Z1736⟩,⟨(R u53 Z2758 53),Z6418,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3858,(R Z7163 u110 110),(R Z253 u14 14)⟩,⟨Z1127,(R Z5157 u107 107),(R Z7787 u110 110),Z1127⟩,⟨Z1987,(R Z5751 u103 103),Z1987,Z1987⟩,⟨(R u121 Z2945 121),Z6610,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4240 u87 87),(R Z7274 u110 110),(R Z465 u14 14)⟩,⟨Z1330,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1330,Z1330⟩,⟨Z2193,Z6002,Z2193,Z2193⟩,⟨Z3183,Z6797,Z3183,Z3183⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z4445 u32 32) u96 96) u114 114),Z7431,(R (R u78 Z700 78) u110 110)⟩,⟨Z1469,Z5508,Z1469,Z1469⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z6193,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,⟨Z3469,Z6927,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3718,(R Z7064 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z4696,(R Z7682 u110 110),(R u68 Z1002 68)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5647 u32 32) u96 96),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u53 Z2809 53),Z6470,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3883,Z7193,(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1203 u32 32),(R Z5210 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2055 u48 48),(R Z5792 u107 107),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2979 121),Z6664,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z4280 u107 107),Z7304,(R (R Z545 u79 79) u107 107)⟩,⟨Z1364,(R Z5372 u103 103),Z1364,Z1364⟩,⟨(R Z2267 u48 48),Z6054,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3259 u128 128),Z6839,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4463 u32 32) u96 96),(R Z7457 u110 110),(R u15 Z717 15)⟩,⟨Z1505,(R Z5539 u103 103),Z1505,Z1505⟩,⟨Z2613,Z6238,Z2613,Z2613⟩,⟨Z3530,Z6953,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3741,Z7095,(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R Z5077 u103 103),(R Z7723 u110 110),(R u53 Z1043 53)⟩,⟨(R u117 Z1917 117),Z5670,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u116 Z2891 116),(R Z6518 u110 110),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4139 u32 32) u96 96),Z7229,(R u68 Z365 68)⟩,⟨(R u57 Z1251 57),(R (R (R Z5245 u32 32) u87 87) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),Z5834,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3029 121),Z6734,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4340,Z7359,(R u68 Z583 68)⟩,⟨Z1389,Z5414,Z1389,Z1389⟩,⟨Z2336,(R Z6088 u110 110),Z2336,Z2336⟩,⟨Z3323,Z6885,Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4506,Z7495,(R u112 (R u78 Z799 78) 112)⟩,⟨(R u15 Z1565 15),(R (R Z5588 u32 32) u96 96),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u116 (R (R Z2718 u100 100) u114 114) 116),Z6314,(R u116 (R (R Z2718 u100 100) u114 114) 116),(R u116 (R (R Z2718 u100 100) u114 114) 116)⟩,⟨Z3575,(R Z6978 u110 110),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7009,(R u1 Z14 1)⟩,⟨(R Z913 u114 114),Z4572,Z7579,(R Z913 u114 114)⟩,⟨(R u65 Z1698 65),(R (R (R Z5611 u32 32) u96 96) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2745 117),Z6370,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3809,Z7131,(R u65 Z207 65)⟩,⟨Z1113,(R (R Z5126 u32 32) u96 96),(R Z7763 u110 110),Z1113⟩,⟨Z1963,(R (R Z5723 u103 103) u107 107),Z1963,Z1963⟩,⟨(R u121 Z2933 121),Z6570,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4204 u32 32) u87 87) u96 96),Z7257,(R u65 Z421 65)⟩,⟨Z1311,(R Z5312 u87 87),Z1311,Z1311⟩,⟨Z2171,Z5970,Z2171,Z2171⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6779,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4426 u32 32) u96 96) u103 103),Z7408,(R Z651 u79 79)⟩,⟨Z1435,Z5452,Z1435,Z1435⟩,⟨Z2418,Z6150,Z2418,Z2418⟩,⟨Z3412,Z6911,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,Z7043,(R u65 Z32 65)⟩,⟨(R Z966 u87 87),Z4632,Z7640,(R Z966 u87 87)⟩,⟨(R Z1763 u114 114),(R (R Z5629 u32 32) u96 96),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2762 53),Z6430,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3866,Z7177,(R u78 Z263 78)⟩,⟨Z1137,Z5169,Z7800,Z1137⟩,⟨Z2001,(R Z5758 u107 107),Z2001,Z2001⟩,⟨(R u57 Z2949 57),(R Z6616 u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4252 u87 87),(R Z7283 u110 110),(R u78 Z478 78)⟩,⟨Z1336,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1336,Z1336⟩,⟨Z2207,(R Z6014 u110 110),Z2207,Z2207⟩,⟨(R (R Z3208 u110 110) u128 128),Z6810,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4449 u32 32) u96 96),Z7438,(R (R u78 Z704 78) u110 110)⟩,⟨Z1473,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1473,Z1473⟩,⟨Z2507,Z6198,Z2507,Z2507⟩,⟨Z3473,Z6934,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3724,Z7071,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z4708,Z7699,(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2819 53),(R Z6478 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,Z3888,Z7197,Z334⟩,⟨Z1224,(R (R Z5224 u87 87) u103 103),Z1224,Z1224⟩,⟨Z2072,(R (R Z5803 u107 107) u114 114),Z2072,Z2072⟩,⟨(R u57 Z3000 57),Z6714,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4296,Z7335,(R u4 Z554 4)⟩,⟨Z1370,Z5379,Z1370,Z1370⟩,⟨Z2284,Z6062,Z2284,Z2284⟩,⟨(R u64 Z3265 64),(R Z6844 u110 110),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4467 u32 32) u96 96),Z7463,(R u15 Z721 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5548,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2639,Z6266,Z2639,Z2639⟩,⟨Z3539,Z6961,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,(R Z7103 u110 110),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),Z5083,Z7735,(R u117 Z1067 117)⟩,⟨Z1931,Z5685,Z1931,Z1931⟩,⟨(R u116 Z2904 116),Z6536,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4148 u103 103),Z7235,(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R (R Z5263 u87 87) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R Z5859 u114 114),Z2136,Z2136⟩,⟨Z3052,Z6742,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4369 u32 32) u96 96),Z7365,(R u68 Z590 68)⟩,⟨Z1393,Z5423,Z1393,Z1393⟩,⟨(R Z2346 u110 110),Z6106,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3339,Z6891,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4520 u103 103) u107 107),Z7504,(R u65 Z843 65)⟩,⟨(R u15 Z1569 15),(R (R Z5593 u32 32) u96 96),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2725 53),Z6322,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3582,Z6985,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7013,(R u65 Z20 65)⟩,⟨Z917,Z4584,Z7599,Z917⟩,⟨Z1712,(R (R Z5615 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u117 Z2750 117),Z6382,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3830,Z7138,(R u65 Z214 65)⟩,⟨Z1117,Z5130,(R Z7772 u110 110),Z1117⟩,⟨(R Z1972 u110 110),(R Z5729 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2937 121),Z6581,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4216 u87 87),(R Z7261 u110 110),(R u65 Z428 65)⟩,⟨Z1317,Z5326,Z1317,Z1317⟩,⟨Z2182,Z5982,Z2182,Z2182⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6785,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4431 u32 32) u96 96),Z7417,(R u78 Z683 78)⟩,⟨(R Z1443 u96 96),Z5471,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u112 Z2430 112),Z6176,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3418,Z6917,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3692,Z7048,(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,Z4644,Z7655,Z970⟩,⟨Z1773,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1773,Z1773⟩,⟨(R u117 Z2783 117),Z6450,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3875,Z7181,(R u78 Z274 78)⟩,⟨Z1153,(R (R Z5197 u87 87) u103 103),(R Z7808 u110 110),Z1153⟩,⟨Z2031,Z5766,Z2031,Z2031⟩,⟨(R u57 Z2953 57),Z6634,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z490,(R (R Z4263 u32 32) u96 96),Z7296,Z490⟩,⟨Z1340,(R (R Z5350 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2215,Z6034,Z2215,Z2215⟩,⟨(R u64 Z3221 64),Z6823,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4454 u32 32) u96 96),Z7444,(R u15 Z709 15)⟩,⟨Z1485,(R (R Z5517 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6210,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3493,Z6938,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3729,Z7075,(R u4 Z145 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z4730,Z7707,(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u53 Z1874 53),(R Z5661 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2833 117),Z6494,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3892,Z7205,(R u4 Z341 4)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u57 Z2086 57),(R Z5813 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),Z6720,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4310,Z7347,(R u4 Z561 4)⟩,⟨Z1375,(R Z5388 u107 107),Z1375,Z1375⟩,⟨Z2299,Z6074,Z2299,Z2299⟩,⟨(R u64 (R Z3285 u48 48) 64),Z6857,(R u64 (R Z3285 u48 48) 64),(R u64 (R Z3285 u48 48) 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4474,(R Z7470 u110 110),(R u15 Z725 15)⟩,⟨(R u78 Z1534 78),(R Z5558 u107 107),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u116 Z2697 116),(R Z6278 u110 110),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3547,(R Z6967 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,Z7110,(R u68 Z168 68)⟩,⟨Z1087,Z5105,Z7742,Z1087⟩,⟨Z1938,Z5698,Z1938,Z1938⟩,⟨(R u57 Z2918 57),Z6542,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4160,Z7241,(R u68 Z379 68)⟩,⟨(R u121 Z1277 121),(R (R Z5267 u87 87) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2147,Z5869,Z2147,Z2147⟩,⟨(R Z3076 u52 52),Z6754,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4380 u103 103),Z7372,(R u15 Z611 15)⟩,⟨Z1403,(R (R Z5431 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2356,Z6118,Z2356,Z2356⟩,⟨Z3353,Z6896,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z854 65),(R Z4536 u103 103),Z7516,(R u65 Z854 65)⟩,⟨(R u15 Z1573 15),(R (R Z5597 u32 32) u96 96),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2731 53),Z6332,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3587,Z6989,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7023 u110 110),(R u65 Z24 65)⟩,⟨Z938,(R (R Z4600 u107 107) u114 114),Z7606,Z938⟩,⟨Z1726,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1726,Z1726⟩,⟨(R u53 Z2754 53),Z6406,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,Z3839,Z7146,Z228⟩,⟨Z1123,(R (R Z5139 u103 103) u107 107),Z7779,Z1123⟩,⟨(R Z1976 u110 110),(R Z5743 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2941 121),Z6592,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z440,(R Z4224 u87 87),Z7267,Z440⟩,⟨Z1326,Z5330,Z1326,Z1326⟩,⟨Z2186,Z5996,Z2186,Z2186⟩,⟨(R u64 Z3171 64),Z6790,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4436 u32 32) u96 96) u107 107),Z7426,(R u78 Z690 78)⟩,⟨Z1452,(R Z5480 u107 107),Z1452,Z1452⟩,⟨(R u112 Z2489 112),Z6186,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3462,Z6923,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,Z7056,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z4682 u114 114),(R Z7669 u110 110),(R u4 Z982 4)⟩,⟨Z1789,(R (R Z5643 u32 32) u96 96),Z1789,Z1789⟩,⟨(R Z2805 u114 114),Z6463,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u15 Z290 15),Z3879,Z7185,(R u15 Z290 15)⟩,⟨Z1186,(R Z5203 u87 87),(R Z7827 u110 110),Z1186⟩,⟨Z2042,Z5783,Z2042,Z2042⟩,⟨(R u121 Z2973 121),Z6642,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z517,(R Z4272 u103 103),Z7300,Z517⟩,⟨Z1349,Z5362,Z1349,Z1349⟩,⟨Z2252,Z6044,Z2252,Z2252⟩,⟨Z3255,Z6831,Z3255,Z3255⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4458 u32 32) u96 96),Z7453,(R u15 Z713 15)⟩,⟨Z1497,Z5528,Z1497,Z1497⟩,⟨(R Z2581 u52 52),Z6222,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3501,(R Z6942 u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,Z7079,(R u4 Z154 4)⟩,⟨(R u53 Z1036 53),(R Z5069 u87 87),(R Z7714 u110 110),(R u53 Z1036 53)⟩,⟨(R u117 Z1903 117),(R Z5666 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2859,Z6506,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z351 4),Z4126,Z7221,(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5241 u32 32) u87 87) u96 96) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z5828,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3014 57),Z6726,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4320 u32 32) u96 96),Z7353,(R u68 Z574 68)⟩,⟨Z1381,(R Z5405 u114 114),Z1381,Z1381⟩,⟨Z2319,Z6082,Z2319,Z2319⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),Z6871,(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4484,(R Z7483 u110 110),(R u15 Z731 15)⟩,⟨(R u78 Z1546 78),Z5583,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u116 (R (R Z2713 u100 100) u114 114) 116),Z6306,(R u116 (R (R Z2713 u100 100) u114 114) 116),(R u116 (R (R Z2713 u100 100) u114 114) 116)⟩,⟨Z3566,Z6973,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z175,Z3787,Z7118,Z175⟩,⟨Z1097,(R (R Z5117 u32 32) u96 96),Z7749,Z1097⟩,⟨Z1944,Z5707,Z1944,Z1944⟩,⟨(R u57 Z2922 57),Z6549,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4174,Z7245,(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5281 u87 87) u107 107),Z1288,Z1288⟩,⟨Z2154,Z5923,Z2154,Z2154⟩,⟨(R u116 Z3092 116),Z6758,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z618,Z4408,(R Z7384 u110 110),Z618⟩,⟨Z1418,(R (R Z5435 u32 32) u96 96),Z1418,Z1418⟩,⟨(R (R Z2374 u14 14) u48 48),Z6129,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3372,Z6902,Z3372,Z3372⟩⟩,⟨⟨Z882,(R Z4546 u103 103),(R Z7542 u110 110),Z882⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u117 Z2737 117),Z6340,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3594,(R Z6997 u110 110),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7004,(R u1 Z9 1)⟩,⟨Z895,Z4560,Z7570,Z895⟩,⟨(R u65 Z1689 65),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),Z6362,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3805,Z7125,(R u1 Z186 1)⟩,⟨Z1104,(R (R Z5123 u32 32) u96 96),Z7756,Z1104⟩,⟨Z1954,(R (R Z5720 u103 103) u107 107),Z1954,Z1954⟩,⟨(R u121 Z2930 121),(R Z6556 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4196 u87 87),Z7252,(R u1 Z404 1)⟩,⟨Z1305,(R Z5305 u87 87),Z1305,Z1305⟩,⟨Z2162,Z5958,Z2162,Z2162⟩,⟨Z3105,Z6771,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4423 u32 32) u96 96),Z7400,(R u78 Z635 78)⟩,⟨Z1424,(R (R Z5441 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2415,Z6140,Z2415,Z2415⟩,⟨Z3380,Z6908,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,Z7038,(R u65 Z29 65)⟩,⟨Z945,(R Z4620 u107 107),Z7633,Z945⟩,⟨Z1743,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1743,Z1743⟩,⟨(R u53 Z2759 53),Z6422,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3860,(R Z7167 u110 110),(R Z254 u14 14)⟩,⟨Z1128,(R Z5161 u107 107),(R Z7791 u110 110),Z1128⟩,⟨Z1988,(R Z5752 u103 103),Z1988,Z1988⟩,⟨Z2946,Z6612,Z2946,Z2946⟩⟩,⟨⟨(R Z466 u14 14),(R Z4242 u87 87),Z7275,(R Z466 u14 14)⟩,⟨Z1331,(R (R Z5342 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2194,Z6004,Z2194,Z2194⟩,⟨(R (R Z3205 u110 110) u128 128),Z6798,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z4446 u32 32) u96 96) u114 114),Z7434,(R (R u78 Z701 78) u110 110)⟩,⟨Z1470,(R (R Z5509 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z6194,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,⟨Z3470,(R Z6928 u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3719,Z7068,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z4702,Z7688,(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R (R Z5648 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2810 53),Z6474,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3884,Z7194,(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),(R Z5219 u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2056 u48 48),(R Z5793 u107 107),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2982 121),(R Z6674 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z546,Z4282,Z7332,Z546⟩,⟨Z1367,(R Z5373 u107 107),Z1367,Z1367⟩,⟨(R Z2268 u48 48),Z6058,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3260 u128 128),Z6840,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4464 u32 32) u96 96),Z7458,(R u15 Z718 15)⟩,⟨Z1507,(R Z5540 u103 103),Z1507,Z1507⟩,⟨Z2633,Z6253,Z2633,Z2633⟩,⟨Z3531,Z6956,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3743,Z7098,(R u68 Z159 68)⟩,⟨(R u117 Z1056 117),Z5078,Z7724,(R u117 Z1056 117)⟩,⟨(R Z1919 u103 103),Z5682,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u116 Z2892 116),Z6522,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4140 u32 32) u96 96),Z7230,(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5246 u32 32) u87 87) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z5835,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3036 121),Z6736,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4352,Z7362,(R u68 Z586 68)⟩,⟨Z1390,(R (R Z5418 u32 32) u96 96),Z1390,Z1390⟩,⟨(R Z2342 u110 110),Z6090,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3325,Z6886,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z814 1),Z4508,Z7501,(R u1 Z814 1)⟩,⟨Z1566,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1566,Z1566⟩,⟨(R u53 Z2722 53),Z6316,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3577,Z6979,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7010,(R u1 Z15 1)⟩,⟨(R Z914 u114 114),Z4574,Z7582,(R Z914 u114 114)⟩,⟨(R u65 Z1700 65),(R (R Z5612 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2747 117),Z6372,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3823,Z7132,(R u65 Z208 65)⟩,⟨Z1114,(R Z5127 u103 103),Z7769,Z1114⟩,⟨Z1966,(R (R Z5724 u103 103) u107 107),Z1966,Z1966⟩,⟨(R u121 Z2934 121),Z6572,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4208 u87 87),Z7258,(R u65 Z422 65)⟩,⟨Z1313,(R (R Z5314 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2176,Z5972,Z2176,Z2176⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6780,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4428 u32 32) u96 96) u103 103),Z7412,(R u78 Z679 78)⟩,⟨Z1436,(R (R Z5455 u103 103) u107 107),Z1436,Z1436⟩,⟨(R u15 Z2419 15),(R Z6154 u110 110),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3413,Z6912,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,Z7044,(R u65 Z33 65)⟩,⟨Z967,Z4634,Z7643,Z967⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5630 u32 32) u96 96),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u53 Z2763 53),(R Z6434 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z264,Z3868,Z7178,Z264⟩,⟨Z1141,Z5171,Z7803,Z1141⟩,⟨Z2002,(R Z5759 u107 107),Z2002,Z2002⟩,⟨(R u57 Z2950 57),Z6618,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4258,Z7284,(R u78 Z479 78)⟩,⟨Z1337,(R (R Z5347 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2210,Z6018,Z2210,Z2210⟩,⟨(R Z3209 u110 110),Z6818,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4450 u32 32) u96 96),Z7439,(R u15 Z706 15)⟩,⟨Z1474,(R (R Z5513 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6202,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3475,Z6935,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3725,Z7072,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4714,(R Z7701 u110 110),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u4 Z1833 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2820 53),(R Z6480 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3889,(R Z7198 u110 110),(R u4 Z335 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5231 u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u112 Z2076 112),(R Z5807 u107 107),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3001 57),Z6715,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4298,Z7337,(R u4 Z555 4)⟩,⟨Z1372,Z5380,Z1372,Z1372⟩,⟨(R u112 Z2287 112),Z6065,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u64 Z3266 64),Z6845,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4468 u32 32) u96 96),(R Z7464 u110 110),(R u15 Z722 15)⟩,⟨Z1531,(R Z5555 u107 107),Z1531,Z1531⟩,⟨(R u116 Z2646 116),Z6270,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3540,Z6962,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3775,Z7107,(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z5089 u32 32) u96 96),Z7736,(R u117 Z1069 117)⟩,⟨Z1933,(R Z5693 u114 114),Z1933,Z1933⟩,⟨(R Z2909 u128 128),Z6537,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4150,Z7238,(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R (R Z5264 u87 87) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2137,(R Z5862 u114 114),Z2137,Z2137⟩,⟨(R u64 Z3058 64),(R Z6744 u110 110),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4370 u32 32) u96 96),(R Z7366 u110 110),(R u68 Z592 68)⟩,⟨Z1394,Z5428,Z1394,Z1394⟩,⟨Z2347,Z6110,Z2347,Z2347⟩,⟨Z3341,Z6892,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z845 65),(R Z4524 u103 103),(R Z7508 u110 110),(R u65 Z845 65)⟩,⟨(R u15 Z1570 15),(R (R Z5594 u32 32) u96 96),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u53 Z2726 53),Z6326,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3583,Z6986,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7016,(R u65 Z21 65)⟩,⟨Z924,Z4586,Z7600,Z924⟩,⟨Z1717,(R (R Z5616 u32 32) u96 96),Z1717,Z1717⟩,⟨(R u117 Z2751 117),(R Z6386 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3833,Z7139,(R u65 Z218 65)⟩,⟨Z1119,Z5133,Z7773,Z1119⟩,⟨Z1973,(R Z5730 u103 103),Z1973,Z1973⟩,⟨(R u121 Z2938 121),Z6582,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4218 u87 87) u107 107),Z7262,(R u65 Z430 65)⟩,⟨Z1320,(R (R Z5327 u32 32) u96 96),Z1320,Z1320⟩,⟨(R Z2183 u110 110),Z5986,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6787,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4432 u32 32) u96 96),Z7418,(R u78 Z684 78)⟩,⟨(R Z1445 u96 96),(R Z5477 u107 107),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z6178,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨Z3420,Z6920,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3696,(R Z7049 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z4674 u114 114),(R Z7656 u110 110),(R u4 Z973 4)⟩,⟨Z1776,(R (R (R Z5640 u32 32) u96 96) u114 114),Z1776,Z1776⟩,⟨(R u117 Z2787 117),Z6453,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z277,Z3876,Z7182,Z277⟩,⟨Z1154,(R Z5198 u87 87),(R Z7812 u110 110),Z1154⟩,⟨Z2033,(R Z5776 u114 114),Z2033,Z2033⟩,⟨(R u57 Z2954 57),Z6636,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z493,(R (R Z4264 u32 32) u96 96),Z7297,Z493⟩,⟨Z1341,(R (R Z5351 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2242,Z6036,Z2242,Z2242⟩,⟨Z3228,(R Z6825 u110 110),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4455 u32 32) u96 96),Z7447,(R u15 Z710 15)⟩,⟨Z1487,(R (R Z5518 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6212,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,Z6939,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3730,Z7076,(R u4 Z149 4)⟩,⟨Z1023,Z4732,(R Z7708 u110 110),Z1023⟩,⟨(R u53 Z1879 53),(R Z5662 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2834 117),Z6497,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3922 u32 32) u96 96),Z7212,(R u4 Z345 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5237 u32 32) u87 87) u96 96),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u57 Z2089 57),(R Z5815 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),Z6722,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4311,Z7348,(R u4 Z563 4)⟩,⟨Z1376,Z5392,Z1376,Z1376⟩,⟨Z2306,Z6076,Z2306,Z2306⟩,⟨(R u64 (R (R Z3287 u32 32) u48 48) 64),Z6858,(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u15 Z728 15),Z4476,Z7471,(R u15 Z728 15)⟩,⟨(R u78 Z1536 78),Z5562,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u116 Z2699 116),Z6294,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3548,Z6968,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3782,Z7112,(R u68 Z169 68)⟩,⟨Z1088,(R Z5106 u107 107),Z7743,Z1088⟩,⟨Z1939,Z5700,Z1939,Z1939⟩,⟨(R u57 Z2919 57),Z6545,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z384,(R Z4166 u114 114),Z7242,Z384⟩,⟨(R u121 Z1279 121),(R Z5273 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2148,Z5871,Z2148,Z2148⟩,⟨(R u116 Z3086 116),Z6755,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u15 Z612 15),Z4382,(R Z7373 u110 110),(R u15 Z612 15)⟩,⟨Z1404,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1404,Z1404⟩,⟨Z2365,Z6122,Z2365,Z2365⟩,⟨Z3355,(R Z6897 u110 110),Z3355,Z3355⟩⟩,⟨⟨Z859,(R Z4538 u103 103),Z7522,Z859⟩,⟨Z1592,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1592,Z1592⟩,⟨(R u53 Z2732 53),(R Z6334 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3589,Z6992,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R Z7027 u110 110),(R u65 Z25 65)⟩,⟨Z940,(R Z4604 u107 107),(R Z7608 u110 110),Z940⟩,⟨Z1729,(R (R (R Z5621 u32 32) u96 96) u107 107),Z1729,Z1729⟩,⟨(R u53 Z2755 53),Z6409,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3840,(R Z7148 u110 110),(R Z249 u14 14)⟩,⟨Z1124,(R Z5144 u103 103),Z7782,Z1124⟩,⟨Z1982,(R Z5745 u103 103),Z1982,Z1982⟩,⟨(R u121 Z2942 121),Z6602,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4230 u87 87) u114 114),(R Z7268 u110 110),(R Z461 u14 14)⟩,⟨Z1327,Z5336,Z1327,Z1327⟩,⟨(R Z2187 u110 110),Z5997,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u64 Z3172 64),Z6793,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4437 u32 32) u96 96),Z7428,(R u78 Z692 78)⟩,⟨Z1453,Z5486,Z1453,Z1453⟩,⟨(R u112 Z2498 112),Z6188,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3464,Z6924,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,Z7060,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R Z4690 u114 114),(R Z7674 u110 110),(R u4 Z984 4)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5644 u32 32) u96 96),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2806,Z6464,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z296 15),Z3880,Z7190,(R u15 Z296 15)⟩,⟨Z1192,(R Z5204 u87 87),(R Z7833 u110 110),Z1192⟩,⟨(R Z2052 u48 48),Z5785,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2975 121),Z6654,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4274,Z7301,(R Z540 u79 79)⟩,⟨Z1355,(R Z5365 u103 103),Z1355,Z1355⟩,⟨Z2258,Z6046,Z2258,Z2258⟩,⟨Z3256,Z6833,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4460 u32 32) u96 96),Z7454,(R u15 Z714 15)⟩,⟨Z1498,Z5530,Z1498,Z1498⟩,⟨(R Z2582 u52 52),Z6224,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3505,Z6943,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3737,Z7083,(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R Z5070 u87 87),Z7715,(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z5667,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u64 Z2868 64),Z6508,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4128,(R Z7223 u110 110),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5242 u32 32) u87 87) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),Z5830,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3015 57),(R Z6727 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4324,Z7355,(R u68 Z577 68)⟩,⟨Z1384,(R Z5406 u114 114),Z1384,Z1384⟩,⟨Z2320,Z6084,Z2320,Z2320⟩,⟨Z3317,(R Z6874 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z758,(R Z4490 u114 114),Z7491,Z758⟩,⟨(R Z1548 u96 96),Z5585,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),Z6309,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩,⟨Z3568,Z6974,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3789,Z7120,(R u1 Z176 1)⟩,⟨Z1098,(R (R (R Z5118 u32 32) u96 96) u107 107),(R Z7750 u110 110),Z1098⟩,⟨Z1945,(R Z5713 u103 103),Z1945,Z1945⟩,⟨(R u57 Z2926 57),Z6550,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4178,Z7248,(R u1 Z395 1)⟩,⟨Z1289,(R (R Z5282 u87 87) u107 107),Z1289,Z1289⟩,⟨Z2157,Z5927,Z2157,Z2157⟩,⟨(R u116 Z3093 116),Z6759,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u78 Z631 78),Z4414,(R Z7388 u110 110),(R u78 Z631 78)⟩,⟨(R Z1419 u32 32),(R (R (R Z5437 u32 32) u96 96) u114 114),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2401,Z6130,Z2401,Z2401⟩,⟨Z3373,Z6904,Z3373,Z3373⟩⟩,⟨⟨Z885,(R Z4548 u103 103),(R Z7548 u110 110),Z885⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z5603 u32 32) u96 96) u103 103),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u117 Z2738 117),Z6350,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3595,Z6998,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R Z7005 u110 110),(R u1 Z11 1)⟩,⟨Z901,(R Z4566 u114 114),Z7572,Z901⟩,⟨(R u65 Z1692 65),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2743 117),Z6364,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3806,Z7128,(R u65 Z202 65)⟩,⟨Z1107,(R (R Z5124 u32 32) u96 96),(R Z7759 u110 110),Z1107⟩,⟨Z1957,(R (R Z5721 u103 103) u107 107),Z1957,Z1957⟩,⟨(R u121 Z2931 121),Z6557,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4201 u32 32) u87 87) u96 96),(R Z7253 u110 110),(R u65 Z415 65)⟩,⟨Z1308,(R Z5308 u87 87),Z1308,Z1308⟩,⟨Z2164,Z5962,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6773,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z644,(R (R Z4424 u32 32) u96 96),Z7401,Z644⟩,⟨Z1429,(R (R Z5442 u32 32) u96 96),Z1429,Z1429⟩,⟨(R u15 Z2416 15),Z6142,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3382,Z6909,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,Z7039,(R u65 Z30 65)⟩,⟨Z958,(R Z4626 u114 114),Z7635,Z958⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5627 u32 32) u96 96),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u53 Z2760 53),Z6424,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3861,Z7173,(R u78 Z256 78)⟩,⟨Z1134,(R Z5163 u107 107),Z7797,Z1134⟩,⟨Z1995,(R Z5753 u107 107),Z1995,Z1995⟩,⟨(R u57 Z2947 57),(R Z6614 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4248 u87 87),(R Z7279 u110 110),(R u78 Z472 78)⟩,⟨Z1334,(R (R (R Z5343 u32 32) u96 96) u107 107),Z1334,Z1334⟩,⟨Z2196,Z6006,Z2196,Z2196⟩,⟨(R Z3206 u128 128),Z6800,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z4447 u32 32) u96 96) u114 114),Z7435,(R (R u78 Z702 78) u110 110)⟩,⟨Z1471,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1471,Z1471⟩,⟨(R (R u112 Z2505 112) u128 128),Z6196,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3471,Z6929,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3721,Z7069,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4704,Z7691,(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u4 Z1825 4),(R (R Z5649 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2817 53),Z6476,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3885,Z7195,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1208 u32 32),(R Z5220 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 Z2070 112),(R Z5794 u107 107),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2998 u114 114),Z6678,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4290 u114 114),Z7333,(R u4 Z548 4)⟩,⟨Z1368,Z5374,Z1368,Z1368⟩,⟨(R u112 Z2280 112),Z6060,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3261 u128 128),Z6842,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4465 u32 32) u96 96),Z7461,(R u15 Z719 15)⟩,⟨Z1509,(R Z5542 u107 107),Z1509,Z1509⟩,⟨(R Z2634 u52 52),Z6254,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3534,Z6959,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3749,Z7099,(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R Z5079 u107 107),(R Z7727 u110 110),(R u117 Z1058 117)⟩,⟨Z1924,Z5683,Z1924,Z1924⟩,⟨(R u116 Z2897 116),Z6524,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u68 Z367 68),Z4142,Z7232,(R u68 Z367 68)⟩,⟨(R u121 Z1265 121),(R Z5254 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z5836,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3038 121),Z6737,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4364,Z7363,(R u68 Z587 68)⟩,⟨Z1391,(R Z5420 u103 103),Z1391,Z1391⟩,⟨(R Z2344 u110 110),Z6092,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3331,Z6889,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z819 1),Z4510,Z7502,(R u1 Z819 1)⟩,⟨(R u15 Z1567 15),(R (R Z5590 u32 32) u96 96),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u53 Z2723 53),Z6318,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3578,Z6982,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,Z7011,(R u1 Z16 1)⟩,⟨(R Z915 u114 114),Z4578,(R Z7584 u110 110),(R Z915 u114 114)⟩,⟨(R u65 Z1703 65),(R (R Z5613 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2748 117),Z6374,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,(R Z7133 u110 110),(R u65 Z212 65)⟩,⟨Z1115,Z5128,Z7770,Z1115⟩,⟨Z1969,(R Z5727 u103 103),Z1969,Z1969⟩,⟨(R u121 Z2935 121),Z6574,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4212 u87 87) u103 103),Z7259,(R u65 Z424 65)⟩,⟨Z1314,Z5315,Z1314,Z1314⟩,⟨Z2177,Z5974,Z2177,Z2177⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6781,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4429 u32 32) u96 96),Z7414,(R u78 Z680 78)⟩,⟨(R Z1441 u96 96),(R Z5461 u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u15 Z2420 15),Z6170,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3415,(R Z6913 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z7045,(R u65 Z34 65)⟩,⟨(R Z968 u87 87),Z4638,Z7646,(R Z968 u87 87)⟩,⟨Z1765,(R (R Z5631 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u117 Z2781 117),Z6438,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3873,Z7179,(R u78 Z268 78)⟩,⟨Z1146,Z5183,(R Z7804 u110 110),Z1146⟩,⟨Z2003,(R Z5762 u114 114),Z2003,Z2003⟩,⟨(R u57 Z2951 57),Z6630,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z482,(R (R Z4261 u32 32) u96 96),(R Z7287 u110 110),Z482⟩,⟨Z1338,(R (R Z5348 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2212,Z6030,Z2212,Z2212⟩,⟨Z3211,Z6820,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4452 u32 32) u96 96),(R Z7440 u110 110),(R u15 Z707 15)⟩,⟨Z1476,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6206,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,Z6936,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3726,Z7073,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z4717,Z7702,(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5653 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2821 53),Z6484,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3890,Z7199,(R u4 Z339 4)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5232 u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5809 u107 107),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3002 57),Z6716,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4302,(R Z7339 u110 110),(R u4 Z557 4)⟩,⟨Z1373,Z5381,Z1373,Z1373⟩,⟨(R (R Z2292 u100 100) u107 107),Z6069,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨(R u64 Z3269 64),Z6848,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4470 u103 103),Z7468,(R u15 Z723 15)⟩,⟨(R u78 Z1532 78),(R Z5556 u107 107),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u116 Z2649 116),Z6272,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3543,Z6964,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3776,Z7108,(R u68 Z165 68)⟩,⟨Z1076,(R (R Z5102 u32 32) u96 96),(R Z7737 u110 110),Z1076⟩,⟨Z1935,(R Z5694 u114 114),Z1935,Z1935⟩,⟨(R u57 Z2916 57),Z6538,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4156 u107 107),Z7239,(R u68 Z377 68)⟩,⟨(R u121 Z1274 121),(R (R Z5265 u87 87) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2140,Z5864,Z2140,Z2140⟩,⟨(R u64 Z3065 64),Z6752,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z595,(R (R Z4372 u32 32) u96 96),Z7367,Z595⟩,⟨Z1396,Z5429,Z1396,Z1396⟩,⟨Z2353,Z6112,Z2353,Z2353⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4530 u103 103) u114 114),Z7512,(R u65 Z849 65)⟩,⟨Z1571,(R (R Z5595 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u53 Z2728 53),Z6328,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3585,Z6987,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7018 u110 110),(R u65 Z22 65)⟩,⟨Z926,(R Z4592 u107 107),(R Z7601 u110 110),Z926⟩,⟨Z1723,(R (R (R Z5617 u32 32) u96 96) u107 107),Z1723,Z1723⟩,⟨(R u117 Z2752 117),Z6390,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3835,Z7140,(R u65 Z219 65)⟩,⟨Z1120,Z5134,Z7776,Z1120⟩,⟨(R Z1974 u110 110),(R Z5731 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2939 121),Z6584,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4220 u87 87) u107 107),Z7265,(R u65 Z431 65)⟩,⟨Z1322,Z5328,Z1322,Z1322⟩,⟨(R Z2184 u110 110),Z5989,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3158,Z6788,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4433 u32 32) u96 96) u107 107),Z7423,(R u78 Z686 78)⟩,⟨(R Z1446 u96 96),(R Z5478 u107 107),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2485 112),Z6182,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3422,Z6921,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3707,Z7050,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R Z4676 u114 114),Z7661,(R u4 Z976 4)⟩,⟨Z1782,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1782,Z1782⟩,⟨(R u117 Z2788 117),Z6460,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,Z3877,Z7183,Z281⟩,⟨Z1155,(R (R Z5199 u87 87) u107 107),(R Z7819 u110 110),Z1155⟩,⟨Z2034,Z5779,Z2034,Z2034⟩,⟨(R u57 Z2955 57),(R Z6638 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4266,Z7298,(R u15 Z506 15)⟩,⟨Z1346,Z5359,Z1346,Z1346⟩,⟨Z2244,Z6038,Z2244,Z2244⟩,⟨Z3237,Z6826,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4456 u32 32) u96 96),(R Z7449 u110 110),(R u15 Z711 15)⟩,⟨Z1495,(R (R Z5519 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6214,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,Z6940,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3732,Z7077,(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5060 u32 32) u87 87) u96 96),Z7712,(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),(R Z5663 u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),Z6500,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3970,Z7216,(R u4 Z346 4)⟩,⟨(R Z1234 u96 96),(R (R (R (R Z5238 u32 32) u87 87) u96 96) u107 107),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2093 57),(R Z5816 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3012 57),Z6724,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4317 u32 32) u96 96),(R Z7349 u110 110),(R u4 Z564 4)⟩,⟨Z1377,Z5395,Z1377,Z1377⟩,⟨Z2316,Z6078,Z2316,Z2316⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z6860,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4480 u107 107),(R Z7475 u110 110),(R u15 Z729 15)⟩,⟨(R u78 Z1543 78),Z5564,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u116 Z2701 116),Z6298,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3550,Z6971,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3783,(R Z7114 u110 110),(R u68 Z171 68)⟩,⟨Z1090,(R (R Z5115 u32 32) u96 96),(R Z7744 u110 110),Z1090⟩,⟨Z1942,Z5703,Z1942,Z1942⟩,⟨(R u57 Z2920 57),Z6546,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,Z4170,Z7243,Z387⟩,⟨(R u121 Z1280 121),(R Z5274 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2149,Z5872,Z2149,Z2149⟩,⟨(R u116 Z3087 116),Z6756,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4388 u107 107),Z7374,(R u15 Z614 15)⟩,⟨Z1410,(R (R Z5433 u32 32) u96 96),Z1410,Z1410⟩,⟨(R (R Z2370 u14 14) u48 48),Z6124,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩,⟨⟨Z864,(R Z4540 u103 103),Z7525,Z864⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R (R Z5599 u32 32) u96 96) u103 103) u107 107),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u53 Z2735 53),(R Z6336 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3591,Z6994,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,Z7028,(R u65 Z26 65)⟩,⟨Z941,(R Z4606 u107 107),Z7612,Z941⟩,⟨Z1734,(R (R (R Z5622 u32 32) u96 96) u107 107),Z1734,Z1734⟩,⟨(R u53 Z2756 53),Z6414,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3841,Z7158,(R Z250 u14 14)⟩,⟨Z1125,(R Z5148 u107 107),(R Z7783 u110 110),Z1125⟩,⟨Z1984,(R Z5748 u103 103),Z1984,Z1984⟩,⟨(R u121 Z2943 121),Z6605,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4236 u87 87),Z7269,(R Z462 u14 14)⟩,⟨Z1328,Z5339,Z1328,Z1328⟩,⟨(R Z2188 u110 110),Z5998,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u64 Z3173 64),Z6794,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4438 u32 32) u96 96),Z7429,(R u78 Z695 78)⟩,⟨Z1455,(R Z5497 u114 114),Z1455,Z1455⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6189,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,⟨Z3465,Z6925,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3713,Z7062,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4692 u114 114),Z7675,(R u4 Z987 4)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5645 u32 32) u96 96),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u53 Z2807 53),Z6466,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3881,Z7191,(R u15 Z301 15)⟩,⟨Z1195,(R Z5207 u87 87),(R Z7837 u110 110),Z1195⟩,⟨Z2053,Z5786,Z2053,Z2053⟩,⟨(R u121 Z2976 121),(R Z6658 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4276,Z7302,(R (R Z541 u79 79) u107 107)⟩,⟨Z1358,(R Z5369 u103 103),Z1358,Z1358⟩,⟨(R Z2264 u48 48),Z6052,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3257,Z6834,Z3257,Z3257⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4461 u32 32) u96 96),Z7455,(R u15 Z715 15)⟩,⟨Z1499,(R Z5532 u103 103),Z1499,Z1499⟩,⟨(R Z2583 u52 52),Z6234,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3527,Z6948,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3738,Z7087,(R u4 Z156 4)⟩,⟨(R u53 Z1039 53),(R (R Z5075 u32 32) u96 96),(R Z7719 u110 110),(R u53 Z1039 53)⟩,⟨(R u117 Z1907 117),Z5668,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u64 Z2879 64),Z6510,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4137 u32 32) u96 96),Z7227,(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5243 u32 32) u87 87) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z5832,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3026 121),Z6728,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4328 u103 103),Z7356,(R u68 Z580 68)⟩,⟨Z1387,(R Z5407 u114 114),Z1387,Z1387⟩,⟨Z2321,(R Z6085 u110 110),Z2321,Z2321⟩,⟨Z3319,(R Z6878 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4494,Z7492,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1553,Z5586,Z1553,Z1553⟩,⟨(R u116 (R (R Z2716 u100 100) u114 114) 116),Z6310,(R u116 (R (R Z2716 u100 100) u114 114) 116),(R u116 (R (R Z2716 u100 100) u114 114) 116)⟩,⟨Z3570,Z6975,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3791,Z7122,(R u1 Z180 1)⟩,⟨Z1101,(R (R Z5119 u32 32) u96 96),Z7751,Z1101⟩,⟨Z1948,(R Z5714 u103 103),Z1948,Z1948⟩,⟨(R u57 Z2927 57),Z6552,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4182,Z7249,(R u1 Z396 1)⟩,⟨Z1299,(R (R Z5283 u87 87) u107 107),Z1299,Z1299⟩,⟨Z2159,Z5931,Z2159,Z2159⟩,⟨Z3094,(R Z6760 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z632 78),Z4416,Z7389,(R u78 Z632 78)⟩,⟨(R Z1420 u32 32),(R (R Z5438 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2412,Z6133,Z2412,Z2412⟩,⟨Z3375,Z6905,Z3375,Z3375⟩⟩,⟨⟨Z887,(R Z4552 u103 103),(R Z7553 u110 110),Z887⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z5604 u32 32) u96 96) u103 103),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u117 Z2739 117),Z6354,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3596,Z7001,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38666 ok38666)
