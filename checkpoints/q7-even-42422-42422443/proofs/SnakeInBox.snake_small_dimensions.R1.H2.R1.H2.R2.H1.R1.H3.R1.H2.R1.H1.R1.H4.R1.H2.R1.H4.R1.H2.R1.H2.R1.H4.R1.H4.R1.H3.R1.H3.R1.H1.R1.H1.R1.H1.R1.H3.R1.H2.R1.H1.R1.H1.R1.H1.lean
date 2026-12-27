import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25326 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113258758275150) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 119853210615884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827885064449117683724) (lf 91268994875406) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114783959) (lf 118759067680816) (lf 17114783959) (lf 17114783959))) (node (node (lf 1155085) (lf 126455380754476) (lf 1155085) (lf 1155085)) (node (lf 34637904994347) (lf 124805307432980) (lf 34637904994347) (lf 34637904994347)) (node (lf 118211661586583) (lf 140749836845076) (lf 118211661586583) (lf 118211661586583)) (lf 3277077)) (node (node (lf 963853893275631750) (lf 963869282746941492) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 1022431477239513148) (lf 31339772698647) (lf 31339772698647)) (node (lf 128108474179749) (lf 6936696432321592819738) (lf 128108474179749) (lf 128108474179749)) (lf 3473755)) (node (node (lf 34636831121431) (lf 9298140900131284402234) (lf 34636831121431) (lf 34636831121431)) (node (lf 139650796044462) (lf 6493992581253686394892) (lf 139650796044462) (lf 139650796044462)) (node (lf 7315497005) (lf 1153024869437767712) (lf 7315497005) (lf 7315497005)) (lf 86870479208478))) (node (node (node (lf 1335443) (lf 126451891093509) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 9371909873022863589454) (lf 11879653541) (lf 11879653541)) (node (lf 1071971074416656526) (lf 120955809267726) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056379) (lf 1153042463234687032) (lf 2056379) (lf 2056379))) (node (node (lf 113811198697611) (lf 95663954509870) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 1044959918186889238) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384921) (lf 140751447654420) (lf 14564384921) (lf 14564384921)) (lf 3457325)) (node (node (lf 12416458905) (lf 102262634922038) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 1044959922884509788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1908841) (lf 6936804518712649908250) (lf 1908841) (lf 1908841)) (lf 3457383)) (node (node (lf 105014031999119) (lf 17046683724) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 103363488743436) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 8560280130087163756576) (lf 16040911023) (lf 16040911023)) (lf 1026916381478387758))) (node (node (node (lf 1237127) (lf 117658348077086) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 1035953265466703968) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 10334978068) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 7674737355146901635140) (lf 2089087) (lf 2089087))) (node (node (lf 5436088337) (lf 95665028431918) (lf 5436088337) (lf 5436088337)) (node (lf 797232803100295312) (lf 1022421579755667488) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1810525) (lf 7674566193072293806102) (lf 1810525) (lf 1810525)) (lf 3359035)) (node (node (lf 981871590588432522) (lf 113256140750902) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4094124085) (lf 846753699786293260) (lf 4094124085) (lf 4094124085)) (node (lf 893003) (lf 118757591285786) (lf 893003) (lf 893003)) (lf 3473779)) (node (node (lf 1335331) (lf 14630518874) (lf 1335331) (lf 1335331)) (node (lf 7047028807) (lf 693632409685622798) (lf 7047028807) (lf 7047028807)) (node (lf 974899) (lf 17181212708) (lf 974899) (lf 974899)) (lf 102263507845178))) (node (node (node (lf 1646745) (lf 783720900679024684) (lf 1646745) (lf 1646745)) (node (lf 103915460059277) (lf 1022405085738827788) (lf 103915460059277) (lf 103915460059277)) (node (lf 14497235140) (lf 936838887815544852) (lf 14497235140) (lf 14497235140)) (node (lf 2105598) (lf 127557308317776) (lf 2105598) (lf 2105598))) (node (node (lf 10403111059) (lf 12080218164) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 1022418281623388198) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287299617) (lf 8117423158830949711894) (lf 53332287299617) (lf 53332287299617)) (lf 3457357)) (node (node (lf 4093911061) (lf 12483035194) (lf 4093911061) (lf 4093911061)) (node (lf 1564735) (lf 8117261023746805940236) (lf 1564735) (lf 1564735)) (node (lf 1958059) (lf 7674638256163890004000) (lf 1958059) (lf 1958059)) (lf 3506557)) (node (node (lf 99517413531813) (lf 138553766936676) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 6493947546356924235790) (lf 1663051) (lf 1663051)) (node (lf 8121131061) (lf 17181229094) (lf 8121131061) (lf 8121131061)) (lf 1089648)))) (node (node (node (node (lf 548875) (lf 117656670634070) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 7516979276) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 96766553096206) (lf 44535523106831) (lf 44535523106831)) (node (lf 13872496543863466164312) (lf 7674692312553558081592) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 94567463469188) (lf 139649520484396) (lf 94567463469188) (lf 94567463469188)) (node (lf 34637904994319) (lf 124806918242324) (lf 34637904994319) (lf 34637904994319)) (node (lf 1108004270019068054) (lf 12616957972) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293463)) (node (node (lf 2214797335) (lf 1135006070466150452) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855638) (lf 140752723673156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1062975421309026468) (lf 7969714100451206758426) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375457)) (node (node (lf 34636696870927) (lf 1144016568389992506) (lf 34636696870927) (lf 34636696870927)) (node (lf 4765294659) (lf 6936768482219049484300) (lf 4765294659) (lf 4765294659)) (node (lf 7584211047) (lf 1153025968949411872) (lf 7584211047) (lf 7584211047)) (lf 94566926090284))) (node (node (node (lf 106501) (lf 94568603549726) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 113257214640206) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 1153049057485979662) (lf 53331750412365) (lf 53331750412365)) (node (lf 14020088513050675347516) (lf 114361826410556) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7600842263877932630150) (lf 113261375242286) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 1022425977399590938) (lf 1450033) (lf 1450033)) (node (lf 12765696388745191374874) (lf 140752253059092) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3522863)) (node (node (lf 3959676955) (lf 14630469686) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124557991190806554) (lf 2097379) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 62129454243913) (lf 7969840201240773361690) (lf 62129454243913) (lf 62129454243913)) (lf 3457387)) (node (node (lf 855771900802154638) (lf 126457662455886) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118211393151171) (lf 104463000387596) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129856913457) (lf 1153049058693939232) (lf 62129856913457) (lf 62129856913457)) (lf 98964972961844))) (node (node (node (lf 1187975) (lf 126454441230366) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 1135033558256894048) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 828750296124751892) (lf 1728707) (lf 1728707)) (node (lf 1720444884832075838) (lf 1153035866970128452) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11879456911) (lf 963865985285799982) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 1022435873407041568) (lf 1466419) (lf 1466419)) (node (lf 68725718605901) (lf 1153009475603660822) (lf 68725718605901) (lf 68725718605901)) (lf 3506491)) (node (node (lf 8043618172539877081226) (lf 119854821228598) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107771) (lf 990868890009632780) (lf 8389107771) (lf 8389107771)) (node (lf 909355) (lf 17181130778) (lf 909355) (lf 909355)) (lf 3375481)) (node (node (lf 12013838499) (lf 14630715482) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 936826793187508238) (lf 7047094345) (lf 7047094345)) (node (lf 111830139851395718072385586) (lf 8560081975002093977638) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13825064967))) (node (node (node (lf 1006739467) (lf 11543167020) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 1022431474018287628) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106587207) (lf 1044926379994693652) (lf 48934106587207) (lf 48934106587207)) (node (lf 3547567) (lf 1153042465382170712) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 12080382004) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 1044959919260631078) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1585320401054597152) (lf 1153030366324899862) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457359)) (node (node (lf 6241624097) (lf 138550948364346) (lf 6241624097) (lf 6241624097)) (node (lf 34638576082975) (lf 6051252709085342334988) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663147) (lf 1153018272367902752) (lf 1663147) (lf 1663147)) (lf 3408255)) (node (node (lf 8412526037914533249156) (lf 138553901154406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893198019) (lf 84671925010446) (lf 13893198019) (lf 13893198019)) (node (lf 2023543) (lf 8560118009296671146032) (lf 2023543) (lf 2023543)) (lf 16912523388)))) (node (node (node (node (lf 1204357) (lf 8926396512) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 125352379449420) (lf 7046766629) (lf 7046766629)) (node (lf 114912858300615) (lf 103363622961166) (lf 114912858300615) (lf 114912858300615)) (node (lf 13872496542763149099064) (lf 7674701319752812838968) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 81604190059559036492267526) (lf 94565516967980) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 124809065988116) (lf 97318524510351) (lf 97318524510351)) (node (lf 53332287348809) (lf 12751192084) (lf 53332287348809) (lf 53332287348809)) (lf 3195173)) (node (node (lf 3825410069) (lf 1026919679140855860) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 15235416144) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 108203214782563297027211302) (lf 1153009475872096282) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490145)) (node (node (lf 88521357615247) (lf 14362001484) (lf 88521357615247) (lf 88521357615247)) (node (lf 13624729795) (lf 96766418878476) (lf 13624729795) (lf 13624729795)) (node (lf 8523735143) (lf 1153029267484344352) (lf 8523735143) (lf 8523735143)) (lf 94566926450732))) (node (node (node (lf 1155205) (lf 10603642910) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 1035945568885276758) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192777) (lf 936831191234035732) (lf 62128917192777) (lf 62128917192777)) (node (lf 141304224653533) (lf 8560280145480326545468) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1140973581) (lf 125356003328046) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672337) (lf 15234973722) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510733439179) (lf 6493947550754970746902) (lf 121510733439179) (lf 121510733439179)) (lf 3424565)) (node (node (lf 102815008776339) (lf 917558) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 6124958620587021942796) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108541542600) (lf 1153024869035114522) (lf 128108541542600) (lf 128108541542600)) (lf 3408241)) (node (node (lf 6509830169) (lf 139651802185806) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 114358605185036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577312605488510992432) (lf 7231916400593078714404) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 117653515976709))) (node (node (node (lf 1187973) (lf 139648580960286) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 1035953266674679908) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 936836688792256532) (lf 14430134419) (lf 14430134419)) (node (lf 9445881521099734106302) (lf 118760544075846) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14026940557) (lf 1135002771931267118) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 140752723378208) (lf 12550840499) (lf 12550840499)) (node (lf 6510321741) (lf 1153012774138593302) (lf 6510321741) (lf 6510321741)) (lf 3195205)) (node (node (lf 6241394715) (lf 138546787385398) (lf 6241394715) (lf 6241394715)) (node (lf 103916399665325) (lf 5903633720499123699724) (lf 103916399665325) (lf 103916399665325)) (node (lf 1958125) (lf 1153011675298037792) (lf 1958125) (lf 1958125)) (lf 3473785)) (node (node (lf 8338730055520019054755) (lf 15435874400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 5903633721598635327502) (lf 14564270279) (lf 14564270279)) (node (lf 2056419) (lf 7674701309857208188966) (lf 2056419) (lf 2056419)) (lf 14630469637))) (node (node (node (lf 11476770955) (lf 102266124582956) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 140752723214348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65426915254295) (lf 936845484885409812) (lf 65426915254295) (lf 65426915254295)) (node (lf 3227913) (lf 17181671516) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 12080578612) (lf 1237015) (lf 1237015)) (node (lf 846777897163571364) (lf 140752723509296) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1876195) (lf 118757322850326) (lf 1876195) (lf 1876195)) (lf 3178841)) (node (node (lf 6241624077) (lf 102262098198586) (lf 6241624077) (lf 6241624077)) (node (lf 69823216672815) (lf 7010483400919983849484) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389533805) (lf 101165807632416) (lf 8389533805) (lf 8389533805)) (lf 3539327)) (node (node (lf 56628003282983) (lf 17046683760) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698504331) (lf 7010483402019495477262) (lf 14698504331) (lf 14698504331)) (node (lf 8121147447) (lf 104465416306736) (lf 8121147447) (lf 8121147447)) (lf 17046683655)))) (node (node (node (node (lf 1335431) (lf 125353252028516) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 138546787582028) (lf 11342766245) (lf 11342766245)) (node (lf 131405532684431) (lf 1153029266276384782) (lf 131405532684431) (lf 131405532684431)) (node (lf 1007675) (lf 114361557975096) (lf 1007675) (lf 1007675))) (node (node (lf 96217938927759) (lf 1035922480349102124) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105872015) (lf 1022401787874983958) (lf 105015105872015) (lf 105015105872015)) (node (lf 66526963769369) (lf 140750776483860) (lf 66526963769369) (lf 66526963769369)) (lf 3227943)) (node (node (lf 5973155865) (lf 12482723894) (lf 5973155865) (lf 5973155865)) (node (lf 12416614552) (lf 15235481688) (lf 12416614552) (lf 12416614552)) (node (lf 131407143297191) (lf 6936768489915630878746) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)) (node (node (lf 105014166282383) (lf 15435874380) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 1153022669072302092) (lf 1613893) (lf 1613893)) (node (lf 8523735087) (lf 8560226086891635212320) (lf 8523735087) (lf 8523735087)) (lf 11678031918))) (node (node (node (lf 188423) (lf 102265185058846) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 1035947767908532314) (lf 12550774955) (lf 12550774955)) (node (lf 114912791167120) (lf 828746997589819412) (lf 114912791167120) (lf 114912791167120)) (node (lf 1153060609606910172) (lf 118760007204926) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2214731789) (lf 138550143057966) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526761) (lf 1022408385615937568) (lf 97318524526761) (lf 97318524526761)) (node (lf 1126020867820241050) (lf 1153006177068728342) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3473719)) (node (node (lf 120409073901723) (lf 6443073590) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150619963546) (lf 693631310173995020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108541313192) (lf 8117504225823265783834) (lf 128108541313192) (lf 128108541313192)) (lf 3506545)) (node (node (lf 10805821592) (lf 14362214486) (lf 10805821592) (lf 10805821592)) (node (lf 8486466157489704943750) (lf 8560280119092047478796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 958547) (lf 7674728330355460833316) (lf 958547) (lf 958547)) (lf 12483338298))) (node (node (node (lf 1253521) (lf 8486529181489698734110) (lf 1253521) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 1144039658134372452) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564352197) (lf 1044923081459761172) (lf 14564352197) (lf 14564352197)) (node (lf 17249059068) (lf 8117540284307098763344) (lf 17249059068) (lf 17249059068))) (node (node (lf 1204243) (lf 1035923579860729902) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1022431475628900388) (lf 12550824083) (lf 12550824083)) (node (lf 16913244378) (lf 101165136543766) (lf 16913244378) (lf 16913244378)) (lf 3260743)) (node (node (lf 4093861901) (lf 12482871354) (lf 4093861901) (lf 4093861901)) (node (lf 103916332548268) (lf 6789095450437302304780) (lf 103916332548268) (lf 103916332548268)) (node (lf 1941675) (lf 1153012774809681952) (lf 1941675) (lf 1941675)) (lf 3391869)) (node (node (lf 88255274378863047984037892) (lf 17046683744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 82472901722126) (lf 15638012101) (lf 15638012101)) (node (lf 1728691) (lf 8117504232420335550502) (lf 1728691) (lf 1728691)) (lf 1089632))) (node (node (node (lf 13624270987) (lf 117659287601196) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 936826794463068174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441748167) (lf 846777889042399252) (lf 119311441748167) (lf 119311441748167)) (lf 3244303)) (node (node (lf 118208171548823) (lf 98962489573428) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366442524836) (lf 1022435875017654328) (lf 103366442524836) (lf 103366442524836)) (node (lf 1876069) (lf 17181098006) (lf 1876069) (lf 1876069)) (lf 3342681)) (node (node (lf 18144022454295) (lf 927843785336537146) (lf 18144022454295) (lf 18144022454295)) (node (lf 140200551866543) (lf 8117288045344570212364) (lf 140200551866543) (lf 140200551866543)) (node (lf 7315693645) (lf 7969840204539308245024) (lf 7315693645) (lf 7315693645)) (lf 10604290078)) (node (node (lf 783718705347707014) (lf 963883575726948428) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388872717) (lf 8560009904213916385294) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 8117504237917893689392) (lf 7986798679) (lf 7986798679)) (lf 138547391594572))))) (node (node (node (node (node (lf 90119) (lf 981902375437156438) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 119854284357708) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 8560036925811680657422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781975) (lf 120958090969136) (lf 16577781975) (lf 16577781975))) (node (node (lf 5167751181) (lf 11543642156) (lf 5167751181) (lf 5167751181)) (node (lf 26941189349391) (lf 124805575901204) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804116066455) (lf 882808885621522452) (lf 135804116066455) (lf 135804116066455)) (lf 3162391)) (node (node (lf 963857191877664902) (lf 981883681256456244) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638307680279) (lf 15235252284) (lf 34638307680279) (lf 34638307680279)) (node (lf 1062977070778040516) (lf 7010483408616565243930) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490139)) (node (node (lf 34636831121423) (lf 1026922976333529146) (lf 34636831121423) (lf 34636831121423)) (node (lf 139650796044446) (lf 6936714439023520940044) (lf 139650796044446) (lf 139650796044446)) (node (lf 16980484325) (lf 8117423164328507850784) (lf 16980484325) (lf 16980484325)) (lf 86870479274014))) (node (node (node (lf 1597587) (lf 126452763656294) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 981897974907617358) (lf 12416524453) (lf 12416524453)) (node (lf 1071971074416623758) (lf 1153042460416114702) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2072701) (lf 17181376568) (lf 2072701) (lf 2072701))) (node (node (lf 113811198828687) (lf 102266258800686) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 1022405086678351898) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311374549144) (lf 14496235540) (lf 119311374549144) (lf 119311374549144)) (lf 3522861)) (node (node (lf 14563942553) (lf 622646) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 140754334482524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454243941) (lf 8117396139432208695322) (lf 62129454243941) (lf 62129454243941)) (lf 3539303)) (node (node (lf 720663361889681550) (lf 117661569302606) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 56630687948871) (lf 8560136003903971360780) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718415) (lf 1153042461624074272) (lf 17114718415) (lf 17114718415)) (lf 95666438078510))) (node (node (node (lf 1368199) (lf 119857371365406) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 125351842578528) (lf 12550758563) (lf 12550758563)) (node (lf 6107619411) (lf 1044919782924828692) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884832141422) (lf 8560181070686570725444) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5436219409) (lf 927837187193028654) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 1022424878290599968) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332555817037) (lf 8117288050842128351254) (lf 53332555817037) (lf 53332555817037)) (lf 3391803)) (node (node (lf 981886983952621714) (lf 113257751363638) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860085) (lf 855760899175251980) (lf 68723570860085) (lf 68723570860085)) (node (lf 892971) (lf 120956614574106) (lf 892971) (lf 892971)) (lf 3506547)) (node (node (lf 2617548835) (lf 125358956118106) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 747675606019375118) (lf 5436416069) (lf 5436416069)) (node (lf 811091) (lf 6789194543922755797030) (lf 811091) (lf 811091)) (lf 1089612))) (node (node (node (lf 1646761) (lf 98967589650476) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 1022408384273760268) (lf 103915728511141) (lf 103915728511141)) (node (lf 14765670596) (lf 792724797103849492) (lf 14765670596) (lf 14765670596)) (node (lf 2105596) (lf 17181573200) (lf 2105596) (lf 2105596))) (node (node (lf 12013723795) (lf 113261777895476) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 1022420480646676518) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585320401323098192) (lf 104463671476246) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490125)) (node (node (lf 6241394709) (lf 126456320278586) (lf 6241394709) (lf 6241394709)) (node (lf 34638576148527) (lf 84671790792716) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859787) (lf 8117360113933724549152) (lf 1859787) (lf 1859787)) (lf 3539325)) (node (node (lf 125906229502117) (lf 139653278580836) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 6936669404126758780942) (lf 5302231115) (lf 5302231115)) (node (lf 8389566565) (lf 6936804530807277813808) (lf 8389566565) (lf 8389566565)) (lf 1106032)))) (node (node (node (node (lf 286739) (lf 117656804851798) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 138546787385420) (lf 7046766631) (lf 7046766631)) (node (lf 12322920481182758551622) (lf 1153018271159943182) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13872496543863466164280) (lf 103366441533496) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 94567664820356) (lf 94564443062316) (lf 94567664820356) (lf 94567664820356)) (node (lf 34637770711055) (lf 124807186710548) (lf 34637770711055) (lf 34637770711055)) (node (lf 1108004270018969750) (lf 1044938474622779412) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3490077)) (node (node (lf 3825410071) (lf 1144013269855109172) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 15235334214) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 57731273252903) (lf 8117288053041151606810) (lf 57731273252903) (lf 57731273252903)) (lf 3408225)) (node (node (lf 34636696838159) (lf 1026922977675739194) (lf 34636696838159) (lf 34636696838159)) (node (lf 5570601027) (lf 7010555458514021908492) (lf 5570601027) (lf 5570601027)) (node (lf 8523751535) (lf 7674728328156437577760) (lf 8523751535) (lf 8523751535)) (lf 94566926254124))) (node (node (node (lf 172037) (lf 783713200205316126) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1135020364117311566) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 693636807732150292) (lf 62127843434573) (lf 62127843434573)) (node (lf 14020088513050675216444) (lf 1153035866433257532) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7600842271574581174406) (lf 117659421818926) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 62125695688749) (lf 936833391532834842) (lf 62125695688749) (lf 62125695688749)) (node (lf 12765696388745191309338) (lf 2097172) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3244337)) (node (node (lf 6107160603) (lf 786486) (lf 6107160603) (lf 6107160603)) (node (lf 105016045559987) (lf 2097403) (lf 105016045559987) (lf 105016045559987)) (node (lf 66528037642341) (lf 8117414153830718210074) (lf 66528037642341) (lf 66528037642341)) (lf 3539307)) (node (node (lf 855771350710796430) (lf 13825343566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127007486173379) (lf 1153025967607234572) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856716849) (lf 6789194542823244169252) (lf 62129856716849) (lf 62129856716849)) (lf 102263507337270))) (node (node (node (lf 1253511) (lf 10604118046) (lf 1253511) (lf 1253511)) (node (lf 24741897609229) (lf 1144040757645852768) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 846764694902669332) (lf 1728659) (lf 1728659)) (node (lf 141304358953151) (lf 1153049061109858372) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14026940559) (lf 981880382721572910) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 1022438072430329888) (lf 3691421747) (lf 3691421747)) (node (lf 6241869901) (lf 7305658333195195957270) (lf 6241869901) (lf 6241869901)) (lf 3522875)) (node (node (lf 2214813717) (lf 125351037239350) (lf 2214813717) (lf 2214813717)) (node (lf 4094074925) (lf 9395404812) (lf 4094074925) (lf 4094074925)) (node (lf 811051) (lf 1153049058291286042) (lf 811051) (lf 811051)) (lf 3408249)) (node (node (lf 11476983971) (lf 138553095848026) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 9529622542) (lf 7047159881) (lf 7047159881)) (node (lf 2023651) (lf 7674674288259443916838) (lf 2023651) (lf 2023651)) (lf 13825531982))) (node (node (node (lf 1812062219) (lf 94563100704812) (lf 1812062219) (lf 1812062219)) (node (lf 103915460010125) (lf 1022435872064864268) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106587159) (lf 828759092217905172) (lf 48934106587159) (lf 48934106587159)) (node (lf 3383707) (lf 17181638744) (lf 3383707) (lf 3383707))) (node (node (lf 945853788618670227) (lf 125356405981236) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916265447603) (lf 1022418282294476848) (lf 103916265447603) (lf 103916265447603)) (node (lf 12986944727638820388896) (lf 8117504223624242528278) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342673)) (node (node (lf 4093812749) (lf 139650460008506) (lf 4093812749) (lf 4093812749)) (node (lf 69823216705583) (lf 6493974566855176880140) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224444023323630321834) (lf 6936804522011184791584) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441023)) (node (node (lf 8412526040113556504708) (lf 139653412798566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698537163) (lf 8559982882616152113166) (lf 14698537163) (lf 14698537163)) (node (lf 8523817079) (lf 7969840213335401267248) (lf 8523817079) (lf 8523817079)) (lf 16912539772)))) (node (node (node (node (lf 1335429) (lf 138547391594592) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 1135032458745249868) (lf 3825606697) (lf 3825606697)) (node (lf 114912858300559) (lf 8117423154432903200782) (lf 114912858300559) (lf 114912858300559)) (node (lf 1024123) (lf 8117423177522647384120) (lf 1024123) (lf 1024123))) (node (node (lf 81605370651179753903570950) (lf 1135001672419639340) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 1859604) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526963769431) (lf 140750239547412) (lf 66526963769431) (lf 66526963769431)) (lf 3260709)) (node (node (lf 5972893717) (lf 1035926877858742324) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289750265880) (lf 1044959922079203408) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 131407277777095) (lf 6936714446720102334490) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 105014166282395) (lf 14630469708) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161600707) (lf 1153018271025725452) (lf 14161600707) (lf 14161600707)) (node (lf 7449927759) (lf 1153030366995988512) (lf 7449927759) (lf 7449927759)) (lf 1135001673023848492))) (node (node (node (lf 1351813) (lf 963857187447685150) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 117655261151318) (lf 3959808043) (lf 3959808043)) (node (lf 101553901350691461298454544) (lf 10066509844) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141304224653501) (lf 1153042463503122492) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214731791) (lf 126455514972206) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 1044959918455324698) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510733439131) (lf 7010456384819777716246) (lf 121510733439131) (lf 121510733439131)) (lf 3473717)) (node (node (lf 120407194820755) (lf 983094) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 6493893502061884063756) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108541542568) (lf 8117423161029972967450) (lf 128108541542568) (lf 128108541542568)) (lf 3441009)) (node (node (lf 6509830161) (lf 119861129461846) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 8560226075896518934540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577312605488510795824) (lf 8560081973902582349860) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 8926265398))) (node (node (node (lf 1253509) (lf 927828389892030494) (lf 1253509) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 9298194966416557129828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698569923) (lf 972865486348091412) (lf 14698569923) (lf 14698569923)) (node (lf 1153061709118619838) (lf 1153042464174211142) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 11879587985) (lf 1144009971320225838) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 1022408385884373028) (lf 12148170915) (lf 12148170915)) (node (lf 8389402717) (lf 7010555464011580047382) (lf 8389402717) (lf 8389402717)) (lf 3342661)) (node (node (lf 1812111373) (lf 139646433230902) (lf 1812111373) (lf 1812111373)) (node (lf 139100906021045) (lf 82472767504396) (lf 139100906021045) (lf 139100906021045)) (node (lf 1941731) (lf 6789149504627947126816) (lf 1941731) (lf 1941731)) (lf 3187075)) (node (node (lf 1351717) (lf 917600) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 6124994650483552600078) (lf 15638012103) (lf 15638012103)) (node (lf 2056371) (lf 8117423167627042734118) (lf 2056371) (lf 2056371)) (lf 14630821978))) (node (node (node (lf 13624254603) (lf 837764095133827116) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 124804099375118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104419557713788998) (lf 990888681219162132) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260681) (lf 1153049062720471132) (lf 3260681) (lf 3260681))) (node (node (lf 47832447049751) (lf 138550545711156) (lf 47832447049751) (lf 47832447049751)) (node (lf 103366442524850) (lf 1022420481854636088) (lf 103366442524850) (lf 103366442524850)) (node (lf 1892579) (lf 120956346138646) (lf 1892579) (lf 1892579)) (lf 3227993)) (node (node (lf 10478164998020239933452) (lf 1135009369000869946) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 69823216672799) (lf 7231844329804901122060) (lf 69823216672799) (lf 69823216672799)) (node (lf 7584194637) (lf 8560118000500578123808) (lf 7584194637) (lf 7584194637)) (lf 783713205641134110)) (node (node (lf 56628540203047) (lf 16912449656) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 7674566188674247294990) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800679) (lf 1153025970023153712) (lf 8523800679) (lf 8523800679)) (lf 125353251864652)))) (node (node (node (node (lf 1204363) (lf 1144039658604183652) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 1144052852273938508) (lf 11879653543) (lf 11879653543)) (node (lf 1071971074416656582) (lf 8117504219226196017166) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2072827) (lf 1153035866164822072) (lf 2072827) (lf 2072827))) (node (node (lf 113810124972175) (lf 98967723868206) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458746023) (lf 1022405086409916438) (lf 131404458746023) (lf 131404458746023)) (node (lf 12691792317210438467608) (lf 990906273405468692) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260711)) (node (node (lf 10805780631) (lf 102259682132022) (lf 10805780631) (lf 10805780631)) (node (lf 12416516248) (lf 1044959922616074328) (lf 12416516248) (lf 12416516248)) (node (lf 9076870068535266394310) (lf 8117360110635189665818) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359079)) (node (node (lf 87421577519247) (lf 917580) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953832472922519257092) (lf 7674692288364302270476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449731119) (lf 1153035864554209312) (lf 7449731119) (lf 7449731119)) (lf 11677319175))) (node (node (node (lf 319495) (lf 837756398552432670) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 119854284406874) (lf 11611234443) (lf 11611234443)) (node (lf 14027440272) (lf 846761396367736852) (lf 14027440272) (lf 14027440272)) (node (lf 1153060609606910140) (lf 1153042463637340222) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3288473613) (lf 139649654702126) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526737) (lf 1022413883174158368) (lf 97318524526737) (lf 97318524526737)) (node (lf 1126020867820175514) (lf 6493974572352735019030) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522871)) (node (node (lf 120409073868947) (lf 8053686326) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 720652908340871180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108407095464) (lf 114359544709146) (lf 128108407095464) (lf 128108407095464)) (lf 3359091)) (node (node (lf 10805821584) (lf 14362280022) (lf 10805821584) (lf 10805821584)) (node (lf 4899528773) (lf 1153042460281896972) (lf 4899528773) (lf 4899528773)) (node (lf 958515) (lf 114360215797796) (lf 958515) (lf 958515)) (lf 102263641866298))) (node (node (node (lf 1384593) (lf 1026907584512950302) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307602444) (lf 1135033558257041510) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832836805) (lf 140748226035732) (lf 14832836805) (lf 14832836805)) (node (lf 17249059068) (lf 118761215164496) (lf 17249059068) (lf 17249059068))) (node (node (lf 1543675923) (lf 12080037940) (lf 1543675923) (lf 1543675923)) (node (lf 837768498751226002) (lf 1044959919126413348) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332555800657) (lf 7674692293861860409366) (lf 53332555800657) (lf 53332555800657)) (lf 3342663)) (node (node (lf 6241345549) (lf 113262180548666) (lf 6241345549) (lf 6241345549)) (node (lf 138551150198964) (lf 6936669403027247153164) (lf 138551150198964) (lf 138551150198964)) (node (lf 1958115) (lf 6789194540624220913696) (lf 1958115) (lf 1958115)) (lf 3416479)) (node (node (lf 88255274414894044227608580) (lf 126459138850916) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564335817) (lf 1153003977508569102) (lf 14564335817) (lf 14564335817)) (node (lf 1126035161941164210) (lf 8560226090190170095654) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 786439))) (node (node (node (lf 11476885643) (lf 119858310889516) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 1022431474152505358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135804250415303) (lf 936849882931986452) (lf 135804250415303) (lf 135804250415303)) (lf 3260687)) (node (node (lf 118208171532435) (lf 98963563315252) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796967) (lf 12348842040) (lf 31339772796967) (lf 31339772796967)) (node (lf 57731139018789) (lf 1153049058022850582) (lf 57731139018789) (lf 57731139018789)) (lf 3359067)) (node (node (lf 18144022454287) (lf 963872581281824826) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551866527) (lf 87970325725196) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693613) (lf 8117414157129253093408) (lf 7315693613) (lf 7315693613)) (lf 927828393717252126)) (node (node (lf 8486285992611741450374) (lf 1026933971449659468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 1153009475066789902) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986798647) (lf 114361021104176) (lf 7986798647) (lf 7986798647)) (lf 963883579015348302))))) (node (node (node (node (node (lf 155659) (lf 1026938371845161046) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 1135026961187029068) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114897932) (lf 7674638246268285353998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528306077785) (lf 1153042462697816112) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 774698310208405636) (lf 11543707692) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994343) (lf 124805710135316) (lf 34637904994343) (lf 34637904994343)) (node (lf 1108004270019068102) (lf 936852081955274772) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227927)) (node (node (lf 963857191810515078) (lf 9298140896832749518900) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 1044959920737026108) (lf 34638307581975) (lf 34638307581975)) (node (lf 1062977070778040484) (lf 7231844337501482516506) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539291)) (node (node (lf 17044242358287) (lf 102262098362426) (lf 17044242358287) (lf 17044242358287)) (node (lf 1144019321196232862) (lf 7674584201973245181964) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15906676909) (lf 104464342564896) (lf 15906676909) (lf 15906676909)) (lf 837764097616855084))) (node (node (node (lf 1597603) (lf 138547391594608) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 1026933971449806926) (lf 15637749925) (lf 15637749925)) (node (lf 1071970524325265550) (lf 127552879132686) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727329366109) (lf 104466221613116) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6420178585566483398790) (lf 837765194645454894) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 1022418280818081818) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794139) (lf 14764703764) (lf 1794139) (lf 1794139)) (lf 3408175)) (node (node (lf 14564139161) (lf 13825065014) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 15571116136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500755045) (lf 1153022670011826202) (lf 66527500755045) (lf 66527500755045)) (lf 3359083)) (node (node (lf 855771900802187414) (lf 119860592590926) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 98530627489893313900199942) (lf 1153024868095590412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718383) (lf 127554087092256) (lf 17114718383) (lf 17114718383)) (lf 12080685108))) (node (node (node (lf 1630343) (lf 10603986974) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1144039658134208608) (lf 12550758539) (lf 12550758539)) (node (lf 1761491) (lf 140747823333396) (lf 1761491) (lf 1761491)) (node (lf 14093884496544902529086) (lf 1153030369411907652) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9731956877) (lf 927837188266770478) (lf 9731956877) (lf 9731956877)) (node (lf 97318457376912) (lf 1022425977802244128) (lf 97318457376912) (lf 97318457376912)) (node (lf 68725987057755) (lf 87970996813846) (lf 68725987057755) (lf 68725987057755)) (lf 3440955)) (node (node (lf 981886983952621706) (lf 117654187327542) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094124077) (lf 882782497342128140) (lf 4094124077) (lf 4094124077)) (node (lf 909411) (lf 8560280126788628873242) (lf 909411) (lf 909411)) (lf 3539315)) (node (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 792711602964168718) (lf 7047028805) (lf 7047028805)) (node (lf 811059) (lf 8117360117232259432486) (lf 811059) (lf 811059)) (lf 13825064965))) (node (node (node (lf 7379454317793767374980) (lf 810742497369554988) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1022418279878557708) (lf 97318390243469) (lf 97318390243469)) (node (lf 14765719748) (lf 855775192826560532) (lf 14765719748) (lf 14765719748)) (node (lf 3416479) (lf 1153049061915164752) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 117659824472116) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 1022425978204897318) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585320401323098144) (lf 1153025968278323222) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3408207)) (node (node (lf 4093911053) (lf 12483166266) (lf 4093911053) (lf 4093911053)) (node (lf 34638576148511) (lf 8559982881516640485388) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859755) (lf 96767761055776) (lf 1859755) (lf 1859755)) (lf 3359103)) (node (node (lf 6641602578041397330052) (lf 15435956326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 7010456380421731205134) (lf 6107537483) (lf 6107537483)) (node (lf 8389566517) (lf 8117396151526836600880) (lf 8389566517) (lf 8389566517)) (lf 1089656)))) (node (node (node (node (lf 548883) (lf 119855693889626) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 139646433230924) (lf 3288670245) (lf 3288670245)) (node (lf 100949364581849158054887438) (lf 101164599672846) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13872496543863466033208) (lf 8560136028093227171896) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1171471) (lf 94565516804140) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 124807857881108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108003719927611542) (lf 140750105313300) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522845)) (node (node (lf 5972893719) (lf 8486529193584326639668) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 1044959921408114758) (lf 1515577) (lf 1515577)) (node (lf 108203214782563847118798918) (lf 87971265249306) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440993)) (node (node (lf 10551816850933027094542) (lf 1144016568390123578) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 13356277955) (lf 7674638245168773726220) (lf 13356277955) (lf 13356277955)) (node (lf 7584211023) (lf 8117450185926272122912) (lf 7584211023) (lf 7584211023)) (lf 1026915281966759980))) (node (node (node (lf 303109) (lf 95668115193886) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 1144027563506401358) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 720658405899026452) (lf 62128917192783) (lf 62128917192783)) (node (lf 14020088513050138345532) (lf 118759872987196) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7600842271574514024582) (lf 119858445107246) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62125695688721) (lf 1022431474957811738) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584816600607743361050) (lf 140753058463764) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309873)) (node (node (lf 6107389979) (lf 15301640246) (lf 6107389979) (lf 6107389979)) (node (lf 105016045559963) (lf 140753059471464) (lf 105016045559963) (lf 105016045559963)) (node (lf 62129454227529) (lf 103364428267546) (lf 62129454227529) (lf 62129454227529)) (lf 3285391)) (node (node (lf 1318945) (lf 13825409102) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 1153030365653811212) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454063665) (lf 6936768495413189017636) (lf 62129454063665) (lf 62129454063665)) (lf 1089590))) (node (node (node (lf 1384583) (lf 10604183582) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 138546787516512) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 855771894291628052) (lf 14698602707) (lf 14698602707)) (node (lf 141304358887615) (lf 114362497499206) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805715085) (lf 1035923578652721198) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 15235022880) (lf 3959857203) (lf 3959857203)) (node (lf 8389369947) (lf 7674593214670058078230) (lf 8389369947) (lf 8389369947)) (lf 3350935)) (node (node (lf 2214813709) (lf 126450683084854) (lf 2214813709) (lf 2214813709)) (node (lf 8389107765) (lf 1044912086343385100) (lf 8389107765) (lf 8389107765)) (node (lf 614443) (lf 6493992592248802672672) (lf 614443) (lf 614443)) (lf 3424633)) (node (node (lf 12013854883) (lf 139652607492186) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 140747017977870) (lf 13490512069) (lf 13490512069)) (node (lf 2023635) (lf 8560118003799113007142) (lf 2023635) (lf 2023635)) (lf 14362386518))) (node (node (node (lf 9597722763) (lf 1035922479140749356) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 15234859020) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254343) (lf 846773490995822612) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178761) (lf 1153049062452035672) (lf 3178761) (lf 3178761))) (node (node (lf 3556974613) (lf 126455917625396) (lf 3556974613) (lf 3556974613)) (node (lf 103915996995749) (lf 1022420481317765168) (lf 103915996995749) (lf 103915996995749)) (node (lf 827491) (lf 114359276273686) (lf 827491) (lf 827491)) (lf 3424599)) (node (node (lf 6241296397) (lf 927843783054819386) (lf 6241296397) (lf 6241296397)) (node (lf 69823216705567) (lf 6789122472035066576908) (lf 69823216705567) (lf 69823216705567)) (node (lf 1941613) (lf 7674674284960909033504) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 8412526040113757855876) (lf 983152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893197963) (lf 1153006176531857422) (lf 13893197963) (lf 13893197963)) (node (lf 8121147495) (lf 103365904662576) (lf 8121147495) (lf 8121147495)) (lf 17046683653)))) (node (node (node (node (lf 1138823) (lf 1035953267547095140) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 126451891093580) (lf 7046832169) (lf 7046832169)) (node (lf 131405666967751) (lf 104463134605326) (lf 131405666967751) (lf 131405666967751)) (node (lf 1040507) (lf 1153025970560024632) (lf 1040507) (lf 1040507))) (node (node (lf 81605370723245044590043142) (lf 1026915280557473836) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 127558583386132) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332287348761) (lf 936856480001851412) (lf 53332287348761) (lf 53332287348761)) (lf 3309861)) (node (node (lf 3825475609) (lf 1035926878395613236) (lf 3825475609) (lf 3825475609)) (node (lf 101716906541208) (lf 140751447810128) (lf 101716906541208) (lf 101716906541208)) (node (lf 135805324288199) (lf 7010510430214329516058) (lf 135805324288199) (lf 135805324288199)) (lf 3391845)) (node (node (lf 88521357582479) (lf 786508) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161633475) (lf 6936804511016068513804) (lf 14161633475) (lf 14161633475)) (node (lf 7449927727) (lf 8117504229121800667168) (lf 7449927727) (lf 7449927727)) (lf 837765197128482862))) (node (node (node (lf 1613957) (lf 86867861487646) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 1135024762163822678) (lf 11745468587) (lf 11745468587)) (node (lf 14027440328) (lf 720660604922314772) (lf 14027440328) (lf 14027440328)) (node (lf 141304224522429) (lf 17181409340) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3288473615) (lf 11677859886) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 140752723329050) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510733373595) (lf 8117261029244364079126) (lf 121510733373595) (lf 121510733373595)) (lf 3359031)) (node (node (lf 102815008776331) (lf 16912449590) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 7010402336126691033100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1049465172316979368) (lf 104463939911706) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457393)) (node (node (lf 88521290481808) (lf 14362083414) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486466154191170060422) (lf 1153035863212032012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974965) (lf 7674674287159932289060) (lf 974965) (lf 974965)) (lf 8926396470))) (node (node (node (lf 1384581) (lf 981871586628550686) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 9371981942711529554020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569875) (lf 990879885126008852) (lf 14698569875) (lf 14698569875)) (node (lf 1153061709118554302) (lf 17181491270) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14027071633) (lf 8486529190285791756334) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 1022418281489170468) (lf 12148170899) (lf 12148170899)) (node (lf 8389369933) (lf 1153018271696814102) (lf 8389369933) (lf 8389369933)) (lf 3162439)) (node (node (lf 4093861909) (lf 1144040757645852726) (lf 4093861909) (lf 4093861909)) (node (lf 139100906021037) (lf 5903651734897633214476) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056429) (lf 7674593220167616217120) (lf 2056429) (lf 2056429)) (lf 3219847)) (node (node (lf 55528894341157) (lf 983136) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 6493929531958414721038) (lf 14027399365) (lf 14027399365)) (node (lf 1859795) (lf 104464745218086) (lf 1859795) (lf 1859795)) (lf 14630469639))) (node (node (node (lf 10403045515) (lf 11543347244) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 1022401787338113038) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419557713690646) (lf 11811553300) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3293449) (lf 17181769832) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 139650057355316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101167217918116) (lf 1022425979412856888) (lf 101167217918116) (lf 101167217918116)) (node (lf 1859779) (lf 1153042460952985622) (lf 1859779) (lf 1859779)) (lf 3277145)) (node (node (lf 10478164998019837231116) (lf 7896134307331279798330) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 69823216607263) (lf 7674566187574735667212) (lf 69823216607263) (lf 69823216607263)) (node (lf 7584194605) (lf 1153022670414479392) (lf 7584194605) (lf 7584194605)) (lf 86870478733342)) (node (node (lf 88858040197222780681601030) (lf 17046683768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 8117288046444081840142) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 1153029268558086192) (lf 8523800663) (lf 8523800663)) (lf 8926396492)))) (node (node (node (node (lf 1335435) (lf 1144039658738401380) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 963883577471844430) (lf 12416524455) (lf 12416524455)) (node (lf 936862535504150670) (lf 1153035863346249742) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2089211) (lf 118759604551736) (lf 2089211) (lf 2089211))) (node (node (lf 113811198713999) (lf 810743597954924590) (lf 113811198713999) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 1022418280549646358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12691900407449987383320) (lf 13959299092) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3309863)) (node (node (lf 12416393367) (lf 981886979388424246) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 140752723837016) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076870068535266394278) (lf 96767358402586) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408231)) (node (node (lf 105014032031895) (lf 983116) (lf 105014032031895) (lf 105014032031895)) (node (lf 15369543875) (lf 7969840193544191967244) (lf 15369543875) (lf 15369543875)) (node (lf 17114718439) (lf 118757993938976) (lf 17114718439) (lf 17114718439)) (lf 95666437718062))) (node (node (node (lf 581639) (lf 10603823134) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1135026961187078234) (lf 11745452195) (lf 11745452195)) (node (lf 114912791167120) (lf 936833390257324052) (lf 114912791167120) (lf 114912791167120)) (node (lf 1153060609606779068) (lf 17181425726) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5435957261) (lf 927837185985052718) (lf 5435957261) (lf 5435957261)) (node (lf 797232803100295312) (lf 1022418281220735008) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9224362949183415074970) (lf 6789122477532624715798) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277113)) (node (node (lf 120409073868939) (lf 138546787221558) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 792710503452540940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 909421) (lf 8560226083593100328986) (lf 909421) (lf 909421)) (lf 3391859)) (node (node (lf 88521290481808) (lf 138552827412566) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416071) (lf 17181016076) (lf 5436416071) (lf 5436416071)) (node (lf 974947) (lf 1153035864822644772) (lf 974947) (lf 974947)) (lf 1026922978548154426))) (node (node (node (lf 1646737) (lf 1035914783767707678) (lf 1646737) (lf 1646737)) (node (lf 103915728511147) (lf 1144040757646000230) (lf 103915728511147) (lf 103915728511147)) (node (lf 120960776290500) (lf 792723697592205332) (lf 120960776290500) (lf 120960776290500)) (node (lf 17249059068) (lf 120960238452816) (lf 17249059068) (lf 17249059068))) (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 140752723410980) (lf 1482805) (lf 1482805)) (node (lf 53332555800609) (lf 103364159832086) (lf 53332555800609) (lf 53332555800609)) (lf 3375437)) (node (node (lf 6241624091) (lf 117660227125306) (lf 6241624091) (lf 6241624091)) (node (lf 138551150198956) (lf 7674539165976971395084) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056431) (lf 6936768493214165762080) (lf 2056431) (lf 2056431)) (lf 3441021)) (node (node (lf 99517413499043) (lf 15301738596) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 5903651735997144842254) (lf 15638077641) (lf 15638077641)) (node (lf 8389599349) (lf 1153040263003439142) (lf 8389599349) (lf 8389599349)) (lf 15301910628))) (node (node (node (lf 13624369291) (lf 11543511084) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 1022435872199081998) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 990893079265738772) (lf 119311441649815) (lf 119311441649815)) (lf 3293455)) (node (node (lf 711652314142883974) (lf 927840485727911988) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638441930791) (lf 1044959920468590648) (lf 34638441930791) (lf 34638441930791)) (node (lf 107598678076773038304280644) (lf 6493974574551758274586) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391835)) (node (node (lf 34636831121435) (lf 963872582355566650) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551768223) (lf 8560009903114404757516) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389501005) (lf 103364830920736) (lf 8389501005) (lf 8389501005)) (lf 981871589245796382)) (node (node (lf 1035920284480454790) (lf 113257751363660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132458639373) (lf 7674593210272011567118) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986667575) (lf 1153035865627951152) (lf 7986667575) (lf 7986667575)) (lf 113258758144078))))) (node (node (node (node (node (lf 286731) (lf 1035945571099918422) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 125351037239372) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 8117360104038119899150) (lf 1695823) (lf 1695823)) (node (lf 66527500640313) (lf 17181311024) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 79174300680324) (lf 138550008840236) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941189316623) (lf 124806381305876) (lf 26941189316623) (lf 26941189316623)) (node (lf 972895731106496662) (lf 990895278289027092) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277079)) (node (node (lf 1677910037) (lf 98963563479092) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 15235317828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1044961022799544484) (lf 7674566195271317061658) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3318163)) (node (node (lf 34636696870935) (lf 1135009369001033786) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650795946142) (lf 7010510422517748121612) (lf 139650795946142) (lf 139650795946142)) (node (lf 16980484269) (lf 8560145022098342395936) (lf 16980484269) (lf 16980484269)) (lf 11543814188))) (node (node (node (lf 7158066364012550996100) (lf 774706000950558750) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1035941170838765646) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 17181032462) (lf 1712209) (lf 1712209)) (node (lf 14020088513050675347548) (lf 108864268189756) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7600770206283894702214) (lf 11677564974) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 1022420479841370138) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696388745191374922) (lf 1044956066809085972) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3457327)) (node (node (lf 1269787) (lf 14362001462) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 2097251) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66528037642343) (lf 7674692296060883664922) (lf 66528037642343) (lf 66528037642343)) (lf 3391851)) (node (node (lf 855771900802187406) (lf 13825212494) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 118211393167559) (lf 8117423153333391573004) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040714415) (lf 17181179936) (lf 16040714415) (lf 16040714415)) (lf 98964972601396))) (node (node (node (lf 79791760605869320014184452) (lf 125354929586206) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 126451354222688) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794259) (lf 792721498568917012) (lf 1794259) (lf 1794259)) (node (lf 1720444884832141374) (lf 8560226106682844512324) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805715087) (lf 963865984212058158) (lf 10805715087) (lf 10805715087)) (node (lf 97318323159184) (lf 1022431475360464928) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510321755) (lf 8560009908611962896406) (lf 6510321755) (lf 6510321755)) (lf 3473723)) (node (node (lf 981886983751221386) (lf 119853210615862) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860077) (lf 936825693675880460) (lf 68723570860077) (lf 68723570860077)) (node (lf 909387) (lf 1153042461221421082) (lf 909387) (lf 909387)) (lf 3252619)) (node (node (lf 11476967587) (lf 14630649946) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 855761998686879758) (lf 5973352521) (lf 5973352521)) (node (lf 679987) (lf 96768163708966) (lf 679987) (lf 679987)) (lf 13825515598))) (node (node (node (lf 1138699) (lf 837764092583657516) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 1022420478901846028) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 936839987327189012) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 120960775323736) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 119858847760436) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 936839988602601510) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1585320401323032608) (lf 108861718052886) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3440975)) (node (node (lf 6241394701) (lf 12483231802) (lf 6241394701) (lf 6241394701)) (node (lf 69823216705591) (lf 1153006176397639692) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 8560081971703559094304) (lf 2056395) (lf 2056395)) (lf 3383707)) (node (node (lf 8412490009117514285188) (lf 15436021862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107553867) (lf 8117261024846317568014) (lf 6107553867) (lf 6107553867)) (node (lf 7852564533) (lf 101166881374256) (lf 7852564533) (lf 7852564533)) (lf 983047)))) (node (node (node (node (lf 1138821) (lf 125353251864672) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 1035953265466703948) (lf 3825541157) (lf 3825541157)) (node (lf 12322920480632667160590) (lf 7674692289463813898254) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13872496543862660726840) (lf 1153024871048380472) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 43433863667727) (lf 927836087681400876) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 124808529051668) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777753) (lf 990896377800671252) (lf 1777753) (lf 1777753)) (lf 3359007)) (node (node (lf 2214797333) (lf 1026919678603984948) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136309) (lf 1022435876628267088) (lf 66524279136309) (lf 66524279136309)) (node (lf 108203214782563847118798886) (lf 8560009910810986151962) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473761)) (node (node (lf 88521357615255) (lf 13825065036) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624713411) (lf 8117360102938608271372) (lf 13624713411) (lf 13624713411)) (node (lf 7584210991) (lf 8560172043696106668064) (lf 7584210991) (lf 7584210991)) (lf 94566926385196))) (node (node (node (lf 565253) (lf 98966650126366) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 981902372954128470) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192781) (lf 828744798566531092) (lf 62128917192781) (lf 62128917192781)) (node (lf 114852565098911132447113276) (lf 120958896275516) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1187857) (lf 11677728814) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 1022435873004388378) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765696388194831515674) (lf 5903651740395191353366) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391797)) (node (node (lf 50031738740763) (lf 15435874358) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 639588114242846732) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642313) (lf 8560136011600552755226) (lf 66528037642313) (lf 66528037642313)) (lf 3375473)) (node (node (lf 6509830175) (lf 138552290541646) (lf 6509830175) (lf 6509830175)) (node (lf 127008023109831) (lf 8117504218126684389388) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577312605488510992464) (lf 7010555471708161441828) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 113258757996598))) (node (node (node (lf 1646727) (lf 138549069316126) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 1144052852273938528) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 882793492458504212) (lf 14430134467) (lf 14430134467)) (node (lf 1153061709118619886) (lf 8560226107782356140102) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 11879456909) (lf 95665028595758) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1044959918857977888) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057741) (lf 8560036930209727168534) (lf 68725987057741) (lf 68725987057741)) (lf 3547567)) (node (node (lf 4093911067) (lf 7516979254) (lf 4093911067) (lf 4093911067)) (node (lf 8389107757) (lf 140746883760140) (lf 8389107757) (lf 8389107757)) (node (lf 109412288176133264657432618) (lf 8560027928508030550048) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251)) (node (node (lf 12013887651) (lf 15301640288) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 5682272792713718054926) (lf 14027399367) (lf 14027399367)) (node (lf 2023603) (lf 7674692302657953431590) (lf 2023603) (lf 2023603)) (lf 14362402902))) (node (node (node (lf 10403029131) (lf 94565516623916) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884109) (lf 1044959917515800588) (lf 130304812884109) (lf 130304812884109)) (node (lf 48934106488855) (lf 855780690384781332) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 127558113624156) (lf 3211529) (lf 3211529))) (node (node (lf 10182836929063844724740) (lf 12080513076) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 1044959919931719728) (lf 103916265447589) (lf 103916265447589)) (node (lf 843875) (lf 1153035863883120662) (lf 843875) (lf 843875)) (lf 3473751)) (node (node (lf 6241624085) (lf 102261024456762) (lf 6241624085) (lf 6241624085)) (node (lf 34638307647519) (lf 6936696424625011425292) (lf 34638307647519) (lf 34638307647519)) (node (lf 7584194661) (lf 8117396142730743578656) (lf 7584194661) (lf 7584194661)) (lf 3506559)) (node (node (lf 1368103) (lf 16912449648) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 6493974567954688507918) (lf 14698504387) (lf 14698504387)) (node (lf 8121147479) (lf 8117423173124600873008) (lf 8121147479) (lf 8121147479)) (lf 17046741118)))) (node (node (node (node (lf 1204359) (lf 125352379449349) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 139646433361996) (lf 7046897705) (lf 7046897705)) (node (lf 113813078204559) (lf 1153025967741452302) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007707) (lf 8117504242315940200504) (lf 1007707) (lf 1007707))) (node (node (lf 96216999387275) (lf 1035922479812231212) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155279) (lf 17181728788) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526963769417) (lf 140750642249748) (lf 66526963769417) (lf 66526963769417)) (lf 3162407)) (node (node (lf 5972959257) (lf 98964100481076) (lf 5972959257) (lf 5972959257)) (node (lf 12416614568) (lf 140752723771472) (lf 12416614568) (lf 12416614568)) (node (lf 128108608413863) (lf 8560036932408750424090) (lf 128108608413863) (lf 128108608413863)) (lf 3424613)) (node (node (lf 105014166282391) (lf 15301640268) (lf 105014166282391) (lf 105014166282391)) (node (lf 8338874188302428700867) (lf 8117396131735627300876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735119) (lf 114359947362336) (lf 8523735119) (lf 8523735119)) (lf 11677319173))) (node (node (node (lf 122887) (lf 86869472100382) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 1144031961552912470) (lf 11611234467) (lf 11611234467)) (node (lf 114912791167120) (lf 792718200033984532) (lf 114912791167120) (lf 114912791167120)) (node (lf 139104127525053) (lf 114361960628286) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5435957263) (lf 11677925422) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 1022407286104293408) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1126020867820241098) (lf 84672461881366) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3424567)) (node (node (lf 120407194820747) (lf 17046683702) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150620029082) (lf 78074720927756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1049465172316979368) (lf 8560181047596826542106) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3482023)) (node (node (lf 88521290481808) (lf 126458199326806) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486466157489772093574) (lf 120955675049996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 958563) (lf 7674692301558441803812) (lf 958563) (lf 958563)) (lf 8926462006))) (node (node (node (lf 1646725) (lf 1144001175227203614) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 1135032458745413732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832836819) (lf 10737680404) (lf 14832836819) (lf 14832836819)) (node (lf 1148555360443678910) (lf 1153049061244076102) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14027202705) (lf 1026916380605972526) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1022420480512458788) (lf 12550824099) (lf 12550824099)) (node (lf 16980353243) (lf 7674674279463350894614) (lf 16980353243) (lf 16980353243)) (lf 3211591)) (node (node (lf 6241345557) (lf 138546787582006) (lf 6241345557) (lf 6241345557)) (node (lf 139100905971885) (lf 6493947545257412608012) (lf 139100905971885) (lf 139100905971885)) (node (lf 1941707) (lf 8560036935707285307424) (lf 1941707) (lf 1941707)) (lf 3375485)) (node (node (lf 88253503491431971867082756) (lf 16912449632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 7010438366023221690382) (lf 14564270277) (lf 14564270277)) (node (lf 1859763) (lf 1153025969352065062) (lf 1859763) (lf 1859763)) (lf 786437))) (node (node (node (lf 11476787339) (lf 113261241024556) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 1022405085873045518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104419007622332438) (lf 140749299908628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326217)) (node (node (lf 84023517438318590189256710) (lf 927840484519936052) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366241173668) (lf 1022431476971077688) (lf 103366241173668) (lf 103366241173668)) (node (lf 1859747) (lf 127553416003606) (lf 1859747) (lf 1859747)) (lf 3293529)) (node (node (lf 1302559) (lf 927843784262795322) (lf 1302559) (lf 1302559)) (node (lf 105015911243935) (lf 7969714092754625363980) (lf 105015911243935) (lf 105015911243935)) (node (lf 8389501029) (lf 7674692299359418548256) (lf 8389501029) (lf 8389501029)) (lf 837756401169678366)) (node (node (lf 88859811084653856798556166) (lf 139654889193596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140421) (lf 87970459942926) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523800631) (lf 1153030368069730352) (lf 8523800631) (lf 8523800631)) (lf 8926462028)))) (node (node (node (node (lf 1597579) (lf 126451354222597) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 9298122896727891165262) (lf 15637749927) (lf 15637749927)) (node (lf 8781587041621250719886) (lf 118756785979406) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056411) (lf 8560280143281303289912) (lf 2056411) (lf 2056411))) (node (node (lf 113810124955787) (lf 11677384750) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651750) (lf 15234940950) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384969) (lf 1044949469739221012) (lf 14564384969) (lf 14564384969)) (lf 3375405)) (node (node (lf 14563877015) (lf 102261024309302) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 15235514460) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 1153018271965249562) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424615)) (node (node (lf 105014032031887) (lf 16912449612) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026930679425286276) (lf 8117414146134136815628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911055) (lf 120957017227296) (lf 16040911055) (lf 16040911055)) (lf 95666437881902))) (node (node (node (lf 1171591) (lf 113260301500446) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 1026940569324912730) (lf 12550791339) (lf 12550791339)) (node (lf 14027391120) (lf 990876586591076372) (lf 14027391120) (lf 14027391120)) (node (lf 1139548160517701820) (lf 1153049060707205182) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3288604689) (lf 95663954690094) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409704) (lf 1022420480244023328) (lf 97318457409704) (lf 97318457409704)) (node (lf 1126020317460381850) (lf 7010483406417541988374) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3309881)) (node (node (lf 837756402512576650) (lf 963883575726948406) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1548349) (lf 828739301008375820) (lf 1548349) (lf 1548349)) (node (lf 893027) (lf 1153035864151556122) (lf 893027) (lf 893027)) (lf 3424627)) (node (node (lf 10805772432) (lf 139652339056726) (lf 10805772432) (lf 10805772432)) (node (lf 5973286983) (lf 1153049057351761932) (lf 5973286983) (lf 5973286983)) (node (lf 974931) (lf 1153042461892509732) (lf 974931) (lf 974931)) (lf 102263507779642))) (node (node (node (lf 1384601) (lf 95669054717996) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 124803965157388) (lf 95119232770189) (lf 95119232770189)) (node (lf 14765719762) (lf 846766893925957652) (lf 14765719762) (lf 14765719762)) (node (lf 17249059068) (lf 1153042464845299792) (lf 17249059068) (lf 17249059068))) (node (node (lf 1812127763) (lf 837768493180338228) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 1022413883576811558) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555735073) (lf 7674701301061115166742) (lf 53332555735073) (lf 53332555735073)) (lf 3391821)) (node (node (lf 2214764557) (lf 119859250413626) (lf 2214764557) (lf 2214764557)) (node (lf 138551150149804) (lf 7969687071156861091852) (lf 138551150149804) (lf 138551150149804)) (node (lf 1958091) (lf 7010555469509138186272) (lf 1958091) (lf 1958091)) (lf 3473789)) (node (node (lf 125906229436579) (lf 15301804132) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143177) (lf 6125012664882062114830) (lf 15638143177) (lf 15638143177)) (node (lf 8121131109) (lf 1153042462026727462) (lf 8121131109) (lf 8121131109)) (lf 15436128358))) (node (node (node (lf 7453250302387237781643) (lf 125355869110316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 124804904730644) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415255) (lf 1044936275599491092) (lf 135804250415255) (lf 135804250415255)) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 927840486801653812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930775) (lf 140752723574840) (lf 34638441930775) (lf 34638441930775)) (node (lf 107598678076773038304280612) (lf 6789122479731647971354) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440987)) (node (node (lf 18144022421519) (lf 981886979791339578) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015844126878) (lf 1153009474932572172) (lf 105015844126878) (lf 105015844126878)) (node (lf 8389500973) (lf 8560136014899087638560) (lf 8389500973) (lf 8389500973)) (lf 1035914784774340638)) (node (node (lf 1035923583082487942) (lf 117655261069388) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114947140) (lf 8117315068041846112270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114783975) (lf 8117540266714912718896) (lf 17114783975) (lf 17114783975)) (lf 1026933971449659397))))))
set_option maxRecDepth 524288 in
private def p25326 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba639b86e89f2b34145b781531a0134160a5815f16b5313e0188035189e2dcc0a98d049e933d24360447988f2176a7c9c2db0bb51c6630c823306c60c82359c2e70e321cdc3594f918d4e1b1a38fc20515d11bee37d87670e12138a373c71f0e9e1b9a7c7c7370e313ca62628f28870b1874310829707093e3641c8373123119c63a38671008d19be023866f03ad0a4e14981fa9f1711f40d446838ea61a0a39ec3a313311aae3ad873d0b910ad602386710e8e1aac15a467d8d5a1c1c33e4f8981b603da7c3c11f01f93e161da84248d6f1d3c35b4f838bce1cfe3a7873f0b911abe3ad86ae8de71d1c379481d8e421b1a348c12301a60192337c6910cdd1bd606a81be8ce7011c33986f49037206c40e80649f03032c0324145824a01920a1c1450036050a7bfc3251eea12ba7bec44d07260ec27bdc4d3035e139a7bcc393071a11727bbc0d5037a018421e4f278c3a16947934f758d961b3c3824f738c3a17fc2ce86509ee318641b387109d5f139c75786fa9ebb17f47ae4f6f8c3e135c31c4f0781a606f2376c74f0dd939e62238e788e4b153c2d78f070e493aee30c812d09963aea779c6cf0d951c8639b87208ecb18641b38ef28c8b1d9436086150c8a17041904f6d9d661d5a7b5c443094d3da606b843f1ecf018c1634f659e1e15aa7b1c75b0e153be62778ef89ec309445c54f5f8be616443214f5d81e60c2a7adc3a30a193d66268858101063ab273fc227063939f63108e7d067639fc16b82d91e3d3d5e33980469cfb18842b48243048a39f27aac2250a711afe38386be9ea718841bc86548cd719ac34f4f519dea190a7a7c58b0c851ca6394854e9e9b020c5de4f4b8c02193a78dc6210bb20b5c16c8f1b097d199633287589deb133430b87650ed219ac33287570dfa3bd42a0862c9e9319ac3ab86289e8f08fc2b54f458c4208fc1bc85a50cae173c19e4f43814610827a0c5d908bd3cfe310823f06f2169419a85cf0cad3cf63b386fa8c9318543244f3b8c42091409e833a8e2317dc32346678cce1c4279cc0e102813cde07081049e6b162c2fb86429e5315fc79486429e6711242258026858718841bd8656857f0b0c02d82be8917188409c8e84890f122c2e684869e63166430a85f706e21912797c3ed07d2009a796c6150c4e1aa430a85f30b221912288c4ef0a213cae279859f075e180c28f4f298d5218b2793c3790ca13c9627984f703f51b762018eed0dba170c393c66b0e4a153a352c54f051a1c9c3ad86a48e07199c3814ea18eae19ac37d87651d413c8e1f385970c2a16d42dc86430876129a790c75b0df93c7e1f88f1a9e3b01f409d8f1b87de009a21dc43b0df93c6601181409e2f176c03e839501d2009a78ac3550b0e09ca789c5230a1d3c462df86429e1f13d427b80269e1b17d432146e18e6e1b82785c5b10eb21d6c3984f099d021cba783c7670e5d3c161f286150ed2199437e87650cd61d5c26486270b72129a781c6150c89324e27885830a092eae6c48c9302be2eaa780c1cd04013bfe051823f06ee0a8a77ec23f05451aa677487648cd319a43544efb8e9e1c7a18cc3190a9d3be61d185109def153c38087370e513bd630b84cd094e16e43154ef3859e0c82778c233059e0ca2321c6150c853bbe21385ae9ddb129c20186fb0ece1b72775c6fb1dd31d9c3ab46a78e6e1a9a773c1f90b4207f235ec04303f2168475f43138626011c35e86738e5a19ca772c38d07653b8e06981be810b00c413380849dc3113425c4edf85a20cd276ec3cf082a10e276dc5cf0bb212126b3cedb1ab6085c6b34edb842608546b94ed987960f1c6cc451989e614642b54ed7838a079a76ac4f109ea0e7a769c21b043209ca6c7ced31b1e0f0c6cc4ed387920f146c54ed18c4208e42b54ecf824a0f7c7674d4d842a08446a64ecf808608740324ecd86fe16941c14ecb80ba016c02481fd004a0ed2764cda90b5a366a763c4f30c3a17fc2ed4ec5865a04fa761c03101091a463aa86909d7f086475f4ec1824206f275fc043038a07f275ec0cf01a23582001c043043607fa000c0090006000402383a50cda1b563a986d49d770c9c2e384ac9d73186c2c1863a8a7f14fc31787570cd61b0439d83210a96172229fc53f0a861724190873f0e9e1b1274dc61f1d353ade2d384249d6b04cc09b80269d671d9c3604eb19d3e138a757c7670e1110ee3328768886b10d402e843a9d5b10a41f18402837706ec25f4eab8852139a754c23501460a8a361c6150d861b2433286670ed21c0c3218547095509662c082589d4f078c13a4ea585a20bda281c4f10a053a8e34287470cf13a8630a859707ce190c2df84a69d3f3a043844e9d8c3e113474dc3eb096d3a1e30f8e869d2b185474d4e8d8c2a3a5433587571d1a1b0c33287691d37191c32485b50a7a18a2746c3230b763a3274cc7691d2f1d6c3614e958c2a1b043b283230b82191a12cc08304b13a4e16683209d230c5c6ba4e8f8852138a746c3250a8618a2745c3d90a713a2630a86fb0dfa19ac33287570ed2189c29e86429d0f0fac742c44d097d0c663ad8726862f0c6402f83169d070b3c1934e818ece1d9273fc4bd0bb20cea0b9c08302e539f625e81bb88a6115401341b9837201640dd4e7b87220ee273cc4d7096d39de1f183a3081514ce02c805f058d14c629880630a65) (q (ReplayFast.packedGroup 6 0x199431350338aee178c313503180ee02b2817c2391dbd40b612182451e6540ae26584aaa05339e42ab8f6ea04f17fc2ce864e9d133a2425385410a8e189c3548642a04b124c27250239d02129c2a386429b1306e46c45021803a0b6a80fc5210742146a80ec7030951406e3548628a03307240f25017871a0ec27dbc4cf1fa610a47db8760a02b18a47b68322a02716742ff83d107be146a808c59d0bfe147c28d900f843e14ea806c44508b9025e12080970545402e07e801b0159402610f81f8a00f3c842535005869a18ba801c1af1b4d1b361cd86cd008d40062c186389fff1d6c3048ffd8db21d227fdc23f054d3fe618682f08e771c0c39d4ff78b06140a7fac07501493fce332874a9fe3088c18d4fef823a03f27f6c5df0a4a182a7f5c22b0a713fa638386fe9fcf158419c423d85460a9411e81fc8d5b1ab433a4fe5847e0cd27f1c07501593f860f182f09ddb3bb473a4fdf9dd618ba7eec6830cd93f6e03a80a68e6b130c1f287349fb3111c25b4fd78b4a3d2a7d4c4c31f513f562d2865482e706bc0b94fd3899e3f462be86268ea710a43a94fcb84663f2a7e7c5dd1f5715f42648fab1f9b3bac3134fcb869218bc7b683249f931ba43804fc78b463d2a7e1c4931cd53ede33384e29f57110c2648fa987ca129a7c4c3e7094d3e1607080fc856f19d435682b69eff113425b4f6b892618227adc23306513ca611485389e0b168c3274ef1819202aa20ec55f08393bb671186071cd53ba61c683b49d8b0c6438e46dd8c2e1b7275dc6191efd3a4e30b8eec8a7f184c29f4e83807e3f0a73bc4f11f09323e00a8c8e9a0b184c794476787ca3aea0ddc61f03751d6e2fc8f5a8eab15c478247538b2639da3a7c4ef1f6d1d3630f8fa88e8f058c7d5474582c234123a1c6191d251d0601c8f888527010c14947378c2a3ba239ac6171ed51cb61b18ef08e231854388471b80de3b12192c619064913f627684fc8a1b13bc28641d9805a07620ebc02d03ad0e6e017839a81ef00e407b40f5807203d2077c02b01dd024601b8090812700dc0494095806e02520fbc03b03ed07d601d81f483b700b40ed47158c323a0a1d2c03d0749191e30a86468a1f13bc28746df8eb61b7a389c75b0e2919de3b386768db31d9c38d46b58ece1ad2347c7670d1d1a6e396869a8d271cb4349467b8e5a19ea367c72d0db11a663a386988d0b1d1c34246bb8d9e1aea351c6cf0d451a36367868c8dc71c4c371468b8e261a2a394c7370e511c5e39b87348e0f1d3c3a646b18e9e1ac2369c74f0e2d1b3636686d28df31b3437c46eb8d9a1baa36dc6cd0db51ab638386ac8d3b1c1c34e46958e0e1a52368c7550da11a5e3a986968b931d142e4473b8e861722395c7410b9119de39d85c88a9f1cac2a740478cee011a33ac675008d19b633680468d971b2c36787711e053c4e2c484ef1e251bf61b6812f0646171c30a83250a9a17042a48f030ed21d6c37e84ae8643186419043298c320ca2191c61906450c9e30c83268c4f184c313462f8c2618ba316c6130c5912ae30b84aa895f185c25744a78c2e129a254c617095112b630b84ac89ff13b427f4fb5808a3ed27c3c0411f0d3df60228f7c9ea716947a94f4b8c3a3d2a780c0431e011af610c86bc9dcf010c7734085819e0212772c0451dc93c5611c8f149dff169c77f4f3780823cda7e2c5971e193a1630f8e849dc3187c7704edf8c423b7a76bc2191dad3af60668ebc83f3010c0fc41fb808607ea0fec04303f908060218200876b01141da43b9808a0ee21d9c04507650ec602283b0876f01141db4e7b808a39ea329c61d0ca5194630e86508cab187432a464f8c3a193a32bc61d0cad07fe02181fe83cf00cc0f344bb8c3e12ea25cc61f09710cf6310833c897f187c25f44b78c3e12da25ec61f097939e630f8e788c7b186c31e408980620222043c031010d074627b81d0872f13d41cb40a9807e02a2056c03f0159147e279851e81ff010407f410180820402082c0410209040e0208102815700fc05540a5807e0292053c03f014d022e018808a81fb010407e450589e21412283c4f10a0d1476279851c8a3713cc28d41e5806607920f6c03303d907a601981e883d700cc0f5439f806a0e7a19ac62106690cde31083368673188419c433b8c420cea284c4f10a1118fe30d863e8c77186c31d46398c3618e24c0c61313013c960218f249dab00d476a4fc3814a01dc03c856a9f8330a40bd8d4a9f7f27bc45c82ab110d2d465a88c2d02a632ba7dcc5db01d63ee27dec565048a090c2ed8fbb889e11440134fb98aca158c03f8f0e9f6f16442874fb587220eca4c0c6170c3226027d9c57b03aa09527d8c045090d3e1627b856503d209d2647c01f07da3e125d3cba7191e057c6c14faf87da027c03f4fad824606fa7d5c14b02be2d827d4c4470bb53136626816302ce2d2a626cca502be2eda5b8cb71189a05b46c14bf59a16330c0c28bf49f4f005400b81409ec7213c0d789d69e93184c7a446c189de16542fd86c089d713ac3accf630eb11b060f9850e8c8b184c322431382220c4a335c66b0d813e962f185770c53184c3144fa3847209d2350c7370d413e860a98aa29f3f00cc7524f9d80a601440df462b8c2618aa749c2331d253e6e62d8f9996fe054c6884f9785c63542774c443095119163148ee90c89) (ReplayFast.packedGroup 6 0x479e092831ca3cb02fc15b51e389e213cc29851e1823a172c2ea8488963b2cb458e860715fd477e8ef84f109e6279429289dca3bf13c427985270a56276a8eec1af1095476e2ea8460a3b304b48e2c443095139de73b863516513e761ea839e9cef161c1ab85d5238a3e7473b845ea3af44b421e51c589e613c429889e713be27b429191c4a3ab0f548e451d38ed23a5c19151d18baa117a8e2d1c5159d39de73b8fac8d5b1ab415951cf824a0194113822304e9473609b81331e1d472e11181e8a393034421f51c7957a2adc1718a80953f2c2c58c846f153d471659081631529470e030805f0a6939de02d80d3019a39da8e0c05b037d46fe3828ef3064546f61f384aaa377162c2f58f028ce719cc24d51b98aa2156415151b7839a0b6a8dac5850a0543fe08f90fea367112c08051b187d610828d7c4810906176a3f3c6070fcd46b610e81fc88e7110c239424385ae090c19a51ab8a3e402428d4d138a12089428148bd885e10b445e4c5f9a262e0c0a98c5e89fb177c27e5143a28613928d4cbf7198a062c6c251a7808200fc0d551a382723c6c8d151a5a3420cea8d1c13923420cf278dc5d91e3546862b48243048a06ea8cfc0d31f5946762fb8f02a33713cc3019196a3330d4c31d5197888a176a8c9c5f50886464a8cad01b0c85463e221918ea3271314744475b89de1d6a8c8ceeb0959463e262918d8c4e3bac7c4518b8b460b0a8c4c6271fe73fcc3045187875e42348be848d0a3e3e1c10f802103f146160798cc49fff163427785271ffd460e08e8102a3031b643ab517f8ebe1c5c2d74f1b897e0fc478d517d875e180c242517b8b0a09da8bcc48b027215a419e51778a5618228bac4d70c7d45ce09c90e8a29b453427f51718af2455a8b7c2d505ed45b67818549064145ae30591698e0e1cca8b3c2cb0ced45961ec839ea2c71c0c3b0862ca2c315cc2d746e38dc61ce28afc58b0ae610bc2d7515d8a420aa42d8515b8b1617ac29586bb1e0545661f7839ea2af1db43b58ff99f1e1c1c27f860b03a63fe28a9d153115d45560f1858504e5454e2b884d30c4e177445b50dfa1be1daa8a8c52b09fe4534305514f888a128a27ec52b09f94536389874aa29709ec13b81dd0476009a8a4c4d3069218b28a3c52309f945162f283430c51450e74f8642a0db0fac7ec4fbd8b0a41b2784c6211f791aee78485ae86171b040f987230d760c2a8a0c435087e032c21241d785c6075a89fc101227b039407185daa27701b40628086801b0034002840901260e9436dc6db0cfd1a5e34b866ca2730b5c121833a8d2f1a0c34b80f503ea05dc13e80a487bb0f7421f442387be14e220ec41d084544de2ce8656a26b138473551338a7244c602f84a2a25f035c21f512d80b2128a895c0d10879429602f90a4801703d400581f4a25304840df512783321082892c5cd08bd448e091911d224301740df511f8b4a0df432a511d8246128a88dc5ad1ce944660708f86a22f034c162805f037d44560668fac9e1715c4785511381ae10f4888c0630589443e2ab856904e544362c3863ea21708ac845510988b2176a883c0e700de0cbc0a351058e421caa881c0e70bb544060e481e8843308640fc45018a0214ea87fc47d020143f602d8534a1f701bc04350f987620ecc87bc603091143d603d8140a1e7016421b50f180da031405350ef8b7a1714876cf0321d73a6419050e987d612fa873c22103d13c2e7858626a15f3cbc85750e581a63b02868c17f0212434406f86790d0a03da871c38101460e0a870c44d0911437e383860a88e717bc2498472a1bb3ccc23050db8926380286cc6770e91435e2e08320a1ab0d244b150d3816a02cc6b050d180d6024a5f7c0c1016e2fba867c3c716250e160648297070a3a0a831d0630129433603080630635431602d90c4a197047418d50c99f761222863c5cf0bb21222862c0590635430e030831a9dd30f3477450c18e0e1daa85fc26503cd42f61a0834b10e142ee14b80c9057942e64cd8429135542de1a790b58afe18b2859c239067142c6066808aa15f167c2b550ad818a022a5f8c18517e142ae1a982d10c76156419d49ff885227fa854c2e316d9429e2ee862aa14b016416250a3847e0cf2850c599119d427e2f58646a13b161c84dc3550c7542662be862ca12f038407f509592f210a44b850938ac20cf2848c5eb20ed423e2fb8930a11b167c30183af0a35422e1ef853a8bcf07542f384fe8e230dcc388508985961cfa843c54d06511d0e1a18742a10b17b439f5083846a09da840c235054541fe11a856aa0fb16941bc865691ff078c17b48fb91f610a447f4fbd85a23ef476f507b84420b1283cc32f0bb541de31386a90c8d41d67de833aa0e7180c2ed50718afa2822837c57f0c4d40162f29004a0db078c282506b85a20cda834c2450671419e290851ca0cb0d342f2862aa0c719c433c50618bba3f4a82fc56904ed41761678322a0b7047c0815059843a07fa82bc05b00be06da7b2c13d02760ccc7b2505580ba0e7a78bc64d0c963c5c768505380ba06f2828c1af1b39413e222845ea09b048418d504b80b210fa824c1290645411e16882f2a08b0cb40a150438c02195a7f3cfe70cad33c6678817f183d41060f1903f8b0a142281ec32d070540ee11c8334a0730b442ed50378e061dbc32350358ed2))) (q (q (ReplayFast.packedGroup 6 0xc2a2a2c54521dd49961679266a48f1674932519d8b164672890c3cb248d01ae05b806a841f02dc89041d7841e075a7f6c5ed1fd9495608f9254a4630d4c918520d82464832280c2250a01434e300907c89fb15bc27e475b8b261d6a85fc221217d2fbe05b90d28e9f030c5f745f38be61d3a3a0c1070e811cb630c872ca3ff00dc6135137818a47fa80bc5ff226d1af61e69016838b071435e4ee5879a3b9276bc0331dad49ae2d380a3054d49a61b386cb0ec9499e1188367064149962ff91aa981b05fc6065035a06a467291bc2d5246d498e0af8c78a4c33acc190525f825a12aa92ec3570c75496e255843b1e05496629e854321d905161138144a4af08a429d525588fe0402929c0d1011549460108100a49f140c0f3524d80c60174163524b8aae1082924c227214a0c6a923c1190c0e1272922c0cf2449490e2b085690849490606890faa47f15442b08272a47b073c123523b81aa3eb203dc07d00f615aa91cc0d5087d48de16980268433071410c50398c4240e2328c5a506fa194291ac2d305aa3cba896c3e307fd0a9602e912c853b0a942b0829ca467160c31f52319dbe48be2ac863ea45b1da474b905ca32b17948ca51478ade451a915c0c71fb548a62e782f2a44f0334912c06f1d85488e11d807e983f307c72d84091ca1476e0c984baa2070ec48ed83b481d303a488151c180be470212fc25f0ad5486e0a68d1880d701ac890427b9a32486c636427184e2156413d50dd8036005c008802121b948861ef84a2a43f07948da81e8a43b0334043521b8296357290cc6010d7d485e06381bca42b155c2125097831e425a058c0690162024a909c0e10201484622384b8a41f168c32a520d87b6128a905c011002e0192904c1c905b5481e007801500c9481602c805d229d47961c7839ea3b7167c28e51c781d2111c0a3407180e201cc2b551218812024a873c19f1fe9434608f9096a187111424646d78062033403246d187b610fa1cdc3bb07120e941cd86d10dad1afe2d186568ceb0d5c8864419882e10642b5425b80be018428b853884a7094c2a1825a8a030f6428043118cea1afc18850538c6a19727c6c12320a6447273bc22b044614123a2c7451672053c5a04aed84e609e40678086954311bc5504ae380ea3c3a059c0b321a12ab655784e115592b6e56d896b126e0d944284adb9f1a0d9c1b6883095af25841b3892a95072a0c56a8af305ca2a2253dc0b314f52b4e2d68ac6954f17541cc8460951f13c427989df13ba285629389da922b1c5c38049118a46285238fc4f109e624344888527121d0cd6547871f15b50996062806d0149035e1328e770aca161c06b833504f2088413b433581ae016c87d40d789e2161c73b80d70aca175c27b8915154e033c19a4aa7a1f6161c73b80d709e215942eb84f7066b0cd413c49158aca175c27884f7066a09ca132c2651cee0c72132c0d70b0e39dc1328aa70aca175c1798ac504f2033c7d68914958b13c427b90e6954f13c42c38e770bae035c179856509ee09dc13981e900b6017c87d81bf0a17142c55f4915957e159413c90fb0a172a8c0aa8a8085270184890426581ae161c73b84f109e613dc27a91db154e0e7c0318265052613d4278839f079a0f64031806100ba175c27984f7037e0bcc55e8ac9159e2ae456281e91506181c285891484cb161c73b80d723b62a9c2b285d709e213dc132827904420cd617981e884cb175c2b28e77066a161c31f80d723b62a9c13280cf05e243ec76a806109ae06fc8e34aa78aca175c27884f704e63b54179806303d12a2e1be8656922f245c48a4a83954e2a2c16f8a82954f0b841718ad681af035c27984f10456430c29b4a8f8422082c569466f838619ba18ec31d02c2053c53f431d9516052c55340d78b0e39dc2b2831d01ad207e05c80c114d10c7609081bf01a6033413b40d78b0e39dc2b280d704e6089c2eb84f109ea0bdc8f7831d024a0e7c8ed40d781ae39dc2ad8563103e299c0688435010e01b4212481f9cee207c1328a67951e297e52f8a6702be2a2a52fc16114bd2a3e55f8a81150f05ac530481f8446035c73b84f309ee09240fe84f3103e2b3c5638ac515722aec28585ad13c9207e56f84f3151e2b8c01d8aed151a2a54543850b077a16b440f8a4703624792576c03b018200ac0878b050792058457685ad056d480e00a8049010d48067ab8aef8d0203ba06bc5871cee035c57751e1844e0c6a8e7cb1309c22c6a06bc0450aca13cc27a83cf076a472413c82770066088c06b91cf23c20192571cae302c22a128ffc06d01512bbe27984f515de43341d94b039da607f2577ce7716062bba52fc16514bd47f65828a94960747f45498161160547f611385d709e213dc55f8a8102d6298485f91fb85ee0c5a577c5871cee15948fd827695bf2b7c577820715d12b7e10a820b15bd2c160b08b04951f2c040b08a8ea3f7156c2b1913b084147e6036808696332c442708b18a3ef2a442708a8ea3eb2b1c0a58aaca3e71ca43638326a3e3016c02c831ca3df0184031831ca2b715bc8ad51ed8a4627b28f5c52313cd245e2918916948713c42798a42a39713c427b91ca9487290c520852b148d290e2928527148547a6187892aa3bf006c0434e7789e213cc2988e76a38f471c55188dd025a239a561c4fb158539de73b91df1649) (ReplayFast.packedGroup 6 0x21560968854a75b038c08253ab86424ea67b6862ea5a316742ff92d0a74f15c43134ef789de165477b50f58aca1584310932d0c0203a487a53a587520e5a9d1c75d20c90eb61698f1f075a3ad2839c44d20e54e861a29264a73f08c4899539d83e61b1435b8306a737149c2f88efb0e0e143c17e860aa03f0f8c2d7901f0815026602d809904794e2e226938b1d0d4e5e3af875d0e421c1c9cb5399a27a0412288c5110ddd4e5e97582fd0a1d4e563658328a727149c9c8c72d103a1b0208ec11d020140d62c59034a71f08cc9b3429f9d7e0a7a9c6c3531dbe15648cc538b8c060ebc8be911909194e2610f81fea70f07cc287517982723c6c8bc53858c024d329c1c5eb1e9d4e0639b843b1e193c261a98f08a6ff162c786537d80f6051a9bdc4f30a622cb29bcc06f24394dde2cb9374a1db0dac2cc823321d94dd6094836d23a63c0a9b9c2ab0b614dc621d84a8911715d42b9888aa6df028c2d38f430ad20a8a9b6c597134d4dae04682a6a6d3410c2af8f7ea6cf166c1f18726a6cb028c0d453638ac209da9b0d137034d49fe93e927f096d4d7e2cb86428be714942f9535984660c9a520c52b14813dce3318f72a6a70da43a148f9a6b223e2328c6010ca24d4a9aec1c90bb54d6e7bf855f1e953a162af8e84a6b3241c21588fc897b0224947807309794d5e09c8ee0a6ab18042ed5353a6663b347a552e78c3e18047bf8ee10ac60fc4973535183a60b9a9a7c2ed0bb54d3633186529f6b12341e88fb4a697113430f8489033a4c369868e84a69300cc17b53478b4a410a9a2c3af0c06167c8d553438b9e195a352c4ef0b2a07cc35253418cc218f299fc0cd2251384e70a86351c254a4e09c92928a8b18542a2533d8b1615c480d45c98d8a4cf22a2c5450b921cfc779933d8ed645b22a2c54b0a894cee7ba84aea67306a40d2807501514cde2448487089e0eca7a3c61d0b4a3d1a99ac35b1c1d2a2e2ce85ff15154cce3008652a223017488853319b4632a40af8bbaa65f149c4a65309a6120cf295dc37b02724aea996c60105854cae1be86bea62b0d4c98a52db80f64b6a994c16b16a94c9e8629128a64b4aa48d5532386aa40ea351c2570d461c12990c1230379459e2f891668a37167428d507f8b0e035c83f531f884e107298ec60126214c6e38b870ea633160c2845317806a00cc284531586f24a12989c60109094c462d28a8aa10b13bc842530f80e20222986cf1f2617158c2ed530984720d7a78fc2d31e3d4c1e91b85daa60b0cf419c82d106bd4c0e0a98b78a60314841cc8502a5ff0e1c81752fd847e0ddc19c52fb85a24a4a97cc3e30e514bde2d28656a5eb010c022851e8d3715a413a41f583ea1a6c34352bd8b124af2979c75d0c554bc616890a2a5df049c116833c8a1f162429385ed0a1d4bb62a38402a5d7149c2f6860aa0cf13bc83352e980b2477a7c9c023004a3e4a896c42b22594b9e074813ea5cb0fac7a152e3889a176a970c4ad0a9a0c9296fc5a707d615aa96ec06f028d4b6e0748146a5b315bc29585aea5af10ac2d74d238296348a8f0c53323c14a2e28e928b0a3d419e2fc873e8d4f1a9c38b828d0b6207bc83341d185a6074296ac59d0bfe14720e8c23703a14b4e019803104e14b460f7851ca59f007c011813e942715cc2b78a12a59b008c0a450898be24222965d0ad034d095e041858104ad4b266438b9f02be35ea963c16b02da35ea66cccdd02fe3042606cd71181a3362962cb7b02d6315a961c15519fd4b0611c82d106a20cea817c351205d4afe1f384ae9ffb07cc7fe52bd8a4e16c28d0d1a11e360cea52dc52b14b54aee19e85610ad2195c2e684bea1470de48514f07a14a3c1a8a8c56f22a14ae60b0816516994ade1f284aca56b01c404352b382c2059459f52ad95da01bc13c522f819e022a68dd22f06752dc668d92ad02c62dc2958c58f0b612e9e5d38d5c9e33007c78c52af86ee4a1290dccfd02b22daa5d3d21b17112dc6956815719f92d0e5d38b7102c6059c5a152ad986e05446234d1b9ac631cc0a58d1aa55731f46918153172d4aa602283ad004d4a9e2af84bea54b3bdc2564e518746394236cc6d90e5d4a8e020803f03514a861e98d12a53f3b6c7c3848c9a27344c29c85029ffb17b42c485270a1e3ff4305529d8a0a3a2c284529b86360bd294cc2a701920b1a94bd1a11e360cf294ac5091a260792288c7210a213d0e2d38f42a52708fc1bb833c8a9f0f942a787291de61c043b350079e1a110c8038768a5231c0c255528f80de0222946c7270e5d4a2e1e9853aa5131a9c35c52878a4216c2942c23f1dbd4a0e04d841ca34b04e48d240779fc602b403b833aa307460c1794f1f8bb20b5478f84bea50312e425d845524ff0fc4013527d88a60fbc25b527ba3f60bc293cc027008a491a93bc0250726491a0e8c1dd03a149d69379138a1bf14ac86f91baa3e718648f95261845614ea75dc7570a924982097c12f0c92191c2a485470b7e3aea939c3d3076149c631486a90e2149be00e8021028145ae8b585b0a4db007411b8aeca037406c7814743a28a3db43a15269859a0d048245267861e17c430550af89e642ba83ac62120e93d963108f648dbb0f9436e50358ae240d27ffc5f91ffd05ce26881729d270f9474951338bee49a2006c0b70019108e1158422a1df0f7c899430b8bf6)) (q (ReplayFast.packedGroup 6 0xf9481545058bbe1c047fc86fe880b27c42b885dd134213547e8875f0dc21a8438b89d9085e1414444834f0106100c202860b0a9a0e642908f7104b2074c28345058a0a2682305d2ed0b5d14162ee84d51fa21d7438386b10ebe3e3c2a5896b0be214149ba860b11ea0c34168835105e23f840e98d8913c514162ee85211ee24f542c293c511ea1414165834d26a138ae17d908493d7110c7c4473f811242b492980730841152e0ec89d90a964f4c32e81d913ee0d2418f93c52669152e0ec93d313ee27c42b883490bba134c315875f0e2e197418f854b024e04b44e6844721d2268421a89b1085e38ac93493d506b9152e0ec93d313ee27c42b883490bba134c31587571d661d74383875f0e2e0b3c30c85f10e2a0c8c2a5823127361cfc44489eb08824f543049269091e124c4d8917d137d4f562908fbd1ee14f4e0ec89d927a622241a2823127ae135c4e689a1025a1c54364870327a94f5e0ec93d3111227649eb86c70d921b8438189a11eb226c49ea906d13994f5626893d4a7b304b426391bca7af07649e9888904620d1438a8127025a1a0c4e653d5825a0f9425553d383b24f4418b93c50cc2388a9e8c6610d394cd618b9334a79f0f94394412f86da04ba9bdc4f126f54b1e0af92c6a5bf187c96f400d877a0032839c61f20e54f362789038a0ff186c83f4a138ae2284a2f3c57b0bcd1a5e01d86969e2f188478b51578bbe455a9e5c05b087d1b8e37193c6a793016c29d53c787ca130c20146b38af6179c0ea86b2a7534ea496c4c4d989a367c62b816d16f5207638c881d270d4e76167939d0e314f1618788f4886f0f6c21b451b8bfe146a9e1c6ff0e0a1cfc779854b064d4f063278ecd0ca5243e2938525121d4efe0d7808f17ed4ee62c19316a7430154019805306360be275bc0a31d6d45a6295917722d249a29a5cf6d0e314b661678365209149a62c6842d0b5d499e2c485aea3f744f407e5171873214847fb50df861e226a38cc2cf0e313dc64f1852b13e11fae11983208dfb163421692d88def180c9dc46c39cf207de2ab863e83b33dc40ec864103ee4d0437b85f10ed23a5c26b8367059e4e8443d86c310f91bde0fb81d90b0e19041d6c6610c75076637b81d8861308dc0fc41d9861226f40ec87691d2e4e84443876b0e0e07dc2f883ad0bbe27847de8f6f0a420c34307849313ad0eb618489bd0ed23a5c9d0888703b21dac38381f70be2275c249860d061a3dbc4f0917713dd0c2618489cb059e17c41b386c313ad0c2622281d90ed23a5c9d088870ed61c1c35b81f706ce17c416783ad0bbe27840f18fbd1ede1484186860f061247ec24780f124d10eb6320865d03b21da474b93a1110e1fac3f4876b0e0e07dc1b385f1063e437c1868f6f13c2499c304848f22e21bf471f83ad0a6145c63b587070c12123c3f587e907064d2c2e79171133d499e29589eea1bf1c1c2f8860b0a423ef44f090df13dd07663b48e9727421dac38386b706ce17c416788f3061e17849338309060e082c0ec5301871a0e7a257ce971e4212ba934c5cf0911457618788f2a10f16e47d44545888e43a2235c42f0ae616ca200c5af26021002173cfbd22ba45520ecc76b0e0e18343b48e970d620d0493490ed05ce151417481d908d61a243a044afa10e12ba97cc57d25f14ec61cf84628def0d2437b53758bc2499a7b7c1e305f11b0e09684c70d863dba27ec4fd22ee0e64247845ca2ef177c8bb49fb885a10bc4fd48f7885e23da932c61b2761497689d81a2a4b70f5c2314f6f865215242a6925a9b13177c2bc84fe8d3b161c92e41f78d3a0cfc1b386f703ee3dc43b48e971ede417237ecf631b111a7637e833f06ce0b3c22390e9024e1a7419146fd867e0d9c16785f10dfa1bdc92c81f724ca165c781876d0ed21dbc3708e970cce41744cf8e9988523a62932c33f0dee07dc4d751d38b4e42020ecc1c303b1456e24984e29d3313449328eac8dfb07dc19f86f713ad04be37e8e99025d3dbe09689ca8ee33bcc3b886c90e06110c7818547095d384e24486031dc91d9677284608def17c42ee876483ef0d9c32082cf03ee177c2f0915b0cc23dbc1ab86f71c2621fa7b7c6410cc2456c0fb85e106ce0b3c37b88630b0e3dba3adc5270eb5384e26b90008de304b482e468389ae48422e4c4d720d907de19f8367059e17c42e487070d6e1ac48768641063e151422086f105ba0c3c93382e905ce1a0c18b860d06120c1c10580db020e070c249848f08be13047098359070609240bb81f701ed1bc61b382cf22b61bc437bc33f23a60d5c44186f710f5474e19f88ef0dee239a378c4d722b60d9c32091d30cc23dbc800858710fe220c3788874a4cb053427351d3a2b623a41ab887ca2b70cfc932869d9de61dc47b841f78d12076634e869503ee3fb40ec46f7825a474c8dd46f1885e456a341c33f0be20d9c16785450b921c1c35b86b121da0c3c93382e905ce183418483070416036c08383cb08d6070c24d86f70de21a7434181f701ee16449ba53bd8b8612b295bc4cb256d4eee2ab84b6a7730ebc24653b784624eda3b2c2cf06ce4964314876527694ede2c59132a20b13bc88286c0a2f708e48bd43ad889a187c3019073075a1212742ce851e954ed692c901a8ecb1d5c2a48eb30ec94ece11993aaa763169c83f53af82524052839c4f320e5) (ReplayFast.packedGroup 6 0x22c124826b04ce2aec6a68ad3056d2b36a148a6094db12145668a6c95632cb4a118b1694db29b45584b0b809606fa536ca9302a629b2566c485019a2b347d691d0959b175c2e585d526160334a204485959a2c1c27884f5090a507c1cf4485811a2c1c2ad856309e63e742108ee5090a2c442048b0a890b2c1c22d84f31dca17542e58485212e2a7c4d150978236425a82ac4f109ea01bc82a8086a69301040709348a2cb13c427a9164a887133426384cb1415281626884d31409510604580d709b1485e0ca9216a87f0bf444f534989ee13d401893489e4b086c14a8f24a87b0a5c873543b8bae50841798ac4a8730d9c45151ed8a4a47b2a1bc03f00860a9aa12c32d06b5433e549815f14d93b56a1289f0862b0f3476a412182420c5402d91288797433c1e583c9161d433e8678b1a9f3b13c427a8f9ca86b04847715433824a0c6a8d6c4f309ee46b2584c5d508c52b765968b0909f62b72561cac3159d50c609881351e1d101620289f4a85f25ac1b18936a85b0f7ca165429a852057c0a68a7ea85b08a429b424d9576093455f542b94c22aec1278ab6831b0a1c0c654299f422a0215ec05500a20af2561cac3156d2bc656e8af1049e29c257fcadd15fe0b8c54b54278b9617542eb85d1032e064c7dc50fd80ba43f29f4c4f309ea4fa2a12c8bb05562222a11c5ad15e1508627884f704c608840f34ad3959e2b4c55d541f8baa50761eb845e95c703845715417a82e316c0b38b4ea82f058ca0b541b87ca0f9c4c74f8187b63e02a0ccd5116fe093c6b4541782da2dfaa0ac8ad055621ea984d309066d504e2a8924aa82329c454b815f15a13f761e28fdc9fa315f42ee852722fe3f4293fc143027e111c00e927ea42b154490a51898bba4622a07ce631caa1024613540d8c021134a02477187d61dc2a05cbb51a7e054c65052ed8b2e4bb2a04c59d0bfe4bd27e0cfc11b514a0693e8eb5250149ce1a69272a80f0f4487f847d00460ec2a02c041008a123294fc5cf253d500e787874ca57718d433152a782724aec2e785d9254d4e2e2378cf8a5133d74944828e833711341f5819b27154dae0f7936a9daf077476b428d8b2a0a32322c5990c894a161a99284a80313247e84e8d86da04a41a48e8c9f5717947d553ff82f630523b8c5a3084912be2218771095e0ca43b493fd8a923c0a95fc443257d4fee1e783b49df317e477c53f98cc6447a983c61f0ac60fc4983530b8c3e4c2c25f530d8c3e1134300930ca73b17ec9ce53f789e6180c1d7859f0dee176c28f913d236d4fd63ab862c9e933d2419353f38b8616dc2de85c50a7d43ae77987630c590da611983688a6f13cc27885368c8b19149f985bb21d54fce78185b50c894fc61b3919ca4e715c4314516d8bee45b27c8c51f0a3a0e44939428d86c61c640f98f910519087610c81f9043a0bc2042c07101094fbe17b82f3044641329f6cf27057d4ed61ce84629df3164c77c4e89888617d4744500589aa15f4802534980de009a81bd03709550cce1a88332a5c7187c97146cb8b8e16fc1b586cb1eb53aee92c93b51d7618a294dc03305e9461e02a803300a64a6a76bc1df1dae37fe28f91870a390cce1689349066537ae6f586351bfd1fae7b687eaa7d7198c8134ed39da607fa9f0c52b0a4a2792102c03b04094a9e9538656a7570d2426993aa9f4b3db47d2538fa04e4f82397c4ed271e1cbc96b433386664b029d7c349275d3dae2f78f6aa5af163496b53e987a60eca9c7c619271d4f9e0e3824686670ccc817522b832248aa202c405126d4f9629083a10a3540960d790248337167c1d786f703361092777ceef1e853fb61b593e48be71d7c3ae87210e0e17cc17e8feca7cb0dc448c535f898240ca96bc52b25ad408e79e9022887710ec9af493d83b224f2860c5eb270643048bb436986d20c929f1c36b0c91435e32486470a92435a20bc569082e0a9a288c2a9054511de288847690bb148c42e53e18a6239d29efc5f712654f762c58648a3570eac8d5528b82724b028c3c3d3044a14ea7b2c59f230d3c7610c81e125150cce1998f65255a077478e53db875212329ebc5610cad46262f685710a4e46228c0c5710a1e46043134a578a4e148c52b4eb1a70610bc75853d58b46106a9e9c075027d3f362be84c30b7e16d47e68fa881a7034c16353c5984e05fc67c4e9389963a4a9ddc58b200d3ade1f58eb69d2716040418e92a63f138c1d0931ea6a310b42b884e30eb31d643135335899a27aa976c5eb0c85450e04c843e8d3317ac26391428d0b007401081468cdf1ba42074205840a19ba005c6850d32002a8ccc267248912ce2ed80e90966051a815c3d7006a00fc06481449ee30d548864ec5822603749004e1b88f610724fbc0cf058d14165b6816d1891101620289f70a9625ac28289cd1c364f1447a82cb09ae3dc44f186612001386e26b844706a64eec31f4505880a27dc2a5896b0a0a278c2c18e1b11ea19848cc46c19d8a1b02122c089251e091419d4e1b93b20b7418b830f080a27dc2a5896b134227c4330842f213a386c444925301062e62282c40513ee152c4b58505278a23d41658f718bbe13e47b886b311123fe6330909c8d670d2c3594d8981062222282c54b12d610144fb8505024e198485545058be210144fb854b12d60d4c16889a10af213e47b885050d63)))) (q (q (ReplayFast.packedGroup 6 0x162c37984c10f1a15c430a80110e2e1ca42d785b30a4213ec28388190f420a048dd478d885e15c40088033006a1db43b487170cca16bc2d987f70c5a1484154833f0a0e4b4c3d082ab0f191e7e4ea80110f3e1bcc26087e10bba4e9c3ab8e811e621eca40ac0110bd61e8a409c3710f59191611986448f5317742f287a8902300443cc46eb85961baa407cf4f10071aa49d347ff98ae32742708ca28ff3162c2d847f78bc63f4a3fac05300aa0c6a008c0110f85092e230844709b1004612587e5002214ac3f047d9a5da1aa48304011849613e4008864100a2015402b853b087e19840188035177e392c1fc8e648337066c743478f9d1e3a7c976478b8e6a3fa47b546bb8a4a1f7a2bcc5790b1614ac21786bb2705092e3ec80110c8218540288031006600d402b878b13aa20643fb93b90a1219642b6858513da10fc12587908f17004401980350f1e203c9dc850910261bcc2c288110bba13043ff878a8f1f00443ec864100a200cc01a80570fba4ee428486590de615b42c2843f09821e3c3fc87890fea17743ffd06f0eae1e4e74093828f1f18540188033006a1e3c3c988250497162c2178bb51b7a392458a85af07ea092c94647938bd600d42ee90610eba1d5c3838f3d0c123dac24784610882111c2228fa910051e3e3c9878f20c2162c217917e8fb300cc01a85210a0e1f723e6c52710291bce029803500ae11948a784628dd713b47c1401180221fba0dbc053006a015c3754011802217340db4605892617bc30640118022014c01a805708c2128c98e8778836f004498887788023003c0088177036e1bcc09f41b780a601440bb87d9036e181431180310022205c1bc80fd0f5a06bc5a880f30ffe1f3240bc7d900a600d402b93470946205c2238460902f014c02b84a300a205dc0db8031035e205c40688030926314c5bb81531a11205e0d7812b1a191f4e2b8862c8c0b1f64029805102ee06dc0188011001e015c3f481af0c0a135c3e981410f8604ac6278b5507f210fc683460580a601440db8011001e00d423184470fa6050426386048fff198c32847e7830a3312393c03525361c7e2ec84628df3173423146f380a600d402b907d0dd7173430084a308c11a5e2ec84608cff179416690148ce7340c5f88cbe8c0f46fc2544605806217ee62a93031a1512be1a98f9e893b2d04625814d1875126e051924324d511b630090e0886715dc2bf878c883f13b4393869f1f650f2e1d9848c8713010c01f85690abe0a9a19ac3cd26010ad62d683c905690c56773908103f108461718c8a841f17ec88241f584ce0d7a08bcaa7008d044e0238399161103d62fb82cf095d01ae1c483a480cf07d407a404782262a4c583804708b6058c58f4047960e45940338047022e019c035820b008e044c8d68a8502be298a035c067008e044c54a806b23960bbc58241c3819250f208bc06b09e213dc85f91ad15bd01ae8d6833480cf019c5488113160e052c557806b20aa29aa035c0670226057c54840679042044c8678b071f3a0f2c023821109ea13c418a8607073e018402e86970386044c08b830d0ab6158c82a913b010e107c00d806700d600ac0a586710ce62aa453a867908ce11bc1078a9902ee03fa035c11709e22a3453f8a73081201ac33c867f0de619c4375849b093a00b43ff843308da18148a84315960e3e7418a81128d2f46b444b4607960e3e745884315815e1c7c8fc881e84230c5458341c3960e13c427a81c3079a0e7a0e1c1c3122629ba0e1cb0d007a044c5838f9d162603048e7811707962a540158606808f2c1c7ce83cb022613c427a88950422070c0238b1b162629bc8e780c1152a0e7c01583cd161a00f4303c6730d2e4d240a58ab2808f2c1c10881c3022622547ce83cb09e213d40238af915ee299454484e1018200ac1cf83cd15ea00f4339846f153a052c9a48aa4808f2c1c7ce87e70422070c089889507961be45838f9d0226181c5878a9114d6030482a804702962ab2303cb071f3a044c0d6860713aa13848fb8a6920aa47d23f3c4f109e600ac5488607102d1be60e180370fce29ac89d8a7c808f044c58380470df244845488a6b0296415455742118aca13c42a984f309ee080c48b8215042e08441058aeb15aa2b840f394211605245e10184f309ee2bf410481fd15d1070e0e189138226057c54a41c38226070c0af8a888387208448981c31521244e0af81129043044c5838f9d1631205e41091ed102d01ae0bd806a912f00f401d8ae4912b045c08a8af88e3f030453d469796362a84586411382262c1c27884f505260e7a242c4f30e3e245c8f6852b12250ade112853482272c1c15b8a7722ca3e7408941c38c0e2752089cacf158e0f24540913b14c202f444a81c30222044c55e902b1591070e2428ab71e4a2ae40e18acf042200b401a8fa11e4a2ae4064803f09ee13d403a8ae3004e2a6c06c8697060a50f45604895a2762b3c242856509e2154c2798ad3285609d444a91ed112d12162428acf150e2af47ce845b1592181ca1d8ad313d92a1e8e582ef150244ec5438abe95470f5c1cf491789e6245c38f443d81aa10f2536c55b0ac61082242c5d509e213d4a0e839e856f2c1c2428a6d15462b3415b8acb02ae2a0215bcf9d158e02dc01b84f109ea116c564916515020e7c76c8113159e00ac0aa805d157e) (q (ReplayFast.packedGroup 6 0x50a3c4c4d50996272a2f9d3750f121d222bbc5770bbe40cc2f98f2c8f4f18749aa47a5854a1b42229c453089a0ee2018c2cd006108162ec929e805b00b41024241898609023d1c4c714091e862af8f908f3f179493946cb8b321b2a20bc5a7082d1e762ee91808f330d8c9ce406b877601aa086c2d1021901561f6805480270f44009479586f64a9a227c44f27491e463018f648f1b184c97c47898bc2459a3c3c5e121111e162b9912c8ef3369c71e8183184d1d0e1a7834d10c51c9e3328e97059a45142a183208e370d2496c46f38cbe369a1b4c12906d11b9e5bc8d9507f23632367c46f183d1aae673840919d906f60258049037919ee26d8d968cb71cd47e48752874b0d741af832f05e9002633d86cf012600241d2461581c2067438d456d8c420b448cd44af80ba016c29c44398bde16341d185270a1a1b9c20544338146169c1bb8ffa87930f6c89743c387860f24721440d805600a459d44018ade17bc2499168868f110c266918c8507210441e8283109620f42b9842b0b1a21447e2876d0e2e16bc29086e107c6213432d92d7108e160c7fb840107320ffc2609233068e0d540418828868f20e42a588308507212c4208347050621121a3c8410e1e2114425842b109a13448ad42838ae61ba4141875310910b062c687170dd210ac80f428d8e0e1adc2f8830f26ea0c1c29092d0850710bc374871724d24f941f1858d081509fe14482871ba509466038bff050a304a120c42f0e6a3cf4384915a83d332340af8ba4838f007c0118146821b0d44178407f90ae20d41b3883a80af043407b40558482028403f4053885e10ac4bb405186a63a9201ac6c91de61c0c3b184ad0a8218b2019c58704e209dc0e381e8802711f487f8023076900462a8856104f1003e13f800f00221e643dc87f50f5a0a34009803305f20cfc7d28718802709fc00987c104fe00440098795006a003c3de90410f0a00cc28487bf0556163c28385210ada1eac14685dd0be23c2c8b584c1061a1c9a009c00f006a004c82087dc80271e1c160828d068e2044008801300aa07e4206873100a21ed438c8ef30ec60a0c314405184a2014c028805500ae163c15585b10f12148440d881925aa1852206c28d1d2e199438c86290bba1eda160c28d006600d42b6850908650a0e14685dd13d909fe00782d1230d06de117834504ae19ac38c400f801e1f0a018c5e506864eca007c1b70f8e20443f0828d085615cc0288057036e10e43d28033006a184c2f2800f0c52189c01883fd1b720b9464a4031806200cc5a382e51709003e21585730b360f8c0288057036e10e4257800f002202a400980550ebe1d5c37487170b6616bc2908283081a29e41d093670a3609fc0fd8bfc850710ac2b9801100260154141828726ce07e457341b784a21fbc00887990de61f84155800f0022014435580a50552168c3d281b700ae1fa43bc87870ae24d4c3dc82c1087e492a355c1b70fd21d0c3f085a30f4a15c435580110f461edc39787c08d571e942f28613002200cc01a805500ae0b0c1bd932d254e17a42ff8809101a14e441187a30f6e110c28384ef059607cc35588190e3a3c4a3a1c28d00221e643f087430de60aa415585710f4a178401880330f0e09c4160833f0b0a18a43ee875d0a561c1c9ba87ac8e871f843d281b700221fa43cc87b90f5a15c4397c3630e851bce3f0828d0f4a00443f287990ae21794008801300aa163c0fc87ad061e17c47fe916b0fbe148496a46bb8306062c65d441f8bc23ff2162c44309590b0601880331f450a363f481b7836e4ee40088051006200cc02a93a1058a09c402a80570a7600443cc87dd0f4a1e1c3f287e10a560b020dbc41f095e409c0db93b900aa015c29a41b78fc206dc25783570d760d4c19f80110f321e1c155828c8d770044009805503f24b52359c6390b0e0d622a7c56f0e5d0a3600887990fbe1ee43d68233051906de3798637083e00440288055058a153c2578031006606dc1ac82750ac2193a30ac6bb0f99153e02a84af27720044009805706aa14ec0fc92d50fca1f743ef87a50f5a1e1c2f0852505960c3c3594211842238341728c7e85830044028803300aa092415581d5058236ca257c2510fdd096611781d50696096215ec6170a9d09464088813102209443f0801100a2015416285990c82185401880330f1a1e1c11782ab057a12bc3dc87ad07024e7c7b08dae857b4ee43ee801100a2015416280330f4a075415e834b1b590af619f82bc8f1b2044128801100a201541628599006200cc2c392d31e2a09d419f87b9045a44cc3d64789806600d498b85070ada4a1a2bdc2e505c62e5220fc6350de50fd616690ec857b4ee41248011006200cc01a82bd0f4a1f742bd81d5083e2e046d883f50f85094612887e884230b7c108464586860a061b5864484a30a0412887571d021f8440a8f4e850309443ab8e811e6209443ab8e810fc24e0c3db425184a21bcc26087e10ae2162c9d390330bca0a043b68717002200cc01a879d0fe61e9c28390410a424dcc3c442818fc21bcc26093a70b6a3d3a128c6f309821f842b886230c8201440188033006a015c21f879f085e19646de8bb505021d7c8308fd30fee18b43d4881904a241043c8428180a2015c3f0843f00621e7c21786230c8219645da80351c920fd40198dbd162a) (ReplayFast.packedGroup 6 0xf6628082f507b214c45e08e8a87b316841ec4bd19a7e366c0bc8cee97871734a048ed70f652f06026839d0fc90f662e783d925ea1f941c6839d201e147a3f9c61d0b3a01ec3f948bf978230d40bf8c2a917b10ac4d34715917a1c5445f4bb7816a2fca447cbb7111e21d25dbc2ab00ce10ac4544b858a7250240324b81957a3afc17b48998c3a0404325913c8d7b14ac291889887271af41d8839308c52dde98880a896a733ec0bf8c28963f05fc67b4b1b82fe30ca58cc17f16a52c5e27b85530bae493c17a4b1590fa0aac4574b1181962b2a587c28505122f0a586c11f02012c260ce8f36960f47248ea83db08c12c1615a88ba9607038496e4afd87a211f408f84a295f3187457ac61b0cbd085e30e861b0cbe2caa105c61f0c361362104cb7702b23422103c209041608541038dcc841708246e1820b1bd10826104821704263722575d069004d2ba62c192a11fed1d1624e81650e8927f64f6842f085a27f2573c15502b22cea24ecf9509392b966598d0302fe2f92571cae3031205f40c38bd095c719cc0bd817917ad001614380048fcf2b843f3817917b12b8668687e717ed1c3641781af11d1183621484e30e1a1c2c3838f21210e183237dc4930df627aa56fc27d06fd023e0f983a3011d1ca62bf822f0c260f9c2cd8adf0e521c043af8f890b7241ba56fc5c30b6e463256ac1f30f392b362ee935095970f5421f4ac99b46055c62d43ff8ae61c5c37083ff22e216ba560cfb50f811ae67598e81059e0d9c8b6466f888a127c230408f811e166c7ae92890d721534337400f807e003a163c22104c60b1a3f3c17b0fcd2afe5f08cfd02fe32c254cca990ad51cde09683271eea1cda54ac01d15292af60e681fc957703c45fa817902fe2f9a1fecd8b07fa2dd255cc14b19552ace67c82ff1c452abe6dd82e31c312ab60a8814b1949026611e809900c610fa554c42f1d25223e217888e954f21546a44aa581920192550cc5b188a05345a74a8981d22a2242acaa110aa20ea550c129025625fa54eca9d176e2d2c0ab8b62953b2a746a1816d18812a760a9815b19491b8e2b9842f0dc6457a54dd1a70356069406380649533073c1238a9580360b6a549c70909c92a46021821f00c90c46096834125220c4227fc6e11e42199c27f4a8d81d2176c544d021028d2a1e0b5816518ad2a1689a8e628e2b233c21588c28cd719ac38a488f8856223a1b2cba11912057c6be407f80fe0db41b2496d80a642544c2405380a625bc216896c9503347c69f85ad1a9529fe05191b8857b0d1415e4a7d929a0d9c525436592a60d944c448d38ab21544a1b436b86d626244a9836311a50dae1b588a506e2247a1b5c36b06ce228253dc12d2701002e096800a94f3481c905814694ef32dc0bf8be8857b08c42c082bc8c4b0b441a98d1a894f15042dc8625094d0fd61a083f494eb0fbc1f8802689ff0f942b9842f09fe12aa539c2d303cd29ae22687a68f1313443c44a0187de2082401d22d27e111a62f78efb0e0e421428684690c111e2e16c8131066d1e261f2842f0e7304ac0d78eaf09551cc618785f10c191cae0b58b6c8e4f185c95245b38aea185c117858f055616cc3988f21277a0c62389c4d70ce91b7e030904a8457089411582f48da715cc21792668d9b15f48b187348c8f200c9bf45b1a4b6117a184c235061115e6a218789140113fe273814d278d13f6263925e89330d0c393438b915e14ac27c838b1172198c9c788bb0bd643047a784930eda1dac3b488ab1f1e1c1c332844526be13f21c5c38b0c8e22a21c5c8af0a5615bc2ef84f909da1e6c3cb85c9115a185c2bc86610f16123c24c8493092e22ac222917d262622cc29883a10bda1624592850d0f4e1c7477d872105921c4c399872b228e13fc2d785b10716030c217820d0d99191e45786fd0e72199c39886df1e421ccc38386d3080222ac2b7844514d6191c27e4a6b8982135c45388ad07ca29aa3c5c8af098e22bc453842f09c61c34383864722ed15e627c88a7099622c42ef852b115e1e2c45583e50ade15e445d8fc711521bf439887391e421b7c3338a6b9d3212aa323c5f1113d0ad67f69439113d02462ab855f00e24872033c99b0556229a005d01d0b81001e10a82b4800b081c00586790122001400380668c0f088417845c18ede191c3b793dd211d0c96167812d06510c46096876f0d920c8c2e38607064a17049fe411982320c42534c3e5280213248c840b19d4602c2532c4e3263616ba531c2ab2561298630b93ce940b1ecc1cb497787ca401a0efc1df22b1245e037813e86d30d241b44913899a18b477589ea912f161411c83512582078c9564895a8861e8c51e400f801e3e0242bc00f286120d60079426904b003c9864823801e500a410c00f260d207e00792969037003c93f4819801e4a0240bc00f2649205600791a09027003c75a4811801e45e2406c00f1e11202600792a88fef003c8d147f5801e3c7a3f9c00f24f11fbe00791a48fd3003c91a47e5801e48da0a2c00f02891f8600791cc8fbf003c8a547dd801e40b23e6c00f1e351f1e00790ae8f87003c83a47c1801e43223dfc00f1f751ef60078f168f73003c7dc4691801e1a423dbc00f1cf91ed60078f2e8f67003c79947ad801e3c3a0ddc00f03751eae0078ece804f003c0134065801e01923d4c6210c3e))) (q (q (ReplayFast.packedGroup 6 0x2b941364cb380c644c2275ca53148215c4275862c994f052c0a68b4c980b15442b0855b269e09d25ffd2bb01fd2d466028d9717ea23dc5ff82e31a9d036e08480b90052359c6028d8f16a200e406d4c2f997614b25adc16702a22d6a2c2c5851a2503fe30e80ff0b460a9464f811319dd13d627a84f30ac60ed467b4b6182ca2d825cfcb9f029a34aa5bcca5116f2056468548b1980a22c45dc85ad16eb2dd40b68d948c1f2dc430785ad196630bc6534d0996e2183c2d68cb30e8e3272659ccb3180933de2d18cf6996332c45704d03a886210a67bd14127a933be3318ce78b0e4ad2661ccc31b06061c685427f84fe094266fc12523de128a653c84d107a21144208241108532565a38167193531be1a0834d12d131861b1826c9773358c6308c4696fb2df463848958c22068a264c89509a613225bec1631bf12dbe10d8abc957f111c93e93b081b7036c9004a2581d20cb49be4a0798de3254653815f177127ee4fd8a2513f610ac5034a5196de34040ad8d7a91f3005409f426984d223e45d18169177123e60b281671c6109a65be8d7f02e2368207fc0ff04d248cc331426994a209a4152843701fe43bc55f8123023e339c66690fb11f12afe13480ff09460f5c37c8abf2276334c32b8ccd03323e3255fc269054a10dc07f8cef1f5a0a9487d90ef19be23e60d188f9157e14b45e74cdf854a337a677cfad1999339e89d8ccc84d3467c07f8ccd04d218fc3314cdfa3be040266bcc850296349a141c1a720b60a0a66ac55720bd334e2a8936298671ecc6194ccd99aa33346698b3b02e2315266accd502ca05840b48b4899ab4b240b181671681334e0b792c716f133365b792c71895332e1bd81a898b335fc62c816b16f9283e2958527141d331e06b8662997f19d43314bcf979e32fc6a2814b194d32fe0b1815118852f3e6028d0f02ae3682084c109179d2b966c38ae5198d183e3078c5916fa054c6874cbd87a20eda65dc1af148132ce683815316e903fe64f826b0cc60a942c380d70c3a03fc32692b494a3404c1c9901091f32b842968da49133047c44c40ff854a10dc7d6901721f603fc87781a5192643c447c867314a23692658c747117d29465288844995f047c25191b30b61328e85291110945327e1528fad18990a7e80b85a5053d03fe152811f09460f5c37c806d034e477c07f461180de471a307c747192a329a2dac60f0b6a184264ac16302ce2d32141c673050531fe90981a898df36845be816d18b131860b68b6a916330146d0816d16f9177e2b785df229a45da1c5c38b11612f5e5eb888498674ed40134c2d9b5a378c1718c6c84db248c217892a84bf09b412f469b8aae1a6a612c459189e0e7a487c8a9055621da486c90f0a5624324fec9fd13a922061558869110220744384a05940a009a580c3c50782390257bc11f2442128c03183d724a2487a52bca57184a32141718db694b7047c9094a57984a0b8416f8c6094a7295c52d8a5295b30fcc2b548eb89e62a0c47b8ad916022bdc4758b12984b36d463d82e51c1108861109299057d301e13182be968b0f7c7aa402f9fee0f7c5ee4029805600bc0148b448a53487c8808c068787090443a40b9817231ba1ddc5290786393c1dd8e46979f2f3c616810b189123e60d186730a5923de47c842d11ed28566198a1513bd2fe62998bf8963f2c7c61240ab81922a9415c80a50156007c03c83b527a92b4e279853115a502e605f80b898df02e406180bb16e92ece64f815f1765318e00f92cc97f30a947b384a294a329447304b77905a0aac4144abf8fce2afc5bb85ad185d294626f8e6e90bb10741e88ae290b701d421048599156229c12088b68a5f10b4217898e83172fe40c58cc68a5b217442d852710b1062e0c58d8687870ef41e145298a5a14bc2948a50860b055c68342fd85fa384466f83011ba10bf61828cd705fa3332182c2ff060a372a572c2ff060a354a339cae50ce52176295885c98a7313c1d947ad81d61eb2627c4f51f2530ce29591ea96ef2c7c5f5406d818a01b45bb90f0985f34ec0bc8cec806f00e401b4bdd8a7214c4112931890a7214c4224ae38b46108420e83e9076900f601c803c8e9f02fc3a7423da02e169411e46738ce62b8c5ee818b195d30166028c5098572edc3a74c1f82f2060469a4c1da432180480b8c1c8c1b0c3c3064109821e042260ecee50919304e30e864b0656176a5dbc0c3176d301e27b85da980b311c2d68c5897ff356c2d68d7297a7057c5cd48eb85be23ac29188ec807b00f401d8cca806f00ec01b8bd2958b2b14110935d243d2da68548b6897df35a4605817f19a92f566b4817919a91aee35d8bef17a92ff62708e0087570eac92340c1817a03045bf4bf597ea290652089d4979f0444087810719792a9601f8aa495cb2b8c572818303022f3a5fdc221044e0be205ccbfb017203045c64bfb96d602f46b04853885e10b442941859a222fec0c28cc8917f1f9c45f4bef82fe302208acc1d02fe33ba084c115021230ba55fc7e7157d1d3e5f7874f180929062938a4097eb27f429589fa95eb1e9c57a4bf18442089c17a46bb8d7605fc6694bc598c631ac6378bc5287d0a0e141883e908f21342958846978b318c1458bc48993265426489c097cf0b4c16a87e510120e5a5f0c06710e92f5e15588b697833144618817f1791) (ReplayFast.packedGroup 6 0x52c29a42df85c231ac16f8c5c8e8f1d1c07f815102ce2ce2475c8bd0296058c6a348bd959234423a7caa10e9e3e6242dcc4302d62d923a7caa10296057c5b343098e9e30aa17ec309043209d216dcdf905fa02d460d4005816a0012150c8bd1329073e8db82db039e0a8222bc2971de10c16182845685fb0bf46fc451f83922a040bc8bd10a3e16b467d482b82ce2d72413cb93177e16b45da40379f362854653803718891eb6027804b09451eae63b8cad0b5a32823a2c08704de01c237cc4c907b3397c70285ad1ce50c161ec830518a117ee133922e830b06142fd8bed02fe32e2307c5a520fd0f661ec84568bf705ec0bc8bda85db0d7c1ae93cd20720b4427982ec8a6b31dc2d68cac8a3f2f5468f40ff81fe17ea22bcd391936052c6ca43d982c6054461e43939b3632840a58d3e85db2ac4115853484ff2a040e4814b1941094613f825115ca37ba14fd30506b907267648d6880ab058c0b48151187500ce176901880431e940e480550066008433185c902863c6493782a519662fe4a19829f08b618d43188f3f208e3fd40fc9295083a217484583d10bfe440a14fc2a5072617fc325885d21de0a7a1c9c5a30c3a044c83680e924de3e9c0a087b510b501563d280210cc62fe465982a5039206e401984590726416c28f83df21de488429b853b024a13d42c184590b4648cc307835906fe01541ec84568c1f160c22c85a30c3a3d147418cb116b1147e010803308b2198c0e481b909ea008401984590cc62fe42e481c90372183a27ac63509390e4e010803308b2198c5fc81c903720a9480b885d21de0e4c14fc5a30cae172c2e690170c3a1be42d88ee90836155c2b491e51d060a7c64941c98f4a0722189cf6d229109161898245167a059463643139aba2dac0b58c46839300cc18991230042072428f845b0cc6135c31a86310f560f4427a87ad033e405c57490ef0e891eb62d1861d00f6296c42e81a90bfe2b123d5c0330626448c28f86630042072431a845b083a067c80b90ef005e1d1650a818a8a3f00cc010912303923132189c313006600840e44501962a3efc2629414839342b422c923b01a2072222cd0ad0b4610841f6808886271e94891831307274aec24e4313995e198c0898cb3224600cc2d180210c3a068c0d2809f0c960dec1c983df21de14ec919858306b20c4c22bc463178614221c9d12300422fe468443138346028c01f845922121fa40d1803f013e1eb42ed923d0ad507269128ec30036072217ecceb1c2e376460d82c782160c02122c15f02c22e22103c19d21a107b61688244806700cc01082a50115072658681a28173072405c8b5b173d07265288b7902ba05c45aa40b9829e05a45b040338172081c2ce85ff09e607240dc80330c3a07b422b8663207227ec24e41ed8b3a17fc80983930a36147c0f690c50f55081e6599433058e081c6598033004229cc0178662858f4aec1038cb300661c7c163943305e50b1e65994330392081c0198463088e1c7c87782a50f4a06e417a82c70cc60d4c0a18d0884db3afc55e82f4840f07240dc845b189907b617c82f30a021c7a0f2cbb9171a059c0b18b3c839302e401991231966008433181e508b618c426b943305f20bcc8238a73093a173c2eb81c905aa00bc0e393110fe50796919943314e5062e1368c58806f057c5b2403399be00cc325864d224602e465987a5004218745fc849d0316198c666803708ae116c31884d724ea0cc40f292950bb6422c475418b8cc6192c326861d06f600de66689fb09e2297c56940339966479c80b90ef224602e43d280210cc600cc24e90d100421e9405c9123202e43bc3318033196600845fc82a50f4a12747ed823d202e07fc65e90ef199a116c01b40338066047c909849c80672fe480b8cb3054a123c99c93110bd2333422d802f03da00cc5a88a15176500ce47b8bf5042200ca05cd2bb193d00de10380370172405c0148745181a1aec0c585ad16020bf46cb8bc1062606bc997418b963e062a35dc6bb1ac91d1642982fd1b2e1d1441382ab10552e365c7815f18e529ce53982f296b32ddc5b84b4996e216b45e74aeb84861e2c5754b4785fa236a539ca7305f12bde196835c95cf43ac38d40db81b6365a572c28b1b892b1630e80e925b60dec0a047ad8bae17543d64abb82aa342a172c7e505e50b8661682e505c236aa180c301000927f63f38abb19691d165c6815f18e10a0e9a7852881ff1d1c61f814d1691008601082a521f6331c01080ff054a021c039823b2276115c30e84bf09b218c42b58fad0c9a168c141450b863a142a010c0ff08ae187401084f30bfe16747638bff202e1d14198866313f718c48ba92da8e8b2ffc0109013223a12763a2849d11332b9c9948c348bbf2d640af8c38870b20e40d7896084db4ae45d1815f1915036e0b08165168d00ce5fa89fd0bbe27ea010c0ff08b643bc8da8bff0c3a0a943318cb31f5a035c3189175004250cc82382f30b9e00cc65185a52622195c96d905b070a12743a28ae715c214b4687403380422ffc07f8cb30cc6035ca1982f30b9e411c16e87a50c6245d41528fad21de116c30e8cd30cae4b6c44c874501b5008607f86630f4a2ffc3189175054a3eb4659845b21de46d422b861d19be00cc65182351e7e09e475f8ac5243e2bdc325801d0042051c3a28a151b32)) (q (ReplayFast.packedGroup 6 0x1be62ba8a628acf039c53940bf817e2eda048c56701211a9ea068824889f0fa4227469b8b1e1a9a33ec3310f79182e0f18f1c818715cc305402b80563b12003c0c3000d19162c48fd08ac7180c40b439b9aea3e5c62d4309917a050a175c41d05b6108402287e884c3364c1cd8d9080a7014c993830900a611140898261093e014c18b82eb07b23fac8859073233640042648b228613111418491d508c50c26029844502262c04130c6610f4e0bac18b41e583524a8c070802680a7079488a826100a614d2130c66303ca014c2b186330c3644ec08986610c02111488a8ee1034e0c24326837b00e24c3c65f8261189e2b622b1c1e507b647222aec16714dd148e2ae8567084911f6800863908c647942a8833508350c2620e847d034507960298a9c8343180435f81a12185014e029913b03c9014e029849f0612148c947920326f209ac2b1927d26ae3dfc222847f10421aca2b1c8b10351148e18480532052127c291430980a60794184863904de4a3a184c30903ca127c02990fb23921be420e8437875e12ba184c49f03ca44ac0298308812b0a2404a4309a20e4a3c264826b195238846df8e5f05ea2d62159c445066a118a0f2c0531ce2014c3224095816a025433e82b2816302c43a0405380a606440cf80750cc2180435f9311202e01b418480a9095e0792184c0cb086d0c0630d835511f1014e0298193031e11142318c1d0cc10b6e20e8a6d08f1014e0bb8053026604dc74e8f7f26ae49f42b18435093e235c0ce8661157e29aca068c330fca48240e683590d3643ec150810906120b6c75e8d6d1aaa33041808bf285b70b6c5be816318622f2463d830118cd235e9b4866080a7235c08988d51f16107408988d511b211142318053220e2bd48844053888a044c46a88d9117a235c57c866101d2176c98890170cae3c045508053040d23e652f814691b311fc0d448d78226235421a92190cc1235633086630c3a18043268633144922f6310907890af188419788570bb522c6814927d026e509429182f524061f9242ec287170d1b9e731911b1c0d001667c8cab1c46309c71e8e071bc2041c17f80048c8b32ac0b68bbc8a473f6409c8abf0aae15a43598ea706b90ff652983fd0a56148c4788a5d11b219144b143fd87fa149c48688d512c6191452a43fd91e229644c5864511ad0456507811487ef1b9c1fb83fc903749540d142bb85760ae40324747a22a2a7202ac7471036015462a814f187d015602a815d1869206e3a388bd02c22aea3a3c747189601546434747917a35ec0a58d2a85e30bc43a38d0d02ae315a3a3caad02c63102178cd43194a052c6cf42018432080416982f08a5f21d443c887d0e6a21ea150c52f054109fe53a84ba81ff03fc3a3827f16aa05b461a427f82b6055c59d4207840e2dd462841e583ca281c2d688b1040f32540af8163175d07265a48304836b369c6a4817919f104564888a10820323e440d40c587be344c29840ab81aa10da010c021204e02ac062920f20b606845ad40c5804202ac0da8ca30156047c010811503920314080801b040e10d48138b7904fd06d688f905a818b3f5482d8a5b26c102ae062885d0042409c0da80ab241d06d608a80c5019e43ec0da885d00422d740c289fc96cb0f7c7944ac989b2147e22384be818b06d408a8b7316ca1e9401090271592031487d90ad0a3e116c5b54ac98042409c0c28ac900de2de6257808696e70454010902713fa44ec5ad49fd822a10d442e90f10042409c65e89fc96d72d1481f853096cb008408a82a5204e2d941ed8b6b0b4644ec647808696d72d941ed91d696cb06d4010902721de0f624fed40f107d22fe4fe88bf02c62b820dac115019a048c42e81b496c332cc18d4abd86ba0d6c13582f482d32af40b48c5a957b058c55e4ae5854a43ea42ec115227604540e482a521f6068a0e4d115022b2b9482d802115ca072408a920f204e02ae1e4885d052e0afc88890a501552d7622b8fd51de104565ae845b0f4a008481381c922462b948778ca317f23f5414b91b502292d768918021160107263d281c88d7b1af443f41c98042448c81390ef03912d465a8865295cb008481390ef15c907a60f48d8096b71e9442e4ae595ca0084813920f16b6447c1528ca30da207225add20d033221725acc2e311ed2b96010911f204e448c21a90ef1946072657281c896a7285473946b38d660d6a5a8c6550b9e424a597c19f1fc52b4e56992c51af92b4e1b2816502c22c6c59743c582ca05845a743c1878a0f0472245df8bbe05340a58b3e9513351c654815317750fee198861d15110fde1fd83f716e51eae1a28349110d0b7e16f8c2c8a5b1f9417b43d987b207240b187aa822b2b4c5a8852d17ea04525a8cb5310a6399259ecc2f161b2c345df4b39942a2d4c6d44b338a5a2c7e5df8da9161b057c6564b01a82e4cc2572c82702be1eaa569cda917ea366a564c1c916a62fbc2d6811482d305a46464abd82de3602550c5610aa209d46029208817b02f406180b71665223e16b802680a7014c4478b8b1abe057c5e2405380a6318438a408f86de023a539c06f065e04fa52fc0d701d1045608a8d9a94a3366c4fdcbb502be3282475cd3d17d6102469b48bd82de01540ab8d008a6b23ac45e8ca902a231120e5c1cb03f10b860a581611a6109fe0e48a8104fe) (ReplayFast.packedGroup 6 0x44ec03781e4850710144af892903b22722130ca45130607644a540c18182293a0bfc17f18ae2dec0a98d0c8443131c2688a0284072ec464e81531a75073e0e78203050a0a24598420390ba2cd20e7c1cf02a6080c142828917bd080e5f282871a29073e5878c65050e2f1a0bfc17f188205345a5417f82be052c5b1417b9c360b6a0a2c66327d904566618115030205e46994115996a05f4670410992ca03be2a5893081b3249418788e2818307644a840a1859e253a049c03f008a1072034cc2102f6350a01ec8cf0e32253a01bc37b266500ce2699064805b18b4253862a80533c8c750862a80070b349bb40018002000c27984f1008e50841cc8069233e2d94014802d006618d42fd8037159e0fdc08a403789e213cc50a855d164100ce06b82bf2842172c2eb8f2706b2478417a402d8ab6198c7a54029808e0e64330937b15ba2a3a001c0690506024c001836b0126000c74e8001233e0a0c30d86330cc2168c90c80850725000e000919f050617ec31a80690c36127c222863708b600cc049908d1fee2944060802909ae128420384670006169c016803f01920a5c1488295154a028c0508419028a0aec1108203077600dc0a08f8501b2042401e8f570d0232ac0778b3d16d236441fc8260805b107423d82ea8007024c00082830c36127c222863708b600cc8468ff70bf618d426b919f057e0d540018143006d000e250800105060afc1ab8e7f06aa0924603919f0bf618d4034861b093e111431b845b0066024c8468ff71f8e2944060817f08f611fc20e90e30006073c084802c82ff000414182bf06aa024c31a85fb09ae467c034817f013e0c043a7417f9f8e05fa1b5c445093e11f2175c5a705b610741758421008a0ebc15d8b6f06b20cac20b417f87020f62016c02d02fe0e6a049c093000217ec8cf806906d50e4e46a80fe81270a0c00085fb0c6a467c0348092806708a45b292570c0614242ed826300650dae150820686132b5c4ec402d82fe366c6ac8d51086200b2176c3a9004d0a0e000919f0cc60a0c8cc82b582fe369a141c001233e198c083c1071b4d0a0628e83ca841715c414041cf86d6290471f417f9956057c5de410f9ce2398c26f8da680d30f2400040539b3e33cc0bf8c208003014c95d800100d22ac41ed91c924765042034c0530002116c2a984f30189000602992bb00a601a4000844508b6073c0dc82830416063c301848d117a03a4289810f09ae18dc9be41cf80a6116c2228069024600041ef923b222a06fc02d8049041612bc84586030bb6073c31b8509269e00cc84e93f70542502a0e7c2ed09b241043e6835a830b0a846fe406980a64aec034800100a6061422d90fb251e016c137826b0a12422a0c2c05300d20004222845b0506180c0e7830903360612141c3df17ba108c2988b450b0a0e920e7c05308b611140348603117a043c30d84d70c6e4b6c2cf8185886a024a087c60309b20d6ca0284b5026e01ae5f3907280d3014c95d81cf0e9e128489d810f00a600043a7845b088a0f7c8e481cf00d2061430d863717ba1424301806b0bb501a621b8068830b0f7c02991c909b23a1c034410f821e0612112c8092185073e3a7925d00021d3c57e83df239244ec20e82a1072504ce15a942f1609041e55c8d488177032c368409381260a846cd4093854227ea035c22504d600ca034c853072500e63de8a7715c10006049923b00a60cfc0498069020e0f0409986370c3610d484684070da2032c057805b02ee116c22283db2392119c01c847f15fa0a0c921800100d6506413a86bc8073014c19f809300d2041c1e081330c6e135c30d8435080e1b4406580af02ee116c1ed91c908ce11640d4832d0176000401c413388b610d4227908d0da2032c057804902ee0f6c8e484270982123c26c8a130a8a04cc09c8813039e13ac6d441cfa11a3f1c2038467000211ec20a92e305a6073c1fe8b0c820f014c034809307b64724213833f091e1b4421a80cb211a0f0408384d7166610348228778881b28547e04107a11a130408343c188b611141ed85030a0e10342a885550aae0f049a7440d886a4234368805b088a0f6c28185070b0a15442aa85572032176c1e0c47b2281043e23f8b2b23f5041e41a8b1e817711ec20a92da807300e466440938dce01a695d8052800301ac0008b931bee37d40348c0a80d72efc72b8e4b00d230a2000c0290782085405d8001021e2d3c64b8bcd00d301ac03486db012500068ff8671000219b433c86d5012601ac60c40bb9932057c5d64039881a00e45bf8c5b1b5235a46c881070e82085405d8fdc88b31b4406581a287b33e2c20e43058ba62a620e4d3c51b4d014e1828053037207241ec853516021ea487d8567233612ba21bd08b086e14c21ecc1b907b10c160e4805303720f6c1824437843e3caa182d1c91601072608981c900a6113433092e718264da20e4c0530cc2180422283090cc2014c0e483050c3a180425081b901fe44ec33943058c3a180425081b911aa03fc8fd913b117d072602988250392198422286010c3a06e4331830901fe0c1489d885308b210742d1843719cd07263308601088a014c0dc88250612072241acc2f09d519ce8fd8672904b014c22281b90cc21804184846323aa03fa410c5dd1e15205e0cc88348fcf33646be4201a0b208023dec1270fcd))))) (q (q (q (ReplayFast.packedGroup 6 0x40bc448906f0eae3cf44f588f9145107de27784cd0c26110c4a78787274502864ea80f5007a1e541bd8415014229241a382d1205e224c2ba88f903ed11a69c386d90df107de2c484ef147a185c51a8a2b07ce1d6c38e8f2106324bbc0fb434793aa149c27780f50f2a28f430b8a35088624242f98950814310544ea80f5007a1e541bd88f901410bee97582fb08d102862b885dd068e028445843478f3e1d7c3ae87210e0e0d1c26a852726e9105607a803d058b0dec7b940a1a05e0e6c432403d93ae00f407a82c506fa21744ea80a10ae2177420a86290ebe1d7439087070a7e25ec4bf891f0886405c4b1850f1c564baa29fc8f913aa3dcc2b885dd0c521d5c759875f0e421d7426a8745068e4e6c37842c5807a03d442e89d50bba0b144c288a50ae218a43af872127d6247c9c38962858b27542ee82c5146602844a78a3b088617bc1b082cf099a14fa162c9d50bba15c4314875f0eae1c5c79e8eb3058a232c2e382cf025a133445092e106c2405c4a688d90f390d1e2b885dd0e8a28c41a38a26807b00f44eb45d38db216ba01ec96101ea174c4ea93eb27f200f226ac94511aa250201ec3490bba18a43ab8eb3007a0d242ee86290eae3acc3af87170e421d7446384d520da15142608127119a0b3c450894d1f96143c46cc285257923369ac832311424e6c46648c7918e1c644a288d58eb62532463c8c70eb62332162c8cb099a04b446a8f49118e153416248cb91961c644a348d584661c647a4812d128d22c64808903068e23f2432c9b51382244c4d345798b1e162446644158c2618644c340f581ea27620fbca35147a4afc5154185827207da07ac9d30b1622c407a818502721a0a0c2c9b513a615e41cd80f50af210542fa81850b1627047a889d6830b0b4409c92930a8a197c15f88d7086a061220ac41510ca15e428188d5146628d44b78a2e91ab219446a8a4d1476241c26685e51d11235646a8865882a03d409c85450af2140c4a547f78272469c3fb457981ea23644b9902f112e0d841bb8865082a3c0c3b48665139e275c2bc903292e7236420a83db13ae27044e9896f9dea3d3a46cc0f5027223642a292c1082a252e9b689d711d2174c8ca42c18ae60b0249ec719125503d607a89608e6f04b439b85492701230e16685e10f7718649e14745945e28e43ad8a22861304b495f42e78d6618f207ac9d906120b9c4da892b01ea2702173c2e70e8a13ae26b844e89ab230c38c894085cf276449e8361129626144bd87bb130e162c2b885f51e061db43b487170cca1e7c46f84d50fa640cc19f84eb13060b9c82081e304760e7429644d589aa25ba4a5c9d713a60d2449e83610b1615c420a901b0bba275249ec65f061238f249cc355047240bc7b8858704862bb422d921e9077177c41d48f98cc6483a3a2c74511f102864c08a33149a261451d85dd069213340508443202e291c83392f2922313d43a7490d8bba3fcc85348f991f2448c330810691f3448c152866121f60ad246cc3db25820e6a46bcb1513a513d627a80fe91ab162c45848cf92c20d1443e48bf86aa42ca458c9c1136a2654439c4cb12ed21962c590a090bb275c1a4896090a73bcc3b187d28f6f17542e587b6907731245b6815319fd20d65d88c9d02be365a412cc4d0c6a0d96412836488fb4a3c15a416982d211f471946f3995605843794825950e2dec0b08b4a901336041708c8c8c23475430884628fc331fc0d347bda1f6021c039851e8d03176434047b78bae1f8498542c7a22a0a42145c0b5058d0a26144828b1b8d084e68e8b9102a631d204bcee7012d025610980948f5713643d4c4c91ce11b0e26b86c28e8b00844e947439be6339460b8e15058e375a3a0c2a113a507de26b81f689bf133426f46db972a31e40a98d208dab34bc5d1815319151b463a2808a8d7b135450445859476132c5044187830e16146c243d3854242e212dc3d304b62a42340c7dd067919ee50a89dd27c227b2339c9b90ce627ba33cc99f13961cd44de457b968215ec5c14673933623bc7d589c68ce3411c63182e48cdb34ec7148155193919665428da6830f16140c344dd9a8213746a1417d8cb205f49ff46599a6a060c5f445858b0a307c65b45d38ae241c22c2c17d02f2338a2b3ce3d030233e22aecb1b179515565bd8b19166d144e3fa82f28a13196471a45078a56455a281c9d7069a0d3c43244eb89d60d3c1a4887289d7224c1a2898689bf178c81a40f5825a03d225dc96f141a076449c407f80fe262441d8373123d061e6868187198911762e6845c83ef07dc25d44a7888e12f223ec1691b460584654445987d610d2227c44708bd10de02e93c887ab0f541e78396884715ac03893e6883325cc49e8a18882f177484844158bea17dc4a243bb87ca132c9dd43a5874a0eea1fbc3f711de1c0c3b7937e881b04e43db43fd89a2131c4c943f9a17a0d1443143f791ce1cd44704393872639c21edc9d7069a23a21ecc743110e0d2c47943cb8f5621c41a7896887770eec6cf43c980c243ca1e0c237004d0eee72e84e11ccd0e961d2867b1b390e9626e84df1cb50e6e4eb834f10f90e4e6d384dd1cd50dae16d89d4818303044c3406b889a01aa180c37710210bae69a8c9102a62ea216dc92b0a96258215dc965025a271a14ac9ed12620c3c47742919a922ef40a98caa83cb) (q (ReplayFast.packedGroup 6 0xf419084930bde0c5c35686b50756185c22186768d6b17241fc46ad857e24c444f886900420d2c1558dea8cef1784165830f0e622bec86c441f860e074c1fc83210bc217bc18b803d0b4618741bd8359217a172439b8e2f1c6a1cfc18786ad0c62192c57982a51f5a4b6c27a430783a60fe419085e10bde0c5c01e85870cf20c1c9079017083e028c932823523a60fac1f6926b05721cdc75f830f15da4a7431a867b0a62387a20fc5e1092617bc18b85c90e6e0b2c18787310e920eac30b844315f619da1d5c41f11590c1e0e983f90cf2178401e84930bde0d841be83ab0b921cdc165830f0e621ab43a480210d6a0c1c1ddc9e503e622d21d5c1d306fa0fe433c80d70b0e17842f7803d07561cdc356802112ca0eec4e34737925224641ddc34107751ab62498317061e38721d5d4090b4618741f5856b047608dc0dd83ab10250c8649982cb0e6e22141a5878512ce08c43568321064e0d84093812d0d7e27242e690e88f0b00f439b88850f2a272422189ed1552267239bc9330b0e19e44b383410d5a1c6445b837d0146447c932823523a6405c1f583ed24d60ae44e48ebf03fa04b457686850de318d46a146ad8d921c0c2e491d9139119e61bd918b0b9e4c8a1fcc03d0cf20fe435688e487f3130483683f88d5b074c01e867911e223cc24986ad0bfe23b48c488ee8d5b236c8c5932b11ba226c1a487191eda429a1d0c3a10ea11a8e18786631c1d19e633c8c6f06b6198c71a467983a619ce1bd88f88777131c1dd4491898e12422bcc5eb0bba203a2a4c4931c5a39ac31a8e6687f3134c26389048777110c1dd43f7976a18d45d743bb859a04b43784309a17a09561fc88dc842b50544e341d38ce600f435683fd0af219cc01e83fd0d5a19e410a83f703a642f418482cd0e6e09544e341d3807a074c1dd888313361be44e3834b0e6a152435146738b9219e210ac249007a10143c286730cf2161c1fe83ad067e08542bcc9b9132226cc2488578842b0ff418483f7042a0b3439b89c68ce73fe4339475586aa0eb2339c6730ea91ab64fa89bf139a268412089f08b8731bc46e834911e513fe70384959bc2388c613828b19f112463b6876909fe1dba12ac3fd0b160c2453d85c2842b17d41fe858b26fe0c243b6876f07ea29ec38b86670fa21f544c9915f08d610bc0d9c21509c6139c248849503661ab20e9c03d07fa162c9bf876d0ed21a8438b8f210a5e15d41a583bb0ff211ac2908993200e153412a8fb303a6324c4cb43bb85523bfc1dd46798f0a00f420286790eab26cc4de899113721d547e68f4e8cf31e1401e84050ce70fdc339937f0ed23c84332879f0cf11e162e485450272197c3b3c35b0eb71d6c46e88f3069238d23adc35b18de38d2378c7bb23890dc6434837110bd15e69bf85788a0b14146f243bb8776166437841638eb61d9c0b1815118711d9e6918c7c8eb733fc6b78157189114166ad816318d5059e0b38c7d1ade057c5cb41678a0a058c0b38b3e8e8b486c0a7816516ad1bc637c941505561bc237cc9b90df2271a033c06711191cb65ca92631ad51c9e07f832d1685107e37588e7138e24a44e4841f13891be6439899a877722ec45a88ab115a0eec45346f1911221e4439887488d3149c234443389de1654530421b86ee028c77f84330a66086c06987e08dd7239c494830f13911b9649b85fd11ea1bac4f146d99ef20ee2354c5dd274d1a7e3728665200910ee21d91bc8cd70d3447245af82c232aa207c59307461ba4390840f26d63be2146c58d099610ac3c28573051a16ba304c1390f9a1fba2f9c57d13350c264b2895f0776256212bc23104ae1a7c79e8eb30ecd0af61f282bd068a0c221c5c38b116917161a2887a8b8721ec1a2939f125116f615588aa87170e2c45b45b7846208cc43040f5868203d22bcd3831375042608489ec8a7f10ac1ff40f58bde03d2184c5b70611143e0e381a28a1b2eec719816b1951004e89d90fb002513561a087988027004c20e409b81364a0c009c013034512b62e68460893715cc53044398bba182220ac2310cd6095a1d0c72103df1624293850f0a1a07bc1d0849a8613170c2de85c50f7612b2162d2ed0d52429a146c3990a4246d2107c7690cca454a07ac443025a230c184403d81ea00f4146879506f60b148c590170b9e4c8c1078eff08663d14299821b2426034c9b2420fa646083c1a98edf24620cdc11684c1024e274c4da89d1138226542bc888b09de110c1f28726841f27544e088e912560b2c10742c5858a03d414689d50f2a27044e989a7136a2744a0d82a10871083e30b89d3136a24ac4e888af11d2149c22185e1041d0b1607a828d06f6405a146c9b512c20b1414680f5007a172430c89d51382274c49589d1088604b427785890a4e4e4c457837d0be623a420a887d057a265220ac58724ca08d41ab834787da49ac75f8aec858b26d414689d513a6269c4e8858d0eb6149c77d82a1132a1ccc8b0428d936a03d401e828d0bfe0b149958961138224ac4578443025a1cb43648703256e2652162c0f5007a0a341a3837d05890d1e80b80f4858b25844e089a7125622bc096844307ce4cec39642c185821c02146c5c903ef50242ff844709ae39e47638819039a1e82050c2cb051900f607a803d06f61e544ea80a11466293451d85dd099a0b1452381f7120e) (ReplayFast.packedGroup 6 0x335401782550cf61b520dfc033032a48640c98197033218048c5931d037e198a0e9c151282506fe14991c1222e04842d186010c3a111437b84890a7248ec88a9413084206fc31f800103a506fe31a845b19aa00bc29490bd05be15ec36d8c5f049e0844171887f09f6320a0cac663006606540cb8193054218042228489247606fc3a3421ba46630920dfc63511d20f5433641958cc600cc80b91c1263a07fc88b86010cae157c2a882a1088a39e4182818f032a06fc10d863f08be000444e82fd04a1086e30086570c6a334c10d43058c02195c2ad84450f4e470488b90c3183a2ba423191010c6a48fc10dc89b11b623b410d88f085430d641bd81930332065c3318293238200cc98e911702421934300861d02ee111486186830912313c247923b222a0ecc2798ec7054218d400082fd052a4aaa17ec2210b090a8654a83f3054248cc19a871e85431304318830505fa0a841a0896112ce257c48c895912b617c430642a186961b6c14a82a11b9e303c1458cda86b300cc30086570ac20c5c1ac840107a2063c0df8339081718d454e43d18066405c8e082930a724c7488b86010cae156c30e9337024648ec7d692051536430c60e8135117a2ba4294893905be295c1e988d686b300cc30086570ab6157c2b08551263a187420091172382102c31a83591efe0f440c780fb037e09d49049196881700cc98e91c1222e180432b85610aa2102c0c781bf04ee42f41fb440b8c02195c2a8917507a3180432b855b0c3a11148618489151a048c1e88a9a88034e1401943f98472161c6698cd50ad50fde6968c8902a62e820dfc0cd00da06fc1fac11b03550f5647b88fa8773069c03684f4876f43f48e181be8757046c89f434b98da2e240a98d18858324ec2148942851b365431a8d7683ef0f3c91c41b387921bd20c2c0491615054636f86f481eb135c17340a1a0462a4a019c033137600f40508435006626e405089a3085a239418b8927061e386202ec05d13f210bc50e405d885a27fa019c0f500ba00f40d9803301420f4c0a8899d13da272432d83a1030a279a0a8c49307fa054427141858b3a17fc160415187fa1c3c3858f21074227244e38993080216341f1853f138503d602e803d036600cc05084d71fb207dc22c8e7b07a6397472684d10e79017601e81b300ba23d447884930756238202ec03300ba03d426b93410cc21aca07ac05d036605444e689f501ea25aa0a8c05d007a06cc2cb85f50c861da479083a1050501760d9803d0066028402e815107fa0f4c21a8e5d030a398c7e286350ed238a4790834b0a5d06161fe859706aa38a47e286f90eda1da43b786e11e42199c1d084e7132605942b98eac82a301744e689a107421c0438b86e10dfe110c30b8f5911121b9414689f080bb04e426b8447030a3dc425e83d3086a01747e2876f0cce0edc27184e902a220aa1dbc48f089d01764d0888909a201720d9c03d014206cc4d289ad135609044c741b3807a02844d68493036600cc26b8e79131e11644d583d309a2008472c41b3814206cc4d289b11356162c439898e8367028401e80330d8606cc268898e836702844d8803d11c617d401983b712b60fd41ac824913564dfc3b786670eda1c5c2c587c90f8a263c1e9846b0366457a1dbc4d70f963dc420684a7131e0f4c21a887700bb020c1fb403380662394019805d11e50c8621686fa80bb0284190803307f223b41d1859300ba239c99a83e70e021ba420582c591ee23ba02ec033058a028401e879506b623741a48e27197a114c1dc83b71cf638b402e806107aa06fc20fce2909c235f21fcc03d0642134c01982c507f2239c99a87030ec223c42ee93a711dd0fe62ff87952622405c46e88db11360d841a482330e32166c9f986c70f1a2382190c0a111c600ce0508033134600f44de84d30bca0d344dd90a70eba1d5c3838f3d064226cc7c48441124e1cc424784d908bd0c8601989bd13760d34162879506b6249c18b86a2806700cc050803d083e0b14190835b18de27bc01e842d07f10c863ca87a3139627cc37d842d13dd00ce162841f007a00cc3ab84d506b63acc1a685e5062e382c1908493061e3edc4914321869a259c499899d0e320c8445b8a8b13cd135620f803d00661d5c79e9335058a1e544e380330eae3cf499a87950ec2199c269842d22b6272220fc0a1135e0d34050803d09a60b144c786cd134a1e541ad89ab05420fe621a8e28858b0b1447282c511e6028401e82c509a623d447188e11f8a15f43b687690ede1b8433286671d5a42640b28eaa875713443c743a1898e27aa162c0a1007a10141d089a3137a26ec269866b05890e8620280a1007a0e844d789f31f8a1784249876b0e0e1cc449a43a189a61794832875d0eae1c1c7408fc5135a124c398892486431a7c3a94307997a1b620e9c9e512ca0a5445a84d51261028601e83f90142074a10dc86308d223ba0e9c8e511e223bc2e488e704822382050c1d3007a0fe4050821b0b920ff2050c927137617c418785e1014222ac1be9017136e26e41d092ea81431784493830f014225741bd9017136e3ff44dc40a1861e0d0438c83630f321b1405089b68437074c1fc8317007a168c19085ef0bc20c1c20f90170756086c1ac90bd0cee1cdc1878e0a8cef3adc97283cf1ed2450a1d5c1d307f2107c9079017060e))) (q (q (ReplayFast.packedGroup 6 0x5760a6801301ea42c4148414d854203d4009847c81eb00cc00980050b0e03d484e93330c361114814863b02ba47040a693f702e2063c0c8868503fa05dc27f8e3d04ba49ac0994171830a0a4c8e0803302e244ec36b80f9035505760028013205203d484e815d038e1a140f282b482bb069c89d8170829b03d40098005213a0b9c260902900664ccc0a640f581ea00cc00980050326427406b815d1f8e0e04932809102e10576002801301ea427401984450526065c30d815d0c02409c629848c82bb00142c380130c7603d40c9909d0332065c06b861b02ee0e0414880cd04ce1b4414d84fe81eb00142c3801321360574002801301e905761b08005002600cc0ae8fc7070249941f0801300663f1c00282e70982101414182e91c460a0481b415d800a035c0ae803300261804002861b088a2a34083415d8026001417384c1029b0f44711410b84a22382014cd751a4a05345cc40058052042c00240298066004c002802901f23b8c0eb815c80530014014810b80660d6c00981c103ea445c0c2830109b2042c1fc8e70805307040028033062a445c8cf837725fa090c7f2813500510c562e180050382004c01991171fae14220ebc5af1b4d0706002801303820d7c13382b48383004c01981c1006e1bcc0ae41c18b860576009815c82e3004c148415d889e3602085ce21190205b45cc40df8a1a037c0b8816f169d025604a841502ba05bc62240df974a05b464640959a6232340ab8e328053173c1914005802600cc00280370ecd00160098e23000a0d6c06f813908a606440c9835f04920cfc00981770052101c7038e3d012a309a06fc0131c4600141af824900660d6c22991c10026352406f87f70f5503de29c86e681bf119c0bb819703320ddc67c84ff0216037c0fc821901ee07046e086890d2a075c655400588a6470400981770a12170c1ec8459031e064c0c88243062a001222cc5090b860f6422991c1002605dc97e9139216607e40cb819909fd114e00980330542114c9998037284a1d6a229c2a10026114c1ad81390f55114e15084530272004c3d544538b861422150c013020d00a620280d907f21bac01489f322ba0a821e2d37b15fe1212170c2e102aa34420f4c1e9078a2dfc0b58c5a889f32ac21dc1611c69107e0a78c44882b32a46a381551c650c168dc8304881b0d1420a428b99ea377c7108e050516308a200c5f705810fee42d815502b22d321e8c40505d20f421fcc6eb098e0f4a1eac4890bb21f0a1e9c9d523d223a212ac72d256609521e8c6eb05be0a06096828111b90ee683f8ed10701086e10d81612585095612a8d6a86e317b44aa4359883e38b21a5cbd713d90d0601387bf27b50bb604982ed08390c8e24380450f810c7644f90df116d0c1611a81c504e90ba62f593de85bf1bac202843b01b1004e009866084b711ec23c419584b6145c25740c5818a33f2017c02f0329071684081c50539093e6bc824f1a5108963018224858b256c4d6854b12490a8649a8929124a00a449b428d91d20d044b0419599ae35da06dc0db032909563958c48849f05345ce421b9872053c62441bf9a02138469441539a4e32140a98b9a832b32145e9828c818b0554623409b86e22222036c0d707f100be0178055829e058461e402f9a0e05546284013805e03ec0ca805500661874300918b088a4fdc22f811308c62a3407f91d50136004a02ac0330c3a1804017918b088a198c9fb80fb00aa48640ca806d0c6a18c40ce8a8d0912121422d80c523fa2b3a07dc3eb1cf2198a02ac0330c0200bc8c581950c3a111407d805502262a3207dc6630066111401783170c02462c30e8635037e01b6318863500661114300802f2316168c0ca931d0c3a13d40368b070e7e44ec06b81a30842176c07d9209221d033e2228765262500be3318033088a00bc300861d019e0dec12a845f0b62118c127821a84ab033c326837b0cc600bc0ca8033263a180430e84c10c62135c21a82c504aa13d40ce92db218612149f48b1284ab0b14040889b11c623bc46e88e711c2166c11985730db9033e3318317006618042229405005e065498e861d202e195c12a855f0ab6033c73c80e90f4e18d454682a1086a0b1409a82431e020b7c5a3428192ce0c3c48c402f805e198c0198445062e0654300861d0226117c23185b10f4e123c1648055024e03a4067836106f619341fd819d236e313c10d92091efe0a0419f800108b214844f682950bc216d43a58e970d5e0c8c174896d155d033e30094050c3a195c9b48551151a215c31f40558066111422f831702c601540008294805f198c26b86350066111418b86010c3a00bc1bd80cf037f2a3434284f101ae07ac54140cf805e0dec33184350c6a00cc2228317032a180430e81bf01f6033c108c3d30e81033e52b92090bb60c74563406d857e033c06b92b4805f198c26b8635006618042229405032a187480b86570abe156c3d38255151a03a409a82430542127c16f845b03522f74017806d04210b7ea03845b14090a8622284611dca3b6a12ac0330c020ee2128c99d061e248a108c67b0315036606c89ac83a7348463c814b1ad506fe0d1806d09390656019931d0c02065490c85a32316064c0cc8197037e198c0e982932382445c22286f7091214e491d91150842084431f824f800223ba108c63508b6) (ReplayFast.packedGroup 6 0x3f4766805908b1030e001832b10aa050c0dc8d0d0656000c4e0887d070a21544ca8257070a21f44ca89c113a61ac404184cb053e1c042d485ab0dc21c5c061432b837204040018353262a0cac15f88d703da0912195d09d02cf0d4c93a8587205e4b047d383008203000c08081b90656059c79f83d3062e1414009858724ea3c647d3830126460b64013806f04a9141615f88d71bcd059e195810106aa18d40dc884507a60c5c2828f4520fa180479b8c0d2276059a282c2bf11ae1412195c1010372211484e8f5307a60c5c2a9832b241e4ccc5a882bf11ae3cdc7f186ba865706e4422832d065613dc0f5883a8aa7409c75c82bf11ae14c433d8de88a17142c23f905a82030a340018855028634b4001814310aa04042a981b9108a18041e9831703d6177c67f45538c6a4f02080c003028606e41e9831702c5000e422861b09ae156c389910d1ee20cfc7ec921109d60fac08080e90006154c9738ae4800717a44ec8961134e000c474455b89ae111c25e85538372135c626454d8ae217741a487eb0c510a7e265829e8a97198c7a945479f7e381a29fc361034d07f60fe892a8a6f0b74002452f8236485a295c0e925b914a63558bd88a4b138470e4517845e0aac34d44fd8b1e149c2e99386801704b400585c10b7e171c38184fd0a9a151c9ca450d825a131c8e240cf8942033a285c3151f0d0f261e481028a0f0f3c28d44fb80823ec227bc44507dd106e2128b11083513ce1bd8005007a180440644f18b464cb401e44ed8bba17ac99e44e98bd6141c8dd40ad83264b0203cd03100f202b2273d2590d724fd2204c4ed0a561c921e0c5d905e502de11d83c0801302dc204800889ab061c805817c896744ec0e4447988f206d2257c44f03450ae615c8b8080f301e417b431b8636411a253c5730b02220a242c2ab114511ee222931288f33fd40e44477a59e06ea235cd8913410ee627782330d81011e02383b884b7011c12d43ab808e0eaa234c04727310976023825c88bf011c45e4459808e4ad2229c047261d113e023913e8847011c562441f808e289220cc04725b5105602387f28803011c53543f9808e4df2048c04701210fbe02387a6810b011c04243d1808e12ca03dc04700f50f160238f46876f011c96f4399808e40e2038c04700e103a602380e886e3011c8d74323808e465a18ac04722790c06023867c85f7011c3a642f7808e15aa177c0470bb50ba61a4896685c30dbc49b42df86924ea215ec9ad08d222a2150c8971105029e082810300360164053429f825a0af2115c39d03cd086e1158e8a8377007c01283ef0375044e2e3811282e3086c0b888388163090c058429d83b225c214dd0cd1fd50a0e0798f37198909ee2ee93a70eba1c1c30985890a4e0bec3ce42758aba315a139c0a7007109466788d9c812f022c917805b012d093e1a48964831316f443c4097a2760224045829d003a025a0bec24f02fa34340c48bf6849f05f46c2424d8f9a1fd41ad422386e6227a0f5d13b0072040c974810483674eb48c140338bd600ca0a5d4051581045e1688822822717e423b400b898e002a06bc4c70e71011e0898047049e011402085cb0baa13c427994050f5a2a7c4058805100e1494592406380c64f2a023c14b008e467c08b40478296011c14f824d0bae035c0f582f70501011e0a581b301ae18d4128824d0446011c1cc855309ee470492782de84a318d406b933f24a6445414d41b38296172c2ad81b31652414c13d81b8849b09d40a541b3835a172c2ad84f109e64cfc066827304ea198c3278ab1053610144f689e5091e4c842c88b2d14861a643db8525147d052e1418a67049a0a8414185cb0ab6052c31a864f0365052e17085cb0ab6094457b86570cba052a150c24d01ae198c0a54283849a0a0c15092450a150b86a168116849b0a0c53391e3050609340f582a181ae0a7e3318b28849b478c14f85d705060bcc1268a83090a47f214fc28323c62ca414f8cc703d50a7e14185d705ee142c03782a085074aec594427381a21ef426c4251808e0e642b285d706be0a7c5f88251162d09362b2855304e6011c1cc84f1049907ae2eb84f109ee0a0c0f542df8bae0bd41e24251844e172c2ea85d70ba2432c85d87b88447088c128428385060bca150d1f1010d0a6e27884f30a622ac458e89ec84eb13c427983b684a315942a98275008e0e642788250849b2adc561824d10fd088e02383990b9617542e884f104460bbc2944283808e0e642a984f70446493a140c005037109ee40b865684af0d1412b425f809e012421f425d84be108a070c0e1122d094656e8af110fd093e027804d0a6d052e5688a970296057c55a919914e1086e095812912bd015e3438056841321344228493108107f6492842d126107d614e81330e8504960928b6083cb2ddc42541d78e8a2e9a0e9c837092620ca0e0c82f109a0c3c41841b389e213cc29886610cf62cb20b8c12d108505961e7912a82bb2024170841f18b5053e20c8a1a818b09ec062814f02c230da0a6c001004103d6127820902ca053c5af40b195d604d40134005862e0012019c5f106e1004e10d81d2800b05340098033000a101c07a846702ee05740c78191244e32ac6138cf901622ef2002c013006605340ae81932666049c00290290366388c1fc83d3080a0b7c73185eb0801)) (q (ReplayFast.packedGroup 6 0x1b3c726409381ce223c09f400fa11a0f7c795821f0c06167c97a84450dee047c032800f083a4a0c04e8790801f111437b811f211a180c2cf92f507be3cac10f800f2282148c1f483ed05de0c54156802705ae4fda03dc2bf1daa381a033c2e913e5018e1a9800480b7125c031811900c6016c4cd85c900b6019c98e80a3138e26e44f6847313a5019e2e4805b0b462594996918b0bfe13c44e388b51372220c25389e50e6a185c1f2822f1ded018e24b8063007601ec1f580672656173425f81270b92267c206888680f7186418f806300b600ec30e807b24324c741b0899b138e22d425385b707ca13dc22286a50366279203dc05b00ce028c4e989c7133626e423989ec80cf018c02d899b00b600ec45a81b71105018e02d85a300c6447c033873f1e9a220a031c2a900f60df4051823d00c64dba03dc07b0632172402d89ed00ce235c10a84c313721cd424984731e7a42b438484e5035a209418c407b8126168c27b807b03420264212407b8632172430e85a3265a18041d3807b03ee472427a84190c6218cc666407b89ee168c90c809300f6066421080998fd2001203dc61d0632168c99686010b921cfc03d841909e901ee31885830565016e18c805b263a01ec2d1873f265a18047e380fb2432187404c819308321a142c18633268a14c433d82688133168c39f831900b63f1c00284f500b6024c2d186012432187420d87e9064501ee2d1873f0632016c7e3809324324cb430080fb0c3a18c420c84f7000a1fa420d84f480b70c6404c85a300b601ec8d880b908420fb41f49413281217fc39f82468173016c03d85a32362026480b837d007a02e415f83fd1c0502e610a83b510b1027e26d8e0280f7016c04c90170042066403d83a5007901ee04c90170332027c02d8319204e0dec1be94090bfe00842d1861d0c6a00f41ac830900f649dc3d98ed70a5901ee17782ad05a646aa02dc0990172032c30e8319013202e402d84370b06168c06a85ff0dbe113c0d1807b202e1724211405b8632026481380b900b6405c1be85ff0b46187428e851b0432072c0fc84110a320734319927b000902e621f83dd0a0d02662d180b906fa028c0c58f690131062e051837d26de493457140b9831600840eb803d0172067c1d2829315c6066489286be833f0fac2ab83190b4618740a886df08261f84325863f083e12ba05cc18b0042168c1e180b908ba1afa05cc37b0b46187405c83190316075c20d864b0e7e172420c80fe81730c640c581d7007a00842d1841b074a1b7c325861d0c66113c2e4803d0042168c20d83a50e7e0a9c1e79215033e02e20ebc0210632168c32a86390aae00f420d83928317075c1f583ed07d2155c01e80930b461cfc18c82bf000a1fa412382c303160cfc31a8353045a381c10a888110b1062e2e680050aae1304010863b05e64314230821b0316091456585ad01b50b0e18c8293238205448268ae30332483c31a82f2848f00142d1861d05863c1415684190c6a0f04862912909e9075e01e85a30e7e0c6415f80210c3a0edc1618f050d7e18d431882f708360f44002824703ae03d4249818887a30afc1a58ded0612075c123c07b048e0b4c1e8441b82a2449a1dbc5a3076e0f0e774841a876f17340108460876b2f5c0c482ab07860852153c43f2282032c1da8ccb0a1d00ee49985a308660df499585ff12620edc30c85e9054e15d401d892e854f168c219837d265617fc4988319054e0edc30c85e910da00ec2b9886a854f028c11a858720fe0a9c1f68ebf000a0d5c57643b792620c64219837d0ab6154c2ae82350cf2161c48d83b70ae615322adc55b12411576433855ba50a00122a9c9310aea15343ca89188a9b10cc4988319265617fc2f4837d0b46001498a891d12c6185c01d447389261cd426186ff1e7a1bb4384931f08e510ce18c85c91262168c30e8933113e248c49485731256090449392190c024cb4191844506c2246416481b3046604b449784330d8e3d6a288c60b06ae45ba282c44508b6122224bc62306310e161698322863319cc018896512624fe445a836304660b3c4f786631f8e27b42ee89ef133600f42be93aa855b1f94177409384be024a0f7c34926964522018c03103dd07c62d1837d1d5100c60f888f90cc60df48138fc7055a24d444f8933006224ba156c6631f8e008481388f906fa0ab445c89f3137a27a40f98527092637749c48e6c855b198c7e388f906fa0d840f884d3059e409c15689e70a9a22ca156c2ad13762b5445542ad8ae2409c13d88b70e5e07cc478822d055a19ec9c742ad9f7a4e246f0422d869607aa0f8c67303e2198c8138fc712d224644b3822d12c609ec4ae422d8ce6134c4b441f18ce625820f7c6631f8e00f208cc67312d100ee0f78efb0e66028c01d92bd045a144201dc4ef0b12149c0f7871d1df60c6439983e11ddd00c6293858f0ae21774269879d274e20848c4803b050a07c43ae82ad0926125c01887070f620464975430f91ca249c18789ba865700844f6429f890e1114709900c853b1bac7484297853a285a12bc0750fcd07ae15f8e0683674fdc795908d05a640220bcccdd02f235f2097c961025e2762080cd0d1a5a058462040c38202000c42281b90656050c06183570b0e095c0f581b3030e00e41bf82972105095e30d84f705aa127489d803902fa) (ReplayFast.packedGroup 6 0x200a15ec72719990ae6091904e80db18840364041808200f2134c62104d10ace33c8672829702340a542ad956638f2081c0fd0206114407183ee855302cc19142658c6a413a004c3bd001109560dc817e845711fc1914025804a08aa125c9d904670dcc49540718082030c038938482c71114244848d093e0eca038c24b00821114038827d108a18040b18233073206e418b83d300260954132806f1e723032119c0410465058e020824b208a1114061807104fa18040dc837f07320c5c1e984d902c5092e3008041088a030c038827d03724d3412582a906fe0e6418b83d304a90aa61258041018618049a681b9088a01c413e837f07320cb418b83d31075092e02080c30c024d34038827d06fe092c02080c30c024d3419686631d09092e02084450f7a431402c913b0c0206e4422824b073203ec1e98f851819092e02080c30c024d34119cadf00e3274c03888af21a62582038c071069215c43118041108a22bc11984c915ce24aa119c041108a4d1c1b08349063e4b9c20084c1059218b47b6904880e30c7c02080c30cc61944468404193a64c7445780050c0201044b0844507310106119858f000a05dc1258041067e0d1443e869d0cea005c26089d5080e1b0c4958211132a27041b1854f07ca0c944e783ff0d8d010600286010c3a24f43638323263a24ac1b182d305aa180430e89d5103a27442ce80410ac621f411d858706ae182c03882788497275c11980050ae20d2412582a91de61d8c264862c85530d2449e424b8c021a9c2268401028e049c1648f7f064e130442941f183e21b2c9b841d780c6075a0b3c3990705044e1258464811f023c07983a3022504661ab869d0b0e059c10f811881631e2c05842a79e76045a14dc353255d0a3e075802684ff0c5c0e0816284ef416c89240a98356069406380a884d3112c16c82ee80c7018c002906b21560dec330425f8e021db478884a884a3461482d8d9c849b17742498fb6805b1314016424789ae01f2122c20f26fd08c66868c5702aa35f20b7c16f0fcd08a67de81e3253a08a4138422f809a4992022c0451ae1087e2b0864d1dbd086e263842d1d5e4f6210cc4c307ca10bc1ff41f7842a07aa0b3d02f0d3a0dec0b3400f875e003a0f8c59927c5075e1c388be80fb187c93e92111fb2111c177807d0029024e18b90c506ae116413b4015802a024a0e6c0150559072e00a8476837b005412641bb802a06ea058c015016106de00a8512836700541a041a1802a0f520cfc0150c11062e00a8680830b0054338406b802a01aa0afc01504fd052600a82e4822f005408b4147802a28020a0c015103d046600a833281f7005440a40f1802a204206ac0150fe902de00a87e8816700543f240a3802a1b5a04ec0150fbd026600a87dc811b00543df4065802a0c02027c0150d21013600a87b4804f0054013404b802a0192024cbfd1bf501162928e18808738e42708e36802f005c331403f85f6136200bc015000a187400b90170bfe16741b0837b06fa010c02d858706ae182c288803e808716742ff80050c3a256c4548925059e08cc2c7804306521b1c02088770b0e1c4c4d28419131e10d41088aab093501062ba8516807f49b43e391ab016d00668e082930a71005e00c8017000a01044ad896112ce016c01d858706ae0114451837d007e4992022c527270e3bec39986d312b10106020803b1249010600a80190b1213bc0028041008a0d5c100804b00920134290853105364e447f08127025a1fd44e4404d8c3216247de89df142a15bc9c883b9025a0f8473c89c880970d5c1c58fbd03c60a6c17c40498a4e0b3c2c4823303e60d8c9c39393103a0c2c391812702aa03c4334828f011a068c8e082930a7231a2022c05b057a21da020c2cf000a0df42d2931d0196010402d8877134615d41a2823100860c9c8f986c907c21c0c73c850d1349010e093812d0d062692020c58706ae41fc01f89ad13461b0c4c78241134900fe11a83468033001400c867506ae130401f837d046a26a40f882b924d500fe459801712c618642c78233135200ec1b189d113ce1b0c4cc89c5085e15cc1f2832508121b1c1ff89da8033016c4d44017802a00143ca837b262a0d4c16884f3205e0cdc76f824300b6087487a8021135222a415f88770556005c49f90db1285005e15581f31b8d005600b80150f9d005e00b803f008a097c20e87ca802f1f8c00a80d50096013c06584a304be011401f8041085a02642944015830a097c06a804b0092011400b8015007e0104026804f00325024a068b850086051c0d187810f061dfc3be87770a4e04b4475809c8087012c024804d009e00645c2940d28120614233803f0082028c665825f01aa010c00b8015007e01043c088450f061dfc0a087730eea149c0f98ddb1aae333c6018d17085a02ca00cc66104be011400b8015003200fc07d82ed09f60004a07880081f7061407d804b00920134027815d03d21ef453c40fb81f6012c026831a81f7097c06a8045002e005400c803f000a0bb4a07877a81ab05dc0de8049008200fc01c8015010e005c00a8177027e00fc020855504ea0d940af832d2351032e01e8844817339ac9c58e5481470de41c488d307890276020803f008a10743bd80390ffa012c00b8015009e0c7c0a4940d0ff61ebc079828319da138425182508133)))) (q (q (ReplayFast.packedGroup 6 0x964129817501da001a125c089053a0b7414a82e7098221144ca89d912c2092c1f2831085b340042608089108a0a740958295132a27641f284ab0e061dbc9c189d2853b06e416e81cd053908ce04482952682135c4e08089052a4d042608845025626544ec83e50bd608cc81b42958112030a085c493031102260098089035e06e416e8d9f035e06e426b810b035e06e418b82231ae21e2414a410b862e042c6b84089835e06e416e827f0982131c26882f105b2088c7b8813d0112313216cc1b905e2050c0dc82d90d8613ac9738283029a24c216cd2e713210a1e0a181711a1909fe0dc8243802619848014223862e1bac6b8421f800a004a0eec1711a69073600981af1381046608c93d0834313340958fdf238900462d2907b002101f61e5807c8337159c6d340358c5618b42dc85bb0a8600d419341878a6217fc6ff40f9883a0ea424080f906e2120c0c781cd014602dc21085611f5d05fe0c48e0681eb0b4c0ee927a81b3061c00940b182fe0a1a04cc0171355018e6f88c090306359202ac3bb126101260248d64808b0d6401781a102c205546864043808a0154766804280ab0e9432c8635008a026402a913b06c205f40094045808a004c0d780b100c6010a058c01301b202c42d382111b2d03661ba82e08163088c45d40458ac20e9432c86350b46193410f8f3f062e0ce40228fe3038203649df831c81330e9432c86350d86050a031c0510cb101561ac80f500aa09fa028c64d0cc100960dc800500a2009485581932719014691881930c4900960dc80250326018a012c1b9000a0b448e08243205e066c0dc80051dbe40bc2b48243016202641cc91c10c6201441ce924f004a145400c42bd898e04b43788d48851346c49fd8770850b4f6448a86fc80ab138402a427f91320d62134c5fd0e764712120c3f1004d079e45d93dd1169068621387fe8337079c93d417f851230041428c08804b00941cb416b84ea05840b58b7a82b7089c303407d86ba38d2009c84b002601f4421884502b6210401088510b163c343b48f210335056e00981a1108a123c03e8843109a20f42b983e5098610bc75884e310a21c3c370815b0372100c040817e8343213c03e8843099a068441f884f00262134331857910a23f1c01041a18026123c03e8845109a06844278d03159906860098845085a01f4421858d091e20f42b984c314ca138c42382190e1d066e39a883c802721340dc80130cc621140d0875703361d7c38b884f0ae2196481384271092149c93341a1909e17742b8807d10861334313419b8f262142014c1b905e1004e41e807d002605c40cd8843099600a40dc8d0b09ba2112014c07d002605c4426819b108621140dc8241085e21046a486350cc213dc23d8697079a13d48e4802e8027066c009909d215621140dc8659062e07049298028802721340cd807d108620f413f8635108a06e43308241108218040d082691fde0b64009427f8c4a06e413f419b833621440ad8841109a01f4421883d048221120adc07d0286186c222860101d2117c0ad42098cc211f20cdc07d108620f442284911e6a20c20adc07d108620f426583e50ae6213493781431e32049c79f882d1062211421785b309fa20a44248587082901f60ad819b0412180403e420982b6212c010819b20da20fc4228209085a20f421a84d11cb1066e42584d7107a13040ad8845085e213c42686630c8a0af20adc15b10962144422884f09a615e4426415b907a135c0ad883f1096111c34182ed221a066c41442ed867e212c17e883905da214217ec4d71ee220a40ad883f1096111c41e819b810610ac25e8845086a13445d7415b90962114428884d0b92213c83684c102b620f4420842f0c8a066c42441cb8732072c0e642ed824e0b0c41842d9861a411c0e042bda04e21220adc84d0bba191c425415782b6055c5a741d780da445415e81b906ee0b641bd81d704720b6419d806d1e82024456442d9a6f201b215ec06d26f242ca06fceed0dce27b2036c06d033e06e416c406d857a01b432f80df00da1362174c2111cc50b6615e806d0cbe07a215eccd305ca0af432582d8857b334c172837b0372334c138917b00da0b9417482e506c200fc15e42e986f60cc4168910120ae1272172d34320750b668bd90270a6219ec73a42d7834e05f4422404380863612145c463088e0a2c3d442c986ce0b3c2fb84e6857317d422190230eae18b429e8541200d003e1d7800f090d0a8e67c8a5b1cd50a7e15f8546851702ec14040c38082030a110c1b923ba368c268899a817702ec31c85570aa218f41a9867505160e0c14f822105ca00f2110cf7f06d60e4c00082211ce10a7e0c991db2162106c0cb82a315120bf4000829e854700f41fe8e70851702ec31c85570aa219d432790271e96173425b82a305ca06e48e0904d01a606640cb8177223e07fc1fe828a854700f406140bb8c7a19d405d85330bf63b8c58040bb85ae18f41a986751c0e02ec09988d71c7613445f040bb8c7215642a88675012e0a8c05d8b0103724704149852f059200f415c8a9a81770b641c980bb021d0b6616c81b885cb0e4c3d2810e85b319d431c82d70c7a0d4c8e080d302a2155c7ec83fd1c76397c0998a7f04210b5e31c85510ca90b260c881b8850f37546f88287182906260c489b8802f05dc00b42c386ce) (q (ReplayFast.packedGroup 6 0x20606889110192004485680810982494c6a480230c6a036c08080bf01424c741a28021037e349a05fc27d0c6a05dc05f853f001502fe05f801111121fb43f880d88203130431a80db004600444388575023225ac2c5825f02021b842d693c712b10466008805b263a259c4ad832112b90406371895881b7008c05f81770022036c42f88a30f2e1e6c06cc2af068a036206dc02300220aac43880a103e22222068c911019205dc00890ad0006085443d87d50fa227044af85c504fa0abc15880cf24a6036431a8d1117da034469f40d99a02349c5f180d1836210b42189062819f00448568007017602ac33040c98022000c06480cf0b8a07346888d010c6a0bc2067c0130022033c43e8345018604ba067c011035e131c3c48d111a1618d4680834510e90326009800312c2257c3c4895881570df40d3409d813a2732050c011000621ec441805b110a21dc142858d27b221fc380821910e902769db892880470044001804110fa25844e989c113b20d1409682c31255001e00281b9000e369c002802303722092011c011251e008a045c0110115008e00281b90045024e008922e811b0044947407b825a0af469640738bd6110c24980a080cb131c2a4405183260a42012c3530049013621a83a4808f0044022c66100f5010e15f817e805f40bc00240298422080a011c0071a1a0bc462b81551afa18d40834015834a0362008c0150006004401e81b900520bc401180110186161c1d64029802a000c008803d0186161c3aa814280470d5431a8aa680230054001802906ae1a74021802322460a9401784f5038e004400d81250291004600181c706ae161c30d8010805f008c00a82a5224600bc30d913b21f6021c00d81a31036047a011c043005e000c0228023008e44ec0d38b03035100461fc809d00224f42023c02300a200a2011c045005e0a4c8e0802322764de41fa80a2804700bc014835705260114021858727a2054480b82290046011c34b846105e61124a1a809c808f0a4c0018357002a186c1cf91e5071a007c0e3860f27aa4fbc05485cf0755008e011839f21b901160148357008a17649f7802906ae0d940148045089600541ab83c1023a010c017913b11290116021800300520d5c30d80470b9e013423080510a564754022405186ae0d92026c02906ae47048268f6f005e064c1498461066a0e7c00f921d27a214ec80883f70cf60fea023c0290d3a186c177864b27a1010e08c8028805f00a408c8003028600a401781b906ae0402017c00302e100a60028029005e001400381b9002a0d546ce8d7d054a315c1b2815521f63432017c005000e06e40178317000a000c1118d7102560702017c005005e42747b884c1091e0134021806506c2005400180070372161c18b8f37044601440238d71198a0f84187840508e240da032c007037208cc6c2404386aa000c93a909d0372161c03282e50b4610d4021404d800e06e4686402f800a00a600381b900060a1a00ac02f000a013400180290286173c2ec845f1e32005403781b906c900a60178007005206e41184029805e001c01481b91b4d00a631a8028809b13dc026404f86f640ea026c02f000a00bc00381b90cc2369a017d3d109ee00bc0dc80030b9e0b5416982d102860134027807325ee405c06784d5002501ce01782d505a60b44026804f0006050c0dc835706fe0814307839107e601cc24e404fa43208bc1bf404d805e0b442ec85cf02ce2b6c001814303b900be30d8587005e013417b82370476023483f81190d3a0d5c00186610c02410c1f7841905aa158c02781970032431c0d98fbd0156445433d821107f6054a027c02f009a41fc08c85870c361a74330860100061064027825d06ae0be48628458809f13d434e404d809a00bc34e83570cc2168c307864d009e334c91f913703c206ac0d3811b0526028a027c5a3222e069c89b80c90021013608c802f0cea130434e83570006186c33085a30c1e18042958cd32226445c025c21101b500be1ab855f005e0a6c81792c101ea04c409a819d009a158c025814a805f00bc30093d080970d5c2e788ff0abe15a42c3861b05e6024c866822728664794256402f8abe15a434e83570b0e000c30d8419005e01cc66a827903c6111427a8293233e4794230402f8006161c2af861b08320d5c1c285690d3a0aa404683e9071e0bbc576866f03c21a5c250804b005e335402784f4805f0d5c04880d1042200ba04cc6611cc5000e00186410cc240a2001c0030132010404c89d8813f027c31a8dec813f027c7004099800600142e48253042210d4223902909ae39e404c81470c0217fc1838259133626744c889990042124c728425989a23972129c003000a17244d889a10852134422384d70e2611ac25e8435175d000e2e484350422000c0dc8013049706bc6cb42478962051a119c01304661012003c0070e1908ce1b9800711b5047e08f844e83ab0afc1a581758cc2381a044c95b11520d8c4924007800e02244ea82dd000a09fa076d00300250226044800705ba001412384eb0c020caa044c00713da001c4ea85370026001c4e487891339001e16e8005000d020e159805a800f022400182950cc20224119833f108a0a7409582d904960d544ca887d0fb61f5c4e784cb07ca020c2c081d509561c043828f8f0dc21a8434685e70806) (ReplayFast.packedGroup 6 0x1bbc20783e3011500ee0148601019500a60568029015239aa014c0a3019a21a403e86010926024c1a784d300521d5c3b08f3d0cce1a2c01d89490f2a074c7bd82c101260d3c2e690e9024e05cc49d403b8926024c26983a1238a250c095803b03a50336051807d019a124c49940cd814602b401781b920a220c2056c601004224c4051c0ad00fa028c2498601005e036a056c07d0146124c06680ad0c26180426980dd0f2a0dec08e80a903ee2d44221812705462c9c71e830304d1037624980db8372004c0d782508147037406d84c1015a01f444290b70eae3cf405187950106272499a89ac814703740568885069e15fc066807d0c0206e442680a3035e06846d389c90c96050206ec07d0c02173c11c802f0372213405181af1b4e192c19e40db815a134c0548e70819b02a406680ad0bba3d4c11640cd815a17742f288f10bc6225c4ef40b5815208b2056c0a9023a02c401781b90156369a017c37b005d028e0d7828280fb01f430089b480fb01f430089bb0bfe26dc49385e9023a22ac4dc85270ae24e1c27e81f30e421e743a884db087101f6300807c808702a402140958092036c71a408f8bba4e9c9cb9034808f0b54075402b83e61654047401f815a40ba00ec0950a6a011c2fd90b1019a44ec703824904d609bc04391ff003e0a2c00e8b231a8e32a46118dbf08b2037405a820d024200ac0918aa307ae028c27c8e7703b63884349811115dd00ae6548e6900560f1c1df8e5f1dba394a00ec0470a6a0334043801d0036057c063412185ba0b8c0908e20808f011c544413184c60712058c0b103d504be16882a6825b05e469640038006142201fc003007d044e0018112824b000c1ed411f80062b22018c00300610476001854a80cf000c033411b800606f208cc003029d042e00193f88203000c2e140c18006030207fc003073503e6001850281b7000c1ec40d980060512068c0030a01033e0018abc8193000c50940c780061322062c0032611030e0019424817f000c9f540bb80064d32058c0031f7d02ae0018f628153000c33140a18006278204fc00306b9027600188b8812f000c50f40938006255a048c00312d1022e0018a0a8113000c51540858006234203ec003137901ee00189ee80e7000c1ad40658c3e03a412b813e80b7000c32f400f801e2112004c46f0011015e1ca84550481014600183ca8097000c4eb400d800627ca004c009001a015a024c00306bd011e0ab8c4502da2d9a014d0b50fa621ba012c61d007205f432584688047000c03e4017800625741a489bc8023000c18c400b8006197c14f400789b2000e003800306a600440f6800b06c9003e0f280488017001c01280038046000c00580470372004402d81930051002e33080230372000c0cb80170096470400880d3264e002c22290f70032037a005c0230372000c3308193058d000e01191c10022034c005817500ca005c01181b90022000c02d931d266601ec00f81c70151002e03280170096008c8e0801101a606e4001807300b64dbc00788d71daa085402881ab0d0a07ec05888a30266002a028c02302660142039c065002e008c0dc8007002201cc85680c7032244a47d690c705e60a4401180c71f5a099400b40738006008c0dc80650356071c039807b80ca005c3308601202e058a039c0650096008c99382ad03fa398a032c0170096008c8e082930372001c30d852f01f20ba401191c10526046c05180170372012c30d852f000e03e40c7801101a606b4001866101864c7480b81ff00ca02241098215039e228c10d809700f5019601181b923820a4c08d80a3031e0baa014c04b005101460dc8011215a06441754047819a022a00bc023052644748e0801101a606e400380510cc2005c04b89ed008e0df4988823d0b9e42b40c8840b27dd011e01181b9007a470400880d30006011c04f821500ca0622023c023037200f402591c10022034c72d810b1bf5005e02380510cc2008c0dc803d0096470400880d30006005c2168dfb00e60214263821480e7012c01191c10022034c0dc837d047a42b40c8820280a3011c02582e8808f008c0dc803d0096470400880d3035a016c0ba8661008e3d0c9b7809100a1011e003866101761304008800303aa011c0fb80730311012e0a880238096008c0088208811b198415a404b8096000c01181430022030c02d808d0c6a024c21a86588127004402580030046050c0468635204e18dc02d86850c36024c21a852b042220d2049c0070022173c3008125196643bc17a845b249d0236011808d189902160088003042a0d2c0c48321121d012e04e80030046050c04980c3010a004402d843500060ff4025409d804602140f440938046021433081e8810b000c0e38007002201bc91290c50291008e0118085000e004424e8bfb13ed0216011809300220afc003861b017603fc31986610b4a0212049c63501261d3a011c0231c0e027431a8b70813b008c0624097802225941a288828047008c4b289d30006271c0088883068a01ea011c9110006008c0b880a1017e130404e812d12c204644b5858b012e0d84324849112b1025e0088096813b004448880230142000c0b890ad12be02ac00880030b8a027443d40bf804602840018171019e2442050c011000608540968081890a21c2011c0c901a2020401184c71a85))) (q (q (ReplayFast.packedGroup 6 0x22ec2c580f1113e22b42fb8d05115d00a6007801106c2027410781e6801f003c08e82bf005e0474014802d008e0042014c11d00aa010c007813b00520afc09e81170f2a3c1c0169111002244bc38a803f1c52004c1258124807f099c01f8206808700a402686be801f003c02180830f2a013c97880048087003c016801100aa010c1bc8046808701740078055000e031c0149219002606e408a93ad00850176007805d00ab00a407d811b05f5003e007804d805a0de4198837b0052004417d804780aa004a007c0290d7e02b40dc804d008e00fc008814d086a04741d28fe3001e235c031405d823a013a026c04706a20014023803f0022053401680290372047435f804d115d015645788ad0f12229a027c02d115e00b44568011005a22a41f3842d01ae02b4009404780aa40bc06d8047005a00a432b85a5009e02741a6889a80ab0474016885f013a0d3c01680db008e00a432b804f802222bc0bb85a31fc622a406e842d1eee38a2023c029043e4f5c76f4043818a062c1cc402d815200b201bc029088e0e62016c0ad005a021401b827d0026004401080290ca6010c0dc81b507921962021cf37165e03aa016c02d062e0f4c711402d806e09f40148399008e021400880b5008600b40588e070ae2177446b890f231e111c0fb404785a200a401b801104fa18841a88897258240bc07a804f1e6e03a410e8013008e01542d180c700ba433486292611d82439c96a8b3880bb0044960802905a20d4407a862101d2011c10e8897021a37fc0c3800716a5015603b807d039100de01b81b901da01c2023c351025d00ee002870c806b112c023402d80520362008c9d3002200ec03d84cd02ee06e40d78d9f0076129400340118026017400889ab007601ec01684c513a500b601a801300ba00b402a803b00f61ca44414055a63a22d2016c0350026017498e88b5006a004c02e8055067e00ec03d89d3005e24c44b2802d1de61c6202ac0bf01524c747a585510ac201547698de080bb004c002803500260414084856d13ca016c02e833f255e01541008de080bb27b403d90a70eae3a047af89f0806b004c01d84a500ba004401a837b202e028a01ac07b049e00ec01e84c5094a26e44b282bb006a143202ec9f1007a00ec03d84c51372464c15c85e3000a2774127834f054100ee07780130076040c082807b022227b42ee805d0c4e1d8433387571d6624c438d902512f9017601d810501de044403d89ed0bba24c442282df130900ee07789d30076004c03d811113da177426986270ec2199c3ab8e81020624c43889025146d00ee03d89d3022227b4081803b01e61774269875900b903ce077801280bb134c812805d1ef503be081803d020626e409a875d0e0e046403d8111138e111c4f685dd020624c430280f300b6048c267824d024203bc4c6812b21d103be07789ec81e70464008810b01e504d608c807b022227b42ee90610c520d244ac412b8926105c17f82a2824727b414b8930824327b44988a2d03b225e2079c07b022227b4498812301e604840f78958824701ec0888103126225f40f788c8824301ec08889ed126203cc12681ef12f104664e3844713da040c03d91731372266c12689aa822317cc03d4103938e24c4226807b020618040888795073201c40dc91dd133623bc267834d1b3e35f401f80a91d090446081860100f627b405485f127824d6c81381110982001401190e10a0a093c24790410cf62432088c60126664f040ce8e84820704244e989f100b611344f6811126ae040a088c07b0bba17dc260899b0afa1f6483b89ab06e645cc009410580f6134c35e41038442274a079c07b118a0934460405986da0162075c1b9039103766be8c110306389206dc0291fcd03362d182888187061491481ca8177337471281811af902b6014837b017500ce06085dd12c600cc5258a7d1d7502964ac83490231028e4dc89ab13a627944e3865b1335024e13182f48117134c1a482c8811317742669034805b1c143b1802c810b00a4782407d9e0e075a01aceeb006900fe014832f007d01a60348d9e80b312643b4834321ae3db474a403b805200ae0548f04801b02d401d8013116e00ac499836f00b2003403e919d0ed219943cf92ff11e101f64fa8059801a00ac01480b50c4201649608351112e0e6409380e913be110409785e3139229a44ce4059805624cc45b803b11e21e7c3ab868f0eba1adc1a682cb0052004c4ea81af00b226ec03e814d015206e405d844526263c1432c80c302ca1d3a03ec0a91c6900ae45b803b001a00ac4b3405986de03cc0c68f5c805715c4009802b13a900ee45b800d007602d4017857112ce24cc0f789d48077001405a803b2516225c81783611266101400689c909be277a01dc96700ce27d4105800c80570c4c1b440298c0200a40658177005218042e781b9005600ec08181051e6e016400d90a3014a0b5a01dc02b02ee06e4054819a805701f4014892b01e617fc4e88177037200ec300864b06f222bc01581f3134e02149c5847919a23b2c6744085961209dc2a28006807700a44ea807d0076012c7e78994807700a42ff89d10052275403e85cd00762704025892b1d36130413d89d2807700a4495802913aa01f401d85dd134e3ffc4e9403b80fa00ec07980290bd2022401583a3010a11d42d28379047e) (ReplayFast.packedGroup 6 0x3c00692fb005e445c014822d001601140a08e07055615c4068809b082d00560098005001e064400a8621001a0b4400b9123233e05ec12d8001255e010a00bc00f002a00343308013000a005c01e856d00324c9c8e080d301bd005e00980150272003400781910326198499391c101a6037c00c83fd0042168477e4015801e005c1498014802f004c00781910326063c00281770cc2448c993919f0002008c8e091151f5a0c1407a80af026607e43a14015804a004c0078191031e198400b8015281e121c05c802a802f0094009800f031e0014330800300ce3f0c00b90c727dd0056009800f031e005400d8f7d21f20e34230401b842e063c0e383b30762431c8cd4015801e4c9c009800f0322064c0c780050cc2005488b809f1e8604c405b82f4802b05dc70380df032a1252009c1b9001f006c006800f0cc200cc00f801500260cb407f8e348027007c00980330036003c3308779227600fc5d5401f8066275400d800f003e1304002803d0ada24ac02589d9011e2742019c01b001e19840068621007605dc0028039005e0b449298033215a489432c8049035100ee00d800f048500e600d800f011900860078661001a002c02285790459006e0548107004a02a407680210152006c012865924820ad200dc01f003600ec92080391b3632840a6843a8077007c00d81e914a200043d24039803e006c09b92411b3632840438161054a00040014021800e007e00f80390042009401e8041001a000407f8002804302a462682f1004200040b4402180420a943309225021e003430840398072007c827803c807302a41c9401f989a0bc4009913b003e02a43bc86150391007e0b482f12276004c330800f01c2007a019c177005e4b2a015c41d0099007e00f8274804b0dac0388041019600540a18047004a10d4015922b227620d2015c0410372010400a80711e6e02a40e44025808200540388143259e00e406685ff0055006e00d8025264e448c02b8050804b006c22d9327006605dc02384b5026e04e49bc81930322063c891919f007601ac05e91c100b609b40fa401b808e016c15a8033008e00940238033003604e487d82a5002210bc00080a50005009602d851f227600943de81a3048e11fc152404984560a92019c033008e00540dc80130c3e016c285903d033500ce0dc80470026187c02d81e90a1612ca00dc04700aa014c00d82a50f7a0d9200dc01b0076003407c80028037015402c8015096a116c019856d00d6180c00d80488067187c02a8059002a111c285804f0942116c26080331fe23a92019c015024e275402e80c10066233c1a490411312247c2bb826080b3116c4ea848f0982001401e819f0182017c08f813700d60164019c0c121aa00ca02fc005096a091c24e847f24b9014e029801500ae00f2029c33f008e015430f84b500a6004c02f832d065e016c0cd822b21a1017e0938047098201764ea807f097603042be85dd0c5e1d5c7408eb300ba417400884ed12a5017684f898880b34624008403380662534167896280a7014c01e4055a246015402bc00100210156891932700a212d40dc805393aa122c16d4051802a06dc002404f8026030c037807515a501364ba8097127e022c510404980264f4c48b911902d60192023c4270422168c8d8803987d6168c0088031001e111c2a293d301ce13dc76380210786437201bca8102b2209a013c09327dd009601d800d0129005600a913b04a9005600a8007002a06e400980c700d1005628f80470372009c00a802508da016a012c0150372009c01b803b0d4e016a00ac1b9004e0fac0098015006e029c0be8025070500560dc802707d6157c2ab81bb0c3e004c00a80392276115c03c82990092046c02690a300b501361f8803b013e074402b828e809304b407d908300a1011e1f883eb008e012400982a51f1a09ca024c04d0d4e06e402d8026808f187c2854027802606d40ae8027006e038c1f8874f010e431406740378c3e009c07284b90abe155c07d804906a200dc0dc905308a61d3a013c1bb07e2009c7f780fd1f0e0184023804d8076012607d800d0091011e1f880b305ea077c089404380b6503c4878e06807f24ac1b78373115e0474202402d99aa488a006c00d062e00b40548e22803f05bc029400d81520d44006801f007e4394823403f86a2075c006c3510022011c703889704723b7c960800d06ee01b4009913b039200fc021404786a20b4411c8edf2582056c0e1804306ee49248234043802607248659046801b003c1b082d1070e003409c8405019213a44e1892d0112028201fc05f1f0900ee0398281020235f40028013035e02ac002801312c204a41468073037200442b8803f06c235f433f803a807f00140dc807300262584094803f00e20a340098d2d1e6e02ea01fc005051a00fc2f2801300860b3402c807f275e15f45064043802626242f289590afa49c448f403f8026237c746890a805f004c01f8043008e00bc15f836100b601147038b15009a00a41558869233a1da433284d30d5208b2026c2bf0102381a017c01306ee00ba023c0430026011c1bb8090808f00fc0054043807e0c7c02d8022807f003c017c0a9004500b601683d3035e05dc0dc80a91b4d00b600281c08053003c00888bb013a00a412288aa805300a4002809d205e217c1a78011001e)) (q (ReplayFast.packedGroup 2 0x60078293002a002c3308023002600140068199032e0e0411a8009224644540008035000609c407a9155005a00dc11282b68013004c007800d0332065c99381770cc2398c67c8c271cd613fc3738009032a3952006c01500160094009800d02664dbc162842d013100363308e3c8017004c00281770cc2) (ReplayFast.packedGroup 1 0x22003c00081b901520a4c8e08031223e409c21e911701ed00060078151002a002c00980050cc2003c01193270002009c06a80070039))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25326 : (runProg 6 (evenMask 217) (s25326,get4 s25326 0) p25326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h91 h96 h102 h106 h111 h112 h120 h122 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25326 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4540 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R (R Z5680 u102 102) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1947,(R (R Z6968 u47 47) u111 111),Z1947,Z1947⟩,⟨(R u121 Z3037 121),(R (R Z7679 u47 47) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z228,(R (R Z5122 u32 32) u96 96),Z228,Z228⟩,⟨Z1131,(R Z6110 u74 74),Z1131,Z1131⟩,⟨Z2230,(R (R Z7127 u64 64) u74 74),Z2230,Z2230⟩,Z3417⟩,⟨⟨(R Z543 u91 91),(R Z5383 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1349,Z6546,Z1349,Z1349⟩,⟨Z2602,Z7297,Z2602,Z2602⟩,Z3738⟩,⟨⟨Z711,Z5564,Z711,Z711⟩,⟨(R (R Z1601 u91 91) u96 96),Z6794,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2763 53),(R Z7452 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4697 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z5724,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2027 u111 111),(R (R Z7031 u47 47) u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7729 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z323,(R (R Z5215 u91 91) u112 112),Z323,Z323⟩,⟨Z1178,Z6226,Z1178,Z1178⟩,⟨(R u106 Z2272 106),(R (R Z7162 u64 64) u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3531⟩,⟨⟨(R u68 Z589 68),(R (R Z5428 u91 91) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1469,Z6694,Z1469,Z1469⟩,⟨Z2666,Z7343,Z2666,Z2666⟩,Z3789⟩,⟨⟨Z748,(R (R (R Z5597 u32 32) u96 96) u102 102),Z748,Z748⟩,⟨Z1765,(R (R Z6845 u47 47) u111 111),Z1765,Z1765⟩,⟨(R u117 Z2845 117),Z7484,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4230⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4982 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5838 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2083,(R (R (R Z7065 u47 47) u74 74) u111 111),Z2083,Z2083⟩,⟨Z3211,Z7797,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z5254 u102 102) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1231 u120 120),Z6314,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2348,Z7196,Z2348,Z2348⟩,Z3589⟩,⟨⟨(R Z647 u78 78),(R (R Z5457 u91 91) u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u14 Z1506 14),(R Z6738 u74 74),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u53 Z2724 53),(R (R Z7389 u47 47) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3839⟩,⟨⟨Z811,(R (R (R Z5625 u32 32) u96 96) u112 112),Z811,Z811⟩,⟨(R u4 Z1828 4),(R Z6885 u74 74),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2922 57),(R (R (R Z7565 u47 47) u64 64) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5069 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1110,Z5970,Z1110,Z1110⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z7089 u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R Z7840 u47 47) u111 111),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,Z6406,Z1300,Z1300⟩,⟨Z2472,Z7261,Z2472,Z2472⟩,Z3675⟩,⟨⟨(R u14 Z664 14),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1553,Z6775,Z1553,Z1553⟩,⟨(R u117 Z2745 117),Z7428,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3878⟩,⟨⟨Z901,(R (R Z5641 u32 32) u96 96),Z901,Z901⟩,⟨Z1871,Z6920,Z1871,Z1871⟩,⟨(R u57 Z2950 57),(R (R (R Z7631 u47 47) u64 64) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R (R Z4454 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4610 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5689 u102 102) u112 112) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,(R (R Z6979 u47 47) u111 111),Z1984,Z1984⟩,⟨(R Z3073 u64 64),Z7691,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z5126 u32 32) u96 96),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1137,(R Z6126 u74 74),Z1137,Z1137⟩,⟨(R Z2238 u111 111),(R (R (R Z7134 u47 47) u74 74) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3428⟩,⟨⟨(R u4 Z551 4),(R Z5401 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1364,(R Z6626 u64 64),Z1364,Z1364⟩,⟨(R Z2611 u122 122),Z7302,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3758⟩,⟨⟨Z719,(R Z5571 u112 112),Z719,Z719⟩,⟨(R u1 Z1663 1),Z6819,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2807 53),(R Z7460 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4908 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5734 u112 112) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,(R Z7036 u64 64),Z2032,Z2032⟩,⟨(R Z3180 u64 64),(R (R Z7756 u47 47) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z330,(R (R Z5236 u32 32) u96 96),Z330,Z330⟩,⟨Z1182,Z6266,Z1182,Z1182⟩,⟨(R Z2318 u47 47),(R (R Z7169 u64 64) u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3543⟩,⟨⟨(R u14 Z602 14),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1473,(R (R (R Z6706 u47 47) u64 64) u111 111),Z1473,Z1473⟩,⟨Z2672,Z7357,Z2672,Z2672⟩,Z3806⟩,⟨⟨(R Z756 u111 111),(R (R Z5603 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1802,(R (R Z6853 u47 47) u111 111),Z1802,Z1802⟩,⟨Z2866,(R Z7488 u64 64),Z2866,Z2866⟩,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4986 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R Z5845 u112 112),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7071 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7807 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z5281 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,Z6330,Z1235,Z1235⟩,⟨Z2356,(R Z7201 u64 64),Z2356,Z2356⟩,Z3595⟩,⟨⟨Z651,(R (R Z5485 u91 91) u124 124),Z651,Z651⟩,⟨(R u14 Z1510 14),(R Z6744 u74 74),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u53 Z2729 53),(R (R (R Z7396 u47 47) u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3858⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R Z6895 u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2929 57),Z7576,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4427 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,Z6006,Z1118,Z1118⟩,⟨Z2191,(R Z7105 u74 74),Z2191,Z2191⟩,⟨Z3339,(R Z7845 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1311,Z6442,Z1311,Z1311⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7277 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3684⟩,⟨⟨(R u14 Z668 14),(R (R Z5519 u32 32) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1567,Z6779,Z1567,Z1567⟩,⟨(R u117 Z2751 117),(R Z7433 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3882⟩,⟨⟨Z914,(R (R Z5645 u32 32) u96 96),Z914,Z914⟩,⟨(R u117 Z1909 117),(R (R Z6929 u47 47) u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2999,Z7641,Z2999,Z2999⟩,(R (R Z4462 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4658 u112 112) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z5695 u102 102) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2004,(R (R Z6998 u47 47) u111 111),Z2004,Z2004⟩,⟨(R Z3078 u64 64),Z7699,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z302,(R (R Z5174 u112 112) u120 120),Z302,Z302⟩,⟨Z1158,(R Z6150 u74 74),Z1158,Z1158⟩,⟨Z2247,(R (R (R Z7142 u47 47) u74 74) u111 111),Z2247,Z2247⟩,Z3489⟩,⟨⟨(R u4 Z560 4),(R Z5405 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1415 u32 32),(R (R Z6662 u47 47) u111 111),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2639,(R Z7306 u64 64),Z2639,Z2639⟩,Z3762⟩,⟨⟨Z733,(R (R (R Z5589 u32 32) u96 96) u102 102),Z733,Z733⟩,⟨(R u65 Z1698 65),(R (R Z6826 u47 47) u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2817 53),(R Z7467 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5797 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2047,(R Z7047 u74 74),Z2047,Z2047⟩,⟨Z3198,Z7764,Z3198,Z3198⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z5241 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1198,(R (R Z6282 u47 47) u111 111),Z1198,Z1198⟩,⟨Z2326,Z7176,Z2326,Z2326⟩,Z3566⟩,⟨⟨Z637,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z637,Z637⟩,⟨Z1485,Z6718,Z1485,Z1485⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7361 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3827⟩,⟨⟨(R u14 Z771 14),(R (R Z5607 u32 32) u96 96),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1813,(R (R Z6871 u47 47) u111 111),Z1813,Z1813⟩,⟨(R Z2881 u64 64),Z7504,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4333 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4990 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,(R Z5854 u124 124),Z1093,Z1093⟩,⟨(R u121 Z2125 121),(R Z7076 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3259,(R (R Z7824 u47 47) u111 111),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z373 68),(R Z5296 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R Z6346 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u14 Z2363 14),(R Z7226 u64 64),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3633⟩,⟨⟨(R u14 Z656 14),(R (R Z5492 u91 91) u112 112),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1531,Z6749,Z1531,Z1531⟩,⟨(R u117 Z2737 117),(R Z7410 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3862⟩,⟨⟨Z859,(R (R (R Z5633 u32 32) u96 96) u112 112),Z859,Z859⟩,⟨(R u68 Z1853 68),Z6902,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2939 121),Z7599,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5102 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1123,(R Z6026 u64 64),Z1123,Z1123⟩,⟨Z2199,(R Z7112 u74 74),Z2199,Z2199⟩,⟨Z3353,(R (R (R Z7850 u47 47) u64 64) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z493,(R (R (R Z5349 u32 32) u96 96) u124 124),Z493,Z493⟩,⟨(R Z1336 u122 122),(R Z6490 u64 64),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7284 u47 47) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3725⟩,⟨⟨(R u14 Z672 14),(R (R Z5528 u102 102) u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1571,Z6784,Z1571,Z1571⟩,⟨(R u53 Z2755 53),(R (R Z7441 u47 47) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3886⟩,⟨⟨Z924,(R (R (R Z5649 u32 32) u96 96) u120 120),Z924,Z924⟩,⟨(R u117 Z1917 117),Z6937,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z3003 57),(R (R Z7657 u47 47) u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4467 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4682 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R (R Z5705 u102 102) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2022,(R Z7015 u64 64),Z2022,Z2022⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7720 u47 47) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z315,(R Z5184 u124 124),Z315,Z315⟩,⟨Z1172,Z6170,Z1172,Z1172⟩,⟨Z2261,(R (R Z7157 u64 64) u74 74),Z2261,Z2261⟩,Z3501⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z6678 u47 47) u111 111),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2658,Z7333,Z2658,Z2658⟩,Z3780⟩,⟨⟨Z739,(R (R (R Z5593 u32 32) u96 96) u102 102),Z739,Z739⟩,⟨Z1712,(R Z6838 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2821 53),Z7477,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4966 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5818 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7057 u74 74),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z3205 u122 122),(R (R Z7788 u47 47) u111 111),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z5245 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1209,Z6298,Z1209,Z1209⟩,⟨(R Z2344 u111 111),(R Z7187 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3577⟩,⟨⟨Z641,(R (R (R Z5447 u91 91) u102 102) u112 112),Z641,Z641⟩,⟨Z1497,(R Z6732 u74 74),Z1497,Z1497⟩,⟨(R (R Z2717 u120 120) u124 124),Z7384,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3831⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z5621 u32 32) u96 96) u120 120),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1817,Z6879,Z1817,Z1817⟩,⟨(R u57 Z2917 57),Z7540,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5042,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1101,(R Z5861 u124 124),Z1101,Z1101⟩,⟨(R u106 Z2164 106),(R Z7080 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7833,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z387,(R Z5304 u124 124),Z387,Z387⟩,⟨(R u121 Z1280 121),Z6378,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R Z7245 u47 47) u111 111),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,Z3647⟩,⟨⟨(R u14 Z660 14),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6768,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u117 Z2741 117),(R Z7422 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3874⟩,⟨⟨Z887,(R (R (R Z5637 u32 32) u96 96) u112 112),Z887,Z887⟩,⟨(R u68 Z1860 68),(R (R Z6914 u47 47) u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2944 121),Z7619,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5118 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1127,Z6077,Z1127,Z1127⟩,⟨Z2217,(R Z7118 u74 74),Z2217,Z2217⟩,Z3385⟩,⟨⟨Z526,(R (R Z5356 u102 102) u112 112),Z526,Z526⟩,⟨(R (R Z1340 u74 74) u122 122),Z6514,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2560,(R (R (R Z7291 u47 47) u64 64) u111 111),Z2560,Z2560⟩,Z3732⟩,⟨⟨Z706,(R Z5538 u120 120),Z706,Z706⟩,⟨Z1594,Z6789,Z1594,Z1594⟩,⟨(R u53 Z2759 53),Z7448,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R Z964 u91 91),(R Z5654 u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1937,Z6944,Z1937,Z1937⟩,⟨(R u57 Z3013 57),Z7674,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4506 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4590,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R (R Z5683 u102 102) u120 120),Z970,Z970⟩,⟨Z1948,Z6969,Z1948,Z1948⟩,⟨(R u121 Z3039 121),(R (R Z7682 u47 47) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z248 14),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1132,(R Z6114 u74 74),Z1132,Z1132⟩,⟨Z2235,(R Z7129 u74 74),Z2235,Z2235⟩,Z3422⟩,⟨⟨(R Z544 u91 91),(R Z5390 u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1353,(R (R Z6558 u47 47) u111 111),Z1353,Z1353⟩,⟨(R Z2607 u122 122),Z7298,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3739⟩,⟨⟨Z713,(R Z5566 u112 112),Z713,Z713⟩,⟨(R (R Z1602 u91 91) u96 96),Z6796,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2784 117),Z7457,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4698 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z5725 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2028 u111 111),(R Z7033 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3158,(R (R (R Z7731 u47 47) u64 64) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z327,(R (R Z5222 u32 32) u96 96),Z327,Z327⟩,⟨Z1179,Z6234,Z1179,Z1179⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R (R Z7164 u47 47) u74 74) u111 111),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3534⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1470,(R Z6700 u64 64),Z1470,Z1470⟩,⟨Z2667,Z7349,Z2667,Z2667⟩,Z3792⟩,⟨⟨(R Z753 u111 111),(R (R Z5599 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1782,Z6846,Z1782,Z1782⟩,⟨(R u117 Z2846 117),(R Z7485 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4983 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5839 u112 112) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2095 57),(R Z7066 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7801,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z5261 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6318,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2350,Z7198,Z2350,Z2350⟩,Z3591⟩,⟨⟨(R Z648 u78 78),(R (R Z5461 u91 91) u124 124),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1507,(R Z6739 u74 74),Z1507,Z1507⟩,⟨(R u53 Z2725 53),(R (R Z7392 u47 47) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3840⟩,⟨⟨(R u1 Z814 1),(R (R Z5626 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),(R Z6888 u74 74),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2926 57),Z7567,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R (R Z4422 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5075 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,Z5978,Z1113,Z1113⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z7095 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R Z7841 u47 47) u64 64) u111 111),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5341 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,Z6410,Z1302,Z1302⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7262 u47 47) u111 111),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3677⟩,⟨⟨(R u14 Z665 14),(R (R Z5516 u32 32) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1564,(R (R Z6776 u47 47) u111 111),Z1564,Z1564⟩,⟨(R u117 Z2747 117),Z7430,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3879⟩,⟨⟨Z908,(R (R Z5642 u32 32) u96 96),Z908,Z908⟩,⟨(R u53 Z1874 53),Z6922,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2951 57),Z7633,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R (R Z4456 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4612 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R Z5691 u102 102) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1998 u47 47),(R Z6981 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z3074 u64 64),(R (R Z7694 u47 47) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z5131 u102 102) u112 112),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1146,(R Z6130 u74 74),Z1146,Z1146⟩,⟨(R Z2240 u111 111),(R Z7135 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3456⟩,⟨⟨(R u4 Z554 4),(R Z5402 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1367,(R (R Z6642 u47 47) u111 111),Z1367,Z1367⟩,⟨Z2623,Z7303,Z2623,Z2623⟩,Z3759⟩,⟨⟨Z722,(R Z5574 u124 124),Z722,Z722⟩,⟨(R u1 Z1668 1),Z6820,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2808 53),Z7462,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4922 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5736 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2033,(R Z7037 u74 74),Z2033,Z2033⟩,⟨(R Z3181 u64 64),(R Z7758 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z332,(R (R Z5238 u32 32) u96 96),Z332,Z332⟩,⟨Z1186,Z6269,Z1186,Z1186⟩,⟨(R Z2319 u47 47),(R (R (R (R Z7171 u47 47) u64 64) u74 74) u111 111),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3547⟩,⟨⟨(R u14 Z603 14),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1474,(R (R (R Z6708 u47 47) u64 64) u111 111),Z1474,Z1474⟩,⟨Z2677,Z7358,Z2677,Z2677⟩,Z3809⟩,⟨⟨(R Z757 u111 111),(R (R (R Z5604 u32 32) u96 96) u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1803,(R Z6855 u64 64),Z1803,Z1803⟩,⟨Z2869,Z7501,Z2869,Z2869⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1082,(R Z5846 u112 112),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7072 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3244,(R Z7817 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z367 68),(R Z5285 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),Z6334,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u14 Z2357 14),Z7220,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3596⟩,⟨⟨(R u14 Z653 14),(R (R Z5488 u91 91) u112 112),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u14 Z1517 14),(R (R (R Z6745 u47 47) u74 74) u111 111),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u53 Z2732 53),(R Z7397 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3859⟩,⟨⟨(R u65 Z849 65),(R (R Z5630 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R (R (R Z6898 u47 47) u74 74) u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2936 121),Z7582,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5090 u91 91) u102 102),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1119,Z6010,Z1119,Z1119⟩,⟨Z2193,(R Z7107 u74 74),Z2193,Z2193⟩,⟨Z3341,(R (R (R Z7847 u47 47) u64 64) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z5346 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1315,Z6450,Z1315,Z1315⟩,⟨(R Z2480 u64 64),Z7279,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3696⟩,⟨⟨(R u14 Z669 14),(R (R Z5520 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1568,Z6781,Z1568,Z1568⟩,⟨(R u117 Z2752 117),Z7434,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3883⟩,⟨⟨Z915,(R (R Z5646 u32 32) u96 96),Z915,Z915⟩,⟨(R u117 Z1911 117),Z6930,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3000 57),Z7647,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4464 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4666 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z5696 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2007,Z7005,Z2007,Z2007⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7701,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z303,(R Z5176 u112 112),Z303,Z303⟩,⟨Z1160,(R (R (R Z6158 u47 47) u74 74) u111 111),Z1160,Z1160⟩,⟨Z2248,(R (R Z7144 u64 64) u74 74),Z2248,Z2248⟩,Z3493⟩,⟨⟨(R u4 Z561 4),(R Z5408 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1419 u32 32),Z6666,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2645,Z7310,Z2645,Z2645⟩,Z3763⟩,⟨⟨Z734,(R (R (R Z5590 u32 32) u96 96) u102 102),Z734,Z734⟩,⟨(R u65 Z1700 65),(R Z6828 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2818 53),(R Z7473 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4957 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5798 u112 112) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2055,(R (R (R Z7050 u47 47) u74 74) u111 111),Z2055,Z2055⟩,⟨Z3199,(R Z7765 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5242 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),Z6286,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2328,Z7179,Z2328,Z2328⟩,Z3568⟩,⟨⟨Z638,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z638,Z638⟩,⟨Z1487,Z6719,Z1487,Z1487⟩,⟨(R (R Z2714 u120 120) u124 124),Z7366,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3828⟩,⟨⟨(R u14 Z773 14),(R (R Z5617 u32 32) u96 96),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1814,Z6872,Z1814,Z1814⟩,⟨(R Z2883 u64 64),Z7510,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4991 u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1097,Z5855,Z1097,Z1097⟩,⟨(R u121 Z2126 121),(R Z7077 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3260 u111 111),(R Z7829 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z377 68),(R Z5297 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),Z6350,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u14 Z2364 14),Z7229,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3641⟩,⟨⟨(R u14 Z657 14),(R (R Z5493 u91 91) u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1533,(R (R Z6761 u47 47) u111 111),Z1533,Z1533⟩,⟨(R u117 Z2738 117),Z7412,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3866⟩,⟨⟨Z864,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z864,Z864⟩,⟨(R u68 Z1854 68),Z6904,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2941 121),Z7601,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5108 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1124,(R Z6030 u74 74),Z1124,Z1124⟩,⟨(R Z2210 u47 47),(R Z7114 u74 74),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3355,(R Z7851 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z512,(R (R Z5350 u32 32) u96 96),Z512,Z512⟩,⟨(R (R Z1337 u74 74) u122 122),Z6494,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7287 u47 47) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3727⟩,⟨⟨(R u14 Z676 14),(R Z5530 u102 102),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1572,Z6785,Z1572,Z1572⟩,⟨(R u53 Z2756 53),Z7442,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z4056⟩,⟨⟨Z935,(R (R (R Z5650 u32 32) u96 96) u124 124),Z935,Z935⟩,⟨(R Z1919 u102 102),Z6940,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3010 57),(R Z7659 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4490 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5707 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2024 u111 111),Z7023,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z316,(R (R Z5195 u32 32) u96 96),Z316,Z316⟩,⟨Z1173,Z6174,Z1173,Z1173⟩,⟨(R Z2264 u42 42),(R Z7159 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3503⟩,⟨⟨(R u68 Z577 68),(R (R Z5419 u91 91) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6682,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2660,Z7339,Z2660,Z2660⟩,Z3784⟩,⟨⟨Z742,(R (R (R (R Z5594 u32 32) u96 96) u102 102) u120 120),Z742,Z742⟩,⟨(R Z1734 u42 42),Z6842,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2822 53),(R Z7478 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4972 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5819 u112 112) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z7058 u74 74),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R Z3206 u122 122),(R Z7793 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5246 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1211,Z6302,Z1211,Z1211⟩,⟨(R Z2345 u111 111),Z7190,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3579⟩,⟨⟨Z644,(R (R (R Z5451 u91 91) u102 102) u124 124),Z644,Z644⟩,⟨Z1498,(R Z6733 u74 74),Z1498,Z1498⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R Z7385 u47 47) u111 111),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3833⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z5622 u32 32) u96 96) u124 124),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1822 4),(R Z6880 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2918 57),(R (R Z7554 u47 47) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5044 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1102,(R Z5866 u124 124),Z1102,Z1102⟩,⟨(R u106 Z2173 106),(R (R Z7081 u64 64) u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7834 u47 47) u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),Z6394,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2465,Z7251,Z2465,Z2465⟩,Z3651⟩,⟨⟨(R u14 Z661 14),(R (R Z5510 u32 32) u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6769,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u117 Z2742 117),Z7423,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3875⟩,⟨⟨Z890,(R (R Z5638 u32 32) u96 96),Z890,Z890⟩,⟨(R u68 Z1862 68),(R Z6916 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7621,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,(R (R (R Z4443 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5119 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1128,Z6078,Z1128,Z1128⟩,⟨Z2223,(R Z7122 u74 74),Z2223,Z2223⟩,Z3386⟩,⟨⟨Z532,(R (R Z5359 u102 102) u120 120),Z532,Z532⟩,⟨Z1343,(R (R Z6521 u47 47) u111 111),Z1343,Z1343⟩,⟨Z2576,(R Z7292 u64 64),Z2576,Z2576⟩,Z3733⟩,⟨⟨Z707,(R Z5552 u112 112),Z707,Z707⟩,⟨Z1595,(R (R Z6790 u47 47) u111 111),Z1595,Z1595⟩,⟨(R u53 Z2760 53),Z7449,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4080⟩,⟨⟨Z966,(R Z5657 u102 102),Z966,Z966⟩,⟨Z1939,(R Z6945 u64 64),Z1939,Z1939⟩,⟨(R u57 Z3014 57),(R (R Z7675 u47 47) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4600,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R Z5685 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1950,Z6976,Z1950,Z1950⟩,⟨Z3066,(R Z7684 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5124 u32 32) u96 96) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1134,(R Z6118 u74 74),Z1134,Z1134⟩,⟨(R Z2236 u111 111),(R Z7131 u74 74),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3425⟩,⟨⟨(R Z545 u91 91),Z5395,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1358,Z6562,Z1358,Z1358⟩,⟨(R Z2608 u122 122),Z7299,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3741⟩,⟨⟨Z716,(R (R Z5568 u112 112) u120 120),Z716,Z716⟩,⟨(R Z1603 u96 96),Z6800,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2786 117),(R (R Z7458 u47 47) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4714 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z5732 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2029 u111 111),(R (R Z7034 u47 47) u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3175,(R (R Z7738 u47 47) u111 111),Z3175,Z3175⟩⟩,⟨⟨Z328,(R Z5228 u112 112),Z328,Z328⟩,⟨Z1180,Z6250,Z1180,Z1180⟩,⟨Z2295,(R (R (R Z7167 u47 47) u74 74) u111 111),Z2295,Z2295⟩,Z3538⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1471,(R (R Z6702 u47 47) u111 111),Z1471,Z1471⟩,⟨Z2668,(R Z7352 u64 64),Z2668,Z2668⟩,Z3801⟩,⟨⟨(R Z754 u111 111),(R (R Z5600 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1787,(R Z6847 u64 64),Z1787,Z1787⟩,⟨(R u117 Z2847 117),(R (R Z7486 u47 47) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5842 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7067 u64 64) u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3233 u64 64),(R Z7802 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5264 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6322,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2351,(R (R Z7199 u47 47) u111 111),Z2351,Z2351⟩,Z3593⟩,⟨⟨(R Z649 u78 78),(R (R Z5474 u91 91) u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u14 Z1508 14),(R Z6740 u74 74),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u53 Z2726 53),Z7393,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3841⟩,⟨⟨(R u65 Z840 65),(R (R Z5627 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R Z6889 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2927 57),Z7574,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4425 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5081 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,Z5986,Z1114,Z1114⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z7098 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨Z3331,(R Z7842 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5343 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,Z6422,Z1305,Z1305⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7264 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3682⟩,⟨⟨(R u14 Z666 14),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1565,Z6777,Z1565,Z1565⟩,⟨(R u117 Z2748 117),(R (R Z7431 u47 47) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3880⟩,⟨⟨Z911,(R (R (R Z5643 u32 32) u96 96) u120 120),Z911,Z911⟩,⟨(R u53 Z1879 53),Z6923,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2953 57),Z7639,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R (R Z4458 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4638 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R (R Z5692 u102 102) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2000,(R (R Z6989 u47 47) u111 111),Z2000,Z2000⟩,⟨(R Z3075 u64 64),Z7695,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z281,(R (R Z5134 u102 102) u120 120),Z281,Z281⟩,⟨Z1151,(R Z6142 u74 74),Z1151,Z1151⟩,⟨(R Z2241 u111 111),(R (R Z7136 u64 64) u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3458⟩,⟨⟨(R u4 Z555 4),Z5403,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z6646,Z1394,Z1394⟩,⟨Z2634,(R (R Z7304 u47 47) u111 111),Z2634,Z2634⟩,Z3760⟩,⟨⟨(R Z730 u47 47),(R Z5583 u120 120),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u65 Z1689 65),Z6823,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2809 53),Z7464,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4166⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4924 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z5749 u120 120),Z1023,Z1023⟩,⟨Z2038,(R Z7038 u74 74),Z2038,Z2038⟩,⟨(R Z3182 u64 64),(R (R Z7760 u47 47) u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z333,(R (R Z5239 u32 32) u96 96),Z333,Z333⟩,⟨Z1192,Z6270,Z1192,Z1192⟩,⟨Z2320,(R (R Z7172 u64 64) u74 74),Z2320,Z2320⟩,Z3550⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1476,(R Z6710 u64 64),Z1476,Z1476⟩,⟨Z2678,(R (R Z7359 u47 47) u111 111),Z2678,Z2678⟩,Z3823⟩,⟨⟨Z758,(R (R (R Z5605 u32 32) u96 96) u124 124),Z758,Z758⟩,⟨Z1805,(R Z6868 u64 64),Z1805,Z1805⟩,⟨Z2878,Z7502,Z2878,Z2878⟩,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,(R (R Z5848 u112 112) u120 120),Z1087,Z1087⟩,⟨(R u121 Z2121 121),(R Z7073 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3246,(R (R Z7820 u47 47) u111 111),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z371 68),(R Z5293 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R (R Z6338 u47 47) u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u14 Z2358 14),Z7221,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3613⟩,⟨⟨(R u14 Z654 14),(R (R Z5489 u91 91) u112 112),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u14 Z1519 14),(R Z6746 u74 74),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u53 Z2735 53),Z7399,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3860⟩,⟨⟨(R u65 Z851 65),(R (R Z5631 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),(R (R Z6900 u64 64) u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2937 121),Z7586,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5097 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1121,(R (R Z6018 u47 47) u111 111),Z1121,Z1121⟩,⟨Z2197,(R Z7108 u74 74),Z2197,Z2197⟩,⟨Z3351,(R Z7848 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z5347 u32 32) u96 96),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1319,Z6454,Z1319,Z1319⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7280 u47 47) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719⟩,⟨⟨(R u14 Z670 14),(R Z5521 u102 102),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1569,Z6782,Z1569,Z1569⟩,⟨Z2753,Z7438,Z2753,Z2753⟩,Z3884⟩,⟨⟨Z916,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z916,Z916⟩,⟨(R u117 Z1913 117),(R Z6931 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z3001 57),(R (R Z7649 u47 47) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4465 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4674,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R (R Z5699 u102 102) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2009,(R (R Z7006 u47 47) u111 111),Z2009,Z2009⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7704 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z306,(R Z5179 u120 120),Z306,Z306⟩,⟨Z1161,(R Z6162 u74 74),Z1161,Z1161⟩,⟨Z2249,(R Z7146 u74 74),Z2249,Z2249⟩,Z3495⟩,⟨⟨(R u4 Z563 4),(R Z5409 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6669 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2647,Z7323,Z2647,Z2647⟩,Z3776⟩,⟨⟨Z736,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z736,Z736⟩,⟨(R u65 Z1703 65),Z6829,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2819 53),Z7475,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4959 u91 91) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5800 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z7053 u74 74),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨Z3200,(R (R (R Z7767 u47 47) u64 64) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R Z6290 u64 64),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2330,Z7184,Z2330,Z2330⟩,Z3572⟩,⟨⟨Z639,(R (R (R Z5441 u32 32) u91 91) u96 96),Z639,Z639⟩,⟨Z1495,Z6722,Z1495,Z1495⟩,⟨(R Z2715 u120 120),(R (R Z7367 u47 47) u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3829⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1815,(R Z6873 u64 64),Z1815,Z1815⟩,⟨(R u57 Z2914 57),Z7516,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5029 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,Z5856,Z1098,Z1098⟩,⟨(R u121 Z2128 121),(R Z7078 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3261 u111 111),(R (R (R Z7831 u47 47) u64 64) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u68 Z378 68),Z5298,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),Z6358,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u14 Z2368 14),(R Z7237 u64 64),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3642⟩,⟨⟨(R u14 Z658 14),(R Z5502 u91 91),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1535,Z6764,Z1535,Z1535⟩,⟨(R u117 Z2739 117),Z7417,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3868⟩,⟨⟨Z882,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z882,Z882⟩,⟨(R u68 Z1857 68),Z6905,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2942 121),(R (R Z7602 u47 47) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1125,Z6038,Z1125,Z1125⟩,⟨(R Z2214 u47 47),(R (R (R Z7115 u47 47) u74 74) u111 111),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3357,(R (R (R Z7852 u47 47) u64 64) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z514,(R (R Z5351 u32 32) u96 96),Z514,Z514⟩,⟨(R (R Z1338 u74 74) u122 122),Z6506,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7289 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3729⟩,⟨⟨(R u14 Z677 14),Z5533,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1573,Z6787,Z1573,Z1573⟩,⟨(R u53 Z2757 53),(R Z7443 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4064 u91 91)⟩,⟨⟨Z938,(R (R (R Z5651 u32 32) u96 96) u124 124),Z938,Z938⟩,⟨Z1931,Z6942,Z1931,Z1931⟩,⟨(R u57 Z3011 57),(R Z7666 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4498 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5721 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2025 u111 111),(R Z7026 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7724 u47 47) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z317,(R Z5204 u120 120),Z317,Z317⟩,⟨Z1176,Z6190,Z1176,Z1176⟩,⟨(R Z2268 u42 42),(R (R (R Z7160 u47 47) u74 74) u111 111),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3505⟩,⟨⟨(R u68 Z580 68),(R Z5423 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6686 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2661,(R (R Z7340 u47 47) u111 111),Z2661,Z2661⟩,Z3786⟩,⟨⟨Z743,(R (R (R (R Z5595 u32 32) u96 96) u102 102) u124 124),Z743,Z743⟩,⟨(R u106 Z1746 106),Z6843,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2843 117),(R (R Z7480 u47 47) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4979 u32 32) u96 96) u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5821 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7062 u74 74),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3207 u122 122),(R (R (R Z7795 u47 47) u64 64) u111 111),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u4 Z347 4),(R Z5247 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1229 u96 96),Z6306,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2346,Z7191,Z2346,Z2346⟩,Z3585⟩,⟨⟨Z645,(R (R Z5452 u91 91) u102 102),Z645,Z645⟩,⟨Z1499,(R Z6736 u74 74),Z1499,Z1499⟩,⟨(R u53 Z2721 53),Z7386,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3835⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5623 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1825 4),(R (R (R Z6882 u47 47) u64 64) u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2920 57),(R Z7556 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4398⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5048 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1104,(R Z5867 u124 124),Z1104,Z1104⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7083 u74 74),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7837 u47 47) u111 111),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5327 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z6398 u64 64),Z1288,Z1288⟩,⟨Z2467,(R (R Z7254 u47 47) u111 111),Z2467,Z2467⟩,Z3671⟩,⟨⟨(R u14 Z662 14),(R (R Z5512 u32 32) u96 96),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6773,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u117 Z2743 117),Z7424,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3876⟩,⟨⟨Z895,(R (R (R Z5639 u32 32) u96 96) u120 120),Z895,Z895⟩,⟨(R u68 Z1863 68),Z6917,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2947 57),(R Z7626 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1129,Z6082,Z1129,Z1129⟩,⟨Z2224,(R Z7124 u74 74),Z2224,Z2224⟩,Z3388⟩,⟨⟨(R Z540 u91 91),(R Z5366 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1346,Z6526,Z1346,Z1346⟩,⟨Z2581,Z7295,Z2581,Z2581⟩,Z3735⟩,⟨⟨Z708,(R Z5555 u120 120),Z708,Z708⟩,⟨Z1599,Z6791,Z1599,Z1599⟩,⟨(R u53 Z2761 53),(R (R Z7450 u47 47) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4092⟩,⟨⟨(R Z967 u91 91),(R (R Z5660 u102 102) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1942,Z6965,Z1942,Z1942⟩,⟨(R u57 Z3015 57),(R Z7677 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4528 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4604,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R (R Z5687 u102 102) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,Z6978,Z1977,Z1977⟩,⟨Z3072,(R (R (R Z7686 u47 47) u64 64) u111 111),Z3072,Z3072⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z5125 u32 32) u96 96),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1135,(R Z6122 u74 74),Z1135,Z1135⟩,⟨(R Z2237 u111 111),(R Z7133 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3427⟩,⟨⟨(R u4 Z548 4),(R (R Z5399 u112 112) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,(R (R Z6618 u47 47) u111 111),Z1363,Z1363⟩,⟨(R Z2610 u122 122),Z7301,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3756⟩,⟨⟨Z717,(R Z5570 u112 112),Z717,Z717⟩,⟨(R (R Z1604 u91 91) u96 96),Z6809,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2788 117),Z7459,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4906 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z5733 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R (R (R Z7035 u47 47) u64 64) u111 111),Z2030,Z2030⟩,⟨(R Z3179 u64 64),(R (R Z7751 u47 47) u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z329,(R (R (R Z5235 u32 32) u96 96) u102 102),Z329,Z329⟩,⟨Z1181,Z6254,Z1181,Z1181⟩,⟨(R Z2316 u47 47),(R Z7168 u74 74),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3540⟩,⟨⟨Z599,(R (R (R Z5434 u32 32) u91 91) u96 96),Z599,Z599⟩,⟨Z1472,(R (R (R Z6705 u47 47) u64 64) u111 111),Z1472,Z1472⟩,⟨Z2671,Z7356,Z2671,Z2671⟩,Z3803⟩,⟨⟨(R Z755 u111 111),(R (R (R Z5601 u32 32) u96 96) u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1796,Z6852,Z1796,Z1796⟩,⟨(R u117 Z2848 117),(R (R (R Z7487 u47 47) u64 64) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4266 u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4985 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,(R (R Z5843 u112 112) u120 120),Z1070,Z1070⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7070 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7806,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z5278 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6326,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u14 Z2352 14),Z7200,(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3594⟩,⟨⟨(R Z650 u78 78),(R (R Z5481 u91 91) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1509,(R Z6742 u74 74),Z1509,Z1509⟩,⟨(R u53 Z2728 53),(R Z7394 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3854⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R Z6892 u74 74),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2928 57),(R (R Z7575 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R Z5088 u91 91),Z175,Z175⟩,⟨Z1116,Z5990,Z1116,Z1116⟩,⟨Z2189,(R Z7101 u74 74),Z2189,Z2189⟩,⟨Z3337,(R (R Z7843 u47 47) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5344 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,Z6425,Z1310,Z1310⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7275 u47 47) u111 111),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3683⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1566,(R Z6778 u64 64),Z1566,Z1566⟩,⟨(R u117 Z2749 117),Z7432,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3881⟩,⟨⟨Z913,(R (R (R Z5644 u32 32) u96 96) u124 124),Z913,Z913⟩,⟨(R u53 Z1885 53),Z6928,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2955 57),(R (R Z7640 u47 47) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R (R Z4459 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4650 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5693 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2003 u47 47),Z6995,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z3077 u64 64),(R Z7696 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z301,(R Z5141 u112 112),Z301,Z301⟩,⟨Z1155,(R Z6146 u74 74),Z1155,Z1155⟩,⟨Z2242,(R Z7141 u74 74),Z2242,Z2242⟩,Z3460⟩,⟨⟨(R u4 Z557 4),(R Z5404 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1398,Z6654,Z1398,Z1398⟩,⟨Z2635,Z7305,Z2635,Z2635⟩,Z3761⟩,⟨⟨Z732,(R (R (R Z5587 u32 32) u96 96) u102 102),Z732,Z732⟩,⟨(R u65 Z1692 65),Z6825,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2810 53),Z7466,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4939 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5789 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2044,(R Z7042 u74 74),Z2044,Z2044⟩,⟨Z3183,(R (R Z7763 u47 47) u111 111),Z3183,Z3183⟩⟩,⟨⟨Z334,(R (R (R Z5240 u32 32) u96 96) u112 112),Z334,Z334⟩,⟨Z1195,Z6274,Z1195,Z1195⟩,⟨(R Z2321 u47 47),Z7173,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3564⟩,⟨⟨Z615,(R (R (R Z5438 u32 32) u91 91) u96 96),Z615,Z615⟩,⟨Z1479,(R Z6713 u74 74),Z1479,Z1479⟩,⟨Z2683,Z7360,Z2683,Z2683⟩,Z3826⟩,⟨⟨(R u14 Z762 14),(R (R Z5606 u32 32) u96 96),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1808,Z6870,Z1808,Z1808⟩,⟨(R Z2880 u64 64),Z7503,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4989 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,(R Z5852 u112 112),Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R Z7074 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3258 u111 111),Z7821,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5294 u112 112) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z6342,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2362,Z7225,Z2362,Z2362⟩,Z3620⟩,⟨⟨(R u14 Z655 14),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u14 Z1520 14),(R (R Z6747 u64 64) u74 74),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u53 Z2736 53),Z7409,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1851 68),Z6901,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2938 121),Z7591,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5098 u91 91) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1122,Z6022,Z1122,Z1122⟩,⟨Z2198,(R Z7109 u74 74),Z2198,Z2198⟩,⟨Z3352,(R (R Z7849 u47 47) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z5348 u32 32) u96 96) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1325,Z6486,Z1325,Z1325⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3721⟩,⟨⟨(R u14 Z671 14),(R (R Z5525 u102 102) u112 112),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1570,Z6783,Z1570,Z1570⟩,⟨(R u53 Z2754 53),Z7440,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3885⟩,⟨⟨Z917,(R (R (R Z5648 u32 32) u96 96) u120 120),Z917,Z917⟩,⟨(R u117 Z1914 117),Z6934,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3002 57),Z7656,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4466 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4681 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z5704 u102 102) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2016,(R Z7008 u64 64),Z2016,Z2016⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7719,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z310,(R Z5183 u120 120),Z310,Z310⟩,⟨Z1163,(R (R Z6166 u64 64) u74 74),Z1163,Z1163⟩,⟨Z2259,(R (R Z7151 u64 64) u74 74),Z2259,Z2259⟩,Z3498⟩,⟨⟨(R u4 Z564 4),(R (R Z5412 u120 120) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6670 u64 64),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2649,Z7330,Z2649,Z2649⟩,Z3778⟩,⟨⟨Z737,(R (R (R Z5592 u32 32) u96 96) u102 102),Z737,Z737⟩,⟨Z1706,Z6835,Z1706,Z1706⟩,⟨(R u53 Z2820 53),(R (R Z7476 u47 47) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4963 u91 91) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5813 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7056 u74 74),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3204,(R (R Z7784 u47 47) u111 111),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),Z6294,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2342 u111 111),(R (R Z7185 u47 47) u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3575⟩,⟨⟨Z640,(R (R (R Z5442 u32 32) u91 91) u96 96),Z640,Z640⟩,⟨Z1496,(R (R Z6728 u47 47) u111 111),Z1496,Z1496⟩,⟨(R Z2716 u124 124),Z7381,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3830⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5620 u32 32) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1816,(R (R Z6878 u47 47) u111 111),Z1816,Z1816⟩,⟨(R u57 Z2916 57),Z7525,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4358 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5041 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1100,(R Z5860 u124 124),Z1100,Z1100⟩,⟨(R u106 Z2163 106),(R (R (R Z7079 u47 47) u74 74) u111 111),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3263 u111 111),(R Z7832 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u68 Z379 68),(R Z5300 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),Z6362,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2380 106),Z7242,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3644⟩,⟨⟨(R u14 Z659 14),(R (R Z5506 u91 91) u124 124),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1544,Z6767,Z1544,Z1544⟩,⟨(R u117 Z2740 117),Z7421,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3873⟩,⟨⟨Z885,(R (R (R Z5636 u32 32) u96 96) u112 112),Z885,Z885⟩,⟨(R u68 Z1859 68),Z6908,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2943 121),(R Z7604 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5116 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1126,Z6042,Z1126,Z1126⟩,⟨(R Z2215 u47 47),(R (R Z7117 u64 64) u74 74),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3359⟩,⟨⟨Z515,(R Z5352 u102 102),Z515,Z515⟩,⟨(R (R Z1339 u74 74) u122 122),Z6510,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7290 u47 47) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3730⟩,⟨⟨Z705,(R Z5535 u112 112),Z705,Z705⟩,⟨Z1593,Z6788,Z1593,Z1593⟩,⟨(R u53 Z2758 53),Z7447,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4068⟩,⟨⟨Z940,(R (R Z5652 u32 32) u96 96),Z940,Z940⟩,⟨Z1935,(R (R Z6943 u47 47) u111 111),Z1935,Z1935⟩,⟨(R u57 Z3012 57),(R Z7672 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4502 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4693 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z5723,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2026,(R (R Z7028 u47 47) u111 111),Z2026,Z2026⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7728,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z322,(R (R (R Z5209 u32 32) u91 91) u96 96),Z322,Z322⟩,⟨Z1177,(R (R Z6222 u47 47) u111 111),Z1177,Z1177⟩,⟨(R u106 Z2270 106),(R Z7161 u74 74),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3527⟩,⟨⟨(R u68 Z581 68),(R (R Z5424 u91 91) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,(R (R Z6690 u47 47) u111 111),Z1447,Z1447⟩,⟨Z2665,(R Z7342 u64 64),Z2665,Z2665⟩,Z3787⟩,⟨⟨Z745,(R (R (R Z5596 u32 32) u96 96) u102 102),Z745,Z745⟩,⟨(R Z1761 u102 102),Z6844,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2844 117),(R (R Z7483 u47 47) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4980 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5824 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z7064 u74 74),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R Z3209 u122 122),(R Z7796 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z5251 u102 102) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1230 u96 96) u120 120),Z6310,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2347 u111 111),Z7193,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3586⟩,⟨⟨(R Z646 u78 78),(R Z5455 u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1500,(R Z6737 u74 74),Z1500,Z1500⟩,⟨(R u53 Z2722 53),(R Z7387 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3837⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5624 u32 32) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1827 4),(R Z6883 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2921 57),(R Z7563 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5060 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,(R Z5958 u74 74),Z1108,Z1108⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z7085 u74 74),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7839 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5333 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,Z6402,Z1299,Z1299⟩,⟨Z2469,Z7259,Z2469,Z2469⟩,Z3672⟩,⟨⟨(R u14 Z663 14),(R (R Z5513 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6774,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u117 Z2744 117),Z7425,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3877⟩,⟨⟨Z899,(R (R (R Z5640 u32 32) u96 96) u124 124),Z899,Z899⟩,⟨(R u68 Z1864 68),Z6919,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2948 57),(R Z7629 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,(R (R Z5121 u32 32) u96 96),Z225,Z225⟩,⟨Z1130,(R Z6106 u74 74),Z1130,Z1130⟩,⟨Z2225,(R Z7126 u74 74),Z2225,Z2225⟩,Z3390⟩,⟨⟨Z541,(R Z5369 u120 120),Z541,Z541⟩,⟨Z1347,(R Z6530 u64 64),Z1347,Z1347⟩,⟨Z2582,Z7296,Z2582,Z2582⟩,Z3737⟩,⟨⟨Z710,(R Z5559 u112 112),Z710,Z710⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6792 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2762 53),Z7451,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4104⟩,⟨⟨(R Z968 u91 91),(R (R Z5676 u102 102) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1945,Z6967,Z1945,Z1945⟩,⟨(R u121 Z3036 121),Z7678,(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4529⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25326 ok25326)
