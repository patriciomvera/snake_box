import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s9428 : Store4 := (node (node (node (node (node (lf 155659) (lf 3408193) (lf 155659) (lf 155659)) (node (lf 50031738724379) (lf 117654187327516) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 116554675683382) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1827023) (lf 118756651761676) (lf 1827023) (lf 1827023))) (node (node (lf 188423) (lf 3260777) (lf 188423) (lf 188423)) (node (lf 11208532131) (lf 117653516156972) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 6040420410) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 108861718052886) (lf 2007219) (lf 2007219))) (node (node (lf 9664831620) (lf 3375485) (lf 9664831620) (lf 9664831620)) (node (lf 4228243471) (lf 95663551889454) (lf 4228243471) (lf 4228243471)) (node (lf 1761367) (lf 126450683035706) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 1769560) (lf 2023655) (lf 2023655))) (node (node (lf 954846693886673028) (lf 95663551791132) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930791) (lf 6442926134) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311374647496) (lf 963886876812034132) (lf 119311374647496) (lf 119311374647496)) (lf 3178773))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 156132597514252) (lf 95661135872044) (lf 156132597514252) (lf 156132597514252)) (node (lf 4228309039) (lf 117653784674358) (lf 4228309039) (lf 4228309039)) (node (lf 16510673062) (lf 91268994875406) (lf 16510673062) (lf 16510673062))) (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 95661404373038) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 122059683840142) (lf 1035941170838618170) (lf 122059683840142) (lf 122059683840142)) (node (lf 1024117) (lf 1261594) (lf 1024117) (lf 1024117))) (node (node (lf 1187983) (lf 3473789) (lf 1187983) (lf 1187983)) (node (lf 1466419) (lf 954858786836348974) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 8322285626) (lf 52232775720983) (lf 52232775720983)) (node (lf 25502392436) (lf 122060286967896) (lf 25502392436) (lf 25502392436))) (node (node (lf 10256632912558071889926) (lf 113254932594716) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 113254932774966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224275530) (lf 1035944469373681748) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211543))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 1826971) (lf 113254932594732) (lf 1826971) (lf 1826971)) (node (lf 55531042021443) (lf 6711623734) (lf 55531042021443) (lf 55531042021443)) (node (lf 199018987208746) (lf 84672327663636) (lf 199018987208746) (lf 199018987208746))) (node (node (lf 1384593) (lf 3375481) (lf 1384593) (lf 1384593)) (node (lf 1035923583015338118) (lf 963865983540707374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430150867) (lf 116554675683386) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 104464745218086) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812127763) (lf 126450682740743) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 98962086740020) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571222) (lf 113256140750924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1827007)) (node (node (lf 1677910037) (lf 6442893340) (lf 1677910037) (lf 1677910037)) (node (lf 466997) (lf 6443073590) (lf 466997) (lf 466997)) (node (lf 1826911) (lf 6711672922) (lf 1826911) (lf 1826911)) (lf 3227943))) (node (node (node (lf 1155205) (lf 3408225) (lf 1155205) (lf 1155205)) (node (lf 1564815) (lf 8321941548) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 8322318390) (lf 127008023109831) (lf 127008023109831)) (node (lf 679987) (lf 84672461881366) (lf 679987) (lf 679987))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 3959808043) (lf 1035923578652377134) (lf 3959808043) (lf 3959808043)) (node (lf 12544308436063486623812) (lf 117654187327546) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974935) (lf 1507384) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 95661135872028) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 113254932627510) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973401685) (lf 8322285644) (lf 5973401685) (lf 5973401685)) (lf 3514795)) (node (node (lf 1253525) (lf 117653516009500) (lf 1253525) (lf 1253525)) (node (lf 12416516248) (lf 113256140750902) (lf 12416516248) (lf 12416516248)) (node (lf 52232909938767) (lf 78074720927756) (lf 52232909938767) (lf 52232909938767)) (lf 3359035)))) (node (node (node (node (lf 286731) (lf 3522881) (lf 286731) (lf 286731)) (node (lf 50031738707979) (lf 117656066375708) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564735) (lf 116554944118838) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 122055186694156) (lf 6510338137) (lf 6510338137))) (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 92370051022980) (lf 6711623724) (lf 92370051022980) (lf 92370051022980)) (node (lf 6375989263) (lf 8322121786) (lf 6375989263) (lf 6375989263)) (node (lf 2023635) (lf 118757322850326) (lf 2023635) (lf 2023635))) (node (node (lf 1215997189164187654) (lf 3391869) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12752117902) (lf 95665833590830) (lf 12752117902) (lf 12752117902)) (node (lf 52232775721043) (lf 8322236474) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023639) (lf 122060286967896) (lf 2023639) (lf 2023639))) (node (node (lf 954862087049461892) (lf 95665833492508) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638441930775) (lf 6711361590) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311374647448) (lf 116554944168020) (lf 119311374647448) (lf 119311374647448)) (lf 3195157))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 1269911) (lf 963865983540641836) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 117654187327542) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 104463134605326) (lf 843877) (lf 843877))) (node (node (lf 1253511) (lf 3424627) (lf 1253511) (lf 1253511)) (node (lf 783718705347707014) (lf 95662612332590) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5839167571) (lf 113258019799098) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 118757591285786) (lf 958565) (lf 958565))) (node (node (lf 1187981) (lf 3506557) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 95663954804782) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 8322318394) (lf 48934106488855) (lf 48934106488855)) (lf 25502392436)) (node (node (lf 10256777027746147745798) (lf 116553870131228) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730989123407855638) (lf 116553870311478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558297154224275482) (lf 116556554862676) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227927))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1237135) (lf 117653515976748) (lf 1237135) (lf 1237135)) (node (lf 55531042086981) (lf 126450683035702) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927727) (lf 1212436) (lf 7449927727) (lf 7449927727))) (node (node (lf 1646737) (lf 3408249) (lf 1646737) (lf 1646737)) (node (lf 11342766245) (lf 95663551856686) (lf 11342766245) (lf 11342766245)) (node (lf 14430134467) (lf 116554944118842) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 1359910) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 3624239132) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 98962757828660) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 963886874261880908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16510599358)) (node (node (lf 3825410071) (lf 8321941532) (lf 3825410071) (lf 3825410071)) (node (lf 466969) (lf 126450682921014) (lf 466969) (lf 466969)) (node (lf 53332690034775) (lf 126450683084890) (lf 53332690034775) (lf 53332690034775)) (lf 3260711))) (node (node (node (lf 1220741) (lf 3440993) (lf 1220741) (lf 1220741)) (node (lf 1826959) (lf 117653516009516) (lf 1826959) (lf 1826959)) (node (lf 8486466154191170060422) (lf 126452159529014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1666396741098422322) (lf 91269531746326) (lf 1666396741098422322) (lf 1666396741098422322))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 95665833558062) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623764) (lf 1035945568885194810) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974903) (lf 1556542) (lf 974903) (lf 974903))) (node (node (lf 83417800140907063963435012) (lf 95661404307484) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319140) (lf 116553870164022) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288983) (lf 954876377411780686) (lf 6510288983) (lf 6510288983)) (lf 3547567)) (node (node (lf 14563877013) (lf 6040272924) (lf 14563877013) (lf 14563877013)) (node (lf 1414164371814629418) (lf 113258019799094) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967038159) (lf 82472767504396) (lf 14967038159) (lf 14967038159)) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 10403070090) (lf 6443188252) (lf 10403070090) (lf 10403070090)) (node (lf 4228341815) (lf 1035944469373550646) (lf 4228341815) (lf 4228341815)) (node (lf 193520556818520) (lf 81373390077966) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 126452159529004) (lf 1368103) (lf 1368103)) (node (lf 14899863750) (lf 954876376337989690) (lf 14899863750) (lf 14899863750)) (node (lf 135256306499762) (lf 1228822) (lf 135256306499762) (lf 135256306499762))) (node (node (lf 13892968591) (lf 3416479) (lf 13892968591) (lf 13892968591)) (node (lf 104465350049934) (lf 954858784151928878) (lf 104465350049934) (lf 104465350049934)) (node (lf 48934106587159) (lf 6711672890) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 1818718) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087250813060) (lf 3892756508) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772698647) (lf 126450682773558) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374549144) (lf 116556554780756) (lf 119311374549144) (lf 119311374549144)) (lf 3277077))) (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 1269903) (lf 95665833492524) (lf 1269903) (lf 1269903)) (node (lf 516153) (lf 117656066375734) (lf 516153) (lf 516153)) (node (lf 24160026724) (lf 1163278) (lf 24160026724) (lf 24160026724))) (node (node (lf 1253509) (lf 3506547) (lf 1253509) (lf 1253509)) (node (lf 1035920284480454790) (lf 927837185984872494) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107603027) (lf 963886874261880890) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 122056126218266) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 927840484519755828) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 126452159529018) (lf 52232641372183) (lf 52232641372183)) (lf 3113085)) (node (node (lf 118207768879251) (lf 117653515976732) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 117653516156982) (lf 1515577) (lf 1515577)) (node (lf 1558297154224209946) (lf 117654187360342) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277079))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 1564823) (lf 6040240172) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 8322236470) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 118757188632596) (lf 7449731119) (lf 7449731119))) (node (node (lf 1384601) (lf 3424633) (lf 1384601) (lf 1384601)) (node (lf 12416524455) (lf 95663954509870) (lf 12416524455) (lf 12416524455)) (node (lf 14430134419) (lf 1035944469373550650) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 118758396592166) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013707411) (lf 117653515894812) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 1035926877187260468) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 116554273030220) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 5972893719) (lf 113254932627484) (lf 5972893719) (lf 5972893719)) (node (lf 12416614568) (lf 8322121782) (lf 12416614568) (lf 12416614568)) (node (lf 53332690034767) (lf 8322285658) (lf 53332690034767) (lf 53332690034767)) (lf 3408183))) (node (node (node (lf 1351813) (lf 3490145) (lf 1351813) (lf 1351813)) (node (lf 1827007) (lf 6442926124) (lf 1827007) (lf 1827007)) (node (lf 6107537483) (lf 116553870311482) (lf 6107537483) (lf 6107537483)) (node (lf 2023669) (lf 101165136543766) (lf 2023669) (lf 2023669))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 927837185984905262) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486509076) (lf 117656066375738) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798647) (lf 118760544075846) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840614172431630340) (lf 954858784151683100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098979476296319124) (lf 117653516009526) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288981) (lf 113258019897422) (lf 6510288981) (lf 6510288981)) (lf 3383707)) (node (node (lf 1515673) (lf 6442926108) (lf 1515673) (lf 1515673)) (node (lf 1414164371814629402) (lf 963886874261880886) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967038159) (lf 84671790792716) (lf 14967038159) (lf 14967038159)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15944730714125) (lf 8322285596) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 116556554731574) (lf 4228341807) (lf 4228341807)) (node (lf 16510673094) (lf 84671925010446) (lf 16510673094) (lf 16510673094))) (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 810743594062610478) (lf 56628540203047) (lf 56628540203047)) (node (lf 14899863694) (lf 113256140750906) (lf 14899863694) (lf 14899863694)) (node (lf 2007157) (lf 122055857782806) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 3441021) (lf 9731956877) (lf 9731956877)) (node (lf 385069) (lf 954858785225736238) (lf 385069) (lf 385069)) (node (lf 52232775721031) (lf 126450683084858) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693418338862694456) (lf 118760007204926) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1237015) (lf 5100716060) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 8321974326) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 116556554829908) (lf 52232909840411) (lf 52232909840411)) (lf 3162391))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 1564827) (lf 3892756524) (lf 1564827) (lf 1564827)) (node (lf 21475344440) (lf 6443188278) (lf 21475344440) (lf 21475344440)) (node (lf 614443) (lf 82473304375316) (lf 614443) (lf 614443))) (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 1035923583082487942) (lf 954858784151748654) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107619411) (lf 116554273030202) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 101166210285606) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 963869282075590708) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 954876376337989708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 25502392436)) (node (node (lf 963853893275631750) (lf 6040240156) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 466999) (lf 6040420406) (lf 466999) (lf 466999)) (node (lf 1558295504352788506) (lf 117656066457686) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490077))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 1826967) (lf 6442893356) (lf 1826967) (lf 1826967)) (node (lf 56630687948871) (lf 8322285622) (lf 56630687948871) (lf 56630687948871)) (node (lf 974899) (lf 122055723565076) (lf 974899) (lf 974899))) (node (node (lf 1646745) (lf 3449251) (lf 1646745) (lf 1646745)) (node (lf 3959791659) (lf 95664222945326) (lf 3959791659) (lf 3959791659)) (node (lf 1744981) (lf 116556554731578) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 104465953177656) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 8321859612) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 98964368441396) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 116556554731596) (lf 53332287348821) (lf 53332287348821)) (lf 3416479)) (node (node (lf 10268893333) (lf 116553870163996) (lf 10268893333) (lf 10268893333)) (node (lf 12416614552) (lf 954876376337989686) (lf 12416614552) (lf 12416614552)) (node (lf 53332690001999) (lf 126452159529050) (lf 53332690001999) (lf 53332690001999)) (lf 3424567))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 1245328) (lf 8321974316) (lf 1245328) (lf 1245328)) (node (lf 6107553867) (lf 117653516156986) (lf 6107553867) (lf 6107553867)) (node (lf 2007251) (lf 104463671476246) (lf 2007251) (lf 2007251))) (node (node (lf 79174300680324) (lf 3219847) (lf 79174300680324) (lf 79174300680324)) (node (lf 3154436111) (lf 963865983540740142) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771093) (lf 6443188282) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 122059079008326) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 963865983540641820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296204436) (lf 6040272950) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12691792317210438565912) (lf 963886875201421396) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3244303)) (node (node (lf 1777817) (lf 8321974300) (lf 1777817) (lf 1777817)) (node (lf 1414164371814563866) (lf 116554273030198) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1827031) (lf 1146892) (lf 1827031) (lf 1827031)) (lf 3375425)))))
set_option maxRecDepth 524288 in
private def p9428 : Prog := (q (q (ReplayFast.packedGroup 6 0x56c19b81a7046208a418340b3802e06d40d3819d023602cc18e82eb025a017c050807d02e20362096c10b02be0b1206cc353069e03641aa40b3802e04b408d81af0482076412380ad02f608ac03a82e9044a02cc176412d864206b4177411f863e06b4176411b836a0d5c19181ad05e9042610a81ae805b044c0e7811b005903fe15e8225057d03a60da82fe80d702e408f404f835e091c055812d022601ac0c18138802f08ec0da81a7033a013c00b82c7060606ec07781090666033401580a703ea0da40d880e8815f087c036c21d0399005e0da804f06c6013c11d81b5034e0674085822f03a60d7c0b88181025e01b41ad4015802a005c09e404f849e08ec06a81a702f60a14027817b05c6016e03a81ef0465013e096815d020e02e40f981cf0492091c12080ab015a080c0cd813b01f603fc027819702ce071c079805b03ca06440c68193015d0a1612780c70545093e0bd819d049e091c12580ad02c60a140ae810b03a605c40c2428580ea0ada127c23b034e072a11dc1b506d60c640d6834a825304540944133869a0b940d4834702660cec07cc15b01f10826097817900d904ce1a3834d026605fc0e181d30352040c17280ef03760d040ba81f1066a05f609881cb026b06ec0778247048207dc05681d903da02a40aa8199041104ce1a682e5037603bc0d483cd048e02b40e381550652070c0be803f026604c404a815082670cd41a382e500ea02b412381cf0699001609981350009085612380ad042907160b981590389028e0f5812f014508e6097817901510226040808880a702040ba8052840303bc082802b0402043a106c1dd041908b609781be83af06a407cc0f903d900ae0eb81c8801300ac00440a7819a029c0fc41878382061a0e2c22d047106b60bd815d035a08ea08cc1c5023108860a28068842b05ec03ac1ad02ba07b2034c07500d103ae07780ea83f7020411041d5810204720a9c15d02f5046608c8152832b077407d40a5814a03a2053c0a703f607dc074411f823e06520a7c1d5039504ae0dc81590256082c10a814e841303ac033c06702a105ee142820902f603bc127417b85e20c3c170817b05690a1608583bb021a093e01783b881ef077407b4209835a0a1c142812d04fa0824138423b81de04140f6823b03b6043a121c10b00fb06040e9402f805e01f211ec0ef05c108a606681bb045207b2117c1c3045d08de0c0805e845f05fc11141e183c2016a115c1750455088e08581d283db06ec11141bf819a06fc1e74195832a02ba0cdc20303b204b4040816e8047008c0cd81ec841306ec104421f820e02e407f4207820a08820f3c0ef020a07fc106417b820e02e4040817b03fa03fa0b7c16f031e03fa0bdc08102f506c6052818882f704b408ec11d02dd057e05c81af043a037a026c175009900b60d8821e801300b400440b382e6081a050c1c100a90086038802080bf07040e9405582fe074a01ac0a1016500c601a8030807f070c0bd81d2807300e401f404780aa017a01fc047007d00de01b823c80ef01e404f406980d2079c0af40318062027a029c11f02d9009602980770049089e097822e842304c411340d9825e01b60e480d90151013605480138422092c0e6400f8352098a004c00f001201b40094043809a010a005c00f00160212002c05d000a008a03ec07d013d01fe03f8237047b00cc04f423780fe05920ffc20303fe043a025c04b047d02ce0598026846b073410e820c846304bc0958364845f06e40ad8173029d08a61148230841303341e7402f806200ba07cc2090395004e0098150805f00bc07c41e980f6019200cc04b0031078e0f181e8845b058c0c2415782ae0612113c1b5034908960e28119030d088e07781c68443033407e40b5816a0182035c1b103920364035421f825604e2107c20f0309085e0ad8184842b04540c3411b8236092a051c211014508260eb8232840f055c0f9c1ef044507c60d4815d03de08cc0e3404180aa01020f7c1d7039d07ae08e821483ab087407f4169823a05a2054c11f02d101ae08e83ca8043008410b405b802a016a034c02100d5017601080688087005402e401f803e010a011c0230151066e11281f2832308941104135845e07c2099c22f03d5046e10f82088163087c0f740af844e0642056c237046902ae11b8206800f08f400340a3845a066a013c027015501be01380ac80c7009c05840298052046a030c027015d007600e80a28037006c031405f80360182020c01b00bd0096012806e80330064020406580360192003c1d5000d004e0998135002508fe03f809e841f083c12141af835e0722115c11f079507e605c80de81ef02e407b41dd83ba07e2106c0b701bd079e106823d03cd078e11f81e2842f013403540cb8196033416b41f7846e07da102c2370456066a0e7c1b1039d07f60fe8205042d082e11b820a848b08140fe42238432061210ec2030481037e08280de842b04bc0b98168841f091410c4191844606420ebc1d704850766127820e82c7076410e416182c200dc0b1421183b208520d0c2450421037e06680fa81b3083c127824080af03640d080de80ab015c02a81a4807f006401f41dd83ba09040e743cf839e0904114c1dd0452066a101c24f03f1076e0ed820281ef032c07d40f581ee00d407a43cd835207221e5c12d02d1) (ReplayFast.packedGroup 6 0x3ec064821105a6062c00f4061844e0454092405f80be018403382dd079a056c0b9820e80cf017c03080af010209b4002826680cb0c4c0c5831080c3031c14a4035838206e40ad81c701da062401a80848083010416d810701720bfc0d480a104d5017e0d482e10172041c13880a1061d0106020803f00af060402b40418302010402f80578132049a020c153026e06040b080bb0062049c0308099078e02f41da40278292060c013401f803e0b52010c0410041012e17681a9041a0a82007c05702fe070c0e9810302fe070c12d8259019a003c131804b0056075c09881f502aa019c04f4051805e0274028405784c6097c12d800f04b208b4130404b84ba096c0d68258808701f405180b28083078c021403d870202ac1d5401b803600f41cf80e50761006e01e80e301c20e6a00ac0bd002900661d880bf071500560608388801300540bf81c303a6006c0048393011e0ea400c8056803700540bf81c303a608bc00d8015026203d40188099012a0464030808880030e3400083a4803700540e1817f03a6023c00a813102fe070c0e98099012a054400d804b00f603d403883b8803704fc020400980ca006c0f4800880e301cc0384015812e0054058808281670f0c0a583a6810703d41dc808301de0b3a04bc01503a202c407a809700fe0ee41dd83a50782038c0ad82ce816303d407883b88157021c1ca40a7822a061c099408381ea0f141dc81730105028e0a3814d074502261c683a50772000600083b2810703c407782d080d704140d480cd00d6075a03ec3bf077a05241d0406d802a0a0413e8271019a0a1c0eb81a9020a01ae0df802b028a07d404f401580d606a40e58241040601b403f81a90396090400a807d010604cc0c58344810706040ec82030106042c1e283bb0782050c082830f03aa0bc203ec1a9002a072c12081d9040601f4036c33906da01b4185407d8352028c053812f00fa06fc04440a78352028c0e5824103b2029a051c37303160dc200ac01500d70dbc18b8375025e0d24082808100d60d6203ec30b04720be200ac1a90396070400a807d0206090c120824d03b6028c11e810e8147080c0ec80ab0102028c0b740158352070405881cb0352091c12081f70406020c1118171002a0db41878105037e03340eb8145013d020e0558081010502c619c833f04120c9a00ac1c904820764040816d02d6063c0cc801481570b2c0fc830e8113022419c40a7825e08e40b4835081130cfc0bc83268107087c10382b480a301441dd407181de03c41664063816a018a021c071008501560e1805480e7048c039407b8096008a031c03500c6034c0424073870a0de4043838680af021c1bf400180e60002009c0830026015a028c10d077100060728000808301ec020403d873a0edc07383ae800f001c06b81a4800302fc000402782a60142011c383075a021c1cb401f844a0b3200ec0b1007a0222009c0d30039001600981ea800702140698026800300140ef801f0002000c01140a3833203f2050c081029d027e0dd80ea810b001c06d4083800e037203ac1b301ed01b608281fa8023045c113400d801a0044042406b83f607f408e406980da07e200bc105002d01760dc80a2809b04bc02640238046017202dc049013d01460288068809f02dc0ca402d81e2043a00bc1bd014d00560ee8100800f01ac0038159002e0054016817b0316016c059401580d605ec035800702b205040da8161002a06040278343035a0c52027c1730791005600b8015009e062c1bb404f800e01ac02781c500e9013e00a80df002d00560ce800700d60054095821b02ad00560b9817706b9001e035817b01b2016c00380a1044a01ac06c817b039e09040ec801505b208ac16f4015814205fc0ce81a7002e01ac02780d903a6040c0a981cf048e02ac1208203031602e407d81990272044c0594007814205fc0ce81a7002e01ac02780d903a6040c0a981cf048e02ac00a8241040602b40c580d50266094405c80af01f60c4c0cc8197019e03440418081027204ec0e38111000d036603580d9035a03a417d815302f603cc10c831502ea0612079c0d900d606b407482fb02f60684115831481d301ac06c81ad0142005c11280df83160c6a06cc2e70142005c035817b03160d34112832b00ea08cc0d0822b0685028600b80a100d6013c0e782410406091c055810905ba02e40a981a7020e03ec0cc81390226047a050c0a100d5013e06c806b02f6037c07481ad0612005c035818b034e013c05940e981be036403581cf048e02b40a981a703da0b72059c0b305e5037e06c806b045e037c15981ad0581037e00b806b02f6073c12081d9031608ac06f82ad044a0ae206fc06b035a03fc09940d980d6036415d81ad05850366035822f01430c340d6833c800f001c07981e080d7036400b80e901be06bc12380ad036a069c0cf819d00d60b6c0f6818b02b60cd41968225014205fc192810302ea04d2035c0d9002e03a406f81af0496058c0358173042d01ae00b818b01b2005c06f81af049206d40d3820105fa0c141178225055e01ac17b40e981b2005c0da81a7066206bc123824103ee080c18081bb019a04140eb80eb040e0814028822081bf03a40da832f01b2069c10040d981b206d40ce8223060e0cdc16480ef020e02e40ff80de81b305fc0da836706c2)) (q (ReplayFast.packedGroup 4 0xe3a015c09300420124043823f007a0dec011c09b004e008a010c04906fa0e4404983990056016401d809b0012008c06a814902a60082015c23f0079007e036817f00da0a1c0e1822304fa003c0348270803b09e413682830352083412a401b82ea02a200bc0630035001602b8237000a007400f829f054a03bc01580170519007e00e8057018e007c01582c2803f079c002401d800a007411a801d018e015c00f803f057e00ae02280c2803f08dc00281330352073412380ad031607b40ad8344803b015c01f8005003a0a6c14e81a901f100760028105019a060402b81d3036e00fc0778069035201ac015828b03ea011405280c4800b001418b8181003a01141178005061a0bd418a81eb0426082c0948226803b0074002831b03160c6200ec00505ea0c5c18c81ab062a089400282e7061a07ac02e82130192032c0568034800b007c00e82ab005a007c00e82b505620014159401d805a01b40c08243038200b402082dd00960a4c1e6824b061200741364041879a091c105806100c900b600f822f056608bc00f82a9005a0abc0e78241007e040c0cd800e805b08bc0d4803f0206070c1e6824d03b600b410880c9009e0a22016c03f020600b4153401f8082017c00f82250266062c171401f807e040c03a80b9038604841e682410406) (q (ReplayFast.packedGroup 3 0x8400c80790062008c004802f0772070c1178055000e000c04a800080330144012802b07820ea41e2802707490046048808f03a5003e0048005803e0044007810b000a08bc1dd801d020a09cc137804d04d1003e007801903f20914063824d079a095a00cc00f018e0062008c01f000a00440dd8264802309d413d827f002200740e18175035205fc02a8265020603bc0f8817d04ed0046097801b0426082c1138011014d00ae03b803300f2059200cc29705320f3412081d9052a0014148825300a60a3a00ac0150031008e0cf8022804300e4010807900b5008e0d18131008d00860498049004200ac11f803d0046) (ReplayFast.packedGroup 1 0x50002002c0188011038201bc01b800d038600a403f808f005e0234048808b001e030c0218015002e0ac2000c031001e000401780128003))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9428 : (runProg 5 (evenMask 217) (s9428,get4 s9428 0) p9428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h60 h64 h78 h79 h91 h93 h96 h109 h112 h118 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u94 := (R (R (R (R (R Z1550 u78 78) u86 86) u93 93) u96 96) u126 126)
  have u110 := (R (R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112) u126 126)
  have u49 := (R (R (R (R Z6553 u30 30) u46 46) u94 94) u110 110)
  have u61 := (R (R (R (R Z6555 u30 30) u46 46) u94 94) u110 110)
  have u80 := (R (R (R (R (R Z7449 u16 16) u30 30) u46 46) u94 94) u110 110)
  have u128 := (R (R (R (R (R Z7765 u30 30) u46 46) u64 64) u94 94) u110 110)
  have u116 := (R u128 (R u120 (R u118 Z2896 118) 120) 128)
  have u104 := (R u128 (R u120 (R u118 Z2899 118) 120) 128)
  have u88 := (R u128 (R u120 (R u118 Z2900 118) 120) 128)
  have u127 := (R u128 (R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126) 128)
  have u24 := (R (R (R (R (R Z7648 u30 30) u46 46) u88 88) u94 94) u110 110)
  have u40 := (R (R (R (R (R Z7755 u30 30) u46 46) u94 94) u104 104) u110 110)
  have u52 := (R (R (R (R (R Z7764 u30 30) u46 46) u94 94) u110 110) u116 116)
  have u8 := (R u40 (R u24 (R u4 Z353 4) 24) 40)
  have u20 := (R u52 (R u24 (R u4 Z989 4) 24) 52)
  have u36 := (R u52 (R u40 (R u4 Z1837 4) 40) 52)
  have good : Claims4 f s9428 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z609,(R (R Z4869 u78 78) u112 112),Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5466 u91 91) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6874 u46 46) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z3797,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z840 65),(R (R Z5129 u86 86) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R (R (R Z5524 u93 93) u102 102) u109 109),Z1977,Z1977⟩,⟨(R u121 Z2934 121),(R (R Z7250 u30 30) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z3873,(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R u24 Z1137 24),(R (R Z5227 u93 93) u109 109),(R u24 Z1137 24),(R u24 Z1137 24)⟩,⟨Z2189,(R (R Z5561 u93 93) u109 109),Z2189,Z2189⟩,⟨(R u127 (R u121 Z3036 121) 127),(R (R (R (R Z7759 u30 30) u46 46) u94 94) u110 110),(R u127 (R u121 Z3036 121) 127),(R u127 (R u121 Z3036 121) 127)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4776 u78 78) u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1346,(R (R (R Z5424 u91 91) u93 93) u112 112),Z1346,Z1346⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5759 u126 126),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5058 u86 86) u91 91),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u32 Z1558 32),(R (R Z5473 u91 91) u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R (R Z2661 u113 113) u116 116) u119 119),(R (R Z6961 u30 30) u94 94),(R (R (R Z2661 u113 113) u116 116) u119 119),(R (R (R Z2661 u113 113) u116 116) u119 119)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z938 u20 20),(R (R Z5208 u91 91) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2028 u104 104) u119 119),(R Z5537 u93 93),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R (R (R Z7358 u30 30) u46 46) u94 94) u110 110),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),Z3877,(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1235,(R Z5275 u126 126),Z1235,Z1235⟩,⟨Z2196,(R (R (R Z5570 u93 93) u112 112) u126 126),Z2196,Z2196⟩,⟨(R (R (R (R Z3180 u30 30) u54 54) u61 61) u64 64),(R (R Z7843 u46 46) u110 110),(R (R (R (R Z3180 u30 30) u54 54) u61 61) u64 64),(R (R (R (R Z3180 u30 30) u54 54) u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4802 u78 78) u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1363,(R (R Z5443 u91 91) u102 102),Z1363,Z1363⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5774 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 (R u79 Z735 79) 80),(R (R Z5091 u86 86) u91 91),(R u80 (R u79 Z735 79) 80),(R u80 (R u79 Z735 79) 80)⟩,⟨Z1720,(R (R (R Z5482 u91 91) u109 109) u114 114),Z1720,Z1720⟩,⟨(R (R (R u53 (R Z2736 u49 49) 53) u54 54) u61 61),(R (R Z7064 u46 46) u110 110),(R (R (R u53 (R Z2736 u49 49) 53) u54 54) u61 61),(R (R (R u53 (R Z2736 u49 49) 53) u54 54) u61 61)⟩⟩,⟨⟨(R u68 Z169 68),Z3858,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z969 u91 91),(R Z5213 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2112 121),(R (R Z5544 u93 93) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2952 57),(R (R Z7588 u30 30) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4351 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R (R Z5319 u91 91) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2238,(R (R Z5656 u102 102) u112 112),Z2238,Z2238⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2401,(R (R (R Z5817 u109 109) u112 112) u114 114),Z2401,Z2401⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3759,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u80 (R u79 Z739 79) 80),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u80 (R u79 Z739 79) 80),(R u80 (R u79 Z739 79) 80)⟩,⟨Z1808,(R (R (R Z5497 u91 91) u114 114) u126 126),Z1808,Z1808⟩,⟨(R u57 Z2928 57),(R (R Z7184 u46 46) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3863,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),(R Z5217 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2157 u46 46),(R (R Z5552 u93 93) u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R (R (R Z7693 u30 30) u46 46) u94 94) u110 110),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z440,(R (R Z4769 u78 78) u91 91),Z440,Z440⟩,⟨(R Z1335 u94 94),(R (R Z5420 u91 91) u93 93),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u60 Z2245 60),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3337⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R (R Z4817 u78 78) u93 93),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5457 u91 91) u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2412,(R (R Z6727 u46 46) u110 110),Z2412,Z2412⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3619,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z619,(R (R Z4874 u78 78) u126 126),Z619,Z619⟩,⟨Z1553,(R (R Z5467 u91 91) u114 114),Z1553,Z1553⟩,⟨(R u40 Z2459 40),(R (R Z6878 u46 46) u110 110),(R u40 Z2459 40),(R u40 Z2459 40)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z913 u86 86) u114 114),(R (R (R Z5166 u86 86) u109 109) u114 114),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u40 Z1986 40),(R (R (R Z5530 u93 93) u102 102) u126 126),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u121 Z2937 121),(R (R Z7252 u30 30) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z3874,(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨(R (R (R Z1179 u85 85) u88 88) u119 119),(R (R Z5233 u93 93) u126 126),(R (R (R Z1179 u85 85) u88 88) u119 119),(R (R (R Z1179 u85 85) u88 88) u119 119)⟩,⟨Z2190,(R (R (R Z5564 u93 93) u109 109) u126 126),Z2190,Z2190⟩,⟨(R u127 (R u121 Z3037 121) 127),(R (R Z7760 u30 30) u94 94),(R u127 (R u121 Z3037 121) 127),(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4782 u78 78) u126 126),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1347,(R (R (R Z5425 u91 91) u93 93) u114 114),Z1347,Z1347⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z5762 u109 109) u114 114),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 (R u79 Z732 79) 80),(R Z5064 u86 86),(R u80 (R u79 Z732 79) 80),(R u80 (R u79 Z732 79) 80)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5474 u91 91) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u60 (R u52 Z2668 52) 60),(R (R Z6992 u30 30) u94 94),(R u60 (R u52 Z2668 52) 60),(R u60 (R u52 Z2668 52) 60)⟩⟩,⟨⟨(R u68 Z161 68),Z3837,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z964 u91 91),(R (R Z5210 u91 91) u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u57 Z2086 57),(R (R Z5540 u93 93) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7388 u46 46) u110 110),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),Z3878,(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨(R u57 Z1242 57),(R (R Z5285 u109 109) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R (R (R Z5575 u93 93) u114 114) u126 126),Z2198,Z2198⟩,(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩,⟨⟨(R Z515 u15 15),(R (R Z4803 u78 78) u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1364,(R (R Z5444 u91 91) u102 102),Z1364,Z1364⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5777 u114 114) u126 126),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u80 (R u79 Z736 79) 80),(R (R Z5093 u86 86) u91 91),(R u80 (R u79 Z736 79) 80),(R u80 (R u79 Z736 79) 80)⟩,⟨Z1729,(R (R Z5483 u91 91) u109 109),Z1729,Z1729⟩,⟨(R u53 Z2819 53),(R (R (R (R Z7133 u30 30) u46 46) u94 94) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3859,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z999 68),(R (R Z5214 u91 91) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2123 121),(R (R Z5545 u93 93) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R (R (R (R Z7593 u30 30) u46 46) u94 94) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5321 u91 91) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R Z5663 u102 102),Z2241,Z2241⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R Z5449 u91 91) u102 102),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2402,(R (R Z5818 u109 109) u112 112),Z2402,Z2402⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3760,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u80 (R u79 Z740 79) 80),(R (R Z5106 u86 86) u93 93),(R u80 (R u79 Z740 79) 80),(R u80 (R u79 Z740 79) 80)⟩,⟨Z1815,(R (R Z5501 u91 91) u126 126),Z1815,Z1815⟩,⟨(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R Z7217 u30 30) u94 94),(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R u57 (R Z2929 u49 49) 57) u61 61)⟩⟩,⟨⟨Z228,Z3864,Z228,Z228⟩,⟨Z1129,(R (R Z5220 u91 91) u126 126),Z1129,Z1129⟩,⟨(R Z2159 u46 46),(R Z5554 u93 93),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R (R (R (R Z7737 u30 30) u46 46) u94 94) u110 110),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z461,(R (R Z4770 u78 78) u93 93),Z461,Z461⟩,⟨(R Z1336 u94 94),(R (R Z5421 u91 91) u93 93),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u60 Z2248 60),(R Z5711 u114 114),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3339⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4818 u78 78) u93 93) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5462 u91 91) u126 126),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 Z2444 127),(R (R Z6760 u46 46) u110 110),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z4876 u78 78) u109 109) u112 112),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u32 Z1554 32),(R Z5468 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6897 u46 46) u110 110),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z917,(R (R Z5185 u86 86) u126 126),Z917,Z917⟩,⟨(R (R (R Z2024 u101 101) u104 104) u119 119),(R Z5532 u93 93),(R (R (R Z2024 u101 101) u104 104) u119 119),(R (R (R Z2024 u101 101) u104 104) u119 119)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R (R (R Z7253 u30 30) u46 46) u94 94) u110 110),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩⟩,⟨⟨(R u79 Z327 79),Z3875,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R Z1180 u88 88) u119 119),(R Z5248 u102 102),(R (R Z1180 u88 88) u119 119),(R (R Z1180 u88 88) u119 119)⟩,⟨Z2193,(R (R (R Z5566 u93 93) u112 112) u114 114),Z2193,Z2193⟩,⟨(R u121 Z3039 121),(R (R (R (R Z7763 u30 30) u46 46) u94 94) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4799 u78 78) u91 91) u93 93),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1349,(R (R Z5426 u91 91) u93 93),Z1349,Z1349⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5766 u109 109) u126 126),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 (R u79 Z733 79) 80),(R (R Z5071 u86 86) u126 126),(R u80 (R u79 Z733 79) 80),(R u80 (R u79 Z733 79) 80)⟩,⟨(R u32 (R u24 Z1611 24) 32),(R (R Z5479 u91 91) u126 126),(R u32 (R u24 Z1611 24) 32),(R u32 (R u24 Z1611 24) 32)⟩,⟨(R (R u52 (R (R Z2689 u20 20) u36 36) 52) u56 56),(R (R (R (R Z6997 u30 30) u46 46) u94 94) u110 110),(R (R u52 (R (R Z2689 u20 20) u36 36) 52) u56 56),(R (R u52 (R (R Z2689 u20 20) u36 36) 52) u56 56)⟩⟩,⟨⟨(R u68 Z165 68),Z3840,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z967 u91 91),(R Z5211 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2089 57),(R Z5542 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z7392 u46 46) u110 110),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5316 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R (R Z5579 u93 93) u126 126),Z2207,Z2207⟩,(R (R (R (R (R Z3182 u30 30) u46 46) u54 54) u61 61) u64 64)⟩,⟨⟨Z523,(R (R Z4804 u78 78) u91 91),Z523,Z523⟩,⟨Z1394,(R (R Z5445 u91 91) u102 102),Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5789 u109 109) u112 112),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u80 (R u79 Z737 79) 80),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u80 (R u79 Z737 79) 80),(R u80 (R u79 Z737 79) 80)⟩,⟨Z1765,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1765,Z1765⟩,⟨(R u53 Z2822 53),(R (R Z7163 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3860,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R (R Z5215 u91 91) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2125 121),(R Z5546 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2982 121),(R (R Z7623 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4759 u78 78) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5322 u91 91),Z1288,Z1288⟩,⟨Z2242,(R (R Z5664 u102 102) u109 109),Z2242,Z2242⟩,Z3317⟩,⟨⟨(R u4 Z555 4),(R (R Z4815 u78 78) u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5452 u91 91) u102 102) u126 126),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2403,(R (R (R Z5821 u109 109) u112 112) u126 126),Z2403,Z2403⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3762,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u80 (R u79 Z741 79) 80),(R (R (R Z5108 u86 86) u93 93) u112 112),(R u80 (R u79 Z741 79) 80),(R u80 (R u79 Z741 79) 80)⟩,⟨(R u53 Z1879 53),(R (R Z5522 u93 93) u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2930 121),(R (R Z7238 u30 30) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z248,Z3866,Z248,Z248⟩,⟨(R u24 Z1134 24),(R Z5224 u93 93),(R u24 Z1134 24),(R u24 Z1134 24)⟩,⟨(R Z2162 u46 46),(R (R Z5557 u93 93) u126 126),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3014 57),(R (R Z7749 u30 30) u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z464,(R Z4774 u78 78),Z464,Z464⟩,⟨(R Z1337 u94 94),(R (R Z5422 u91 91) u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u60 Z2254 60),(R (R Z5730 u109 109) u126 126),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3341⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R (R Z4819 u78 78) u93 93) u112 112),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5464 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u79 Z2445 79),(R (R Z6775 u46 46) u110 110),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z657,(R (R (R Z4887 u78 78) u112 112) u126 126),Z657,Z657⟩,⟨(R u32 Z1555 32),(R (R Z5471 u91 91) u126 126),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R Z2660 u113 113) u116 116) u119 119),(R (R Z6928 u46 46) u110 110),(R (R (R Z2660 u113 113) u116 116) u119 119),(R (R (R Z2660 u113 113) u116 116) u119 119)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z935,(R Z5193 u91 91),Z935,Z935⟩,⟨(R (R (R Z2027 u101 101) u104 104) u119 119),(R (R Z5535 u93 93) u112 112),(R (R (R Z2027 u101 101) u104 104) u119 119),(R (R (R Z2027 u101 101) u104 104) u119 119)⟩,⟨Z2946,(R (R Z7254 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),Z3876,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5271 u114 114),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2194,(R (R Z5567 u93 93) u112 112),Z2194,Z2194⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7787 u46 46) u110 110),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z493,(R (R (R Z4801 u78 78) u91 91) u102 102),Z493,Z493⟩,⟨Z1358,(R (R (R Z5429 u91 91) u93 93) u126 126),Z1358,Z1358⟩,⟨Z2310,(R (R Z5772 u112 112) u126 126),Z2310,Z2310⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 (R u79 Z734 79) 80),(R (R (R Z5088 u86 86) u91 91) u93 93),(R u80 (R u79 Z734 79) 80),(R u80 (R u79 Z734 79) 80)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R (R Z5481 u91 91) u109 109) u112 112),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u53 Z2735 53),(R (R Z7049 u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z968 u91 91),(R Z5212 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u57 Z2095 57),(R (R Z5543 u93 93) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),(R (R Z7578 u30 30) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),(R Z5318 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,(R Z5653 u102 102),Z2210,Z2210⟩,(R (R (R (R Z3183 u30 30) u46 46) u54 54) u61 61)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4805 u78 78) u91 91) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R (R Z5446 u91 91) u102 102) u109 109),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5800 u112 112) u126 126),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u80 (R u79 Z738 79) 80),(R (R (R Z5095 u86 86) u91 91) u112 112),(R u80 (R u79 Z738 79) 80),(R u80 (R u79 Z738 79) 80)⟩,⟨Z1782,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1782,Z1782⟩,⟨(R u57 Z2922 57),(R (R Z7167 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3861,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1032 53),(R (R Z5216 u91 91) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2136,(R (R Z5549 u93 93) u126 126),Z2136,Z2136⟩,⟨Z2999,(R (R Z7688 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4766 u78 78) u86 86) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R (R Z5325 u91 91) u126 126),Z1322,Z1322⟩,⟨Z2243,(R (R Z5670 u102 102) u126 126),Z2243,Z2243⟩,Z3331⟩,⟨⟨(R u68 Z574 68),(R (R Z4816 u78 78) u93 93),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5454 u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2406,(R (R Z5830 u109 109) u126 126),Z2406,Z2406⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R (R Z5113 u86 86) u93 93) u126 126),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112)⟩,⟨(R u53 Z1885 53),(R (R Z5523 u93 93) u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2933 121),(R (R Z7248 u30 30) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3868,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u24 Z1135 24),(R Z5226 u93 93),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2178,(R (R (R Z5559 u93 93) u109 109) u112 112),Z2178,Z2178⟩,⟨(R u57 Z3015 57),(R (R Z7751 u30 30) u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4775 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1340 u94 94),(R (R (R Z5423 u91 91) u93 93) u109 109),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2264 u36 36),(R Z5755 u114 114),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3385⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R (R Z4824 u78 78) u93 93) u126 126),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5465 u91 91) u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R (R Z6844 u30 30) u46 46) u94 94) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3614⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9428 ok9428)
