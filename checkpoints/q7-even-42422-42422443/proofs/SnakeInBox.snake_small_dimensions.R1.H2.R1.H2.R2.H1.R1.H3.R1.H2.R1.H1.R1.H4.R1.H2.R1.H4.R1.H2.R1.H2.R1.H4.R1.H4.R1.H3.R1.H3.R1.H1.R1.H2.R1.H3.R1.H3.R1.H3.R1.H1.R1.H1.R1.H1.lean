import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s20712 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1022424877619511318) (lf 155659) (lf 155659)) (node (lf 131404458745999) (lf 7674539171474529533974) (lf 131404458745999) (lf 131404458745999)) (lf 121510330671253) (lf 3260681)) (node (node (lf 10805715087) (lf 1022425978875985968) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124557991190806554) (lf 7969786161343779700768) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 138553297895628) (lf 3441009)) (node (node (lf 120409073868947) (lf 8190993956846249820172) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 990906279042613296) (lf 13356277955) (lf 13356277955)) (lf 8389533805) (lf 139652204838996)) (node (node (lf 3825541157) (lf 8191075022739054264334) (lf 3825541157) (lf 3825541157)) (lf 130306960662733) (lf 1859795) (lf 138552693194836))) (node (node (node (lf 1188989886728962064) (lf 1130507970409906202) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11879686289) (lf 6936768487716607623190) (lf 11879686289) (lf 11879686289)) (lf 122610110881943) (lf 3490079)) (node (node (lf 12013723795) (lf 1022421581634715708) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 1044939577892519968) (lf 68723570860077) (lf 68723570860077)) (lf 6376071249) (lf 3441021)) (node (node (lf 6375612431) (lf 1044923083875680268) (lf 6375612431) (lf 6375612431)) (node (lf 116561924391109) (lf 8191210156016643063868) (lf 116561924391109) (lf 116561924391109)) (lf 7584210991) (lf 2080894)) (node (node (lf 11611234467) (lf 7969849201842958352398) (lf 11611234467) (lf 11611234467)) (lf 14966988943) (lf 1040503) (lf 1022407284762116108))) (node (node (node (lf 11476787339) (lf 1022421579755667488) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 990910675344359446) (lf 33538930286629) (lf 33538930286629)) (lf 5973401685) (lf 3522875)) (node (node (lf 1237015) (lf 1022435875822960708) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 1044936279626022948) (lf 4228341807) (lf 4228341807)) (lf 8781695141208057757862) (lf 126455380754476)) (node (node (lf 2617548835) (lf 127558113918988) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 999920077514719312) (lf 13490512069) (lf 13490512069)) (lf 13577312605488510795824) (lf 112161863598126)) (node (node (lf 103915460059301) (lf 1044917586854330388) (lf 103915460059301) (lf 103915460059301)) (lf 16174948557) (lf 1711436586065756268) (lf 1022413881966198798))) (node (node (node (lf 1215997189231337482) (lf 1022431475628900388) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 9002857885867424645268) (lf 7969849208440028119066) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 122610379350171) (lf 3473755)) (node (node (lf 5972959257) (lf 1130525566220091472) (lf 5972959257) (lf 5972959257)) (node (lf 1564861) (lf 1044936279760240678) (lf 1564861) (lf 1564861)) (lf 1958125) (lf 138550545711156)) (node (node (lf 98967590576290) (lf 990874390923231246) (lf 98967590576290) (lf 98967590576290)) (lf 1794251) (lf 974931) (lf 139650057355316)) (node (node (lf 8707709974640019669132) (lf 7010591491709087449108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14698569923) (lf 17114783967) (lf 1022424877485293588)))) (node (node (node (node (lf 548883) (lf 1022435872735952918) (lf 548883) (lf 548883)) (node (lf 8781505959783715651726) (lf 6493974572352735019030) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9002984002601856041108) (lf 3195149)) (node (node (lf 11879456909) (lf 1022439173015715888) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276715) (lf 6936804522011184791584) (lf 105015911276715) (lf 105015911276715)) (lf 778331) (lf 3391859)) (node (node (lf 119859250946194) (lf 7674521151578461880332) (lf 119859250946194) (lf 119859250946194)) (node (lf 8338874188302428700867) (lf 7010609525898806263864) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 893005) (lf 138552827412566)) (node (node (lf 12416524455) (lf 990883187016384526) (lf 12416524455) (lf 12416524455)) (lf 121509793800333) (lf 2007157) (lf 138552827412566))) (node (node (node (lf 1384601) (lf 1130517866014703642) (lf 1384601) (lf 1384601)) (node (lf 8855234388183685070992) (lf 7674674279463350894614) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 122609976631447) (lf 3457327)) (node (node (lf 7748434236364146507923) (lf 1130525564877914172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107381) (lf 1044949473497317408) (lf 12685107381) (lf 12685107381)) (lf 193520355442768) (lf 3359103)) (node (node (lf 6375563287) (lf 7674638245168773726220) (lf 6375563287) (lf 6375563287)) (node (lf 14430036163) (lf 7969930293024530235454) (lf 14430036163) (lf 14430036163)) (lf 16175194343) (lf 102266124582956)) (node (node (lf 12550791339) (lf 7969930266636251168782) (lf 12550791339) (lf 12550791339)) (lf 14966907023) (lf 17114783959) (lf 1022420478901846028))) (node (node (node (lf 7453250302387237781643) (lf 1022431475360464928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 6493974574551758274586) (lf 101716973740197) (lf 101716973740197)) (lf 119311374647496) (lf 3350935)) (node (node (lf 117657945956498) (lf 127558584139844) (lf 117657945956498) (lf 117657945956498)) (node (lf 69823216705583) (lf 990895283120865316) (lf 69823216705583) (lf 69823216705583)) (lf 131957033582760) (lf 139649520484396)) (node (node (lf 11476983971) (lf 7010429358823966933006) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 127558248792158) (lf 14027399365) (lf 14027399365)) (lf 16175177961) (lf 8855473078959908634670)) (node (node (lf 97318390243469) (lf 6936696429023057936404) (lf 97318390243469) (lf 97318390243469)) (lf 132505178579089) (lf 16980549821) (lf 1022431474152505358))) (node (node (node (lf 1187857) (lf 1022418281623388198) (lf 1187857) (lf 1187857)) (node (lf 4228177943) (lf 990910675612794906) (lf 4228177943) (lf 4228177943)) (lf 9224371956933029675210) (lf 3375457)) (node (node (lf 12416393367) (lf 1022439175700070488) (lf 12416393367) (lf 12416393367)) (node (lf 1564849) (lf 990896382766727206) (lf 1564849) (lf 1564849)) (lf 1941675) (lf 126456320278586)) (node (node (lf 127005338443943) (lf 6493947546356924235790) (lf 127005338443943) (lf 127005338443943)) (lf 1679437) (lf 2023669) (lf 117660227125306)) (node (node (lf 26941189316623) (lf 990895282047123476) (lf 26941189316623) (lf 26941189316623)) (lf 48933972254741) (lf 17114587327) (lf 1022435872601735188)))) (node (node (node (node (lf 1335443) (lf 1022405086678351898) (lf 1335443) (lf 1335443)) (node (lf 62125695688749) (lf 7674566193072293806102) (lf 62125695688749) (lf 62125695688749)) (lf 52232775721031) (lf 3162383)) (node (node (lf 1204243) (lf 1022421581366280248) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 1044936279357587488) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6376087639) (lf 3539315)) (node (node (lf 2214813719) (lf 6051252709085342334988) (lf 2214813719) (lf 2214813719)) (node (lf 11953868503918762827842) (lf 8191210153817619808312) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 16175177933) (lf 139652607492186)) (node (node (lf 15637749925) (lf 990888684574605326) (lf 15637749925) (lf 15637749925)) (lf 8707800064226900869260) (lf 958549) (lf 139652607492186))) (node (node (node (lf 1138699) (lf 1130525562596212762) (lf 1138699) (lf 1138699)) (node (lf 483379) (lf 7674701301061115166742) (lf 483379) (lf 483379)) (lf 135804116066455) (lf 3309873)) (node (node (lf 10182981059645284720658) (lf 1022431477373730878) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 139100906021045) (lf 1044957170078826528) (lf 139100906021045) (lf 139100906021045)) (lf 195720855257156) (lf 3473791)) (node (node (lf 4228046863) (lf 7010609501709550452748) (lf 4228046863) (lf 4228046863)) (node (lf 1035945575462789314) (lf 990910678028714046) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1958119) (lf 9371927868729675431980)) (node (node (lf 6862972516324592599178) (lf 1044957168870866958) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1071971074081079438) (lf 1040507) (lf 1022435872064864268))) (node (node (node (lf 1207006484530069517) (lf 1130525562998865952) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 101716973625493) (lf 990879889286758426) (lf 101716973625493) (lf 101716973625493)) (lf 119311240331416) (lf 3162439)) (node (node (lf 1677910037) (lf 124809335324742) (lf 1677910037) (lf 1677910037)) (node (lf 1040447) (lf 1044939578160955428) (lf 1040447) (lf 1040447)) (lf 131957033337000) (lf 138550143057966)) (node (node (lf 1351717) (lf 5682272792713718054926) (lf 1351717) (lf 1351717)) (lf 15638077641) (lf 16175145169) (lf 139649654702126)) (node (node (lf 103915460010125) (lf 1044923084412551188) (lf 103915460010125) (lf 103915460010125)) (lf 6107619411) (lf 9335178535360133824700) (lf 1022399588717477908))) (node (node (node (lf 5435957263) (lf 1022431475763118118) (lf 5435957263) (lf 5435957263)) (node (lf 12416622745) (lf 6936714450018637217824) (lf 12416622745) (lf 12416622745)) (lf 9224371956382669815962) (lf 3457381)) (node (node (lf 14563877013) (lf 138003609256030) (lf 14563877013) (lf 14563877013)) (node (lf 1548465) (lf 990893084902883376) (lf 1548465) (lf 1548465)) (lf 1958059) (lf 139650460008506)) (node (node (lf 126455112851618) (lf 8191048001141289992206) (lf 126455112851618) (lf 126455112851618)) (lf 12249124497688531337228) (lf 2007219) (lf 9372080998813587701818)) (node (node (lf 97318524510351) (lf 990896381558767636) (lf 97318524510351) (lf 97318524510351)) (lf 119311307530389) (lf 2072817) (lf 1022401787874983958)))) (node (node (node (node (lf 204817) (lf 1022413882771505178) (lf 204817) (lf 204817)) (node (lf 11879702701) (lf 6789140491931134230550) (lf 11879702701) (lf 11879702701)) (lf 103367511432038939215151126) (lf 3277077)) (node (node (lf 10403094675) (lf 1022435875017654328) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 7674701306558673305632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 140202699612375) (lf 3219847)) (node (node (lf 2214780943) (lf 7305631306099873546252) (lf 2214780943) (lf 2214780943)) (node (lf 954875284611965122) (lf 7231979464182001549372) (lf 954875284611965122) (lf 954875284611965122)) (lf 15906480301) (lf 1966192)) (node (node (lf 1400875) (lf 990895281644470286) (lf 1400875) (lf 1400875)) (lf 14027415695) (lf 16443416757) (lf 1022395190134030348))) (node (node (node (lf 10403029131) (lf 1022413883174158368) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 1044939577221431318) (lf 12550824099) (lf 12550824099)) (lf 9076770979996205891734) (lf 3359035)) (node (node (lf 98966248267922) (lf 127558584090686) (lf 98966248267922) (lf 98966248267922)) (node (lf 16980091053) (lf 8191147092427720228900) (lf 16980091053) (lf 16980091053)) (lf 135805324288199) (lf 112161729380396)) (node (node (lf 10551960982613441822734) (lf 8191210129628363997196) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 5973286983) (lf 990906280384790596) (lf 5973286983) (lf 5973286983)) (lf 1958063) (lf 9372080991117006307372)) (node (node (lf 33538393350157) (lf 7010438369321756573716) (lf 33538393350157) (lf 33538393350157)) (lf 1712209) (lf 2089211) (lf 127558583681036))) (node (node (node (lf 112159850864778) (lf 1022418281489170468) (lf 112159850864778) (lf 112159850864778)) (node (lf 9002857885867424759972) (lf 8191147086930162090010) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12765696389844703002650) (lf 3424599)) (node (node (lf 2214797333) (lf 1130522267685158992) (lf 2214797333) (lf 2214797333)) (node (lf 17114325167) (lf 8191147093527231856678) (lf 17114325167) (lf 17114325167)) (lf 909387) (lf 116560312827956)) (node (node (lf 99517413531813) (lf 6936651389728249266190) (lf 99517413531813) (lf 99517413531813)) (lf 13758980291) (lf 8892402629997261095088) (lf 116560312827956)) (node (node (lf 6936768500368374268044) (lf 990883187419037716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14295916691) (lf 14093884496544902398014) (lf 1022413882368851988))) (node (node (node (lf 3288604689) (lf 1022418282294476848) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665770) (lf 7674593220167616217120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 139103053717709) (lf 3457387)) (node (node (lf 7969822190145161576596) (lf 5682236762817187397644) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515681) (lf 8191201142220318539824) (lf 1515681) (lf 1515681)) (lf 2056363) (lf 139651667968076)) (node (node (lf 2751782949) (lf 7010483402019495477262) (lf 2751782949) (lf 2751782949)) (lf 121509793849485) (lf 2023603) (lf 138552156323916)) (node (node (lf 131403519221903) (lf 5903651740395191353366) (lf 131403519221903) (lf 131403519221903)) (lf 121510599237781) (lf 3383707) (lf 1022413882503069718))))) (node (node (node (node (node (lf 286731) (lf 1022425977131155478) (lf 286731) (lf 286731)) (node (lf 7010555477762724118670) (lf 990876590483390486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9003002018649834406084) (lf 3293449)) (node (node (lf 11879456911) (lf 1022431476434206768) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559963) (lf 990888685782564896) (lf 105016045559963) (lf 105016045559963)) (lf 1826911) (lf 3457393)) (node (node (lf 120409073868939) (lf 8191020978444014092300) (lf 120409073868939) (lf 120409073868939)) (node (lf 13624713411) (lf 990910677089189936) (lf 13624713411) (lf 13624713411)) (lf 7584194637) (lf 119861129461846)) (node (node (lf 3825606697) (lf 1044923084009897998) (lf 3825606697) (lf 3825606697)) (lf 121510062301325) (lf 1859763) (lf 139652204838996))) (node (node (node (lf 1253521) (lf 1022424877887946778) (lf 1253521) (lf 1253521)) (node (lf 16174686381) (lf 7010555464011580047382) (lf 16174686381) (lf 16174686381)) (lf 119311441649815) (lf 3195173)) (node (node (lf 14161207443) (lf 1022424880169648188) (lf 14161207443) (lf 14161207443)) (node (lf 68723570810925) (lf 1044942876427452448) (lf 68723570810925) (lf 68723570810925)) (lf 6376071201) (lf 3473789)) (node (node (lf 6375858209) (lf 7674584201973245181964) (lf 6375858209) (lf 6375858209)) (node (lf 1630279) (lf 990906279847919676) (lf 1630279) (lf 1630279)) (lf 8523735143) (lf 139654889193596)) (node (node (lf 12550774955) (lf 990896381156114446) (lf 12550774955) (lf 12550774955)) (lf 16040730767) (lf 974951) (lf 1022408384273760268))) (node (node (node (lf 13624270987) (lf 1130507970812559392) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 8191327228716233981974) (lf 33538930286613) (lf 33538930286613)) (lf 5973401673) (lf 3244349)) (node (node (lf 712727) (lf 124809335308356) (lf 712727) (lf 712727)) (node (lf 516155) (lf 7010609514903689986084) (lf 516155) (lf 516155)) (lf 9076870067985174806694) (lf 131952938975276)) (node (node (lf 11208532131) (lf 5534689832924518449166) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 127558114476112) (lf 14027399367) (lf 14027399367)) (lf 16175194345) (lf 116559910174766)) (node (node (lf 95119232770189) (lf 5903651739295679725588) (lf 95119232770189) (lf 95119232770189)) (lf 16174948553) (lf 14020088513050675347516) (lf 1022420479036063758))) (node (node (node (lf 11745239183) (lf 124809335046180) (lf 11745239183) (lf 11745239183)) (node (lf 4228325415) (lf 990896381961420826) (lf 4228325415) (lf 4228325415)) (lf 121510733373595) (lf 3490139)) (node (node (lf 5973155865) (lf 127558584238160) (lf 5973155865) (lf 5973155865)) (node (lf 12819308721) (lf 990895283255083046) (lf 12819308721) (lf 12819308721)) (lf 1941731) (lf 139650057355316)) (node (node (lf 98967590600869) (lf 8191029986742780477454) (lf 98967590600869) (lf 98967590600869)) (lf 1663115) (lf 974899) (lf 9372080995515052818484)) (node (node (lf 8707709976289488437388) (lf 990893083023835156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698569875) (lf 17114783935) (lf 1022425976996937748)))) (node (node (node (node (lf 1204363) (lf 124809334931478) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715618958) (lf 6789122477532624715798) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9003002017000365523092) (lf 3244301)) (node (node (lf 14026940557) (lf 1130525564072607792) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 7674674284960909033504) (lf 105015911276699) (lf 105015911276699)) (lf 8523604055) (lf 3424627)) (node (node (lf 119859250946186) (lf 8191029985643268849676) (lf 119859250946186) (lf 119859250946186)) (node (lf 1613893) (lf 990895284463042616) (lf 1613893) (lf 1613893)) (lf 8389501005) (lf 139652339056726)) (node (node (lf 15637749927) (lf 8191102044336818536462) (lf 15637749927) (lf 15637749927)) (lf 130306960629901) (lf 1024117) (lf 139652339056726))) (node (node (node (lf 1646745) (lf 1022435873004388378) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 8191183113528157863958) (lf 1466419) (lf 1466419)) (lf 118211661586583) (lf 3211569)) (node (node (lf 1220629) (lf 127558584074300) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 990910676015448096) (lf 12685107373) (lf 12685107373)) (lf 1892579) (lf 3383707)) (node (node (lf 4228079631) (lf 7969786150348663422988) (lf 4228079631) (lf 4228079631)) (node (lf 15503777987) (lf 990906279982137406) (lf 15503777987) (lf 15503777987)) (lf 1974511) (lf 9371783753541599313964)) (node (node (lf 11745452171) (lf 8191291195521168441358) (lf 11745452171) (lf 11745452171)) (lf 16040845455) (lf 16577781975) (lf 1022421578413490188))) (node (node (node (lf 1155085) (lf 1022435873407041568) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 6936696432321592819738) (lf 103915996995749) (lf 103915996995749)) (lf 977398781112287384) (lf 3547567)) (node (node (lf 14362542231) (lf 1022431477910601798) (lf 14362542231) (lf 14362542231)) (node (lf 8523341883) (lf 8191201135623248773156) (lf 8523341883) (lf 8523341883)) (lf 1080992019110232232) (lf 116559910174766)) (node (node (lf 12013854883) (lf 990873291411587086) (lf 12013854883) (lf 12013854883)) (lf 14564270277) (lf 16175177937) (lf 9371981913024715604014)) (node (node (lf 130304007577765) (lf 7010483405318030360596) (lf 130304007577765) (lf 130304007577765)) (lf 1080978823225868432) (lf 16980484317) (lf 1022435872199081998))) (node (node (node (lf 1140973581) (lf 1022420480646676518) (lf 1140973581) (lf 1140973581)) (node (lf 11437512784544167936022) (lf 999920073890840602) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 9224371956933029675162) (lf 3514795)) (node (node (lf 14563877015) (lf 1130525566756962392) (lf 14563877015) (lf 14563877015)) (node (lf 1564833) (lf 8191210143922015158310) (lf 1564833) (lf 1564833)) (lf 1958115) (lf 131953878499386)) (node (node (lf 127005338427555) (lf 7010456380421731205134) (lf 127005338427555) (lf 127005338427555)) (lf 44535388872717) (lf 2056437) (lf 119859250413626)) (node (node (lf 34637904994319) (lf 1044938477575569428) (lf 34637904994319) (lf 34637904994319)) (lf 12544308436063486623812) (lf 9408965512754617893054) (lf 124809334915092)))) (node (node (node (node (lf 1597587) (lf 1130491477735243802) (lf 1597587) (lf 1597587)) (node (lf 11215841098488869093392) (lf 990879889018322966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 52232775720983) (lf 3178773)) (node (node (lf 1543675923) (lf 1022424879901212728) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 7010609512704666730528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8523604059) (lf 3252619)) (node (node (lf 2214813711) (lf 6493974566855176880140) (lf 2214813711) (lf 2214813711)) (node (lf 117111478853827) (lf 1044939579503132728) (lf 117111478853827) (lf 117111478853827)) (lf 16175177901) (lf 1884262)) (node (node (lf 12416589993) (lf 8191147080333092323342) (lf 12416589993) (lf 12416589993)) (lf 8707854109071898132620) (lf 958517) (lf 9372026979807314968678))) (node (node (node (lf 1006739467) (lf 127558583795738) (lf 1006739467) (lf 1006739467)) (node (lf 12550840499) (lf 7969849206241004863510) (lf 12550840499) (lf 12550840499)) (lf 9076798002144061571270) (lf 3424567)) (node (node (lf 1243039680132481045) (lf 1022435875420307518) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 139100906021037) (lf 6789194542823244169252) (lf 139100906021037) (lf 139100906021037)) (lf 195720855257124) (lf 3506559)) (node (node (lf 6375530511) (lf 7674692288364302270476) (lf 6375530511) (lf 6375530511)) (node (lf 1646665) (lf 8191327250706466537534) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 9371981911925203976236)) (node (node (lf 1417261) (lf 5682272796012252938260) (lf 1417261) (lf 1417261)) (lf 1071978771065159822) (lf 1007707) (lf 124809334849548))) (node (node (node (lf 112711552835723) (lf 127558583844896) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 8191075029336124031002) (lf 134702591025301) (lf 134702591025301)) (lf 1794139) (lf 3211591)) (node (node (lf 2214797335) (lf 1130525565549002822) (lf 2214797335) (lf 2214797335)) (node (lf 8523341871) (lf 999920074561929252) (lf 8523341871) (lf 8523341871)) (lf 909421) (lf 139649654702126)) (node (node (lf 3557138469) (lf 5903633721598635327502) (lf 3557138469) (lf 3557138469)) (lf 15638143177) (lf 16175145137) (lf 9372080992216517935150)) (node (node (lf 130304812884133) (lf 6493992585651732906004) (lf 130304812884133) (lf 130304812884133)) (lf 14430150867) (lf 2089087) (lf 1022405086275698708))) (node (node (node (lf 2214731789) (lf 1022435873809694758) (lf 2214731789) (lf 2214731789)) (node (lf 101716906541208) (lf 990882088712699936) (lf 101716906541208) (lf 101716906541208)) (lf 121510733455565) (lf 3359079)) (node (node (lf 12416458905) (lf 15571116252) (lf 12416458905) (lf 12416458905)) (node (lf 1548449) (lf 1044936280431329328) (lf 1548449) (lf 1548449)) (lf 1859787) (lf 116561923440716)) (node (node (lf 126455515512999) (lf 6493974567954688507918) (lf 126455515512999) (lf 126455515512999)) (lf 121510062301387) (lf 2056439) (lf 116561923440716)) (node (node (lf 97318524477583) (lf 8191210134026410508308) (lf 97318524477583) (lf 97318524477583)) (lf 121510330785941) (lf 17047716080) (lf 1022405086409916438)))) (node (node (node (node (lf 598033) (lf 1022418280818081818) (lf 598033) (lf 598033)) (node (lf 132503030849709) (lf 6936714444521079078934) (lf 132503030849709) (lf 132503030849709)) (lf 122610110882003) (lf 3293461)) (node (node (lf 12013707411) (lf 124809335210040) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 7969849211738563002400) (lf 1548349) (lf 1548349)) (lf 17114587355) (lf 3375485)) (node (node (lf 4228128791) (lf 7674566187574735667212) (lf 4228128791) (lf 4228128791)) (node (lf 112163609419970) (lf 7674701321951836094524) (lf 112163609419970) (lf 112163609419970)) (lf 1135039063399170220) (lf 138554572243056)) (node (node (lf 3959791659) (lf 8191201123528620867598) (lf 3959791659) (lf 3959791659)) (lf 14966988999) (lf 2023543) (lf 1022399588180606988))) (node (node (node (lf 11476770955) (lf 1130500274231050272) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 990906277297782806) (lf 12550824083) (lf 12550824083)) (lf 9076798002144061472918) (lf 3391803)) (node (node (lf 116558434312338) (lf 1022425980218163268) (lf 116558434312338) (lf 116558434312338)) (node (lf 139100905971885) (lf 1044931881579446308) (lf 139100905971885) (lf 139100905971885)) (lf 128108608413863) (lf 116559775957036)) (node (node (lf 1318945) (lf 990906276626694156) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 999920076709412932) (lf 5436416069) (lf 5436416069)) (lf 1974385) (lf 9371756733043346669614)) (node (node (lf 33538124849165) (lf 7674521155976508391444) (lf 33538124849165) (lf 33538124849165)) (lf 7583965261) (lf 2056411) (lf 1022399588314824718))) (node (node (node (lf 112161729912970) (lf 1022420480512458788) (lf 112161729912970) (lf 112161729912970)) (node (lf 9002857885867424759956) (lf 7010609509406131847194) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12765696389844702937114) (lf 3490135)) (node (node (lf 3825410069) (lf 124809335406672) (lf 3825410069) (lf 3825410069)) (node (lf 140200551866543) (lf 1044931881713664038) (lf 140200551866543) (lf 140200551866543)) (lf 909355) (lf 126455917625396)) (node (node (lf 810742502202319010) (lf 7010438366023221690382) (lf 810742502202319010) (lf 810742502202319010)) (lf 14698520779) (lf 974965) (lf 8043744285419708792884)) (node (node (lf 8707709976289488486564) (lf 6789194534027151147028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14698602707) (lf 14093884496544365527102) (lf 1022418280415428628))) (node (node (node (lf 5436088337) (lf 1022420481317765168) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665754) (lf 6936768493214165762080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 121510666338508) (lf 3285391)) (node (node (lf 1269787) (lf 5903597691702104670220) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 7969849220534656024624) (lf 1450145) (lf 1450145)) (lf 1663147) (lf 117661971955796)) (node (node (lf 3288670247) (lf 7674566188674247294990) (lf 3288670247) (lf 3288670247)) (lf 121510062301381) (lf 2056419) (lf 117661971955796)) (node (node (lf 96218744414351) (lf 6493947550754970746902) (lf 96218744414351) (lf 96218744414351)) (lf 134704738771141) (lf 3178761) (lf 1022418280549646358))))) (node (node (node (node (node (lf 548875) (lf 1022431474689376278) (lf 548875) (lf 548875)) (node (lf 8781505959783715651750) (lf 8191048005539336503318) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8117540287063797563540) (lf 3326217)) (node (node (lf 14026940559) (lf 1022435874480783408) (lf 14026940559) (lf 14026940559)) (node (lf 103916399648923) (lf 8191147090228696973344) (lf 103916399648923) (lf 103916399648923)) (lf 6376087639) (lf 3482023)) (node (node (lf 102264984453258) (lf 5682272791614206427148) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161584323) (lf 999920075367235632) (lf 14161584323) (lf 14161584323)) (lf 7584194605) (lf 131955757547606)) (node (node (lf 11342766245) (lf 8191093037137563779086) (lf 11342766245) (lf 11342766245)) (lf 130306155323533) (lf 1728691) (lf 119861129461846))) (node (node (node (lf 1384593) (lf 1022425977399590938) (lf 1384593) (lf 1384593)) (node (lf 16174686377) (lf 8191147084731138834454) (lf 16174686377) (lf 16174686377)) (lf 135804250415255) (lf 3260709)) (node (node (lf 12013756563) (lf 1022431477239513148) (lf 12013756563) (lf 12013756563)) (node (lf 1423171021246464044) (lf 1044943975939096608) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 6376005665) (lf 3506557)) (node (node (lf 1812127759) (lf 7969732107153134878732) (lf 1812127759) (lf 1812127759)) (node (lf 1468220762355195970) (lf 990910677894496316) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 7449927727) (lf 9371729710346070769708)) (node (node (lf 11611234443) (lf 8191210130727875624974) (lf 11611234443) (lf 11611234443)) (lf 14966939847) (lf 974935) (lf 1022413881831981068))) (node (node (node (lf 11476885643) (lf 1022424878290599968) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 999920073622405142) (lf 31339638464533) (lf 31339638464533)) (lf 119311441764553) (lf 3277117)) (node (node (lf 118207768879251) (lf 1022439174357893188) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341883) (lf 7674692301558441803812) (lf 8523341883) (lf 8523341883)) (lf 132506789404841) (lf 1409068)) (node (node (lf 11476967587) (lf 5682263785514463297550) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 999920078051590232) (lf 14564270279) (lf 14564270279)) (lf 16175194321) (lf 117659421818926)) (node (node (lf 103915460059277) (lf 6051252713483388846100) (lf 103915460059277) (lf 103915460059277)) (lf 16174948497) (lf 1711436586065690684) (lf 1022421578547707918))) (node (node (node (lf 11745222795) (lf 127558583877668) (lf 11745222795) (lf 11745222795)) (node (lf 4228325399) (lf 8191210137324945391642) (lf 4228325399) (lf 4228325399)) (lf 122610245066907) (lf 3539291)) (node (node (lf 10268893333) (lf 124809335472216) (lf 10268893333) (lf 10268893333)) (node (lf 12819308705) (lf 7674701309857208188966) (lf 12819308705) (lf 12819308705)) (lf 2056429) (lf 112162668904506)) (node (node (lf 1368103) (lf 1044917586451677198) (lf 1368103) (lf 1368103)) (lf 14698504387) (lf 679987) (lf 116560715481146)) (node (node (lf 1433647) (lf 1044936278552281108) (lf 1433647) (lf 1433647)) (lf 8043744303020015894674) (lf 17114718431) (lf 1022431474555158548)))) (node (node (node (node (lf 1335435) (lf 1130525562327777302) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 6936696430122569564182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9003002018649834291348) (lf 3260685)) (node (node (lf 14027071633) (lf 127558583975984) (lf 14027071633) (lf 14027071633)) (node (lf 105015911211163) (lf 990893083829141536) (lf 105015911211163) (lf 105015911211163)) (lf 778327) (lf 3473779)) (node (node (lf 981886983751221386) (lf 5903651734897633214476) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5704851525) (lf 1044938479991488568) (lf 5704851525) (lf 5704851525)) (lf 8389500973) (lf 1785946)) (node (node (lf 11879653541) (lf 1044926382544830478) (lf 11879653541) (lf 11879653541)) (lf 8707854109071898132676) (lf 8389566549) (lf 126458467762266))) (node (node (node (lf 1646761) (lf 124809334964250) (lf 1646761) (lf 1646761)) (node (lf 434227) (lf 990895282181341206) (lf 434227) (lf 434227)) (lf 135804653068487) (lf 3244337)) (node (node (lf 1243022086067363858) (lf 1022424880303865918) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 16980091067) (lf 999920074293493792) (lf 16980091067) (lf 16980091067)) (lf 1859779) (lf 3408255)) (node (node (lf 6375563279) (lf 8191147079233580695564) (lf 6375563279) (lf 6375563279)) (node (lf 127008023044291) (lf 8191291221909447508030) (lf 127008023044291) (lf 127008023044291)) (lf 16175194287) (lf 8043744281021662281772)) (node (node (lf 12550758563) (lf 8191327224318187470862) (lf 12550758563) (lf 12550758563)) (lf 1071978771065159878) (lf 139654554501334) (lf 1022424876948422668))) (node (node (node (lf 1206988890464952330) (lf 124809335013408) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 103915996995733) (lf 7010483408616565243930) (lf 103915996995733) (lf 103915996995733)) (lf 119311374647448) (lf 3195205)) (node (node (lf 14362534034) (lf 1130517868967493702) (lf 14362534034) (lf 14362534034)) (node (lf 516143) (lf 7969849213937586257956) (lf 516143) (lf 516143)) (lf 128108541313192) (lf 126455514972206)) (node (node (lf 12013887651) (lf 8191020979543525720078) (lf 12013887651) (lf 12013887651)) (lf 15638012101) (lf 16175177905) (lf 9372026949020989390894)) (node (node (lf 103915728511117) (lf 990879888884105236) (lf 103915728511117) (lf 103915728511117)) (lf 5839167571) (lf 16980484285) (lf 124809334865934))) (node (node (node (lf 2214731791) (lf 1022421580158320678) (lf 2214731791) (lf 2214731791)) (node (lf 1405154423310975000) (lf 1044957169676173338) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 9224371956933029609626) (lf 3391845)) (node (node (lf 10805780629) (lf 127558584303704) (lf 10805780629) (lf 10805780629)) (node (lf 12685090993) (lf 999920074696146982) (lf 12685090993) (lf 12685090993)) (lf 2056431) (lf 1523770)) (node (node (lf 95668787273890) (lf 7969687072256372719630) (lf 95668787273890) (lf 95668787273890)) (lf 12249124497688531386436) (lf 2007267) (lf 138550948364346)) (node (node (lf 34637770711055) (lf 7674701299961603538964) (lf 34637770711055) (lf 34637770711055)) (lf 121510599237843) (lf 2089213) (lf 1130525562193559572)))) (node (node (node (node (lf 1597603) (lf 1022407285701640218) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795094032) (lf 8191075027137100775446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 48934106488855) (lf 3195157)) (node (node (lf 1812111379) (lf 1022425979412856888) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 990895282852429856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8523604055) (lf 3449251)) (node (node (lf 4228128795) (lf 7010483400919983849484) (lf 4228128795) (lf 4228128795)) (node (lf 117111747289283) (lf 999920075904106552) (lf 117111747289283) (lf 117111747289283)) (lf 16980484301) (lf 138553901154406)) (node (node (lf 15637815465) (lf 990893082621181966) (lf 15637815465) (lf 15637815465)) (lf 8707854107422429315212) (lf 16980549845) (lf 138554572243056))) (node (node (node (lf 1812045835) (lf 1022407286104293408) (lf 1812045835) (lf 1812045835)) (node (lf 12148170915) (lf 990896381692985366) (lf 12148170915) (lf 12148170915)) (lf 8191327264458147414166) (lf 3227961)) (node (node (lf 117110136283283) (lf 1022439173955239998) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 6936768495413189017636) (lf 12685058221) (lf 12685058221)) (lf 1603345246266621988) (lf 98967589650476)) (node (node (lf 6375858199) (lf 7969840193544191967244) (lf 6375858199) (lf 6375858199)) (node (lf 4899528773) (lf 999920076306759742) (lf 4899528773) (lf 4899528773)) (lf 2089199) (lf 138550008840236)) (node (node (lf 33538393350181) (lf 5903633724897170210836) (lf 33538393350181) (lf 33538393350181)) (lf 1071978771065127054) (lf 1007675) (lf 1022439170599796748))) (node (node (node (lf 112711552868493) (lf 1022408385884373028) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 1044923084815204378) (lf 103915996881045) (lf 103915996881045)) (lf 52232909840411) (lf 3457357)) (node (node (lf 3825410071) (lf 127558584156230) (lf 3825410071) (lf 3825410071)) (node (lf 12819325103) (lf 127558114115620) (lf 12819325103) (lf 12819325103)) (lf 893003) (lf 102266661453876)) (node (node (lf 10773132750418941878306) (lf 6493929531958414721038) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 6107537483) (lf 132506789224625) (lf 9371783757939645825076)) (node (node (lf 130303739076749) (lf 7010501419716539875348) (lf 130303739076749) (lf 130303739076749)) (lf 14698586323) (lf 14093884496544902529118) (lf 1022407285298987028))) (node (node (node (lf 3288473613) (lf 124809335062566) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 1044925284241145888) (lf 1531963) (lf 1531963)) (lf 139103053766869) (lf 3424615)) (node (node (lf 14563942553) (lf 127558584352862) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 7969840213335401267248) (lf 12416589985) (lf 12416589985)) (lf 1859755) (lf 117661435084876)) (node (node (lf 126455515504802) (lf 6789122473134578204686) (lf 126455515504802) (lf 126455515504802)) (lf 114912724082829) (lf 2023651) (lf 119860458373196)) (node (node (lf 105015240155279) (lf 1044939577087213588) (lf 105015240155279) (lf 105015240155279)) (lf 121510599237829) (lf 3416479) (lf 1022407285433204758)))) (node (node (node (node (lf 598041) (lf 1022420479841370138) (lf 598041) (lf 598041)) (node (lf 16174686383) (lf 7674593214670058078230) (lf 16174686383) (lf 16174686383)) (lf 122610110881991) (lf 3326229)) (node (node (lf 14161191059) (lf 1130525564609478712) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504365) (lf 990896382364074016) (lf 33539064504365) (lf 33539064504365)) (lf 17114587351) (lf 3391869)) (node (node (lf 6375612439) (lf 990879888347234316) (lf 6375612439) (lf 6375612439)) (node (lf 116561655931074) (lf 7969849227131725791292) (lf 116561655931074) (lf 116561655931074)) (lf 7584211047) (lf 139654083887216)) (node (node (lf 3959808043) (lf 1044938477172916238) (lf 3959808043) (lf 3959808043)) (lf 14027382927) (lf 8523800679) (lf 1022401787203895308))) (node (node (node (lf 13624254603) (lf 1022418281220735008) (lf 13624254603) (lf 13624254603)) (node (lf 837768498751226002) (lf 8191291199919214952470) (lf 837768498751226002) (lf 837768498751226002)) (lf 9076798001593970114710) (lf 3473723)) (node (node (lf 116560313360530) (lf 1022431477776384068) (lf 116560313360530) (lf 116560313360530)) (node (lf 1135011022429913260) (lf 7010591500505180471332) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 9076870068535266394310) (lf 117659287601196)) (node (node (lf 270353) (lf 990910674673270796) (lf 270353) (lf 270353)) (node (lf 5973286981) (lf 127558114394182) (lf 5973286981) (lf 5973286981)) (lf 1657386792662171728) (lf 102266258800686)) (node (node (lf 97318390292645) (lf 990874391325884436) (lf 97318390292645) (lf 97318390292645)) (lf 7583965257) (lf 2056379) (lf 1022401787338113038))) (node (node (node (lf 112161729937549) (lf 1022421580024102948) (lf 112161729937549) (lf 112161729937549)) (node (lf 9002839869819446395028) (lf 8191201130125690634266) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12765696388194831515674) (lf 3359067)) (node (node (lf 5972893717) (lf 138003474939984) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044462) (lf 7674674288259443916838) (lf 139650796044462) (lf 139650796044462)) (lf 614443) (lf 131953475846196)) (node (node (lf 94569275629730) (lf 7674521152677973508110) (lf 94569275629730) (lf 94569275629730)) (lf 13758980235) (lf 958547) (lf 9371909858729212428340)) (node (node (lf 8707655931444491223180) (lf 6936768486617095995412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14430134467) (lf 115457101795695841518534718) (lf 1022420479438716948))) (node (node (node (lf 5436219409) (lf 1022421580829409328) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550600218) (lf 7010555469509138186272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 138553297944788) (lf 3375473)) (node (node (lf 6107389979) (lf 7010402336126691033100) (lf 6107389979) (lf 6107389979)) (node (lf 855787295642878112) (lf 990896383437815856) (lf 855787295642878112) (lf 855787295642878112)) (lf 9224444023323630321834) (lf 119860995244116)) (node (node (lf 3825541159) (lf 7969714093854136991758) (lf 3825541159) (lf 3825541159)) (lf 130306155323589) (lf 2056403) (lf 9371909876321398472788)) (node (node (lf 105015105904783) (lf 6936669408524805292054) (lf 105015105904783) (lf 105015105904783)) (lf 119311307415701) (lf 3211529) (lf 1022420479572934678))))) (node (node (node (node (node (lf 286739) (lf 1130517865746268182) (lf 286739) (lf 286739)) (node (lf 8781442908838841073806) (lf 1044919786011836438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9003002018649834406036) (lf 3178765)) (node (node (lf 10805715085) (lf 124809335144496) (lf 10805715085) (lf 10805715085)) (node (lf 103916399583387) (lf 1044931881311010848) (lf 103916399583387) (lf 103916399583387)) (lf 8523604059) (lf 3359091)) (node (node (lf 119857170497674) (lf 5903633720499123699724) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161600707) (lf 127558114213936) (lf 14161600707) (lf 14161600707)) (lf 1024109) (lf 1753174)) (node (node (lf 11879653543) (lf 1044925283033186318) (lf 11879653543) (lf 11879653543)) (lf 130306960629957) (lf 9224480056518695862450) (lf 9371927891819419615318))) (node (node (node (lf 1646737) (lf 1022431474957811738) (lf 1646737) (lf 1646737)) (node (lf 16174686353) (lf 6936804516513626652694) (lf 16174686353) (lf 16174686353)) (lf 122609976631495) (lf 3309861)) (node (node (lf 14161240211) (lf 1022435875286089788) (lf 14161240211) (lf 14161240211)) (node (lf 1423205656064065580) (lf 990906277968871456) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 5973352481) (lf 3539325)) (node (node (lf 4228079639) (lf 8191093036038052151308) (lf 4228079639) (lf 4228079639)) (node (lf 14430052551) (lf 999920076172542012) (lf 14430052551) (lf 14430052551)) (lf 8523735087) (lf 9371756731943835041836)) (node (node (lf 11745452195) (lf 1044939576684560398) (lf 11745452195) (lf 11745452195)) (lf 14966939791) (lf 17114783975) (lf 1022418279878557708))) (node (node (node (lf 13624369291) (lf 1022425977802244128) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 1044957169407737878) (lf 33538661720085) (lf 33538661720085)) (lf 119311441764505) (lf 3309885)) (node (node (lf 10201784466) (lf 1130525565414785092) (lf 10201784466) (lf 10201784466)) (node (lf 4228341807) (lf 7969840206738331500580) (lf 4228341807) (lf 4228341807)) (lf 131957033582792) (lf 138550008840236)) (node (node (lf 12013838499) (lf 5903624714399380570126) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 127558114541656) (lf 15638012103) (lf 15638012103)) (lf 16175194289) (lf 119858445107246)) (node (node (lf 103915728511141) (lf 6789122476433113088020) (lf 103915728511141) (lf 103915728511141)) (lf 132505178579145) (lf 14020088513050675347516) (lf 1022424877082640398))) (node (node (node (lf 95667176464522) (lf 1022413883576811558) (lf 95667176464522) (lf 95667176464522)) (node (lf 3825524759) (lf 1044939577489866778) (lf 3825524759) (lf 3825524759)) (lf 122610245001371) (lf 3318163)) (node (node (lf 10805780631) (lf 138003475005528) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 7969849215037097885734) (lf 1564857) (lf 1564857)) (lf 1941707) (lf 116560715481146)) (node (node (lf 6912598055) (lf 5903651735997144842254) (lf 6912598055) (lf 6912598055)) (lf 14698504331) (lf 13651140118578578735154) (lf 8043744288718243676218)) (node (node (lf 34637904994343) (lf 7010609506107596963860) (lf 34637904994343) (lf 34637904994343)) (lf 1744981) (lf 17114718399) (lf 1130517865612050452)))) (node (node (node (node (lf 1597579) (lf 127558583762966) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 7010483406417541988374) (lf 1450033) (lf 1450033)) (lf 1761367) (lf 3293453)) (node (node (lf 14027202705) (lf 1022420481854636088) (lf 14027202705) (lf 14027202705)) (node (lf 102816351084699) (lf 8191183119025716002848) (lf 102816351084699) (lf 102816351084699)) (lf 1040479) (lf 3506547)) (node (node (lf 981886983751221386) (lf 8191048000041778364428) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5704884293) (lf 7674701319752812838968) (lf 5704884293) (lf 5704884293)) (lf 16980517101) (lf 138553095848026)) (node (node (lf 12416524453) (lf 7010555459613533536270) (lf 12416524453) (lf 12416524453)) (lf 8117504253868195217548) (lf 8389566517) (lf 138553095848026))) (node (node (node (lf 109962438312080) (lf 1022439171539320858) (lf 109962438312080) (lf 109962438312080)) (node (lf 3959857203) (lf 8191201127926667378710) (lf 3959857203) (lf 3959857203)) (lf 122609976533143) (lf 3260721)) (node (node (lf 1243039678253408274) (lf 1022425979815510078) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 103916399665325) (lf 127558114082848) (lf 103916399665325) (lf 103916399665325)) (lf 1859747) (lf 3441023)) (node (node (lf 6375858203) (lf 8191183108030599725068) (lf 6375858203) (lf 6375858203)) (node (lf 15503909063) (lf 1044949475510583358) (lf 15503909063) (lf 15503909063)) (lf 17114718439) (lf 9371909854331165917228)) (node (node (lf 12550758539) (lf 999920073085534222) (lf 12550758539) (lf 12550758539)) (lf 999913480043151502) (lf 1024123) (lf 1022431474018287628))) (node (node (node (lf 1207006482650996746) (lf 1022439171941974048) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 99517816152213) (lf 7969714100451206758426) (lf 99517816152213) (lf 99517816152213)) (lf 119311374549144) (lf 3342661)) (node (node (lf 1253401) (lf 1022435875957178438) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 8191210142822503530532) (lf 8523341871) (lf 8523341871)) (lf 1080992019110232232) (lf 1425454)) (node (node (lf 8338730055520019054755) (lf 1044916486940033038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14564335817) (lf 132507057660081) (lf 138550143057966)) (node (node (lf 130304007577741) (lf 8191075026037589147668) (lf 130304007577741) (lf 130304007577741)) (lf 6107603027) (lf 16980353213) (lf 127558583697422))) (node (node (node (lf 3288473615) (lf 1022424878693253158) (lf 3288473615) (lf 3288473615)) (node (lf 12416622761) (lf 6789140497428692369440) (lf 12416622761) (lf 12416622761)) (lf 9224362949183415074970) (lf 3424613)) (node (node (lf 12416393365) (lf 124809469722718) (lf 12416393365) (lf 12416393365)) (node (lf 1548473) (lf 6936804530807277813808) (lf 1548473) (lf 1548473)) (lf 1958091) (lf 138550948364346)) (node (node (lf 1035923583082487970) (lf 990876589946519566) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 12248998395249496195084) (lf 2007251) (lf 139650460008506)) (node (node (lf 91277957943850287122169894) (lf 7969849205141493235732) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 119311307530437) (lf 2089201) (lf 127558583746580)))) (node (node (node (node (lf 106663500726410) (lf 1022408385213284378) (lf 106663500726410) (lf 106663500726410)) (node (lf 11216124826914660876304) (lf 1044923084546768918) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 52232641372183) (lf 3227925)) (node (node (lf 10134659219) (lf 1022431476971077688) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 8191201133424225517600) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14967070935) (lf 3187075)) (node (node (lf 6375612443) (lf 7231844329804901122060) (lf 6375612443) (lf 6375612443)) (node (lf 117111747322053) (lf 127558114279480) (lf 117111747322053) (lf 117111747322053)) (lf 16980484269) (lf 139653412798566)) (node (node (lf 15637881001) (lf 8191183109130111352846) (lf 15637881001) (lf 15637881001)) (lf 8707854109071898083468) (lf 16980549813) (lf 139654889193596))) (node (node (node (lf 9597722763) (lf 1022408385615937568) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 8191210135125922136086) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061571222) (lf 3309881)) (node (node (lf 117110136316053) (lf 1130525565012131902) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091061) (lf 7969786163542802956324) (lf 16980091061) (lf 16980091061)) (lf 1612353545167495206) (lf 102266124582956)) (node (node (lf 6375858191) (lf 8191201122429109239820) (lf 6375858191) (lf 6375858191)) (node (lf 5436416071) (lf 127558114328638) (lf 5436416071) (lf 5436416071)) (lf 17114718383) (lf 139649520484396)) (node (node (lf 26941055082509) (lf 6789077440436839301140) (lf 26941055082509) (lf 26941055082509)) (lf 1071978770662473870) (lf 2072827) (lf 1130525561656688652))) (node (node (node (lf 94567664820362) (lf 1022413883442593828) (lf 94567664820362) (lf 94567664820362)) (node (lf 6936804533563976614036) (lf 7010555466210603302938) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12765696389844703002698) (lf 3473749)) (node (node (lf 5972893719) (lf 1022435876628267088) (lf 5972893719) (lf 5972893719)) (node (lf 17114325179) (lf 990888686185218086) (lf 17114325179) (lf 17114325179)) (lf 892971) (lf 112162266251316)) (node (node (lf 99517413499043) (lf 6789077437138304417806) (lf 99517413499043) (lf 99517413499043)) (lf 1679563) (lf 16174948529) (lf 112162266251316)) (node (node (lf 130304812884109) (lf 990882087907393556) (lf 130304812884109) (lf 130304812884109)) (lf 14295916739) (lf 14093884496544902529086) (lf 1022408384810631188))) (node (node (node (lf 5435957261) (lf 127558583894054) (lf 5435957261) (lf 5435957261)) (node (lf 34638710399003) (lf 6789149504627947126816) (lf 34638710399003) (lf 34638710399003)) (lf 139103053766861) (lf 3457383)) (node (node (lf 14564139161) (lf 5534662810227242549260) (lf 14564139161) (lf 14564139161)) (node (lf 1515697) (lf 990895283926171696) (lf 1515697) (lf 1515697)) (lf 2056395) (lf 1671244)) (node (node (lf 1384489) (lf 6936696425724523053070) (lf 1384489) (lf 1384489)) (lf 121509793849541) (lf 2023635) (lf 126457528238156)) (node (node (lf 131404458762415) (lf 999920073488187412) (lf 131404458762415) (lf 131404458762415)) (lf 134705007239381) (lf 3514795) (lf 1022408384944848918)))) (node (node (node (node (lf 598057) (lf 1022421579353014298) (lf 598057) (lf 598057)) (node (lf 11879686313) (lf 6789194535126662774806) (lf 11879686313) (lf 11879686313)) (lf 135804653084887) (lf 3162395)) (node (node (lf 10403111059) (lf 127558584041528) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 8191210140623480274976) (lf 68723570860085) (lf 68723570860085)) (lf 139652943790294) (lf 3416479)) (node (node (lf 4228128783) (lf 8191075021639542636556) (lf 4228128783) (lf 4228128783)) (node (lf 116561924366530) (lf 990896384243122236) (lf 116561924366530) (lf 116561924366530)) (lf 8523751535) (lf 2064508)) (node (node (lf 11745468587) (lf 7674701296663068655630) (lf 11745468587) (lf 11745468587)) (lf 16040845521) (lf 8523800663) (lf 1022405085738827788))) (node (node (node (lf 10403045515) (lf 1022420480244023328) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 1044949472826228758) (lf 1482805) (lf 1482805)) (lf 1777753) (lf 3506491)) (node (node (lf 116560313385109) (lf 1130517868833275972) (lf 116560313385109) (lf 116560313385109)) (node (lf 1564735) (lf 990893084097576996) (lf 1564735) (lf 1564735)) (lf 9076870068535266394278) (lf 119858310889516)) (node (node (lf 10805772432) (lf 999920072951316492) (lf 10805772432) (lf 10805772432)) (node (lf 5973352521) (lf 990910679236673616) (lf 5973352521) (lf 5973352521)) (lf 1657386792662171696) (lf 9371783754641110941742)) (node (node (lf 97318390292621) (lf 8191029990041315360788) (lf 97318390292621) (lf 97318390292621)) (lf 14027432137) (lf 2072701) (lf 1022405085873045518))) (node (node (node (lf 1171471) (lf 1022424878559035428) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 7674701303260138422298) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 122610379350227) (lf 3391835)) (node (node (lf 3825475609) (lf 1022439175163199568) (lf 3825475609) (lf 3825475609)) (node (lf 12819341473) (lf 990893084231794726) (lf 12819341473) (lf 12819341473)) (lf 13355992209000642461738) (lf 1474612)) (node (node (lf 98967322140834) (lf 7969669057857863204878) (lf 98967322140834) (lf 98967322140834)) (lf 1663171) (lf 958515) (lf 9371927873127721943092)) (node (node (lf 8707709976289488486540) (lf 990888684977258516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14430134419) (lf 17114783983) (lf 1022421578950361108))) (node (node (node (lf 9731956877) (lf 1022424879364341808) (lf 9731956877) (lf 9731956877)) (node (lf 94905178115550791936065562) (lf 7674638256163890004000) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 138553297944780) (lf 3408241)) (node (node (lf 10404369013426299748362) (lf 7674485122781442850828) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4765294659) (lf 8191210149419573297200) (lf 4765294659) (lf 4765294659)) (lf 925805) (lf 1736788)) (node (node (lf 3288670245) (lf 990879888481452046) (lf 3288670245) (lf 3288670245)) (lf 114912724033677) (lf 2056371) (lf 119860995244116)) (node (node (lf 105015105872015) (lf 7010456384819777716246) (lf 105015105872015) (lf 105015105872015)) (lf 134704738771093) (lf 3227913) (lf 1022421579084578838))))))
set_option maxRecDepth 524288 in
private def p20712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191e33386468c63199c31846278cce189a326c6990c99159e34885668d1b1a3c2b346878d1a159a302c6870acd008630280208c07180c01045fd8bfa00822fdc5fb004112de28e84b684f316d413c42818b6a0a0213dc5b504f509fe2da827e8b8b16bc2e245dd8b62177222dc5b308b5115e2d9845688b316cc22c445d8b661172612c4ad1849308e1e08c22974706145d14ba181122e825a8c5b716a12f160d18bc4973f16ec5cf4b9d8b7a2e725cac18517292dd60cb8b748bd716e42f5446d8b7611b2235c5bb08d50a662de829888e316ec23844698b7611a2237c5bb08dd13262dd84c896d311dc5b4414f895e053a184c4ad0611130e25584c2898312ac26044bf895612fa25ec4ab09790a462de8290852716f414942958b7a0a5214bc5bd052d2d862d78b608ba316dc2e84b4f8b762d3a61bc0670082010c27e4c3588c20422183c331095a0c1c2c34c338b0e02a46164c3189ea06bc0d68587185f0f741ef8016985b13d42798049178130ae29184b6985312bc27a815f03b9304e00783631825309e1e98408984b0d141a58308984714ac610c3570765307e5288a13024a25fa2d1c5250b46059c25b4ba58446078a2ebc5af0bad170e2d785c296b706745ad45d78b862e942eb4c1d847a161a31ec5b5033a0b0413c46298c5218f260dc17910ed305660a80208ce31a1433845ff8d2617fc0104c0d804230340aa4c198b16141c12e825b02a20a6c25985c3182f19bc34a86a096fb03a401746898d3e1a242b346158d321852304c60916fa085a395c727053e1caa60acc110bf9304e19883b68c671a5431946978b261a2e34a868b0acd184634b861098231a643044c0f811a00ba606c6230bf9042e07b802e8213042c00581089817089c112802e881b14b41044405880a15bc2064bff8b7611b423584ef17fd2fde5fb846f09fa0f8c1f08c09834a068400b464b847608e41ac46418b6608c407e8b6708b219043258664980f16d416285f884d7169413546598d2a1962264c3d509913016047802e9807192c32046a98432081233bc6850ced18e62da8231058609e22ebc6a90c7216c42eb856304f130065a5869a97ff15dc2f54bfd8b6a03f4244845a97f72f0427e4bf98b3a148c2ea4bf789e61604237426b818609aa26cc5c109b12fd629c84fc969f0d6c1ea847308dd2d362de8b4d052e2d3c11c823b1799187e34b861e8c0318040104b4d8b7a13ec0d681af169918d634986348c6f199c31b4bf387a2106225dc4bb099919e628f85d489bf19e426f4bf18a262fbe1b08bdc979316f42c2823904762f24238469d87c2005a2fac5f50d392ee62d983550a162ee25f6c5bd03520b5414a4beb835213f25f4c5bd03520b6c29b85eb0af20a625f3c5710b0a101a5e1c5bd03520b6c29b82910af217aa32ec6ab0cb913662d9845b08b213645e145db8b62176a5f2c027005604fa5b5c5bd16d5197e2958b8a8bf316842ec45c18b5e1aa435685f90bea1a6c32f845b08b213542ae85c097c7027c0834be1813e03325efc5d30be52f462ca8406889b110420c44498a1a2f442ea443b889200ac22643d787ae0f6400b4435887615dc21a42cf8a4e16c42d082cf0bad2f7629584fc97b70d8c1af801697b316c42e08bb10b62167429185d697af06542664bd5895614c419785ab09852f4e1ab8bba97a32ec42e24663895612bc0b745f78bee198a5e7c69f0cbd2f361b38bc89797011c0808bc986ca005a1acc35d06b2005a5e3c013020d2f16159851703b519d633a86ae978715842ea4bc1895a12bc00b46558d0a19525dfc53f0d3a1a7c33f4bbd96a619f25ddc51917152ee635685f50cbe1aa42fc869b0b82157422b4bb78a3e2ed62d885d6976706a41044bb1974a1aa233ac6950ce9198626f86610d0a19e25d7c19d04620a025d6c0eb018d2eae2808ba98b5e17022eac5b10ba92e9e32e8ba58d561a6a314c6850c512e8e0b6853316e5180633d860084c306140a1815e84af095c2b882609743073402b4b9f87b611aa04ec09d0136161a5cec23305212e6e2bc85850865106e20d841f0b0d2e66543818315212e5e077802e972b050c0ae4b93830e06140ed4b91908e0cdc4244b8f954a0cd45514b8d829206c25c5c5bd034613f25c4c53106ae13f25c3c09901712e160828107051a119c27e4b8381322e0607780b896ff067c28c835b09f92df634c862a885b05c400a8330884f10b4213858696f70f540834b79895616e42d3858696ef015c02c851903b52dd61a88551099d188e34c862296e706140a181708ca31a5c32845c78b5e18e431f85f90bee1a6c331845908b6157426a85c696e3068c0f081db052e00e4044805896971aac31c46698b6208c42d0828116ba175a254c66909512c665a5847092632c64498836b16352dbe2de81a305560a525b6c5170572077a5b5c293052a15c427485d096d316dc28a835b0ba215bc2374b6781fa0a02334cb530cd12d962dd83db092e0d842344b638b760f6c24b836108e12d862c7850d0546170a5afc5b10bb2176c2ad84d30b852d76356863b8d3e18ea5adc22f04f12d662d8865d0cbe17e42fa869b0d5a170426985d496af03f40ce84590aca0a025aac5b3079e115a5a9c6ab0d512d462ca85d0969f11bc2c28296969b11bc5a5c3e107c6005a264c47508d1131e263802d0991) (ReplayFast.packedGroup 6 0x18c631882129b1703dc01781931b15363613082049b17063c0ee4d89831e057a6c3c83d106a09143e94d858132360e01c8bc09b030fe466c46658cca300c13d476789161d9a25dc347097535fe27084e9041135f604b80b88977062c25d4d7b86020c72218c361076510ae21584310b0d35e60c481709aef025c07280c89aeb050c0ad4d738112015a6b8c239035a0a42626c4c3189a12f26b7c51903c135b60818c90959703c45c34937926e2b2c0db8af8990702346414d6b810e0e4a6b4c55705f9359e0408c448d3b13ec0d6869d08d12f262c28bc89acb13ec0d681af0d09358e0618a449ac316845da4d5f831e058a6aec5ab1949356e25585ab197d35662048389080d32fe1e98cbe8c0b08b42d286049aaf0cbc65e8d4d087a130c5d6818b1aab00440b64d53893217aa6a8c0c31429353e07480ca8cd719ac34d4bc988e20d9c5e44d4d865e16ac2194d4b88ca2d326a4c47916a1351e01c82949a8b11d45a84b8989562e22343c07504260134608862a89bf137c3434d43869a0c6a6a0c51f0a060eec29e4d3f833609e2110c1db03c2088402c4c5d8b0a34b462e82968cff15e412c466d8cda19fa69ec1e303be055c0d280169a77163c14f85c29a7314042c78ba8994b16f46524d378b1a2ea2617c3cb010a0eda062c011001603146174d35819234ce05180a10b0d34c601b807f00ae01640338d2f86ae14e468c43978a6608121c7c39709ce0e3a1c5c38b06f213f2696c239035a0a5a68bc33505fe02bc68b83109a5703b405d4d298bfa185405743b586a613321d7c3af0769349e29785ea9a4b133c691c029089d3486011844e9a3f0e0c1e54d1d86ea0f2a61dc35b1875308629a8c209a37138427783929a3314646554d178c92187268ac0f5089d344e04f8bac977f14045df4d1189ce13ec0ed4d0f8a2e0e162cb85d086eb0dd41c284fc9a1b0fbc1fd85869a17029401c82850219342611b82729a0f0c0418d4d05814a161a681c093015d34062c38627828e057a127c24f0171183e0c2816c803f0644268401d803a006c00f81550c4e186c3078cff815a00040264cfb803a006c001800719f533f604c80ba99f7013466380ae99f302540574cf78072016267ac045020d33ce2a884d099e30fe405d4cef976a33b65ae827899d706340af4bbf977e2ea2667cbdb199d33a60c7815c9927121c64947598b22164c3ac4ce789a62ed22b1c56304f133961f486d899c72a0c580cb03094e2c02617cc2f086d33862bc8585086d1a7e1a0869e99bf05040aa4cdd8392057266dc7ef048e21925ecc58b17b1336607880be99af068c14a4cd58ae20a5a669c08700b9334607380ca999f14c427e4ccd8072041a665c03f020d332603f805c8a1304944bc44b58a1212d2663c60d0c3133160d4829887cb029c1f2800f020d330e04f80c899831acc35285db0bb2134c2ad8ba8997f16642c34cb58cca17dc60186b3196932f629885ab065e12f265dc35309a132e616885f8996f0b4c2ec4cb58596176c2ec84db0ac60a02659c2d3196519ee14f867a9967149c2ed4cb18556319a341c2c7033a19946018682995f067c0ef4cad833e0822655c19f09f932a607e827e994f14dc16d85ea896b0c3c25a4ca5846630c45ce4ca3850a161a650cbdb09f9327e5d48bb10bb1327629a85ea993700dc00b4c6d8a6e31b23a4c5270e91323e16a8c8e96b3163c5ac84d89933039406346758cea168a64bc5ab097d32561198292992717042ec4c91835e0a52647c1a90631323632186170159322e0668be101420a4a135c23104d53226016802908a1196e18084088833196c20c444d818616941e6844c990f13ec0ef4bf3818616942208bf2990b03ac0654c83810e0e425fdc025005204fa146c10302020a345fd4c818636101263fc3d3080d31f61ea8c7298f7008c1e54c798466096a141c283021131de29c8c7585e20812639c36108d131c617485ea98df039c0634c6d85b217aa635c6150bf931a616b8c6098cf068c1484c658466161a631c5070b162ea2630c1a30631317e0d68c5d835e0f5a62dc03b00ad31660ab81da86330aa45ce4305860a0c6262bc2d5188109f6165819b04fa2d742ec4c558bee1162346c3d50805195e29984bc87d7170c600827a86db14242208591079a0c3c1f5836d0caa195a32dc65b0d19314e29785a7068a0d4c25e4c518a5e169c26184bd03161342627c3d3080531360c5816c98971a945d44c498b1a30e2010c3110c920082623cc370761311601f8066988703a406346318c62180a620c1a9052130fe04e80b8987b180c318821496ab14245aa4c3b88e60f542344c398a162ea260cc08d027d2fde20e844e975f0f445d2c35508ad2dc623c831c96cf06340b14b5b813e031a10bc6030c62085a5abc43508660f7c0634b55861e12c258cc19d05011aae0ca84ce875f13bc1d7469f86020cc234cc35516a91a562d78c188d2716ec5fb44498b5e1122348c5bd16e11a3e1638b568c830b0c32046858b762c62341c5b516cd19a616286688cf716d45ad46738a262e92337c2c1175d17e62d885f884fb16d413e45d98b621762336c69f0cd9181635586048cd71aac33946258cf61892306c67b0c1918be33d862e8c2f1a4c30b465b8cd6196a310c66b0c41137e34284de8ccf1a14341464f8d2a19ba324c6490c9d)) (q (ReplayFast.packedGroup 6 0x2e8a735c19b058a09e2734c5a71899399e08c811d132d391e11b8e46995f086c6574cef89a6135c6774e6586a61142085c1930215398e0c6815a84a703bc05f82531c053986045805c9cbf0d342664e5d8022032272dc4e70765396629c83b09caf038c2ff4e55817602fc005802f02b2015a729c0891c5939460418c4492b304844ac4cfb99f60072727c08b070633da726cc51098d392e27084f103b53926023804509f91aae2aa86aa9c8f08d400b4e4586fe0c6a307c1430c1d390e29583570a2213f2342c6851c83040400b4c0f81ce303a632c5bd18c938fe11a823717b534860418c368417009c6904203841613c41014e3d973a165c71dc4e90ba138e629b82d903520bec1044e3785d6327218ec4ad063938d61ed849908d1103610e840c9c67003c00983e1020a11ba718c2fb0ab138be0438e2d8072015a715c053034a0122681c0d11a0538a66fe83309a0b029c6824e27806601ac0274e25838613f2711c37500b138861a2802e9c3f02040174c0d811630320f1c3e708a107660ec84e903c5387601182729c3703dc1394e1988c211f270bc2ff064938561a383309c27021c02b4e11806a013a707c5a9093a3272706c3d508dd382e01b807f00b138261ea846a9c0f00e45bb4cf1813233c2702c1470479380e04e80ba99cb30446724deb9a6637aa181c3030635380617f8020849309240af4dff832e13326fec531097d33e606c8cf89bf700ec01e84fc9bf310846fa4df7869a0c726bac1851ae937d60758cc29be701fc02b4df187a610f26eec399074613f268dc34f0795193619a82ff064a0c4432686529a1f0ebc1ab83ad1a3614e46ee42bb8576343a0fcc1f103f213f26f7c095048a02b26f6c34d09a137ae07584210191028e21480a3019133c60788cf09bd314441ca4de78f5e129c3d848b39166129c4584de591da128c47a4de3807e2f02415c82b094e209a6ddc4f51b7537863ea8859111e091c3ed4ddb80da1f226ecc3331a3e18ba6ddc1e119d6077a60dc3f91b891fa63e980dd1095191612180db015918be464833b11c5180e60d88648b7f091c66f42a78aa6131a128c0e101b21fa20e4c2b9036616fc1288dbb1b7207243018dd9113e22ac4468833030601e4088880f1bb60a9c322862f0426044c0f287cf1bbf01fc6eec03700cd376e11f82431afa1fba6ecc251039236e444f821f1bb1180e28b82b909ea07840ef818d039236e41288dda83930ae427a85170392180c0f0818d03bd180e28b82b9039200a4012856d0ba2180c6dc8dbb19ee11e41c184511b81072628b82b904a2372c6dc8dbb0b7e072428b82b904a215b46dc8dbb09ea160c25781b31bb9180e6dc8dbb04a2145c2b682b909ea160c25781b30b7e00b43018dcb039237760f0815f047e096c04c8bc1006222ac2df82a70c8a18343dc8073009907260d981c9007236145e080911156377444f80d90faa32341534ddd9b0a1fba6e5c4f50b0612bc2b681df03b636146e54603805a36e412886031bb7227c6ecc2b91b7236ec12881b30b7e160c27a8297095e22ac4198dd902be219412086d505d209dc45c4dd99156160c257856d047e09641538cdd0c8a1ee43068dd780e6375601a804c8c0713d415c8333005a36e46dd82510a2e12bc0d985bf03b6057c11f889f01be22ac446818300f2180c1534ceb895e33aa6e9c0f107f211426e8c2fb10a5373e03e806f0f912dc65b8831a9b97096c0af4dbb8be236ec17d82eb0b0613d415c851703b609442b68dcb04b6098425584c7113e12ac26388b91b9b098c43b4dcb8a2e13d415c81df1b93021c6e3c0ed027d36ee25585f11b7537160728097017536fe2558dbb898e214a3eacdbb0fba09043ea4dbb8486091442d47d790d6090c3eb48a7914a129c453425184a236e625585f1098d30361c1805882830504606425185f217c41284daf80e601ec3d74cff8bfe17f43058ce58c2a33fa128c517057213d412882f703b5190e2008389063d11ee66d8ce484a3190c28b856d0572174427584f30b0236241288daf1b720e0c0458d911a3e0164015834f001600dc20483b708f6125c06488530f9e04644074db989ea0bdc0ef4daf85ee3624128823f031e190c15c84ab095e06cc0b885bf10a636f447187ef01b201ec46a8dbb066e180e3238602972713ac27983ac8c87145c2b682b90ba213d45c9864305ee076c6c5c2511b112e4e27a84ab095a0d0c1988d1f03c2077c0c7808f1b1636bc01746438a2e0ae427a84ab095e190c5c981708c870bdc28b82b909ea06cc2df81df03b6362411f8db91b3236fc3214dc390a6370647184a711d936fe471833f11d9190e6de88530c86238a6dec88d02f621da321c07b0fde03642ff86431b770a9c4554d99868a36626dcc4eb09e613d41d9807f006e0b9c102806691d3237c425884f0942212246fc8e911ae128c46f48e9894e12944744db78fd2129c3f24db581da02fa6bec0e51af936262578d889b67002c02c4db180f2085a6d7c0e91b5b15d42c08439073610da6d5c4ab095e05c26d4c84d1b4f236c25388e49b4b12bc0c8815e9b470eec18788bc9b4321141f4884a9b3f12141e884589b3b12b41fa831c9b370094045808f1851366625584ad083a0cc26cbc37b1b2b0d2418d4d939b0e1b626c8c34901160dfc1e54d8f9706101a68fc08b1a3d) (q (ReplayFast.packedGroup 6 0x11762cb84910f2a1c842cb87790b321e0479f878f06aa11741b6ce0f0f120eec1b6445d85ae11743b644918e4216642c4856f0ad21a643b984910efe3b141b0849b08e203ec61c869b169631b43a182d70cde1d92248c3550b321c842c48c390d361974248877b1c1e0b5c5fe8764892312445d746998d32141c3908d370d4619c479f8b550ee93cfe2cb85990ade12046394699974e122434c86f69e7b0cac6264f3b89363ce2347c65d16961a3a79cc36108e1007e1a3801e9e6f140469b4f3586b611c2799c5311aad19d633a82ce9e6319dc2d14f2f85520a4a796c42108753cae1dd84a89aa714d41d64cc1875a324e1a2833098970b646a94bb9807e04125d2c39f09f915861118ec889b32ee466085d90bee15845d244d38b82136464985db0bee156c2698c4a9e53122c2cf86789e4f0ae46a24f25864e0eba791c00d002204320a0c17902813c860e68e529e3f03b45c34f1d86ae0f041c64f1b80b639cc0d7829697eb06a45fa4f19807a016a78bce6f1de7305c6314c15982a375a10dc52d033e086c77981de9e2b024c6944ec78b063b1a75dc5bd1d7539e60d68e78896b164425a4ead8a223ab25aac59116a909260a382489e2700942684f11802206c2752c5a71d493ba62868ee88e730a7439c4c73893631ca787c2d91d8911de23b8f0d8a2a0e1615b83848a7b147429e466b8cd6318a785cd33018d18f6118863c9def16ac77b46178c2e340a784c52b076115061dd85030a813c1e28f853c9e0b03dc17e4ca18a56328264fc487193d3c0e29d85f29e03382c1d943c78a220f1c18b855906a6101277fc4ef07291a2e11885b5090e0f3c3454cab8b6e32aa77ec34b08153bee1b183b29df30c2c20546c38d860a7436e4ba5890e2e9277bc32f08793bd60cf82069de7382c1034e1d804a38720e5c4f1189906f60de81cb09f914a629484c08b5f0f3c2d74ed186ae3b42146c467051932ae29c8caa9de31ab4777c5f518c53bb611882809dd702840664ee9854218e2773c02304513b9619483089dc708ec08082929dc30d6c23b8ecf0ade11a273ec2191cf93b7e00881048d130f6c24b868916c53b7669980cc8cd719ac2d14d1387b611c46898b9e9daf2dcc0ed4d1386b61202673cb7304091a2e76b8c068d1316ac1978d4d1a2610f22d7c5af0d121a2c35686a119cd3b6e724810c9db316cc2ea8ed78d161aba76ac47716c93b4e108888c9da314ac1e08ea11af60e32767c5151d7d3b3672481049d9713c40ef4ce799ce2ea2764c51303bd19ee163867a9d8f15b45ca82589d2b16a42c34e358b7616a424c8e35173e13cc1b38e948c73066c31c424b8496161a6a9c5371aa53b1624d8c9c9aa716a46a94a7d865e16ac2988c4c931f29f45118119131d3b0e14c8ec18af217aa75fc4770ba13af629583c10ab13a861e08ea11d612dfe2dd852d16fd3aee2968bea9c0314b47004eb98696114275bc5b90a6e2faa75ace491d293ace14384fc9d6314441e089ce9d5f268c51a811915393ab61e0835707213aae1a483209d53012c0ec46619c92198273fce6506a639fa753c2db18813a9629784bc9957145c0e48caa88bb03f422e4ea386b60e4a750cdf307612e9e5d38c629d3f13cc2c34bcd846a2f3274ece470b0d3a6e1b0846c9d3303f4388416f89f607720a1c14302dd3a5e04a80ac983b004c00a8c1c9d2b341408240bb801602ea749c53907593a460158e7f8052134273ec19f1cfe39f45d181da88bb14840ce85b50a061172747c52f0b4e12fa22ec35508b9399e55889830266285a547c4e709f60782542cd27098d1c3e07e870e9457003c0098104939f0d5c1c9410f8026043a330cd05021d1176330845c93372a145248129141125de4bb8a0d02662a5a4bac97f142604cc556495992ea25645174975823a04644cd495792ae2a3c505813312e9255e7338a2b0242255a4a3c9b5139e04cc4a340ef81de33f2746c1a304660abc14b4d6583520a525e4cd6517920a5a662c2db19893a2e333854088bb0f3c1aa845c9d13088401c81e08cdb19b429f4e878112017271dce3b052d3a16290853e945b266454a811914592f1e0078bc6865b0cb400b4e83811638b2740c5390409311e27884f509f6311a023c04700720e4a73fc1df1c16080a73ec1df1c1632b273dcb9b175a10f273cc2391a8e0a6273bc5b3079e1a2273acd6517920a62739c03900b519fe2b4867e98b3068462c4e719a9e032c072825a9cdf141c2c584b2979b161411b8bcd08e130061f0836508d118e62e18c010c7139b628981a303b539ae6a38d2c9c03067c28984fc9763170c5d88cb899672d845d88cb28cbf144c1b0865e9a8f003400881068077016c01d8d468cf734ec600867a9a7f08bc14e8d3e9a3b022c68e4ccf8956333a146c5bd0519372e19a8e008d3b06bc34e4d4b89c6372a618c5bd18611a3e2da868e8ecf121c3b34c99812e32621dac197076934961a98d2488bf117c6a54c2989c630a2734c2311cd538f62978e689ac3147c6b04cf386a633ca6f7c0db1bdd38ce1b28e328b7f05e42df4e2b81b202ba6ddc48f19710ac61588e3c86bb0d747154249831e092266fc17919bd366e2718d9a99bb138c6dd4c2b831a33722cec59d185519be2da866e9be700dc6f94d7b868235ea6cec34b1b39349e2d38d269a9314546a44ba38286) (ReplayFast.packedGroup 6 0x1ce43fe82e910f6060c3b185070b161d543a6862d0c72084a3a6c3c9111e0ba443d818319321f7431ac0db0c6a09b239cc3c9111e12ac257826710d605c40c588aa81cb0f2425584af047e0394435817102ea07fc5b980290f86378439c87fd024a2e1c40e4739812e031a072c3c9111e08fc25782670ffa1ce4063802901ca057c3ea4739847e0f2444780970faa369445547278e4e059c2c187330da6315c39c86e28e9703f43af47398e460a7c378472b8e561dc439c87628e670f2425584af039217c40b084c711720ba473d472782ce10662c184190de219b662b86d2883315b41e4858304b2106466a84ab16e6096c27584f50cda02645e0803f040e1b4a336c3c90b0615b412d8c99079212ac2b6858304b22dcc39384af083205740168cd501fa19b439984e30ada1c8c75f87108e670f24255856d0b0609645b9872701fa15d4275858109ea138c256831b0da61c8c38886f9040e17c46a285c507421c746d187008cdb0a843644419895615b41e4858304b22dcc0a8825b0aea13ac2c084f509c612bc25681c902b219b40ef8d4b052e1b4c1038037002e326405a87270de21c8c380858b01fa1c445b185c50e16120c20c4727902e1fc4133881a8cdb0724255820f0432088c3a9874d0a0e1d2c3368e6e8cd7096c7638c991da5059e7a684ab095e07940ba87331e9e059c43682e905c21c9c33587708e4f21ac43384f50b060a5c7a887270f4606e4364472790d60f244348583095e15b43eb8d8504b6058439381b510a93d462c184f5052e0f2443484e303be1f5c2c184f5052e0f242b686e31b0a31e23ebcd850fad3b4e3fe826710d51e4e27a858305d20bc41484733895612bc0f28175039217c426388771172059c17487331da61e4a7a6cf4f04ea12ac25781e502ea059c7a64f4f89561c5a7a6c2dd10d91cfe37481670e7d0f2627a82e709d60bdc7a48205079221dc44688b903ce1b4a6cbc4ad1b2d3d2625584af1af1368625584ad092e0cc26abcda10fa51e5e6ab8884879312ac0cb84f50b06131c26683c906a617c417782f905ce0a447a487970e6e3d140a88f169e933d244534f4b8d923d2637882a10e453d1e1a98f43832a1e2a66ac4af19a91cae7a1872a9e8b13d4271822303b53d0e15182a10ea9397e25581971cbd3d066ac831a8f531ea4451836b11493cfe3cf8839036e20d23dec7f10f7a04644084815902a20640db879c9e5f20d441e8241107d3c9e1a9878a9e1f061c3314e7b89c613d40ed8e7b11193bce01380250f153a7e4438863036e1eca74ec1810306215a42ec30b08111f7e42e8891048a1f7a73dc56d0b06096444f8865115609040da87269cb712ac25684230661378e1fe8cec914f229c41f474b8a4214743a54d5d856a057203fc07f005d355e3ec83e910fd34860c58662977f14742c58bbe99db0d2c18e41c7895e071c66ac18d02b9305642287ad104601cc06c8c149987027c6f14ac98486091456443c986a21e2a1adc473169e0d6c288838d072a0f247164ca586da329265bca73150606dc48e4caf89c2396a654c53506ae0eda648c11b022a280a624c345069e0eb260bc52b06c216ec2ac8d210761301e2bc8e7a97e7128454c4bdf8aee32720fcc1f9186d2f661658cb716ba2c621bfc35706fe0c041d84baf8102387417e47918912123c3c84b8984663cba5aac2ad1d9e15c41484b298a2e1742074c0e9198514965f08a3683df14940f7455b8a4e156a57bc5170566068c66a85d084d70b0c1354ae380ce31146484999822626923cac5171e4d0d0e1a183308f1f0db42dd84f306ce3a722e2c5bb1d3e11c21b8c69b0b890dbe1b884d506dd1e2e25584cc8baf117434d44b59892305c25a455b8bae156c2af8cec8ab72ed42ad85d68f130a84734463d858a3582314c5010b8507be160863d02ce18a40f746a9833e1aa23c0c36d0c1e05b40c482588eff06440ae477b847206b414c477982ba0962354c5370d511dd628c8b888ee7141c5ec476d88821e2a3b5c36d1ab9094e1b6825904a6097a00fcb950986007c25f4769894a2ca239ec2e11c1d159607e8ca90aca11622ccca8f0721165e2898cae89b705140d844b18a0e3bcc258445d96a60b3a1b6c45d0b2e0db428385891762123c2cb44918596136a1b6c36d08ba141c2cb84911a6e1a6c5a985990e7a123c603473d88ba141c2cb8d370d362d4c167873c86db1664376845d05420db428384911a6e1a8c338829b0ada15ac10e86c51c0234440a88e6e8b33166437f845d0b2e141c69b869b16a6323c2b147658a0e34da2cbc5970e411d3e57b899903d22b8a34cc10919ee068c0ef4563859e1b3a26dc5db0bb2136c2b145978bde0db61b6859717bd1a2e2d0868a8cdf147c2ed436d86da12462cc86fe86db117439085350ade15a463186a30d421a6c33b86590cba0db41e7848908b203f434c82d705b21cf42d1866f0dd212443b446998912318c34d865d079e116407e80fb0ae23cbc376466f89122fca1b6c7210ad20db4762870c86db1c842c482d706da120c24d849d0ed61e1420cc3cd088210621b6c72105b20b5c376845d18c61a6c5a586cf06da0d5c2b7866f01f611c43864491893a355a20cc5b50462030c2d2841888bb165c38f436d8e42165c2cc856909221e043bc845d0e9e0db41aa8f0f0f1d0db63ca82d906d9)))) (q (q (ReplayFast.packedGroup 6 0x2b430c801d0c4a0bb2109c1e3112612bc11f82450486217c45181d102c1055600388010126000c45e81e31126036c03b801d099602b200ec1e31126036c30c86010c5e099c31c886e800f000c45e81e31126036c00e82130c320ccc2fe86230c56217c1228def015a208c048800702aa360c3d681b70e7d18ae00188bd066600740f1889301b617f460882130c3212bc2568727047e02b40488001012a005c41180390ee10cce03e807b0ea621fa109c003117a189410982ed80fa01c439b887f0f8e21bc136c18703e6198a109c003117a00740f1889301b6180200ec333067e0cdc39d88c08007000c411809503c6224c109823f003a036c056861b0c6e09b2109c0031046084c4228117022618aa109c2fb05da217c0018823012a078c44980db042602b430c860d10fe18d43d681b7006918d631a8e610706230a31ac2ed10be000c411809503c6224c06d8213015a186431281b319be21bc31c88c885db078c449826110de098c17588ac806b00d403a804c8427078c10988928007078c4498003108a0bb412182f3114518b60dd86b485db078c05585830ada18b412e82ed112619b442f87ad09ea138c43f81dd036e1ad2316c76f0e4d1556073813e8007000c03687c70742330c462811d1001000e0f18893003a000c265c23f04270914393885e803b12ac0bb8183119221fc2aa83510995000e39288ad0c6a182c316821305d2078c42f889301b621fc3dd80031d061eb2001c1b7009a3394001801d0bf91eee27a84e305da0772109c1e3015612bc0e3887f0ede058413081b31b3621bc10981e503d231143e3476f83c602ac44985830ada1dbc12d47718f5a232402681b30efd1dbe25584af16e621bc1338801013e031c0148d5c8c6b078c31a88928ec312bc3bf82b51b49078e3b081e28e4b048c08f862b918a0e843e342ed9c9e230a10ac1f51889078e10a86231e9221bc39b82ed10fe05ec17c884501b21c940f281e90f8e377c0f182f91e9221bc176887f02f61dc43d6862b1829078e176887f1e9221bc10a86230e6e05ec17c884501b222f439281e90f8e079430a84af095a311401f80270046005c04884a71c56078c46047258ede1dc461e462b895e06cc0db8ce910bd0bb63dd82ed0f8e047c31542f5812a1c92176c2150c463d2443787370c2a1f5442f82f5108a036417680371782024439988a30f87091c05642ed9e9221bc10a86230e6e1f5442f87ad0f860bb445147d58326085460884af1b120574615823f03661eb46728dd501a2208c66188008f8706ec2df4737917a12bc03e807100ee21fc3e387ad0e6630ac39b88a310be06cc2df477186661dc210acf4904291eee17a88448ee312ac3b84215842a22b43dd82e310fd1eee10a88ad0f8601e43dd47c390de05ec10a88ad09561f0c2fe83331bfe23223e1c0d90f770b9442247719bfe18ba315c2e311590856437821503ce0bdc43f421590de18ac17b887f02f61d8445e807d042a1dbe255853b0ec7131c464476189562dd4464473f90fe0a9c464466d8cda1cfc437475385f621123a6cc9910011cfe13182e911591cee72d88ba838f160c2b681c704b633aa153c4ab054d1ce61998f430c5d1cde01b8d728e6700dc5d047279b4a2322392c0d901591a5644f8865048222aa343c06d00f21f021e4c74d0222044c3dd40e581ca0f2420cc2c30edd0f2607282bf09ea160c14882ab059a1a54257841902c2039415f83c90d0e1ccc392873a8d2b039416684f50b060afc14c8419079213ac34a82650e4e1cec3aa880f0cda330c104472781ca098c13282cd09ea160c15f8299095e106414882ab02c21d4439b81530fea2154661866d0e711a561e4889e8d0f13ac27a863918e9106634383c90e4e1d843b187530d2a1a1c25584af02ea039439f82630ec6106443546958b0615b412a86948ec70b34072473f89561a1c2578175079221a427a80e5057e0c6439f476189ea039415f8319095612bc343817507921d84434873f85861cfa3b0c3c901ca15b42c1825d095612bc343817504ca098c64c87f68d0f039415f83c909d613d42c184ab095e15b40f28761040a08240b88b730c7205dc12c825d056a1d2c6f9888d0e6620cc3dc8035036e1a1a3b0c0e5057e0f2410c82f109d613d42c1856d1d8e096466a82048e4f072407283c909561c9c2f882b7098e3b1c3aacdcd113d1cce42c886504c618e442a4727895e07240b080e5079212ac2f884c7113e098c43b866d1cf6173c479416791662102072c0e505e2059a336c4ab095e061c0b8466b8e4e219a0b3c1670cda059c16a87330cd61bc4364858b1dd11cce0728733056a1b8a335c66b0e451d363f981250f7d1d2e25784ad007e026400b473989d613d417082088cdb13ac27a866d04091cce072823f02ce0f2427584f5095612bc17082f3040a21040b88b7300521f7c5c38d7d103e04443ff416782ce1b4a393c2670ff119ae07282b70cd51c960a987248cd719ac1e480e505c22242335c761095e07240b0866b07921f7c6be87ff04ce21b4336c639117119ae17080e48c7312ac257818b02e103960b383c90e4e228407281c90e66223c2c1856d0cd503962c1866d0792160c2b687390ffa039464c825a81cb039439c87fd0eaa0ba443d863900f220fc0738cd1018e027c40e8b630e9518e61e4888f01ca) (ReplayFast.packedGroup 6 0x6544138089022a22c20cac4af185621846c287e50b7e06cc729410b806e022200cc07b00c212bc0018c2b10c20c5c1368871006e2f0404887330032189430c810b100a09a413388b105c6225a085c8a5012e1f0c3f2406180da000c030807f0f9d01860308e4f07421c9c405811d11dd018601b800300fe0e840308117106502260fa806680c3000c0348061105d01fe1a8861080c3045403381f51169000e03c807b0d0e0cfc4418037181a221a000c00300c202240008339067d000600180011b3a23cc00180011b3a378c39d807f09c613cc0a0839280ff000c0008ced07ce081c0308737032a1c9c0858cf90c3236741a58e5b11a203ac06c88db066e044c30087cd02ee01fa0cac0030e6e018410380d9011200046ce81950c32236c44384a511de366446883370c02060c4798e5f113506561038003000233b41f38d9d1a06202a085c003000236744164089800600046ce80890696138c6f1873b09e60e4c30888f28113000c0008d9d1bc61fac0858f21000600046ce806101121f34089882c8113018406c810b1e4202240018737000233b41f38d9d0696378c2c08583006e2f0404880a901d6396c01788d102ee06541a68d29066e238a085c089000600041a5810b00c2081c06c80030002378c2578c2b19da0f9c6ce8de1016618641a68389094a218c44d88ef030236644688443866e18021c4c00300021cdc6ce88da869b000c19cc737000236743558060840f000c0008de31b3a1faa000c0030e7e0d342558bd700061cfc72f876300c2000c3218d97095a1cfc1a6831b071236bc6fb836909d613d419c88d70f62226443988850306237c0008337119e0ea43e5820703d21b3a19cc4130006190c6cb80610672129c441433980c2000c3218d97095a1cfc1a6831b071236bc1b48b711bee237c25388970f5e060c00083390886232c38483a9085e1f2408c88048ec718e439f4603895e36f461586028003000c3218d9700c20f9c20082511b6e17f4608804f000234a23a6c0951a511cfe03080030c86365c6e046438c860504479472582fe060c4328d8b113d190e00184ad09c6190c279839306360d3447946ab80f6236a321c00300c21cdc6d3417982f2219a19fc07900e61e92191c0e101a6202218ec0df11310c5e03d8dda816320cc088880e80c3000c0588061063a0c5c055431d81620c8c00182f305f20bec2b684f50b06138c25784ad067e1004321831d1b6a077c0168778867f160c2b6825b0c6e378419f4637895e2fec0af433f9156223427a84e303b62194199c1b50d69018619180610f9d0c8e0588bfb00060d343c5414189560cca058c00310a60d347a18e5f0e4a000c03087bf0d56214c1a6878b107a20e40c1884900fa1f4c06d84ad1bee0f9c1a6831b09e6138c257818b032220dc41a8d870282212c6ce8393006e005c04880b10c3218045c882671cb61fca0a0c83900fa10fc19f863706460502355c4ad10a637dc200884c8cdb2104136883704d21fca30bc197172d095612a8da4864712bc0d9877f1e7d018600180610646211c33684ad06820c6c6bd84ab0d3e017c27584f3076610bc3f986170712213230bc36907ce13cc271879f0726389c200860b0c2e1f4a336c847068235ec2c0856d1b2e0e6c42781330fe6396c64c84068647000c3a6800300be13ac279866d06460ec2336c05f09d613cc1d8857509d613cc2c085830af612ac256856d06821a7c6bd83b3063636642178d59080e19b4619432389e612b41a0831b1af6138c2008d6b0d550186001873f064601823a9c0d11e290c8e191805f0cc61d366cb808d0d570c5c09f461189561aaa303c3391cad018625584ad10920d2439b831b0f3e0da4019806b009e181c308806103ca214c690883703d21aac41c473f8646017c27584f307720ec2336c66d1869170e15085c28e771604256856d063e0c6c1a58406862f12b40158029004603d418e831b0b0215b418b840701da00ba39bc4ad06923912258c2eb0bd5104e2c584b088231cdc208841310051cde467841710111c9e04f8d828e4b365c42646bd81ea04fa336c4f50b060bac17982908cc713ac27983b08c6f1604256856d069a3d046fb44cb993210e20aac4eb076502ee2f780e4803b0d1472d400380061f840aa884501da007405d84eb09e6132a0aac0030fc205543a64635810e04fa317c383090118ae078834f089d132e09f8be5011a02046d083b082ab000c3f081110232208c3a587c68177132c00187e109e6138c46185f1068611fc46083c102aa22f204bc0971781015e05d80568c470e3470583b082ab129c0aa8844899712ac3b1434387f211f2199c551098d05560768c83027d012e1c18e60803b230c46280030fc200740258cf11182128c422805d81da3062025c01d0aea16042c1856d0b8a012c3d6808b070601740e4847e8097007400187e10426012c00e88c500061f842ba858109ea138c46084a3066621140aa843705e60bec451887f03be06e435e4333881e104445d82ed895612b41a14213869e374a00ec0030fc213ac279801d108a03b40f1c13f01020eca0aac0ed012e30b4055c081027d0076462801d022e208a00ec11d0242200466187c6800f173c23e40038006078c44980ab0306060443f81c710bd000e00188bd03c6224c06d80071002024c0aa87ad0426)) (q (ReplayFast.packedGroup 6 0x8221a0c113068121c60148ee690df25a4524811913f521b62208f2909163caa433c00d10cd21ae0a581708dcb1be416286e48183030460f8111023225ba398c02d07951cbe01580b90e911cb6397848709161cb2397c731090a1cba434c903125e09144934867801608f2431c22d0b423b62430cb5d0cdd217e0c5802e908b066c77648378f7620da3afc085188a0b54084475b890e122c3ad475d8ebe12143ae4351926e0d440da81bb12590d461a889268fb327cc5908acf0fb22112427c5910965211612386b490830a7416286e2907f009c0168228906f2b140db8932906b06dc49a4787891e12342448786905f281408c8970905b27d41228b12904f07f41cc84fc904714ac218481d95862c2412289e689a70b2c24780fd09a5206e11a815c8f1f0f6c3d7436586ca1e3a40bc5a918d9202e2c3840306160002400c1a316d91ffe38e83bb0df11ff65e2851703460ab46a48e8905d22dba3fbc5ed0e411fd674586b08fe300ac63d41978322065c12e47499dfa101a291c5230a3e1d220c9c193031e07620e1c08b038637ec71147e5852e34b42c1823b194109e614f82788fbb1f742438c548fc30d845b284971c9e3c023efc1a905aa08223eec4870d6617e23ecc93903762b3a3ebc6c50dbe34fc37647d584223a123e7c2d50531189601c81048b7f08ec5ed40938b7e091c312861901251f1e2de85bb02111f0e2898d3c8f7706e40da89228f6b077c0d281a302091ec62c08ef900011ebe2dc8e948f5b082c68d47a78b0215dc2be856f1db91e8e1a78c048f3b020c5d741f581ea07d23cdc585180d136624384d88437144c10d47638a561d8a2ffc4f90bfd06b602281ac8f3316f45fa45c38a1a170a049c0d10125191604a86448f2f0cd470b404986c601221eec3dd1dc91aa616c86a88ef30db463c477186da319212cc36d04b1097e1b6825e84b70db412d476f84460aac73645af9c922e122c6c58d0b5d1d8e1ab8ea08c87144476845ff89d2311a26bc36d1ce102b62d58f328127024c056400586d617fc305804f000a190a221c07b088509e62fa863b045e34ec26b82788baf175c61c473f8226258239dc0fd196a2ff22eec4e109ce0ec22b3c30f1671074e08f8131142106b60d68e40838307040e984df87560e9c27e425d86da097222ac421190900d60dc803483eb2f94227410b81e2042c0fa4281879e168428f82c51cee159c26f86ad1806177422a82808e6f16f41198d5a8e67009c01284ce8e1300fc60946fb83d607a457446ab932226240f389a28d0f0f645bd464b843232b41018ba31c9515fe2bf864b17d5043e007810e8cdb14640d2805303b906ae1b6823704bd01260d58065009119960d482048ca70b9c658464386d60cec010463789c213c40f04615920a046447c461186ae156a300c5010cf5159608f8131141107be0ce81ee81130224586824713c9156e28c8390811309040444509853e0b240ce855a89232d2c5a9848f0921137635886671e0d105628f853e877f162c61c438987d22cea1a8c1b915710d365fe84dd0ac90d06096812514290cfe4c0812912a50ce6537824715110c962c2840a862f15a42bb840a85db161420442e3949a1424507426d891a354210ac0fd0cca1162103c4bd02e107fe1a08d0683eb33641b68e0282170fc41ff8586811309144f54061893630ea02ec4811e6a11f200cc00300ba1fcc00c880500fa0bec3fc4019800601743f9801900d2000418585810ada01841c18cd30392120435e8dc708110186405805d8032022402e8e61070637cc08580f280bb018403486bd00ba02240fa807f11e507d6030805d00020c2c2b68581080607fc0fa8089003201a407984e309ea076c2c1856d040e096c31b42079c1603b41df8e5483ff0bcc030405d80c201a435e81c9003202241c184810ada160403080010616017420441f585f20182079c88700de1f32044c019011203ca0cac291021103ce000830b09e6138c1c68e0b11b601c43e6408981e601840348001061616042b680890d7a1022044c08902170bec030408981e6018400c80690aea13ac27985810b0615ec255856d0112006c6f980a9039211f409f8be508c203d40628307075903ce03080691b8d02266e787c100e2220a030c019000601a4030884900e201f43df883904da20dc08582691081018600180890032018400188110032006c1e44089800600640798089109103ce001806900e201f43df8839042a19b2044ce4f109901860058c0d1099006e25784ad1935006600c8075003601846d682ed011222043fc8075110a1054001883900d2371c03a8001061616042b684090f2e1bea044c06100fe000c6e8406180c2006200dc0190036018603b8003109201d417d888280370004044801900ea01ac3e0839d11020bfc3fc806101ea0d3c00d85750b020e8421e88890896105c1f383250ca618544438d0307f21f62044c2fb00c3006403a80031072000c03f885280331e6c00c8061011204cc3cc408980061e7c6b381350f5607fc3d1826705ca1e9a030c1290f390066001879f00321e6403087af00fa1e9413687a301121e6c07982670f4d0226001879f00d204fa030c7b500320e843cc401980e201bc3d780610f49000e0398019000636bc030c07f0f710066001807b00d2018418b8733006e09b445288710032) (q (ReplayFast.packedGroup 6 0x7d42dc82b505e20aac08489330752070448d83e71d4a01ec40687570e6a24d608a811b140d24ce24d82ab021217a437dc1f500e51a1e37d86aa8d033664331464f83b2093c04e459380721a1a29fc4e309ea0782259cd151e0a113a044c4ff0a7e1a0432780890b261b7a044c4b301121b7a127c4e309ea077a04ec0f1013a093c085492f84b6057a496c4e7190d19362708eca81a3193406842e395420b8c50b49298b723ad21f7c34b07dd0e3e686838e819303ac064492781e230fa491cd270a6e339a490c5190725246e4898a8491bb2f6c1d8482d956a2bbc12289dc8eaf0eec3ab4735905a2b420eac1d51c4905be273816e87df0fbc46e831a8e531cd414f87289233005c1eb8308918f03ac227802d1cba057a19cc339138a271c12089c884c729e454582631531036e06d8d288c53163c314475382be189c463407180e21d4a48bc11b0232267a461c11b0232269a068c0d1136a03544e347ed8fda04540888a228fdb295c08d89fa867f20343f680af0c32230c19f491386a61344726802911fd0cde29d84c702fb05f4579817d066d01e629d8dbe80e301e4038475380e201f403a891a862329d45488a8713a209143a9407b8a76131c5cc8a87062201d403d891a9207240c0888117148d240e503811d14d924061d78345119923f64c188fd142d23fe1a28bf691fb04c455048c391862c5a47dcd29137a046c4f848f98ada1ec2477c11b022a2802134c269161e28c41338ae484d309a45148263143909a6132826915b923ae531811114690b8e132826914ed01ce03982e2864b15c41924443898e05d422148c5869e2312473c0f704e600b446248e194be044451848df81522f0246ec4ad183920fe41f8871089d02ce68180b291b304844a848d38296005a0e9c95d03a628c2466c53507660ebc1af833088871f9c4c6894f12ca261c049899c867f110c59e42e385c60cfc4b3813113f101ee03e807a919727ec08b8a24917b044408d811d14c902ce45e80b28c9b0364326431186222aa2462ce0f089d05f60bf818302fa2b02034c06900f201f4037807511f6245c483891b1a360da41d0839d123e105c48c433782fa2312188c311066e2a92464ce49002d231e257858682fb09840be48c583022aea461c18115a9230608e811b023223f42f48900917f33ac0c68d00917b22f450c8247144d0ce619c8243048a29c245ec243048a286a225c44b1bbd22ee17382d90c1e095a45ac6370bd501ee03d8a8681a3036c06c80d114150d061d28ea480e70cfc1a0811f02362542038c07100e601ec4944071922601dc53f406d80da01c445a486f90de25ea038c07700e223ea45ac91b00d625ea036c07300f601b447f489d85762272437c1d31531193606f80d3136d105e20b864c8ebb0aec43746498eba19244a148a986a6113a44ec945138604644d9488b90d62dcc12f40c98b7203242f18d32905326ec08d89ec901b28fc08d8b2e900f2d0c2538b468fdb27444e0811b13e91d4e490807514ea285c490817f036e33ec3a947e78242046452347b7824204644df475d8232047c4dc475b8232047c51c46498236252230ecd1f1b220d3c20444f7885e0332225c2fd05b217ca188c9d10ea6285a17fc5111e3903d607a82ff10a2122407a82ff10a2123c2dd85b90e210bfe2dd85b90b6e1d6c06c82ff0946129422588d908fa11fc1f383f506d222fc3e38829012a345c4668311023a201c2118703090e1c2a188c48b090a1c4217fc75b0b7616f42db88e1094e23ac478847d08fe0f9c1fa8369118e0cec27b88d305fe0c44324861d19f21eda27bc4f70eb91d3606c874c8ebb16ec2de875d0f6f0424418475d822220323adc5bb0b6e1d6c47087ed094e23ac1a188f08eb716ec2db84a3094a112c46c83430fcd15ae3ad875c89ef0d1421184e581d6113a225c4a511b9078e1a383ac81eb112c07a85bb0afa15ac2db82fb05d60be417981e3115223c423f88b501da1f1c6ac87b6889722f468a85b909da13942db83531c6217ca07ac8bd117613dc276888b0942227407a844a913b16ec2db847d11cd222e2dd85b708fa23c2225cc4908951ede3db888b113a20c43f688b70372090c06d861a917b22d42be857301ce03d421b48bb91c2078e2dd85b90afa15cc27b84ed0f0e22ec21b80f503c522ee07388b5815622c627b84ed076522b62dc85bb093d229627184f3072105f60be88a502f62b82452caf302fb05f40c18ada8f4f090c1238abc885310a43d348a381d63882450c3810fe1191e0c3816c8c373a5c13b861b0c8e0a9244cc4410e0d1e6e11d879a8fbb0f3c3ee47998b5610e231ec2d10cdd16fe2de8cce8b6b0b5462b87991ae216fa1a0c9ff149a04644b5433f867e04ac08a812712a50cfe17181130222256a15dc2810682044408b896285030a041a0833e8503259c4fc813314a5001619d8004845717c438c88810fee18f435882bb0d8a14140cd85b50456225c37b8f0d08ee11e414048978cce350231ec7f70c7a2202140c6ff0e1a164414042bb910205442f887f70e320aec31e86b10ce2199c27f8f07109e1bfc23c83bb0ded224e18a801691230d241e5488f86563962442c2c3110308cc376473b86aa1cea2bfc5830afd092e1b6824a90ff0264666487b828a056a201c5710b0a100a439c4ed09ee0ec2022c03f008a) (ReplayFast.packedGroup 6 0x224034814706f2014c1b1820b07ea0fb41fb85b90bc217942c3838b0342071407b8d091c4224620e2c069037e17a40dec079034b07d417e414780f202241fb83ed00d216e40d28575039211fc24d8146834b01a4044820b00b200f41f681a508e209220d2c0690112082c02c803d034a16e42f284fd0a2e0c5a03cc08904160fdc1fc83ed00d20f9c0e681c503ae0bcc15a82e105de0aac03c803919ee0da41bc84731a1604345bc809f066e03440de84eb0aea17ac6cc80ae837b16e468285df09f901e6044853b05de0b8415a82f306c60fd40348cbb03ae07140e683f907ce06f41b48379044212ac27585750002376403c83370bd6000c6cc81cf01b21d346e58824844316e429a84fc837b02242e7806904160fb423f805906ce126c238416f8b7214d4064414788fe11c42e284e709f600f45e6822100b200943a940c997161982057c0190002372c457889504ca200a034c08907ee16e429d80c90956169c0b781bd1a4e01a468282e9015e14643da40af8b4e0c0a034c0c9037a349c0b7808918a6113c07580cf1a2a082c1f683f716f214bc2d384ab07ea0fe41f381b30b7214ec12683690a3231b41748c3703b20d740a38c4d0656005c048828105761d7444e8069015e186430680510c2909360b78089019206f469383ed0bda11fc174892d08e106f629d8089019205bc0de84170b4e17b42f4824c882f314c1f683f716f20fd428c8219082e0e441cd8c50882f2a3c1d281471c7909262f6847e837b17a40b780c918a612ca0b7c089019214ec2e782e11236349c1fa8ea507360e942ad85a70499032604483f902de092406482f705d2188c0de8519019202241b1816f07ea105c07588c70f46166220bc16f19ba09240de85190112032410c820b07da0fdc1fc81b3082e115431b8a8f1ade06842dc853b03f2110a22accdd0c21105e06482e901120d8c0b78cdd049206f461d851906d20fd429d8d2508aa07d410583ed07ee0f9c3088637151e0e441a7864f021e0cc420b464f85d216e40fc80728c2316e445f85df0c2106f60b780890492032417482f707f206f4311c25b0af232720dec0890bda11fc29d87ad02de0924064821904160fb40de8637151e11c462283b2837b05bc66e80890bda11fc06483ed07ee16e445f85df06c206f222ac1a319622e742bc8627116903260fa808906c6082c124853b1a4a05bc1f683f70b72093c0ec864d08aa178c16b82d90192161c3a982370c46146461d8edb186e0e52311c53b02de09240fa84550bc60c0a22ac64d125a0bf407b8c49089d092604483f502de0fb41fb83f90b7217942f6824905ee0c5c22a8257038e18461ab81bc88ab146417d85e50bc217a42dc8cdd117e2a3c5dd839112520e846f58072849302241b185ed0bc217a40b783ed07ee16e4127892d03b2161c1248753046e0bf468a8c25062e146469e4363805a348a18bc49b08fd073e00087e30fb6037c6e5416f82de0b8429a85eb0aea05bc0e78c3b0556082c17082f30a3216e418b834f089e34bc075810906c5105e5528aa3142e105c55843638b7230dc03943178112073c1fa86108497138427884eb049607720e7c0890a760fb42e7816f08fe1eb4155853506c231242388d5314560cc20b7c0890b9e0fd41f683f70b7217a42f081cf005a0d3c15a82f10ea605bc2ad824d9d8a11fa0e7c0890b9e126c23f835707ea14641c883a10bd207d4155844f186a03ac039410b8216093449340898a6a02240e7831701e218ac2278345189211541d74317839e022429d83630ad215dc2d383170e92364434f88cd1aa611561ab8e0a86c714ec2dc8535039e23e404481f5193a0b5c6428d3106c60d5c61d8c490212113c01484d1072b240c140436384161eb477d8058839f022429a85b9039e03c4105862b089e0d1462483af09ce13cc1b1892d043230da1b1c5350112073c078844f189213cc273862b068a0ebc629802d041616e415a80b9002205c43548c36839f022429a85b90a7623e410581cf06ae14646978c49072a13f42278315034a068401484d1002e3554747869f186e32a20e7c20b011214ec3d681cf060615a42bb85e30b4e0c5c3a4869f119a354c27383631cfa019a1fdc71f0dda0a7c36f43038f5a082c29a8c9d18da0ba40ec892d0c1e312404e83b3089e019c014800f09a238a20e7c53b0f5a02240e785690aee169c18b87490d3e0c0c6a941cf81120b8464e409d8a6a30bc6a940898a6a14ec044809d0ada138c27980011b321ec4185862b0c4502762f481f50a6a16e4698809d06ae146427e81c5037e0bf407b88ff118a0ec204ec20b0f5a01641b18dfb0762075c0e78f0511fd022624d85e10bd207d429a85b901120d5c28c8921072a18ac1d083fb11f237ac5e9810900e502262f085e903ea16e404483ff01e2113c016809d0c9e0bbc22a409d81e223fc454853b0f5a082c17882190bfe0274033800b01723944366c51d0216221459b452194262a740938a508a3b214c45c81e1822a20ca04ec6810bba02740f0445585fa0ad46148926811317b404482ef05ee07640e0c1511e2e1c7a044c4550bd214d424d873511f207d42dc853b03820bf4107821900e60e9c1d481bd04ae244c75280890a4214743664735978e04240d18cb1063208ec2b88585064a1cbc18d41c191f214ec3d6849b0bd2))))) (q (q (q (ReplayFast.packedGroup 6 0xd8470641fb83f62e32171cbb7177a1052142cd4916523322115c2570456096a141c1b503722442125c9e913c609044eb42298b9217ca10acdfd0656234a0fcc08d1a35058e1108162816707e40598117023a280a0fcca51142604a455641f3921a241c094891e83e30a8c39441d79b6634aa0dfc3d508e1051e0a38e66834b209c61b415b920606fa0a7c117022626c203cc079133505263b88108813b027441641459c8e097a083c461050503de27884e103ba092c70240cf8472005a064cc45076103060a4816c813b06944ed824113a502261e487bc80f714640ef406d89c23bfa034c3a703f101961e88214809f0224060873f183d010e34386ab03ae2bf2007c53b00d214d421d820b06c607d4007834f0796113c1ab80f7009e30ec02181091a8e2f1c16b83371a4e0bc41438c9302e21c247408067076d010e027800f069e113c07b80eb0a76082c315843b03ea0d8c1f3853500d2010c17482d90bc601941ce8df300ce00346268d2502ba1152032c00f06c633cc0fa804f001e0d3c22780eb0729010e29d8069087607d4027800f069e113c07b804304160f2c075862b06c614d42f582fd0af215dc114825b01522d9c039839d03e207cc032814f0491010e027800f069e113c07b820b0c560d8c2f6853500d20bc417085eb0af2010c25982bd04ba057400681451246019a021c00f069e0b84021404f801e0d3c22780f70a76082c1e583570c5610ec0fa83630a6a01a424d85e90bc20e6c1d0838b0212013c17e82290f263adc62b88a106fa0c92027cd470212082c716834f0c560d8c17882a91766056c626853b1a4a113c07b80eb07ce0c443ad88c312c9010e22780eb0df5003e21d81f506c6082c29a853b001e03c46bb83f90086113c4548e2118a6013c6248d0f09e6027416c8393155d013e00780f108760fe4454804307fe07d42dc85e90bc21b3428e8926801f14d429d804f001e01b40848bc700f60b5c1ab8d27198101b61b1820b0a6a10c41b08c45075a312463682d90b4e324c216806d145501ee1b1820b0bda10ec0848d4708fe0b5c47c8d27013a05c4036cbc3035231da007c0690876013c1b381f506c6082c29a85b90a76003c03d806d06ae30841d68e2101ee0cdc06482d90bc6019c19f822110cd03261058363009e14d421d807b00da0d5c1d68e2101ee228c62481f50a76349c692842d05c501ee1ea8f3880db01a42f6843b03ea013c1b3853b001e0d8c10583e708fe23e403682d9190a027462984d100f502ce5358111148901ee17482e71d1e22ec6ba845480db17b40fa804f0a76349c6928c85072611fc064400f86c6082c2f6843b0a6a0bbc17882e11a4e17ac4808d250af215dc0078f39057a09740368357075a057400a8c9280db14d42f585750aee15a4693847f013a102c491869f09f60eb2027c43b03ea0d8c10583e70bda14d403485b90a76126c2f485e1071637d471681091a8e01ec142836906ae0cfc2b880a50466105c083815b00da0ec4018891311fe033c07b88fd0c921d6c05986190c1a013a142c10904160d8c29d81d511f20a1407b82fd0452146c2da428586c6082c2278e2106960c941488c570bfd01ee24d843b0716042410580691c5a17842dc853b050a0cfc489807a867f0cfc1fb83ed07ea22942c3433f91f20e3a03dc069093610ec1c58d4706c60424154815b041638b40fa82f11bea0bbc06882870bd20f9c2f685350b7214ec0ea88f90a36112c27e810706820e94048833f00f5130e1d481f309850b8e1c982e287e33244475438b8a76244c1f880eb07150fc664288a9071717a40fa837987260e2a021c3f906f20fc41ff80f10a6a02645c380431a8e2f1c083823317b600fc5bc8c93076114be3b88926809f013c46088f680870de4084400f97d214d425980670bc6003c006804302da312471483ac813b14d42dc8901186e019c273800f1892324c04e44b38bd615d42dc8be91d8613a461b445592060c42225c03f0d023922221ca13026225fa20bcccb074e37cc68284e300021ec4185839103a90e4e49a8a67022228e21c5ca171542049c52a437987aa31ca1b3cdf30a6a0ecc6108f1886bb0d5c28a8392828f1f9c0a38964866f0b5c5e1883f05f90c5e57c8a7b023a2882181c6e10daa0a8435a426583d625fa126c4e309e60e32110c22104b509261ac88931231088640d825683af07b456b41d588c211fa0e7c5830b02237a0e6ce4704b506fe50b8ab1025229520d2c82d048e090c55941a185c217aa0b7c0f119f9051e08e89b0821b08d412e40c9953a2ab409a8a1281130304501406980d210ea03cc8cb023a044452c40698a7602241fc83f707da01a4105836300f2051c01c8cf708e6032425585831a4a07343298108819302241058069028e33dc23983790a3201e41fb80c905ce04342ef816e821b00e41fc85b91716075408681ab11cd032629a8089041601a40a38cf708e60de428c807907ee16e41c580c9037e178c0d2414780f202241b1820b0a760fdc1fc83ed00d2051c029851908f2068425584f51a4a073417b81c103b507362ba84f50b0616e412d875316ee071617482191e1e06f63aa88b8834314d40d08089028e11e4034837900f20d8c29d83f707f20fb430e85b9071607540df81c50af2178c12f8e1b0379071629d85eb05d60b9c2258c208343) (ReplayFast.packedGroup 6 0x9c78941c1898e064a0d3cce3034e06e422a891c834f24f40dc81a6835706240d58b01196d06ae3dd84a70505069e5808a808327201c5574189831224ac0dd8ab6831306e40da892482bf046c08f895e81272bec5668093036a2c720a2c14504ca0d9a0accb3109462a72049ca3315ce2c744f78093159905163a184410e8903be29185da81831fc470e873104e5010e021865f02b2190c0218b4d0182113c32f81590a5612842f8871f028a35c40f882cd0d9e315c2da81a9043a03bc10285790a920bf41d48189040d051607d82d505d21b3c0a285070d92105c0dc8b0282b3010c5a680c1089e117c0af85f102b21c7a0afcc5705aa087464785711b1e0bf20acc6cf0e42051622784830a4e051416981f0828b0afc77885da81830f040218b4d020216ec060869d06c20fb2060c043169a0e84077839b0786117c23384830182040408185f10d9e1c7c3908527028a35c400b83210611051615f85db08261bfa060c3c1008631f41d080ef07360f141e1852b080a030439040ef83520b5420640c18a961b3c2938b4d09060f54080828d1ad211ac20385890b42175435685f5014f30e437b40438be2010c25080a7089609ba053c043014e113c23385bb1c020c6a053c043014e17c42508f4b05ba07c416986ce814f010c28984a10be216ec2958ecd01320fec0e081aa80870f0402183611d3611bc1d08429009d010e2dd83610a560f1467b80430b2e029c60084690a960fb41f18e49034e005a053c5f107422f8438f86c5145a0a843764043878a33dc2958361008616ec05380c1180211a42ab854b07da16142bb83e30f86392426d82528183029c1e28cf7078614ac1b080430b7628ac060814501de02641e3854f1d990516515854b07da392426d81448183144c11187b50ce6392404c8159039a09c401740a78182152c05340c18086057c24185f10e3e030415b84131971057e2898223078a33dc3da80110ce6057c0c982dd1ad10d9612c867f0b0a0d94237444b8a560d84289869288271ab42fa87648183141c3958b24816f06240604043808602dc18dc4a10be209be38f81c30dd902de1e080b683870a8436240b7816e112a064c2a105461b5205bc0b7089e119c02185bb0a56032410e854d04dd032602180b7019214ac1ea85f1080a12840e1804503e2041404c840706da1bb4165872a83870b9c18d868d06da070a18dca2b0a560c6c2ad802d0a420044052809902ba09740e144058be21c7a137ce4909fa3c4476640c9945614ac22784670be20324346836d0e3e070c25040c9863607fc01380c8816f155c225804318fa02dc29685bb078628ac64080990a963b3205bc3d5080a0db43468407069202dc23385bb0a560f1413783c6880b119c2dd852b078628ac1e38b8319010f1e17e854b07da15147248f1083e32cc459584a71539070e0f886de80ab16ec234844f09de070c68840438446144c2f885bb06c210b4295844b14563804766809f01321014185855b1d620f0415d83c71a6201542ff8e150976131401780f905ce010c20986d08ab7350c6ca85588a8b14ac2d74529813214860ff8e33020a365401f85dc8a130ef41d08b2a8a0f1db43be84410f05133e1b0846e89672c9454a84a3164d12865928a95094e2c8a227c4a1089e128c2528b3e89432aac55684a1154d11ae5c08b970c2e1dc40c485290b591156253893a889f2d042538b4488970f54188846a8387070c496443181323b32216c5bb17e1029e2dd83611d3614ac23480a71d99105e49e8e7314d109961de826515390fb62a283ec87ff144c5ee43f7894a2cd21fac66d0491016e6f9805b1cc200f41d9426f84de00ba1f8c05304910fb62a584fc87bb04ac0988a02821f3c8c087809f11910d3e1a9834f0ab10f261f88520877b0ef408d811913450ef651a811f12c10e2e51e811b16590de6000833511a90d06116858c866f26bc0898a6a8577144475e42b78db21b9c36585070a110a060068ede816302c4429426392ea0d045228119135d01c61788070847b125c084415b825a25e20a7c14f106501c629d815b00e108a615d8281105e047446c41fb9a2611f20adc5cf0e7a17ca0a6c3f51d71042e1ab8d5280ef0e2c4288813025e210a038c071095614ec26388f280e32d9439e853b0be60ab408482e105de0adc15c85cd0b6e08a4179807702b60f9c22283d3088e1e4419b810b00e2131c2d58f0b1ded01c629d8421083601cc0688df309be01c44e781fb029a2f5411e84cf012205dc13183bb077a23ec3728d291395098e13188ef11c10cde5a4842106f1056e084853b0f2239fc5a48f2d06f1042e08585ab098d01de29d80771cfe0b8470782e1098e16ac22383d305e617cc11485b7066e0f2203bc2e11c1e0b8403b82f30a7617cc11482ad021214ec2f985b707ba107c212815a87bb111c1e4cf0b00e60e841ce8df080ef0bcc1a7853b08a203ac1708e0f0be60ab408480730742056a002c07700090e9e4ac8976850b165414242bb81f60aea1d2c7e116c50e5628287d483f701040fd41d7810e075a1afc35f07b90d36244834c871f28d4531812916690e2e1c58117024620821c5c8b7022a20c21b3c98f0aca255408d897284f70b2c13d4341823a04844b0433f822e04844b74337866e042213dc86104f505562798154866f16f46514311893e)) (q (ReplayFast.packedGroup 6 0xe32261c58304ba0dd42618d9280eb000c41c80750f3d13266f3879e895b1efc3e484a70f9511962578ce880fb000c424807d10710c8e232800082a714fc000830b09e6138c1c887a910b61b5c0a986b8863b12b474e817f10b1035e19180d681c3038418e884a898b000419d833d11ad094612887e8898700041858d5689772fec0ae41d183a21dfa25cc5cf03a9038e31781c90095038607180e1107912b674e8878820713cc25784ad02061a1206bc84b01ae1fca0bdc17f02f62152259c3a10311128624b8d7688d313ac271846881ab128441e80d50fe5128606980df0ff51156046855507361af421c410d8c1e04340b642539e12115470a825288d722b4235443189e213e427484308363136c08681b088df0fe421d4469884211a2236cc9905c20f22235cbef093d11a61a784e4881b372c423437387020dcc20644678bd20bf2232c335067a233a22fc5111d4503e622380f888ab094c25c8f0888970264312421b8a26086c0cf8ed687e311fc1f8847c801f01c4007444388fa10a423f4441865e1e62214cead08023ac21eec3d31be2388421b40bf87a60f7432d8434817b02fc1e980bc882f0f4c21c441381c6035c50f42bb857611fa1c6c2e1071910362de8eb2880f220c252888884d300640008217067609a2202c53b171e085c41d883907d90f8e1ef823b01510f762b4856f086d0e264fb838916890f5e3078bd484831e9c4ea824113c103160e483d6817f35f46c08436817b02fc05e8cd901890f5e0d185170c9a24b427e43c787aa101a1bbc40706ee102202dc52b1be6308c02d43bd82da12fa1d4c1dd05790dc62488cef06e10c6618c8c5f0ee10e7e05a80a8872f165423a868c864315d4190438f99621ff46308626856716f429741ed8566335a0b4c169072d06fe1598b2880b32c440f68a36807b30ec67b8059007a06fa0f6c26715d507ae0f581ed15b10e3614c82bc8357292c0948a0c8127024c0d58a9e870b081c526813513f10dfe635864486eb15b42c0885d00010d9e000830b11490d961eb8bd086932a344e6824514e50c862b685830b02202a18fc58319aa097a093c5571121049609389a3146a0494531412787ba25bc093896086370c6c169812712c509de0cf8d8c81ff025432282770c26187c07f41a7834e0c7c54d430586920c1218fc1a7149e04ac4be431b82560b4a049c1ab01250b4e4d28a65024a28da15bca6b148a049c1c7428d83ce05ec318427184e204544cc427194ca047c4b841ab835609c2141c21d1ca109c645e8a05024627fa129c4e909e21562103c129025e283a0d5c115022228da0d3c1a714c2044c4d041a7822a047c4b640558f6e253200fc01f0b0615b42c0857b0aea202c02a88e48333068c2b04189877a110c757414590e20bf2074c54d05f903061be8ba480ab226437f404f811603a4730404383122b1c41a8af4803f007c02a804f00860ba40ac878714d60454556404380aa013c00f80c11a9e1e1c6bb84b3008629ac55688f113ee2c5432286190c1a044c01a89af1a6224fa074cc5b06e9030602780550165024e5298127142901565f0801f009e1e1c5228aad00aa046c0ac4055889e1d7c131404f803e127a021cb051606128c541401f80aa081c5b48093169a010c027801f05ce07c438c87210dca0a3444b86b0803f12845b48b4d01820e141b284e109ce11bc2bb801f038103061d4831b051a147c35886ad0cce18ec37b8541041e0bf415f87d6809f2da402740b785ce01ca051c6ef0dc20a74363404f86c211b423787f10742013a049c055040e2ca42b784ce809f028c027405581820404081820700aa069c17b82e7056235c46af8bcb002e024c25080b703561b1205bc5bb1a6239cc28a8b55071a13c41bf40938202040c1738d71002e30041588b8307c22f445e58d5f05ee03a43fb839f07420e6c5d9814506121b3c7558b55016e0b4c04940c1834e030417381f105a21c82060c055040e069c02185bb06c23a0c0cc8ee10966132423482f70ade16142bb85d109c20304129801f0d8a2dd458381b91281066674183b901d20e840cc838505ee0b9c6bf82730a120d9c58f86c5037224520ccc2e709060ee438c84ff0dda0664165872083332c7c13283a880ab081c0d38b290a2e15bc2b882f705ce01543298467033207c4655826e8333069c10382f70a2e2ca42b780550ae2194c376846701f6010c2dd839f09fa066438c87210a3e19a20acc1591669069e02182070506113c23382b7034e0bf41388103020235c400b844f058e310429c85790382130c44742c784e607c2138c043040e0a0c15b81a705fa083c0f884a1058e28ac13883211d9e0c7c1e387010ffe159c37c43c78a3e0a3435886e50cce15021d4c6f10d920a74371432186da1bb442086c4858f0b1c227431b8d861baa0d3c2bf05d20c6c16a844f0906128438c87210d8a19bc356863b06423b3c73981a686430db43eb431b85d2338c367871904221b12163c4651a922d442ca8bd10a521a3215bc283089e119c1038043165215c415b82fd1962086413781f0856f145c65582dd171614c40e0428385060bf4021820f07721c6427f87210a3e1fd4146cf290e0d0a0e02182bf07721c6439084ff091e0992139c2cd0d9d09c637582c50e3909be37682c705961b4a132c4dd0cdd081e02185f2839b) (q (ReplayFast.packedGroup 6 0xd401b81c519a900de1078557006d006600c8009000e001401a818d1b8500de2c182590d2a148a01ac2f7000900c617b8de10d6a22ac432801b83761ee200cc0050012153c17b81c680130bc40024007854e0016003801901da30640038005039200242e780190036138c27584af0ab20be41b3803102c21a542904031800a07242e7801905f2160c25784bb04b1006e076808719a6352402b4019800a001c00480190392012c03a839b0426173c2f6801b0062223445588ed113e1ee446a88330e4a181c305803480630e6c10985750b021184265849e8037362c00d4019800e00246e18cf1183602c2004cdb9000b001400482f905d613ac27a8bfb1b56081425584af02ea06f2002c019000e002400283531ba5001617c84f50b06050400084e3095e37240ef83670efe120412c831d07ce35f40a986c5036a010c4418413000a1e9200cc2f30013001c27584e3001211bc6e9834309320d3c2f940098012001c27584e3095e006403e803101c214ec2ac839b064600dc025807500de05745ca81771ad217bc0448097015e075204bc4f50b060a5c16e408983ca30f464c866b10f101be18e888d0a2a22aa01bc4e309d6156429d8001061613cc27a84ab0366093c0ed8c0d1b0a0e0c01b821b012e022441c87bf00de101204bc4ab02ee050c30140899b62206408987c080fb0064004800709ea138c6c581db10a63704025801b911a22ac0da86c4803300240038583095e050400c801b0efe09646be86df1e5e13bc088811910561d2c256401b81c212ac263824f1e8a361400d84ab036601f426284c70a76025c10b8838803312ac26385ef01ca0504262853b0012001c24184f50b06138c6c582e703b60a4400c8367090211fc26488a707ce02ec5fc86b10cee16740b281790112128406b40bb8dd21b041508714811300040028849110620dc6d8401989ea001c6c58009095637fc1a384e303b605046f986628013001c27584e3001200641a78dd28033001c00484eb09c602242ac839b06460bbc17080e10032012c28e84b9015f10a470c401985c20bbc27184eb0ab214ec000830b09e613d40d982b51afa05f400c8405042e21f408d87f88113001c004853b04aa050426280af05de038405d80891be60b840a086c51e7e205408a88b28113326404440bb84aa0bbc18e82e1028201f40d982b51afa085c3f68838815f000418584f309c612e46c28390801312ac26388530be617a445c811b101e35f41548c3503c1001e0038009039217c425584c7004202ba004c5cf000f001c004857509d6160427180bb069e345406984550ab1034e5fd878a817702ec00380090956131c0578021049e021c35e40bb85e60022010c583095e15940b04009800e36640108379001210fc2c180d304b600c40be84690175034e0038009004236641bc843f01aa11a47a48dbd0177006427184eb0ab20ee429d84830952214c44680d3187a0b3c05d40d59b320de425585f30bd202bc2328d89031e06cc44587ef111a214c45c887701b2000c14640af89ea160c271825f03b602a644688ab10ca336c19940218012001c2c184ab06a61e2c6ff819703221512004c0071b3202a41bc800109560bbc07f84b91c3237e4083836907ce006406a80af16e636f40108dcb0012225406d87e2815f035418e80ae81ff02a4170851c8153001c1a9878b19120f9c2558dff098e11a406a80190322160c0cb836302ee366400080a90972041c2848369081902a62c184eb0b0213d427184af0152133c0ee83f107ea0e92018c4670be5001e0038583095e094401881c905f2130a018c25102ce001c1ba8001061613cc271848108fa3864641845305f215540e7803105d622ac3f788b9113e03fc4194251800e160c2578251039211ec261c25b02c2151223dc2510392059c00383750002160c232825f115623b423d87ee84a3059c003837509d613d42c184e3095e094417e825b057e17a407285f309ca15646f080e303be0582128c16706ea0b9c70c851c82cf001c0b3858305f2096c6d2854482cf12ac26385f10282001c1ba84f50b06120470c8367052e229c0b3825b07f5059e0a08567114e094425584af1bfe009c1a382e702ce130c3bf8d89036608fc30d84dd1021130e27584f509c612bc0ed8b771be6002c46e4007800e173c1ba84811c32130c07182f309860e6c191836909d613d42c1825100ea0bbc17082990752141c0bb8185040a17f460882730f56384440f43a989ea160c27183a889870bcc6e1400786ea001c23082f302820bbc3b082e1098613740b345679b6e1f4a0bdccfd08e105e60bd817910ad1596232825a8a9f0bdc2a7455b89ea362470e8b768a9f160c12f85459bc21b7a297c74b02a914a60158b5a853b15ac396829d0ecd0fe6443887503d21f320c6c3f901e2160c2578d8104b230ac0c68cd50f4607241b384808a4712ac36d86e1177e1b72290c6d70dba0eec4714515842e06d60da81b90f41034e06c80d30fa10ea612e83a88a13136c2e784b91bf238641b483e7015d136e06c84da8a0f15d42c0857b095e15b46ae875289b7037c3ed401b803620f40c18838803736944158507016a006c26d45079b8a141a04bc82b022213bc04b803709b5141e08884ef900a129c40444e589561b6c3b986e089bb045441544db822612b2267c4f50b06) (ReplayFast.packedGroup 6 0x123c1658181853e124413c869b0d5a2d7a0abc23502ad028e2c283f304b5024e2d085a50e1501fe03f80a2811f14ac1d940439926023a010c093008600820abc15704b10026004864c82ff0b5429c8664800300041b9417b800211aa0bcc001086105de0008c3e82cf0004159415b80020c62060c0010181013e000804e82ab00041f64153800210b20a7c00107fd05260008ecc821f00040874143800206920a0c001029101a60008068824f000469a412180021e3a08cc00109bd044e00087ae820f000460b41038002328207fc00117a503de0008eba81e700045bf40e580023922071c0011c850386000877081bf00046ee40dd8002341206dc0010855035e0008cbe81ab000469940d3800234c2068c0011a3903260008d18817b000468640bb800230da058c001084d02be000841a8153000427e40978002161a047c3611d25022e15487788113143428586b880ff032435b829f0d69001628981a3000901f62b88579017a309a03ac099199501be00085bd0ee230fa02ac055128d017624984950e05016e16286ec80af06ac08b811d13f9012e5e482e11ce900860498021070a22f44ff404382460e1201ec03d008604bc091813712cd010e01e827114a604ac4c0403d807a010c0ad8a4c8087045c090896a807b09c454f403783ee0b7201ac0fb063500c677584d68043045c103401d811e049a00dc48d089900661558198801313b407b40079ae216fa002c5bd0fc9000e2bc821480030014479800100063bcc35e4001800a001c4798001061600140044007800a23cc00280031de6001c6e387ea800f001400387b3000200641b5814111b5006600288e500020fa42bd83210de5001e25584c70a76000400288e5067a15ec190800319a6382c0eb81b3044603cc3f5888701ba085c0c182f91135000e0028007003623e40788019000a21340018001061612ac7a384c71de60d4c793853b1bfe217c0bb81911136037c00e82ff004100760028001066a0cec46888db1b320e7400e8262804300144438217187a06cc74f8cc907f1006e003800519123c9c4794007800e006600288f2801305041264007828236a4002c00705f60024003800511ea214c17481231171002615380078012072401884af0976006c2c184f50062002400281c9000e03b401082eb052217b407282f9003215d447a88ab04b202f414e4031806200840028de510a500c600380050aea16042378dd3068a306c21e40219b72002200dc5cf00110066003800509e6160423a817a8013001c00d80ed18320064003801b0012001427584f30b02160c27184af06ce156423f847117f63c7c010815d007a0be412c4021856a093a00dc00900ea001c00280010aea160427a85830af6138c25584af0ada006400d81df0042362c0ae802d02ee374c0708c99086e0c1c47a8379082217ec328879711a9008600d8019000e00142ba84eb0b06214c01085eb05ce09646c08de48043138c002800709d617cc2ac82131bc9006e0038019000a00f4170800910a6110c279858108e21d2c47a812102461f1200cc009000e0014279858102820d9c23f852f08e100260038dc9000e160c2b68581000a15d46c285c5068600244744007800e0bec0038019003607242c184af05f2096c0b08db90151006e00c84f509c6006c0ef80310042223445581b50b06008412f80568063006c779814106ce001c24086bd06e9006e00380050aea13ac27180090036156425885f28037001c00c800509ea160c27184ab098e0be412d8da5006900661798007800a00640038043006e006c0e48cd5063e00c200dc007006e001400c80430b06012c0e3825b1bc214fc35a86e11156006c78b404b85ee0062021c4eb09e601fc0f18f42800f00642578c2b006e0a9c000830b0086394c025873905ee001a021c00500320724111857509d631c42f9403785e2006627a84e30032010c01b81df00ea0084429888d115606d400088650fde1ee466d817f01b233fc1868cfa80af336c35a40378032160c021805704b6016c01081c904c2001427584e3001215642f986a9006d016e00c804310a613d427181db000a012c47a84a511c5015e0218019000a15d427584e300ae00840e480090ab217cc17385ea80af010c00c800509ea160c27181db10a6097c6f9814f0072156a021c4eb003213d402182e10a0e061410282731171010e2e784e309d60064002803d0ab2002427a858303ba0bbc12e83a9071a040c15d403d8aea13ac0d085f28013022c00440198032050425584c709ea160c27184af007a077c1b3877f04be054c2f88583095e1dfc12f800509e61604255848108fe0dd423883b502063784181403d82820014255803d032213341a38b92807b006425584c7000a13d4271803583b6016a00cc5cf028200142798581095600641b3847f090211c41ba810306a61e2c6ff8191075100662e78ef30b06006401a8e2d05de0974267403580320bbc17080050b9e050427584f5036600d41ba83530f16062c10280379bbe055201ac31d0956131c29d8141000a160402e872701a218e413484071071006625781d0801300141c180e3007a11fa003c8ab10a6227c43287ef1066000c26d818106fd001600282fb0012001c0028583003200d40e48cd500960bdc12c88ab10ca1a5431687b8806b001400c8009000e)))) (q (q (ReplayFast.packedGroup 6 0x48416b8b8901f62e9c07741bf832e1c8401782d70d8a06fc7078706837f06c436f819b96c21a6c2c785b307a21812017c02f0e0e12141e88479037e1bbc363819b0c8100be1e98479037e1bbc0cb872308e61274084802f091203f42f784c714d906fe37686c503360a8424480fd0b8e0d3413f85f70abe1a942e141bb8d3619741a641978d8a06c4286847305a21c342c58196836311e438f4199858a08c42d08370817714ac05d417f95d62bfc0f489a482ef0f8418440c186ae03020a4c7c7029101a61d58068818b16f4062416d89f20712017c02f1a99020e27d825280d3020c03441678332059a0b4c57105d9059e149823b18dd0586120881c828b070c38f4143818e032c1ef80a1022505061d18142817b0d2c05e8450826714ec3f8412997f62f940738e1e81ff0b4c051c0a3025a04a44ad40a392d604cc4ff40978a6a03fa01dc3151811001e00386ff012e1fdc01d851f000e17b43c886df0eb21c341e78862812f1fdc01d85ed0f2218f43568bcf0d6219c41688233055a025c1e787dd08ae03ec26a8c9505ce09640a8884e812f323c3fb803b0bda1e4431e86af0cb21ac433b82ad0e8e168c00d878d0f0a1dac173803b191e1fdc2f687910c7a1ac433b87470b461e34357865900361e1411982ad07ae0962003c0070fee16841568d490bda00ec28f87910baa1ac433b866709fe16846a084150eee083c33a84b70e8205940bf403b8be21c62003c5f100760504003404597da072c14a4007808a00ec00385b70b2a0f4c2d5809704760ab46a485f105d207240518c27065e059a051c5ab03fe028c21c8871018d011601d85f1088a111c0dd4007855a00ec02285b70b2a0f4c2d580970472001c5f68a7c800f08ec145828f000d05060168029037501162db859507a616ac04b823b04721cdc1568d490be2138427485cb0e5e01140148177064a07fc62682d502d101162d584d1192e12f40b6832d05aa01145f640a383fe37b432b403b855a16542f885ed00762d4427080a31c7634b45b58bed0af20bac00f836319760ef2051c0fb0bda1e1c3fb82ad1a921c3465c86ad179e04c201dc2ad1cd600ec0e382ad007631740518e6b0b9616542db81bf012e0a2411d8cce8077028c2e582ad0b2a16dc5e3814100760ba40df828b012e03742c987b50361050662b853301ca018a01dc7f70bda127c1568d49039200ec73581610f0e16542f881cf052215e42c281cd00de2e0c0a08144838f0ab41498d65052a15e411d81af038e005a0e7c2ad1cd607240b087f70bda127c67a8099039b0b443ec41bf8af20ab473585cb1a920ba417381b103461a4440081cd052d06c62f6849f0f0e0ab47358d4902c23c6c05ac3510d89028e2ca82ad0b6e06c405a80a2836308cc2ca82ad0bda0ac40df82eb05ce007c12c83631cd6057205ac2ad1a9217c43fb870d191e08cc73587810b36121c0e7813101f63a3464a829705ce13c40d7825903621dfc05a84c10656005a0e7c4870bee1acc33c8718814708cc04b815b05ce028a0e6c28b0d3221fc012892e8393145c1568d49071e07b4012821f0d3106f62d5849d065e00bc0de8b5680a7014c69e41c78a623cf20a1c085028500be197802e838b13c427480850175070616a8c8f0432192c069819c8317062c59984a71659062e251876882d72cac1fb8a9c82430db42dc85a90242035c23e41319b3e116c1aa86f4820b0b8412d40cf82622812056c4ff0a79004e009831080c702940678104805f32f41a98bd5031605ac77b80eb005e07041d78063015907060b58ef701d632f41a98bd5031600bc1e28cba82d732f41e98e6507be15f45ea8531004607041d68bdb02d60eb427380bb075d070665e8551037b3a4465e41b583de1c4a0d8c7790361042e1ab810a83230db4723809682332be457a84a314f5042e28c80a881df1c346cf870681a32cd457681e7160902be34f837b021502ae244868e80e308c42d08bd8809321bc48b81d2805714e43ef4027804e00ac01681908027120c5b180ef002611e42f686f70e1a1bb439d8720802717c42ca804918fe01c4009404180820462038c2f308d9012600980710e31004e2ca85d11a92143c009841d088a02bc02481f9015502be2ca85d10a1e13a427085b7050a0342024c595002617b42db80af083e108407785950ba2143c2228447037606d402441bb97aa32f40e6885e836b16542e8850f098e0ff46a485950b6e0fbc442822b05ce0e4c5504049888e0f4c2ca85b708160d7c0bb8e4700920b741e440ab8b2a174427084e70762111c05540138b2a174428784e709c22ca46a483d3189e31fc0ff8c990872110400983b1038202de0408dc680270e843f888911b2a30640128013002a057405c80b70cfd03be15680ef08f2120c2f887f717da09cc38c866f0d62199c6a086f681df165407782ad1c7503be11c82ad1a9203ba068c0d10bb903be2ca85d10a1e2dac15f8af709061fdc16a8a7d01de1b3c35886670e320e546a086b882cf059c26541ab945e044454b418d831a109464241a581ce068664c80c7046e096a0cec1d90c9a09da0ccc09f18dd05060a08f1e80eb118403a41978b42327a064c3770191064606383dc831f1224118819d0c82157424480fd0d1e2c6434d863f175217dc26a8bfc831b03545d64185923e243c08a89388307) (q (ReplayFast.packedGroup 6 0x17c10786cf02161bb416082310cf61b7c15a80a7163203ec05786a30d3619545a98077031e005438680d10dfd02be631810a814f042c60186a718c5025e02f80df0dbe1b3c085858f012e0da4053869b0bae1974390800105ae2dbc7628e0f01f61c340e38130812f1bdc06f86df0216017c69c869b012e02ba06fc05f0d9e318415f8c690e42358435685f50d6219dc0d185bd0216168c1df87130eea1bda068c3d51e75017e362805f04221b3a057cb5300ef158c390405f800e017c28287210b420b8a02fc2d1059a1d42003c0770d9e084402f85a704ea001c0da405f80ee1b3c02f8ec5021602ae055870c80ef017c70786ed0e0e000476280771712056c1f280e080ef1b7c085819b0e19017e2dc82d705d217a417582e10d9e1bb408582110542180436f8119062e01661b6818c8087126c5ef8f3a805b00046534015861e12d41b781511d51003611b82351c8e0c041244001828a16a400085e1001a2f842468d62801b0b5c2f080010af205142d38cc505261dec0ba82f10d9e123406840018bc215e416b81790002331473a82f300ea003402f803c801b15e414c8cc5184213ec27485a70b52377c0578390800305e416b85ef0af2053c0a285a70b5216e414382f305de003429b82f104120814000802d06c605c400a80431cf100b65f0815e80030a1c000807701bd00362d48be105ae05142d385df001a12341398058801b05cc0ba802d004a00540068e7900ce0cc423183b682f30b5c2bc81450b52315c645848d018609cc51b415f80c60124136414f85ae32c20a2c5a90e0d04f611b839e827702946ac807480af015c0d58a5c800f001c0bc4123800e07ea08dc0070289045e00381d48223001c387410b800e1c7a076c0070d8d0296003847c8123001c391407f800e120203bc0070a3501d6003847e802707cc03a8117002501d64858111121d01ae54984a7163500ae035802100ea00ac70780308057001c03b803d01a601fc0c2806b00ea32541b6823f004232640d88a9f14ca27cc17a86190c1a375c0d98031031a2d8c015815880ff01ac03a802100fe00c45b1879080d701ac0488123025e292a048ca93022e296a03fce0f091a1c1a03ac077007a034c03a800717da01fc10c819c80eb00f4003879d15c60fea035cb2114ba045454b4051800e30d40ea8e1901de068c3e383570216053c2f9404980d6001c08d8123027a04ec3e380490716034c4848a3b00ea075470c846110520da41f380ef199606cc0488051198e38aa035c0070236048c2538a4302be290461a81d51c3211840778ccb014a32c2026c0ed037d00ce019806b0c1201320e5c0071e05006e79b86a10cb2006a0c8c191049503962a3854d01c9042e29a810a838f12342448784838701cc230806282ff1dec0e18298814f163c05340ab81fa1224055869b175615742af868308b1000e00184bc82730b147348b5d0bf104765e482df1ce9011e02384a7094a26b207fc36d1c69033e07e86fc815b071c0bf4035806a03fc0678970812714dc5d9405f82da14d4761405b800e17ca023c9ab094626a2017c007005711fc077847c8027047448240078bda1c8400985b1000e17c438c85ed0d8a1e5437f802b01261c1c794886d079a1abc37b84770dbe08b434b402b80261b14003836119561b3c015845d0cf900ae00385f10e3200ac37b86890e260eec056402b9daa001a009c0070be21c640098dbb0d62199c6a08ed50ded004e38385f10e323ca435986210d5a18ec35786590d62199c24581b30a3e001c22985ed05a2030c00d86ff008e004c37b80fb0a82211409c820f04221bb402f802b0d9d001e3fb802f000e016a017c5ed0e42001c0e5870d005e0ae437686f71a921bfc2c8868a805f00bc3ee80fd0dd900be2f88719090e19bc356863b0dfe1f5c37b802f1e19072e2f887190a060eec386848704c907264cb894d048a261207bc5430a9202a2042c5bd0732021407b80ba838f07ac4c581e7132507162de8103038706bc00b41bf81e2007a0d8c2d1083106b61e98112826b326463f401388ea004c70440a3814604d409b812f12a106465648abf048e2c2a043c9df13b207a44a54029834606440628087005218d2043c0c5010e068c70382eb18c2189c633419185d60a520c5ca4515da099c58a40c583463b240c580c50be5062e32682d7031501564a387b71286047402a418b9d82319a090cb831702026e04d829281830a545c4887a817b35c41404083888e1114605406383162a6c5f98a9e80c3323415240478d8a1c34060835b062a14445a78c3b0b7603bc1e0845f008e38b40318061017a082a030cb4f01de0f0422f8e2f1ca637cc288804706b60c5403083d50b762d94071801f035a020c140844b03220d9415e40bd888e107c05e40c18e1a01840608120832f0bac6b841798dda0a8438f40c18e1a30ec24b870d032e03bc03081bf03620b8478682f30b2a2d3c61d80c1078e37d41058e2d09660d72060cb4f187616ec565817908960e5c060835c836301840d841bf855a06c6390829b1876120c28f85a108921c7a0cbc70d00c230ec077871d16ca1c142cf8197053606c437582ad0e36143438e84830b162ec20d8c71d169e03ec61d848304f9065e3868061024335242f940ef88e61c3407781970e4103be0178275037e22040d8847308f2) (ReplayFast.packedGroup 6 0x8400c8081016e1af41f180bf19c205fa00bc5bd006a012c5f6801705d2014c11480d3018a00bc059405380962fb417580178056006400b8ae280970b841798020808700d401880a5016500d6025836108e20f6c00340238f360a6427884fb035205b41d64019814600d200bc0070046032c04081f5011a1dec09282f305260a542b885790b0a08ec27484f109f606bc037801707620c040b48c8300fd0016016800500861b3a002c1e500321b7c0d185bd0176072c024809300ca00740418087000a01d443f86991c16183c70e805280333a3400c810103460abc11985bd0ca6055c007804900d50066157802d04663a34329877910fe072c00c40bb856a0aac04840b985c200f2048c09100ee1b7c376810b03061c82048c10b0dbe1bb404880b9053e14042c78007045e2d8c07d81b107d502e636f86ed0c021b3c625800681231b7c37680070122042c14f81830c52180434d86cf0cba2d2c1a688170e21024637686df01220a7c085409189061bb4003849d01723a6404887110b8e06ec31440b9845e060c088827a807f072c01f400f8a76003a000c53b000102be07b8718810b021438c40a781761c6204fc53b0379007600e8718811f023c38c4005800a1c6204dc17b0e31006600c8718813337a438c409782aa1c62049c1530e31021e2b0871881071dbc38c407d8a761cca039c5970e3101ae081871880d31d8c38c406781e61c62032c0e30e31017e2a8871880b7152c38c404d8a5a1c62024c5130e31010629d83ca807f0f0438c402d8bde0002007c05b0003017c016849b005a010c0008ea7047615c416b8d65035214dc0178ccb1c720134106818902863a440434001805a323c29b82d70e320bc4179800f05de0aac02686650dbe35d400083a1008200bc01f8ccb03e2012404c83488083126c016400180020b5c76282d705560bcc01783c90e7a010202fc0970e31015606580cd00460192001c5790005010e2de804280a30f6409e404d85b6024a004c5850011011e03e8402808b124c2e082ce80870aac0e040419dd62f84662401d8aae087417482fb0086030c1118047005e16ec00e80411b8a010c178821d0d9e088c11282e905f601fc230851100d2069c17b804d01820112026c6ed059a046c0354041803a088c10e822705d20bec0238051005e01fc03985bb0a22010403340478086087417482fb058d010e00e821d05d20bec21d80430842125c05281891ca20f22021c2e9003a0bc4111821d044a089c17d802b01ea05bc72880e5017a0bdc11086df1cc601540c8809f01d6228c017807f002e0d6402f401d85e20bdc02182e9003a020c111821d05f635a413981f116c600ba021c01d050614ac112822705d20bec02380431816013419482f701d203e404c8149017a0712026c2fb05d2089c112821d003a020c1418047082e15e402682910aae17fa026c01d01060bec1748227044a0a0c023823d0869010e00e808305f60ba41138225043a0a0c02383c3064e010c2ff8417092e15e40ca40478a52027c295804d16fa125c2178d6901d223744398046809b14ac04f8b7d1ad203a41d9882311622f6c023cd71021d007605782fb000e17bc026801d0172026c00f822305d235c473186df043a089c17d811715c60bdc2ab80a70672047c02340b98446007472980ef1d610076026800704460ba4149809b17ce03bc00e409b800e0ba402680af044635c4731821d044a386c022c273014d007617480071ae20a4c11d8295035e005c11184e90af2013410e822517ce05a401781ff06260114266801d020d013600382e9009a026404d404d85d202bc0038121043a35f417d80e91ad217bc2de8223017203c4026802f01de0344025806904e6070a068c117018709cc03140af8446089417482f7015e001c6b8823302ba0962057c0af05ee088c11282e91ae232940ae867e815f087436780830aa6151c2f7855705ee088c11282e9041e1bb405780c304b60434085811b0af212fc0cc81ef0e2d030e04182fb0802064a057c6ed06da313c0778e870dee09bc08d893080ab0e9c4ab824300a902ae1198258814f058412b86de810f061c04f85790296191c43584f70cad00c605380e7027e0204175808700622cd44d7812b14d5029e1758087014e2ffc15b84891c1e123438140a7810e029c15b8b9f0f21029e0038e750f0e0ada043c123014a0474003407b981201ea032c00b00cd017e0a6817680a71d3c0438243132a2b7c0f48af0806707240198868807f00fc5f1404387863c92003c0070e0d00c6018896f025e268a018c137025a298a00ac01514a225fc0968aac802b0cfc19b4007802a001c390401b8a3231640298016802b1bb400a86cf0592167c2938bb50d5a3bbc085401582160b4400a859f000e1bb424585d903021abc36f8633056a016c00a819f0432001c20786ed0a2614b4764817b00363bd40b2826a8037382c06983c101e9005636286ed02361bb40038721091604e2003c07702161bb402186cf00be180436f840f000e1b1415a803101860b0c246801b0dfe126c51b8c3b05d21bdc00a8a2480bf1bb40218077021602ac36740438216030c37682c304620b640218109091a103c38680fd00ca017c4ff404385b2123406186ed0586103c24d8525008501de2f7871880bf0a6c14f80310dbd00561dd8503012e))) (q (ReplayFast.packedGroup 5 0xdb400781ad046e14d424e8c9d0e7a38dc04f8e3f0012009c1738bb907660104099807d0342051a007c07f03960004003800d01fe042424e8008801b003c048400b82120026006809106da0064009801701aa00440058c99006a1bb4003800918fe113c00a801b073a10cc182801f0f2229ac1c480ce803f01dc09980c680370e64069800701220db406a8c99003601b404c839d1736072c2f58c430209006e1be8141193a00fa004c00701220db403a80a5005e0f4c20480d70a3204ec1bb837b110a00ec03185e7006e002200bc011001a02441b6800b0026326401a85790aee005c00d80150276001c017811303960b7405d80728037004c00b8011001a002c00c8c99006a15dc2bc809106da001c08982dd03fa080400d844f0732072c04b401b80ea0294064802e802f15dc2bc8011001a02441b6800b006a00ac0038113036202ec017815880230034048836d002600640c6400d8016003405c80110026015477581a90f9d004600b801107a6002c0098c99006a06a416a8299007a008c2b8842308122f9c29c8075070e15fa00bc00d017600d4017800d001609cc05c800d005a002c17081cb02d6016c0424011801a00b40058035014a1e445568a6b022a0b8459a400d805a09d400580130032326401a802b057e0ba4008800d014a00543c880d3160a2ab44fb8a6b164e031449f80d9012a06e407686bb0d7e1b2403085a1068100460058013006a3bac6428297003e068c017400d801600ac173800b00560ba45f6802d0026006464c80350116004414b800d000a072c2748025014e00bc00a401198ba004c00c8c99006a15c411d818d026a011c03a813b062a01ec077400d8016004c00c8c99011600ac174802d052e00140e584e909e221ec00b800d010a017c027817d06a21b7c019809c801b005c14b84fb0032001404780d30169002e009800b05e60bac0b3400b8026039c018801901220db4005857707a6049a005c0350026006401880e702522fec5f28c0f0122002c17d80cb018e00440508d5b02e2003410180ad0d9d003617282df0349002e00d836d19321e1c02c83af18fe102406380db00ea002c006401b86da050a00cc5bd006a006441886ed01fa1c3200cc5b9002f00d43c840138096004c17d8bfb0086005c0488051006a0bac17c8019010202dc35e825b04ae2f9c0b48075062a006c0b140138086005c0488051006a008402982e900ae0b8411480d300f200840098519125a19340a0803a80af08a400b85730afa03d41ce843d000d004e11480d30026015c0dc86c480770e4401d80a880a701d40594017802e00140598035005d005e00b82eb0086) (q (ReplayFast.packedGroup 4 0x34003800500020074005805d0ba6127c0178b05001e0024008893f037206dc5938ad305520bbc6ba818a802337cc01c8e1304c5000e008829b001a001c00585d30002007400180130092068c04d80288027000c5fd800d00220a6c00382f9002602ac0cb815c80271b7c15186c48007000400e80110536003400385bd00261b3c02681a905aa199462b8d7105fa35b47718d7906c202bc001401380163bc41674011801a002c00785a1091e001c00886df191e1b3c29384488023002c247800f0a1a163c5d8400f801a001c00286c4801b002c006800f09a61bb2007c005001a003c36f80110b42002a008c58f0016124c2de800116b203ec00886cf03522fb4032829b01122ec2008c00b092632cc362400f801a114c017800b0b7a09d4000836d1102323c3678273008a136407d8009016201a437b400d8016123c65c86b10d5a18ec2fa800d0dda001400786df1102323c3678011011234dc37f87371e621c4a008c6df191e1b3c000836d0b7a019461885ab0cea1c4a007c00b091e32e435685f516c21b12006c00b0f121b14386800d077e1bda006c0010016019c367807101f62d3c3b286fe8017000403b87208003003c0e58001000e16a42dc800d06da14d424e8009001603740a48bb91c6a0e04657400f8396000400385a9001a) (ReplayFast.packedGroup 0 0x216000c00585d3001a127c0048be10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20712 : (runProg 6 (evenMask 217) (s20712,get4 s20712 0) p20712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h52 h60 h64 h78 h79 h91 h96 h103 h112 h114 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4037 u14 14) u60 60) u78 78) u124 124)
  have u66 := (R (R (R (R Z4038 u14 14) u60 60) u78 78) u124 124)
  have u3 := (R (R (R (R Z4039 u14 14) u60 60) u78 78) u124 124)
  have u67 := (R (R (R (R Z4040 u14 14) u60 60) u78 78) u124 124)
  have u27 := (R (R (R (R (R Z4810 u14 14) u60 60) u78 78) u91 91) u124 124)
  have u48 := (R (R (R (R (R Z4886 u14 14) u60 60) u78 78) u112 112) u124 124)
  have u50 := (R (R (R (R (R Z4891 u14 14) u60 60) u78 78) u114 114) u124 124)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have good : Claims4 f s20712 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6202,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1175,Z7182,Z1175,Z1175⟩,Z2180,Z3355⟩,⟨⟨(R u68 Z365 68),Z6466,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1473,Z7429,Z1473,Z1473⟩,(R (R Z2400 u78 78) u112 112),Z3828⟩,⟨⟨Z644,Z6728,Z644,Z644⟩,⟨(R u65 Z1689 65),(R Z7674 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2755 53),(R (R Z4867 u14 14) u78 78)⟩,⟨⟨(R u4 Z984 4),Z6943,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1964,(R u121 Z2942 121),(R (R Z5786 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6260,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u96 Z1222 96),Z7228,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2222,Z3465⟩,⟨⟨(R u65 Z427 65),Z6534,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1509,(R Z7459 u52 52),Z1509,Z1509⟩,(R u48 Z2459 48),Z3876⟩,⟨⟨(R u15 Z714 15),(R Z6791 u52 52),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1764 u66 66) u114 114),Z7738,(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,(R u53 Z2810 53),(R (R (R (R Z4902 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u117 Z1056 117),Z7004,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u103 Z2012 103),(R u57 (R u27 Z3012 27) 57),Z5974⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6314,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1299,(R Z7283 u46 46),Z1299,Z1299⟩,(R u48 Z2243 48),Z3596⟩,⟨⟨Z493,Z6610,Z493,Z493⟩,⟨(R u27 Z1564 27),(R Z7520 u52 52),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2662,(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z6879 u46 46) u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R Z7837 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2883 u64 64),(R (R Z5255 u60 60) u124 124)⟩,⟨⟨Z1107,(R Z7051 u52 52),Z1107,Z1107⟩,(R u103 Z2059 103),(R (R Z3179 u46 46) u64 64),Z6054⟩⟩,⟨⟨⟨(R (R Z304 u3 3) u39 39),Z6378,(R (R Z304 u3 3) u39 39),(R (R Z304 u3 3) u39 39)⟩,⟨Z1340,Z7365,Z1340,Z1340⟩,Z2325,Z3738⟩,⟨⟨(R u4 Z564 4),Z6664,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z7586 u52 52),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,(R u117 Z2737 117),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z6913 u46 46),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,(R u117 (R u103 Z1911 103) 117),(R u57 Z2921 57),(R (R Z5416 u60 60) u124 124)⟩,⟨⟨Z1127,Z7119,Z1127,Z1127⟩,(R u121 Z2126 121),(R u128 Z3243 128),Z6138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6214,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1179,Z7190,Z1179,Z1179⟩,Z2186,Z3373⟩,⟨⟨(R u68 Z372 68),Z6482,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1484,Z7434,Z1484,Z1484⟩,(R u48 (R u15 Z2405 15) 48),Z3835⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z6758,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1706,Z7688,Z1706,Z1706⟩,(R u53 (R u50 Z2759 50) 53),(R (R Z4874 u14 14) u78 78)⟩,⟨⟨(R u68 Z1004 68),(R Z6967 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1968,Z2946,(R (R Z5814 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6272,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1231,Z7242,Z1231,Z1231⟩,Z2228,Z3540⟩,⟨⟨Z436,Z6560,Z436,Z436⟩,⟨(R u96 Z1527 96),(R Z7477 u52 52),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R (R u48 (R Z2475 u46 46) 48) u64 64),Z3880⟩,⟨⟨(R u15 Z718 15),Z6823,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z1802 103),Z7782,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u117 Z2833 117),(R (R Z5112 u60 60) u124 124)⟩,⟨⟨(R u117 Z1064 117),Z7022,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u103 Z2021 103),(R u121 Z3037 121),Z5990⟩⟩,⟨⟨⟨Z225,Z6326,Z225,Z225⟩,⟨Z1316,Z7295,Z1316,Z1316⟩,(R (R Z2289 u112 112) u124 124),Z3613⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z6622 u52 52),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨Z1568,(R Z7527 u46 46),Z1568,Z1568⟩,(R (R Z2714 u114 114) u124 124),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),Z6892,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R (R Z7849 u46 46) u52 52),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u128 Z2896 128),Z5303⟩,⟨⟨Z1114,Z7072,Z1114,Z1114⟩,Z2072,(R u128 Z3197 128),Z6078⟩⟩,⟨⟨⟨Z334,Z6406,Z334,Z334⟩,⟨(R u27 Z1358 27),(R Z7388 u46 46),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2342,Z3758⟩,⟨⟨(R u68 Z580 68),Z6678,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7601 u46 46),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u117 Z2741 117),(R (R Z4821 u14 14) u78 78)⟩,⟨⟨Z950,Z6920,Z950,Z950⟩,Z1924,(R u121 Z2930 121),(R (R Z5556 u60 60) u124 124)⟩,⟨⟨Z1135,(R Z7133 u46 46),Z1135,Z1135⟩,Z2151,(R u128 Z3247 128),Z6150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,Z7196,Z1186,Z1186⟩,Z2194,Z3382⟩,⟨⟨Z387,Z6498,Z387,Z387⟩,⟨Z1495,(R Z7442 u52 52),Z1495,Z1495⟩,(R u15 Z2414 15),Z3841⟩,⟨⟨(R u15 Z706 15),Z6779,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1734 u2 2),Z7702,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u117 Z2782 117),(R (R Z4882 u14 14) u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z6978 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1973,(R u57 (R u50 Z2954 50) 57),(R (R Z5836 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,Z6284,Z175,Z175⟩,⟨(R u57 (R u27 Z1248 27) 57),Z7259,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2235,Z3550⟩,⟨⟨(R Z464 u2 2),Z6578,(R Z464 u2 2),(R Z464 u2 2)⟩,⟨Z1533,(R Z7486 u52 52),Z1533,Z1533⟩,(R (R u50 (R Z2581 u49 49) 50) u52 52),Z3884⟩,⟨⟨(R u15 Z722 15),Z6839,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1815 u67 67),(R Z7787 u46 46),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 (R u103 Z2844 103) 117),Z5171⟩,⟨⟨Z1070,(R Z7034 u52 52),Z1070,Z1070⟩,(R u103 Z2026 103),(R u57 (R u53 Z3116 53) 57),Z6010⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z6340,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1328,(R Z7303 u46 46),Z1328,Z1328⟩,(R (R Z2294 u112 112) u124 124),Z3642⟩,⟨⟨(R u4 Z548 4),(R Z6638 u46 46),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R Z7537 u52 52),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,(R (R Z2718 u114 114) u124 124),(R (R Z4782 u14 14) u78 78)⟩,⟨⟨Z864,Z6901,Z864,Z864⟩,(R u68 Z1863 68),(R u128 Z2902 128),(R (R Z5311 u60 60) u124 124)⟩,⟨⟨Z1119,(R Z7080 u52 52),Z1119,Z1119⟩,(R u57 Z2095 57),Z3209,Z6102⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6426,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1432 96),Z7401,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2347,Z3780⟩,⟨⟨(R u68 Z587 68),(R Z6692 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z7639 u46 46),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u117 Z2745 117),(R (R Z4825 u14 14) u78 78)⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6929,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,(R Z1950 u46 46),(R u121 Z2934 121),Z5586⟩,⟨⟨Z1158,(R Z7141 u46 46),Z1158,Z1158⟩,Z2166,(R u128 (R u96 Z3305 96) 128),Z6170⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z6246,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1210 96),Z7204,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2212,Z3417⟩,⟨⟨(R u65 Z418 65),Z6514,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1499,Z7455,Z1499,Z1499⟩,Z2439,Z3868⟩,⟨⟨(R u15 Z710 15),Z6786,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1760 u66 66),Z7733,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u117 Z2789 117),(R (R (R (R Z4898 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z1023,(R Z6997 u46 46),Z1023,Z1023⟩,(R u103 Z2007 103),(R u121 Z2982 121),Z5954⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6302,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),(R Z7263 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2239,Z3589⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R Z6594 u52 52),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u96 Z1541 96),Z7509,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2647,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u15 Z731 15),Z6853,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1827 4),(R Z7804 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 (R u103 Z2848 103) 117),Z5192⟩,⟨⟨Z1090,Z7044,Z1090,Z1090⟩,Z2030,(R u121 (R u117 Z3142 117) 121),(R Z6022 u52 52)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z6358,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1336,Z7340,Z1336,Z1336⟩,(R Z2318 u46 46),Z3719⟩,⟨⟨(R u4 Z557 4),Z6656,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1588 96),Z7575,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u53 Z2728 53),(R (R Z4789 u14 14) u78 78)⟩,⟨⟨Z901,Z6907,Z901,Z901⟩,(R u117 Z1903 117),Z2908,(R (R Z5379 u60 60) u124 124)⟩,⟨⟨Z1123,(R Z7103 u46 46),Z1123,Z1123⟩,(R u121 Z2119 121),(R Z3234 u64 64),Z6122⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6450,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1469,Z7417,Z1469,Z1469⟩,Z2391,Z3806⟩,⟨⟨Z595,Z6715,Z595,Z595⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7649,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u117 Z2750 117),(R (R Z4848 u14 14) u78 78)⟩,⟨⟨(R u4 Z973 4),Z6937,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1959,(R u121 Z2938 121),(R (R Z5705 u60 60) u124 124)⟩,⟨⟨Z1165,Z7173,Z1165,Z1165⟩,Z2175,Z3341,Z6186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6206,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1176,(R Z7184 u46 46),Z1176,Z1176⟩,Z2183,Z3357⟩,⟨⟨(R u68 Z366 68),Z6470,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1476,(R Z7430 u46 46),Z1476,Z1476⟩,Z2401,Z3829⟩,⟨⟨Z645,Z6745,Z645,Z645⟩,⟨(R u65 Z1692 65),(R Z7678 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2756 53),(R (R Z4868 u14 14) u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z6944 u52 52),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1965,(R u121 Z2943 121),(R (R Z5787 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6262,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1223 96),Z7229,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2224,Z3489⟩,⟨⟨(R u65 Z428 65),Z6538,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1518,(R Z7466 u52 52),Z1518,Z1518⟩,(R u48 Z2461 48),Z3877⟩,⟨⟨(R u15 Z715 15),Z6800,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1765,(R Z7755 u46 46),Z1765,Z1765⟩,(R u53 Z2817 53),(R (R Z4903 u14 14) u78 78)⟩,⟨⟨(R u117 Z1058 117),(R Z7005 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u103 Z2013 103),(R u57 (R u27 Z3014 27) 57),Z5978⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6316,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1300,Z7284,Z1300,Z1300⟩,(R u48 Z2247 48),Z3601⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R Z6614 u46 46),(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨(R u27 (R u15 Z1565 15) 27),Z7522,(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,Z2665,(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z6884,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R (R Z7838 u46 46) u52 52),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u128 Z2890 128),(R (R Z5274 u60 60) u124 124)⟩,⟨⟨Z1108,Z7053,Z1108,Z1108⟩,(R u103 Z2062 103),(R Z3180 u64 64),Z6062⟩⟩,⟨⟨⟨(R u103 Z317 103),(R Z6386 u46 46),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u27 Z1346 27),(R Z7366 u46 46),(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2330,Z3739⟩,⟨⟨(R u4 Z566 4),(R Z6666 u52 52),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1637 96),(R Z7593 u46 46),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u117 Z2738 117),(R (R Z4798 u14 14) u78 78)⟩,⟨⟨(R (R Z916 u66 66) u114 114),Z6914,(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,(R u117 (R u103 Z1913 103) 117),(R u57 Z2922 57),Z5417⟩,⟨⟨Z1128,(R Z7124 u46 46),Z1128,Z1128⟩,(R u121 Z2128 121),(R u128 Z3244 128),Z6142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6218 u46 46),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,Z7191,Z1180,Z1180⟩,Z2187,Z3375⟩,⟨⟨(R u68 Z373 68),Z6484,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1485,Z7438,Z1485,Z1485⟩,(R u48 Z2407 48),Z3837⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z6761,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1712,(R Z7693 u46 46),Z1712,Z1712⟩,(R u53 Z2761 53),(R (R Z4875 u14 14) u78 78)⟩,⟨⟨(R u68 Z1006 68),Z6968,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1970,(R u57 (R u50 Z2951 50) 57),(R (R Z5815 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6274,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,Z7245,Z1235,Z1235⟩,Z2230,Z3546⟩,⟨⟨Z440,(R Z6562 u52 52),Z440,Z440⟩,⟨(R u96 Z1528 96),(R Z7479 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3881⟩,⟨⟨(R u15 Z719 15),Z6824,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 Z1803 103),(R Z7783 u46 46),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 (R u103 Z2835 103) 117),Z5114⟩,⟨⟨(R u117 Z1065 117),Z7024,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u103 Z2023 103),(R u121 Z3039 121),Z5994⟩⟩,⟨⟨⟨Z228,Z6330,Z228,Z228⟩,⟨Z1319,Z7297,Z1319,Z1319⟩,(R Z2290 u112 112),Z3620⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z6630,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R u15 Z1569 15),Z7528,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R Z2715 u114 114),(R (R Z4774 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z6897 u46 46),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u68 Z1859 68),(R u128 Z2899 128),Z5306⟩,⟨⟨Z1115,Z7073,Z1115,Z1115⟩,(R Z2082 u112 112),(R u128 Z3198 128),Z6082⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6410,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u27 Z1367 27),(R Z7392 u46 46),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2344,Z3763⟩,⟨⟨(R u68 Z581 68),Z6680,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7602,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u117 Z2742 117),(R (R Z4822 u14 14) u78 78)⟩,⟨⟨Z956,Z6923,Z956,Z956⟩,Z1937,(R u121 Z2931 121),(R (R Z5563 u60 60) u124 124)⟩,⟨⟨Z1137,(R Z7135 u52 52),Z1137,Z1137⟩,(R Z2157 u46 46),Z3263,(R Z6154 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1203 u32 32),(R Z7198 u46 46),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2196,Z3412⟩,⟨⟨(R u1 Z389 1),Z6502,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,Z7444,Z1496,Z1496⟩,(R u15 Z2417 15),Z3854⟩,⟨⟨(R u15 Z707 15),Z6781,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1740,(R Z7703 u52 52),Z1740,Z1740⟩,(R u117 Z2783 117),(R (R (R (R Z4895 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z1013 68),Z6979,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1974,(R u57 (R u50 Z2955 50) 57),Z5865⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6286 u52 52),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),Z7260,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2236,Z3575⟩,⟨⟨(R (R Z466 u2 2) u14 14),Z6582,(R (R Z466 u2 2) u14 14),(R (R Z466 u2 2) u14 14)⟩,⟨Z1535,Z7501,Z1535,Z1535⟩,(R (R u50 (R Z2582 u49 49) 50) u52 52),Z3885⟩,⟨⟨(R u15 Z723 15),Z6842,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1818,Z7788,Z1818,Z1818⟩,(R u117 Z2845 117),Z5186⟩,⟨⟨Z1076,Z7037,Z1076,Z1076⟩,(R u103 Z2027 103),(R u57 (R u53 Z3122 53) 57),(R Z6014 u46 46)⟩⟩,⟨⟨⟨Z264,(R Z6342 u52 52),Z264,Z264⟩,⟨Z1330,Z7304,Z1330,Z1330⟩,Z2295,Z3644⟩,⟨⟨(R u4 Z551 4),Z6644,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1573 15),(R Z7561 u46 46),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2721 53),(R (R Z4783 u14 14) u78 78)⟩,⟨⟨(R u50 Z882 50),Z6902,(R u50 Z882 50),(R u50 Z882 50)⟩,(R u68 Z1864 68),(R u128 Z2903 128),Z5312⟩,⟨⟨Z1120,Z7083,Z1120,Z1120⟩,(R u121 Z2112 121),Z3211,Z6110⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6430,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z7407 u46 46),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2379,Z3784⟩,⟨⟨(R u68 Z589 68),(R (R Z6694 u46 46) u52 52),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z7641 u52 52),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u117 Z2747 117),(R (R Z4839 u14 14) u78 78)⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6934,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z1952,(R u121 Z2935 121),(R (R Z5669 u60 60) u124 124)⟩,⟨⟨Z1161,Z7142,Z1161,Z1161⟩,Z2169,(R u128 (R (R Z3311 u112 112) u124 124) 128),Z6174⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6250,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1212,Z7205,Z1212,Z1212⟩,Z2216,Z3418⟩,⟨⟨(R u65 Z421 65),(R Z6518 u46 46),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1500,Z7456,Z1500,Z1500⟩,(R u103 Z2441 103),Z3873⟩,⟨⟨(R u15 Z711 15),Z6787,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7735,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R Z2805 u114 114),(R (R Z4899 u14 14) u78 78)⟩,⟨⟨(R u53 Z1032 53),Z6998,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u103 Z2008 103),Z2999,Z5962⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6304,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R Z7279 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2240,Z3591⟩,⟨⟨(R (R Z488 u66 66) u78 78),Z6602,(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,⟨Z1544,(R Z7510 u52 52),Z1544,Z1544⟩,Z2649,(R (R Z4758 u14 14) u78 78)⟩,⟨⟨Z758,(R Z6870 u46 46),Z758,Z758⟩,⟨(R u4 Z1831 4),(R Z7812 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2859,Z5207⟩,⟨⟨Z1093,Z7047,Z1093,Z1093⟩,(R u48 Z2044 48),(R u121 (R u117 Z3148 117) 121),Z6034⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z6362,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1337,Z7353,Z1337,Z1337⟩,(R Z2319 u46 46),Z3722⟩,⟨⟨(R u4 Z560 4),(R Z6658 u46 46),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1594,(R Z7576 u52 52),Z1594,Z1594⟩,(R u53 Z2729 53),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨(R Z911 u66 66),Z6908,(R Z911 u66 66),(R Z911 u66 66)⟩,(R u117 Z1905 117),(R u57 Z2914 57),Z5382⟩,⟨⟨Z1124,Z7107,Z1124,Z1124⟩,(R u121 Z2121 121),(R Z3235 u64 64),Z6126⟩⟩,⟨⟨⟨(R u4 Z352 4),Z6454,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1470,Z7424,Z1470,Z1470⟩,(R (R Z2396 u78 78) u112 112),Z3823⟩,⟨⟨Z599,Z6716,Z599,Z599⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7655,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u117 Z2751 117),(R (R Z4859 u14 14) u78 78)⟩,⟨⟨(R u4 Z976 4),Z6940,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1961,(R u121 Z2939 121),(R (R Z5758 u60 60) u124 124)⟩,⟨⟨Z1167,Z7176,Z1167,Z1167⟩,Z2176,Z3351,Z6190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6210,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1177,Z7185,Z1177,Z1177⟩,Z2184,Z3359⟩,⟨⟨(R u68 Z367 68),Z6474,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1479,Z7431,Z1479,Z1479⟩,(R u48 Z2402 48),Z3830⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6748,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),(R Z7682 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2757 53),(R (R Z4872 u14 14) u78 78)⟩,⟨⟨(R u68 Z999 68),Z6956,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1966,(R u121 Z2944 121),(R (R Z5793 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6266,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1226 96),Z7235,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2225,Z3493⟩,⟨⟨(R u65 Z430 65),Z6546,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z7472 u52 52),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u48 Z2463 48),Z3878⟩,⟨⟨(R u15 Z716 15),Z6801,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z7759 u46 46),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u53 Z2819 53),Z5072⟩,⟨⟨(R u117 Z1059 117),Z7006,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u103 Z2014 103),(R u57 (R u27 Z3015 27) 57),Z5982⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6318,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1302,(R Z7287 u46 46),Z1302,Z1302⟩,Z2270,Z3602⟩,⟨⟨Z523,Z6618,Z523,Z523⟩,⟨(R u27 Z1566 27),Z7525,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2699,(R (R (R (R Z4765 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u65 Z843 65),Z6885,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),(R Z7843 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u128 Z2893 128),(R (R Z5282 u60 60) u124 124)⟩,⟨⟨Z1110,Z7068,Z1110,Z1110⟩,(R u103 Z2066 103),(R (R Z3182 u46 46) u64 64),Z6066⟩⟩,⟨⟨⟨(R u103 Z323 103),(R Z6394 u52 52),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u27 Z1347 27),Z7367,(R u27 Z1347 27),(R u27 Z1347 27)⟩,Z2334,Z3741⟩,⟨⟨(R u68 Z574 68),(R Z6674 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1638 96),Z7599,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u117 Z2739 117),(R (R Z4814 u14 14) u78 78)⟩,⟨⟨Z917,(R Z6915 u52 52),Z917,Z917⟩,(R u117 Z1914 117),(R u57 Z2928 57),(R (R Z5548 u60 60) u124 124)⟩,⟨⟨Z1129,(R Z7126 u52 52),Z1129,Z1129⟩,Z2131,(R u128 Z3245 128),Z6146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z7192,Z1181,Z1181⟩,Z2188,Z3376⟩,⟨⟨(R u68 Z378 68),(R Z6486 u52 52),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1487,(R Z7440 u46 46),Z1487,Z1487⟩,(R u48 (R u15 Z2408 15) 48),Z3839⟩,⟨⟨(R Z650 u78 78),Z6764,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u50 Z1726 50),(R Z7695 u52 52),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R u53 Z2762 53),(R (R (R (R Z4880 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z1008 68),(R Z6969 u52 52),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1971,(R u57 Z2952 57),(R (R Z5829 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6278 u46 46),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z7253 u46 46),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2232,Z3547⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z6570,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u96 Z1530 96),(R Z7483 u46 46),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3882⟩,⟨⟨(R u15 Z720 15),Z6826,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1805,Z7784,Z1805,Z1805⟩,(R u117 Z2836 117),Z5157⟩,⟨⟨(R u117 Z1067 117),Z7028,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u103 Z2024 103),(R (R Z3050 u91 91) u124 124),Z5998⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R Z6334 u46 46),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1320,Z7298,Z1320,Z1320⟩,(R (R Z2291 u112 112) u124 124),Z3633⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z6632,(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨(R u27 (R u15 Z1570 15) 27),Z7534,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,(R (R Z2716 u114 114) u124 124),(R (R Z4779 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),Z6898,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u68 Z1860 68),(R u128 Z2900 128),Z5309⟩,⟨⟨Z1116,(R Z7078 u46 46),Z1116,Z1116⟩,(R u57 Z2086 57),(R u128 Z3199 128),(R Z6086 u46 46)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6414,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z7395 u52 52),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,Z2345,Z3776⟩,⟨⟨(R u68 Z583 68),(R Z6682 u52 52),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1643 96),(R Z7627 u46 46),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u117 Z2743 117),(R (R (R (R Z4823 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6927,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,(R Z1945 u46 46),(R u121 Z2932 121),(R (R Z5584 u60 60) u124 124)⟩,⟨⟨Z1146,Z7139,Z1146,Z1146⟩,Z2163,(R u128 (R u96 Z3294 96) 128),Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6238,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1207 u32 32),Z7199,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2198,Z3413⟩,⟨⟨(R u1 Z392 1),Z6506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,(R Z7449 u46 46),Z1497,Z1497⟩,(R u15 Z2420 15),Z3861⟩,⟨⟨(R u15 Z708 15),Z6784,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1743,(R Z7727 u46 46),Z1743,Z1743⟩,(R u117 Z2787 117),(R (R Z4896 u14 14) u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z6988 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1975,(R u121 Z2978 121),(R (R Z5869 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6294,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1270 121),(R Z7261 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2237,Z3583⟩,⟨⟨Z476,Z6590,Z476,Z476⟩,⟨(R u96 Z1537 96),Z7502,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u50 (R Z2585 u49 49) 50),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R u15 Z724 15),Z6843,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1822 4),(R Z7791 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 (R u103 Z2846 103) 117),(R (R Z5190 u60 60) u124 124)⟩,⟨⟨Z1087,Z7038,Z1087,Z1087⟩,(R u103 Z2028 103),(R u57 (R u53 Z3123 53) 57),Z6018⟩⟩,⟨⟨⟨Z270,Z6350,Z270,Z270⟩,⟨Z1331,(R Z7305 u52 52),Z1331,Z1331⟩,Z2310,Z3675⟩,⟨⟨(R u4 Z554 4),(R Z6646 u52 52),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1581 96),(R (R Z7562 u46 46) u52 52),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2724 53),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨(R Z885 u2 2),Z6905,(R Z885 u2 2),(R Z885 u2 2)⟩,(R u53 Z1879 53),Z2904,Z5339⟩,⟨⟨Z1121,Z7086,Z1121,Z1121⟩,(R u121 Z2115 121),(R Z3232 u64 64),Z6114⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z6434 u46 46),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1447,(R Z7409 u52 52),Z1447,Z1447⟩,Z2380,Z3787⟩,⟨⟨(R u68 Z590 68),(R Z6702 u52 52),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),Z7647,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u117 Z2748 117),(R (R Z4840 u14 14) u78 78)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6935,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z1954,(R u121 Z2936 121),(R (R Z5684 u60 60) u124 124)⟩,⟨⟨Z1163,(R Z7143 u52 52),Z1163,Z1163⟩,Z2173,Z3331,Z6178⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z6254,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1217 96),Z7221,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2220,Z3420⟩,⟨⟨(R u65 Z422 65),Z6524,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1505,(R Z7457 u46 46),Z1505,Z1505⟩,(R u103 Z2444 103),Z3874⟩,⟨⟨(R u15 Z712 15),(R Z6789 u46 46),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7736,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u53 Z2807 53),(R (R Z4900 u14 14) u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z6999 u52 52),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u103 Z2010 103),(R u57 Z3010 57),Z5966⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6306,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1282 u91 91),Z7280,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2241,Z3594⟩,⟨⟨(R (R Z491 u66 66) u78 78),Z6606,(R (R Z491 u66 66) u78 78),(R (R Z491 u66 66) u78 78)⟩,⟨(R Z1551 u78 78),Z7513,(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2660,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z6874 u46 46),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u4 Z1833 4),(R (R Z7828 u46 46) u52 52),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R Z2880 u52 52) u64 64),(R (R Z5232 u60 60) u124 124)⟩,⟨⟨Z1103,(R Z7049 u46 46),Z1103,Z1103⟩,(R u48 Z2047 48),(R u121 (R u117 Z3149 117) 121),Z6038⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6366,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1338,Z7359,Z1338,Z1338⟩,(R Z2320 u46 46),Z3733⟩,⟨⟨(R u4 Z561 4),(R Z6660 u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1605 u79 79) u91 91),Z7582,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u53 Z2735 53),(R (R Z4795 u14 14) u78 78)⟩,⟨⟨(R (R Z913 u66 66) u114 114),Z6911,(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,(R u117 Z1907 117),(R u57 Z2917 57),Z5389⟩,⟨⟨Z1125,Z7108,Z1125,Z1125⟩,(R u121 Z2123 121),Z3237,Z6130⟩⟩,⟨⟨⟨(R u4 Z353 4),Z6458,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1471,Z7425,Z1471,Z1471⟩,(R (R Z2397 u78 78) u112 112),Z3826⟩,⟨⟨(R u15 Z615 15),Z6722,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1653 96),(R Z7656 u46 46),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u117 Z2752 117),(R (R Z4860 u14 14) u78 78)⟩,⟨⟨(R u4 Z978 4),Z6941,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1962,(R u121 Z2940 121),Z5760⟩,⟨⟨Z1169,Z7178,Z1169,Z1169⟩,Z2177,Z3352,Z6194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6212,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1178,(R Z7186 u52 52),Z1178,Z1178⟩,Z2185,Z3372⟩,⟨⟨(R u68 Z371 68),(R Z6478 u46 46),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1481,(R Z7432 u52 52),Z1481,Z1481⟩,(R u48 Z2404 48),Z3833⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z6749,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),(R (R Z7683 u46 46) u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 (R u50 Z2758 50) 53),(R (R (R (R Z4873 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z6957 u52 52),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1967,(R u121 Z2945 121),Z5795⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6270,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1228 96),Z7238,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2226,Z3495⟩,⟨⟨(R u65 Z431 65),Z6550,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z7475 u46 46),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u48 Z2472 48),Z3879⟩,⟨⟨(R u15 Z717 15),Z6803,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u103 Z1796 103),(R Z7763 u46 46),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2821 53),Z5087⟩,⟨⟨(R u117 Z1062 117),(R Z7007 u52 52),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u103 Z2018 103),(R u121 Z3036 121),Z5986⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6322,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1305,(R Z7290 u52 52),Z1305,Z1305⟩,Z2272,Z3603⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z6620,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u15 Z1567 15),Z7526,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R (R Z2713 u114 114) u124 124),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),Z6886,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R (R Z7844 u46 46) u52 52),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u128 Z2894 128),(R (R Z5289 u60 60) u124 124)⟩,⟨⟨Z1113,Z7071,Z1113,Z1113⟩,Z2068,(R Z3183 u46 46),Z6070⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z6402,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R u27 Z1349 27),(R Z7368 u52 52),(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2336,Z3756⟩,⟨⟨(R u68 Z577 68),(R Z6676 u46 46),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7600,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u117 Z2740 117),(R (R Z4816 u14 14) u78 78)⟩,⟨⟨(R u27 Z935 27),Z6917,(R u27 Z935 27),(R u27 Z935 27)⟩,(R u117 Z1917 117),(R u57 (R Z2929 u49 49) 57),Z5551⟩,⟨⟨Z1134,Z7128,Z1134,Z1134⟩,Z2136,(R u128 Z3246 128),Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6226 u52 52),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z7193,Z1182,Z1182⟩,Z2189,Z3378⟩,⟨⟨(R u68 Z379 68),Z6494,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1490,Z7441,Z1490,Z1490⟩,(R u48 (R u15 Z2411 15) 48),Z3840⟩,⟨⟨(R Z651 u79 79),Z6776,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u50 Z1729 50),Z7699,(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u117 Z2781 117),(R (R Z4881 u14 14) u78 78)⟩,⟨⟨(R u68 Z1010 68),Z6973,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1972,(R u57 Z2953 57),(R (R Z5835 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6282,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u57 Z1242 57),Z7254,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2233,Z3548⟩,⟨⟨(R (R Z462 u2 2) u14 14),Z6574,(R (R Z462 u2 2) u14 14),(R (R Z462 u2 2) u14 14)⟩,⟨Z1531,(R (R Z7484 u46 46) u52 52),Z1531,Z1531⟩,(R u121 (R u117 Z2551 117) 121),Z3883⟩,⟨⟨(R u15 Z721 15),Z6836,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u103 Z1808 103),(R Z7785 u52 52),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2843 117),Z5164⟩,⟨⟨(R u117 Z1069 117),(R Z7031 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u103 Z2025 103),(R u57 (R u53 Z3110 53) 57),Z6006⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z6338,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1322,Z7302,Z1322,Z1322⟩,(R (R Z2293 u112 112) u124 124),Z3641⟩,⟨⟨Z546,Z6634,Z546,Z546⟩,⟨(R u27 Z1571 27),Z7536,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2717 u124 124),(R (R (R (R Z4781 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z859,(R Z6899 u52 52),Z859,Z859⟩,(R u68 Z1862 68),Z2901,(R (R Z5310 u60 60) u124 124)⟩,⟨⟨Z1118,Z7079,Z1118,Z1118⟩,(R u57 Z2089 57),(R u128 Z3200 128),(R Z6094 u52 52)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6418,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1431 96),Z7400,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2346,Z3778⟩,⟨⟨(R u68 Z586 68),(R Z6690 u46 46),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7633,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u117 Z2744 117),(R (R Z4824 u14 14) u78 78)⟩,⟨⟨(R Z966 u67 67),(R Z6928 u46 46),(R Z966 u67 67),(R Z966 u67 67)⟩,(R Z1946 u46 46),(R u121 Z2933 121),(R (R Z5585 u60 60) u124 124)⟩,⟨⟨Z1151,Z7140,Z1151,Z1151⟩,Z2164,(R u128 (R u96 Z3299 96) 128),(R Z6162 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6242,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1208 u32 32),(R Z7200 u52 52),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2207,Z3415⟩,⟨⟨(R u65 Z415 65),Z6510,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1498,Z7450,Z1498,Z1498⟩,(R u103 Z2438 103),Z3866⟩,⟨⟨(R u15 Z709 15),Z6785,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1749,(R (R Z7728 u46 46) u52 52),Z1749,Z1749⟩,(R u117 Z2788 117),(R (R Z4897 u14 14) u78 78)⟩,⟨⟨(R u68 Z1016 68),Z6989,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z1976,(R u121 Z2979 121),(R (R Z5872 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6298,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),Z7262,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2238,Z3586⟩,⟨⟨Z482,Z6592,Z482,Z482⟩,⟨(R u96 Z1539 96),Z7507,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R (R Z2635 u49 49) u52 52),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R u15 Z725 15),Z6845,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1825 4),(R (R Z7792 u46 46) u52 52),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2847 117),(R (R Z5191 u60 60) u124 124)⟩,⟨⟨Z1088,Z7042,Z1088,Z1088⟩,(R u103 Z2029 103),(R u121 (R u117 Z3136 117) 121),Z6020⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6354,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1335,Z7334,Z1335,Z1335⟩,(R Z2316 u46 46),Z3712⟩,⟨⟨(R u4 Z555 4),Z6654,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1583 96),(R Z7574 u46 46),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u53 Z2725 53),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨Z895,Z6906,Z895,Z895⟩,(R u117 (R u103 Z1900 103) 117),(R u128 Z2905 128),(R (R Z5360 u60 60) u124 124)⟩,⟨⟨Z1122,(R Z7091 u46 46),Z1122,Z1122⟩,(R u121 Z2117 121),(R Z3233 u64 64),Z6118⟩⟩,⟨⟨⟨(R u4 Z347 4),(R Z6442 u52 52),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1450,Z7412,Z1450,Z1450⟩,Z2382,Z3789⟩,⟨⟨(R u68 Z592 68),Z6714,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7648 u46 46),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u117 Z2749 117),(R (R (R (R Z4846 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z970,Z6936,Z970,Z970⟩,Z1955,(R u121 Z2937 121),(R (R Z5699 u60 60) u124 124)⟩,⟨⟨Z1164,(R Z7167 u46 46),Z1164,Z1164⟩,Z2174,Z3337,Z6182⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z6258,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1219 96),Z7227,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2221,Z3441⟩,⟨⟨(R u65 Z424 65),(R Z6526 u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1507,Z7458,Z1507,Z1507⟩,(R (R Z2450 u79 79) u112 112),Z3875⟩,⟨⟨(R u15 Z713 15),Z6790,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7737 u46 46),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u53 Z2808 53),(R (R (R (R Z4901 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u117 Z1053 117),Z7003,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u103 Z2011 103),(R u57 Z3011 57),Z5970⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6310,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,(R Z7281 u52 52),Z1288,Z1288⟩,Z2242,Z3595⟩,⟨⟨(R (R Z492 u66 66) u78 78),Z6608,(R (R Z492 u66 66) u78 78),(R (R Z492 u66 66) u78 78)⟩,⟨Z1553,(R Z7518 u46 46),Z1553,Z1553⟩,Z2661,(R (R Z4760 u14 14) u78 78)⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z6878 u46 46),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u4 Z1836 4),(R Z7833 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R Z2881 u52 52) u64 64),Z5234⟩,⟨⟨Z1105,Z7050,Z1105,Z1105⟩,(R u103 Z2057 103),Z3158,Z6042⟩⟩,⟨⟨⟨Z281,Z6370,Z281,Z281⟩,⟨Z1339,Z7364,Z1339,Z1339⟩,Z2322,Z3735⟩,⟨⟨(R u4 Z563 4),Z6662,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1635 96),(R Z7584 u46 46),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u53 (R Z2736 u49 49) 53),(R (R (R (R Z4796 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R (R Z914 u66 66) u114 114),Z6912,(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,(R u117 (R u103 Z1909 103) 117),(R u57 Z2918 57),Z5396⟩,⟨⟨Z1126,(R Z7114 u46 46),Z1126,Z1126⟩,(R u121 Z2125 121),(R u128 Z3242 128),Z6134⟩⟩,⟨⟨⟨(R u68 Z361 68),Z6462,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1472,Z7428,Z1472,Z1472⟩,(R (R Z2398 u78 78) u112 112),Z3827⟩,⟨⟨(R Z624 u14 14),Z6725,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u1 Z1663 1),Z7657,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 (R u50 Z2754 50) 53),(R (R (R (R Z4865 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z982 4),(R Z6942 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1963,(R u121 Z2941 121),(R (R Z5765 u60 60) u124 124)⟩,⟨⟨Z1172,Z7179,Z1172,Z1172⟩,Z2178,Z3353,Z6198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20712 ok20712)
