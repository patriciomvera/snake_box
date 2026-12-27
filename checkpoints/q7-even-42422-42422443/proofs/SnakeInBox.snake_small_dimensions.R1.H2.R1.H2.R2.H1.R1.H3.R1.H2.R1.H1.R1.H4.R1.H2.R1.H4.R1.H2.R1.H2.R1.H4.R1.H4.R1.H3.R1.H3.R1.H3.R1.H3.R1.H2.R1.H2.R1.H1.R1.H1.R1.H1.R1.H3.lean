import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s21914 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 1116994974384062518) (lf 1161964990027055108) (lf 1161964990027055108)) (node (lf 26941189365777) (lf 1022438075651555408) (lf 26941189365777) (lf 26941189365777)) (node (lf 6376054863) (lf 891795194289553430) (lf 6376054863) (lf 6376054863)) (lf 3473695)) (node (node (lf 918813498284261508) (lf 139652607492174) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094074925) (lf 936825693676208140) (lf 4094074925) (lf 4094074925)) (node (lf 8781695141208057757862) (lf 90165859516452) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163)) (node (node (lf 5973155865) (lf 9372063007504822370404) (lf 5973155865) (lf 5973155865)) (node (lf 1663051) (lf 7010555459613533536270) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 1044949469739221052) (lf 7449927759) (lf 7449927759)) (lf 12214919222)) (node (node (lf 56628540203047) (lf 124805307629600) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698602707) (lf 8117360107336654782484) (lf 14698602707) (lf 14698602707)) (lf 8523800663) (lf 963864884029325356))) (node (node (node (lf 106501) (lf 8486529194683838267446) (lf 106501) (lf 106501)) (node (lf 12148170915) (lf 639588118806249484) (lf 12148170915) (lf 12148170915)) (node (lf 6510338129) (lf 999881586957287446) (lf 6510338129) (lf 6510338129)) (lf 3506479)) (node (node (lf 2214731789) (lf 1035953265466703956) (lf 2214731789) (lf 2214731789)) (node (lf 12752126112) (lf 999876089399148556) (lf 12752126112) (lf 12752126112)) (node (lf 136904835915945) (lf 7674701309857208188966) (lf 136904835915945) (lf 136904835915945)) (lf 3391851)) (node (node (lf 4093911061) (lf 1022424876948422668) (lf 4093911061) (lf 4093911061)) (node (lf 121510062301387) (lf 8117423154432903200782) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192074417) (lf 999907975236354118) (lf 132507192074417) (lf 132507192074417)) (lf 1089614)) (node (node (lf 3825541157) (lf 1022425978070679588) (lf 3825541157) (lf 3825541157)) (node (lf 1761367) (lf 7674701299961603538964) (lf 1761367) (lf 1761367)) (lf 2039929) (lf 1008906378532012078))) (node (node (node (lf 1630343) (lf 14362820694) (lf 1630343) (lf 1630343)) (node (lf 134152566751396) (lf 6493929530858903093260) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709823778976) (lf 882793492458733600) (lf 123709823778976) (lf 123709823778976)) (lf 3244349)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (node (lf 1026930679425286276) (lf 6493929531958414721038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 114354578489400) (lf 1958125) (lf 1958125)) (lf 3383707)) (node (node (lf 778263) (lf 1022439170734014478) (lf 778263) (lf 778263)) (node (lf 8707854107422429315212) (lf 7674521155976508391444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023669) (lf 1785861)) (node (node (lf 12550758563) (lf 15234203704) (lf 12550758563) (lf 12550758563)) (node (lf 53332287348821) (lf 720658407778156566) (lf 53332287348821) (lf 53332287348821)) (lf 8523604031) (lf 15301640238))) (node (node (node (lf 1384601) (lf 8486466156383682871372) (lf 1384601) (lf 1384601)) (node (lf 855784546461073558) (lf 7231862344203410636812) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003074085041039229124) (lf 8560226086891635212320) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260753)) (node (node (lf 118207768879251) (lf 15436824678) (lf 118207768879251) (lf 118207768879251)) (node (lf 1646665) (lf 7305631307199385174030) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 882809985133166652) (lf 7584194605) (lf 7584194605)) (lf 117656804573230)) (node (node (lf 12013838499) (lf 1022405086409916438) (lf 12013838499) (lf 12013838499)) (node (lf 44535523155985) (lf 6125057704176870785044) (lf 44535523155985) (lf 44535523155985)) (lf 2007157) (lf 16107044871)) (node (node (lf 130304007577741) (lf 1022424880303865918) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510321749) (lf 7674593214670058078230) (lf 6510321749) (lf 6510321749)) (lf 1729451534196801632) (lf 12080234548)))) (node (node (node (node (lf 1597573) (lf 12214452278) (lf 1597573) (lf 1597573)) (node (lf 11879686313) (lf 124809468690520) (lf 11879686313) (lf 11879686313)) (node (lf 140202833862875) (lf 999881586957058070) (lf 140202833862875) (lf 140202833862875)) (lf 3227941)) (node (node (lf 3154255887) (lf 15435874382) (lf 3154255887) (lf 3154255887)) (node (lf 69823216672815) (lf 1044912086343712780) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243941) (lf 90165859549220) (lf 62129454243941) (lf 62129454243941)) (lf 3375461)) (node (node (lf 87971199107220) (lf 139653412798566) (lf 87971199107220) (lf 87971199107220)) (node (lf 14698520779) (lf 855761998687174670) (lf 14698520779) (lf 14698520779)) (node (lf 7449731119) (lf 999920069864292412) (lf 7449731119) (lf 7449731119)) (lf 963882479503720524)) (node (node (lf 127005875298467) (lf 1022425977802244128) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569875) (lf 855765297222058004) (lf 14698569875) (lf 14698569875)) (lf 7986667575) (lf 117659287601196))) (node (node (node (lf 1155205) (lf 131953610063926) (lf 1155205) (lf 1155205)) (node (lf 12550824099) (lf 5903624713299868942348) (lf 12550824099) (lf 12550824099)) (node (lf 6510288977) (lf 738678303577374752) (lf 6510288977) (lf 6510288977)) (lf 3260721)) (node (node (lf 5436088337) (lf 1080990361923141716) (lf 5436088337) (lf 5436088337)) (node (lf 13624713411) (lf 5903624714399380570126) (lf 13624713411) (lf 13624713411)) (node (lf 136904835899593) (lf 1044926379995103270) (lf 136904835899593) (lf 136904835899593)) (lf 3285391)) (node (node (lf 4093812749) (lf 1022438071088152588) (lf 4093812749) (lf 4093812749)) (node (lf 121510062301381) (lf 8191246159524894654478) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057660081) (lf 8560280156475442823248) (lf 132507057660081) (lf 132507057660081)) (lf 126452897726548)) (node (node (lf 7046897705) (lf 124805710282790) (lf 7046897705) (lf 7046897705)) (node (lf 52232641372183) (lf 8191237155624174780436) (lf 52232641372183) (lf 52232641372183)) (lf 66527500640313) (lf 136351925076014))) (node (node (node (lf 1106053) (lf 139652607983742) (lf 1106053) (lf 1106053)) (node (lf 134152566636692) (lf 8191029985643268849676) (lf 134152566636692) (lf 134152566636692)) (node (lf 1876195) (lf 999887084515196960) (lf 1876195) (lf 1876195)) (lf 3260743)) (node (node (lf 14161207443) (lf 9150611998930776129622) (lf 14161207443) (lf 14161207443)) (node (lf 56630151028807) (lf 7231799294908138962958) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958115) (lf 127550328635448) (lf 1958115) (lf 1958115)) (lf 3506559)) (node (node (lf 6375530511) (lf 1022407285298987028) (lf 6375530511) (lf 6375530511)) (node (lf 52232238784527) (lf 6051252713483388846100) (lf 52232238784527) (lf 52232238784527)) (lf 2007219) (lf 15033491552)) (node (node (lf 24741897609229) (lf 15234433080) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769429) (lf 7674566193072293806102) (lf 66526963769429) (lf 66526963769429)) (lf 140203773386943) (lf 16643981358))) (node (node (node (lf 9597722763) (lf 8855473095452583051340) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220062870) (lf 747674509863337996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003074083391570215076) (lf 8191345248612301635616) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424597)) (node (node (lf 963870386017198214) (lf 8486529217773582450784) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 5973286981) (lf 8191075022739054264334) (lf 5973286981) (lf 5973286981)) (node (lf 16175177957) (lf 990896377800671292) (lf 16175177957) (lf 16175177957)) (lf 819754097153851444)) (node (node (lf 55528894341157) (lf 124804636540950) (lf 55528894341157) (lf 55528894341157)) (node (lf 101553901350691461298454544) (lf 7674584206371291693076) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7852564533) (lf 16643981319)) (node (node (lf 1062946280693907596) (lf 1022425980218163268) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15034196186) (lf 7010555464011580047382) (lf 15034196186) (lf 15034196186)) (lf 3449251) (lf 9150548929844295155764)))) (node (node (node (node (lf 1597575) (lf 1116992771199762486) (lf 1597575) (lf 1597575)) (node (lf 16174686377) (lf 1044959923018727518) (lf 16174686377) (lf 16174686377)) (node (lf 1144037465621479638) (lf 8191210135125922136086) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3309863)) (node (node (lf 79174434898054) (lf 1144050653250650190) (lf 79174434898054) (lf 79174434898054)) (node (lf 17114325179) (lf 882782498684698636) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738633) (lf 8117504231320823922724) (lf 66527500738633) (lf 66527500738633)) (lf 3506533)) (node (node (lf 761889) (lf 1022395190134030348) (lf 761889) (lf 761889)) (node (lf 1679437) (lf 855761998687207438) (lf 1679437) (lf 1679437)) (node (lf 139654084813030) (lf 8191237178713918963774) (lf 139654084813030) (lf 139654084813030)) (lf 13691297868)) (node (node (lf 1035927981128999046) (lf 1022438072430329888) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51133264076869) (lf 1044916484390191124) (lf 51133264076869) (lf 51133264076869)) (lf 16712130743) (lf 131952938975276))) (node (node (node (lf 1105927) (lf 13691732044) (lf 1105927) (lf 1105927)) (node (lf 33538930286613) (lf 7010429357724455305228) (lf 33538930286613) (lf 33538930286613)) (node (lf 106389051217826615441096736) (lf 747685503100567584) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3424567)) (node (node (lf 11879456911) (lf 16107044948) (lf 11879456911) (lf 11879456911)) (node (lf 8338874188302428700867) (lf 7010429358823966933006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150666052579048063176) (lf 1044931877553012784) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391859)) (node (node (lf 270351) (lf 1022407284896333838) (lf 270351) (lf 270351)) (node (lf 130306155323533) (lf 8191345238716696985614) (lf 130306155323533) (lf 130306155323533)) (lf 8892402629997261095088) (lf 1106004)) (node (node (lf 11879653541) (lf 1022431475763118118) (lf 11879653541) (lf 11879653541)) (node (lf 103367511432038389123694614) (lf 8117504222524730900500) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905708437736) (lf 131948912164910))) (node (node (node (lf 1646727) (lf 15436562534) (lf 1646727) (lf 1646727)) (node (lf 31339772698647) (lf 7010483400919983849484) (lf 31339772698647) (lf 31339772698647)) (node (lf 57731139018789) (lf 8117423164328507850784) (lf 57731139018789) (lf 57731139018789)) (lf 3457357)) (node (node (lf 5704687637) (lf 126458199326806) (lf 5704687637) (lf 5704687637)) (node (lf 98531217821732469624815622) (lf 8117243010447808053262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 999903577189630008) (lf 1859787) (lf 1859787)) (lf 1105925)) (node (node (lf 270361) (lf 1022421578950361108) (lf 270361) (lf 270361)) (node (lf 100949364581849158054887438) (lf 720657308266528788) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 2023603) (lf 15301910628)) (node (node (lf 33538124849165) (lf 124807723647036) (lf 33538124849165) (lf 33538124849165)) (node (lf 122610379350219) (lf 6125057705276382412822) (lf 122610379350219) (lf 122610379350219)) (lf 1148555359906676926) (lf 100067638165556))) (node (node (node (lf 13624270987) (lf 136353133035596) (lf 13624270987) (lf 13624270987)) (node (lf 94300641405253634983526424) (lf 7674638245168773726220) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 108203214782563847118798886) (lf 8560036937906308562980) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424599)) (node (node (lf 2214797335) (lf 126458870415456) (lf 2214797335) (lf 2214797335)) (node (lf 99135754527527676485877828) (lf 8191093037137563779086) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676909) (lf 107758045659196) (lf 15906676909) (lf 15906676909)) (lf 100064484294710)) (node (node (lf 125906229502117) (lf 1022431474689376278) (lf 125906229502117) (lf 125906229502117)) (node (lf 132505178579089) (lf 747678905762365460) (lf 132505178579089) (lf 132505178579089)) (lf 16443547829) (lf 17046757502)) (node (node (lf 26941189316623) (lf 1022439174357893188) (lf 26941189316623) (lf 26941189316623)) (node (lf 1826911) (lf 8560081966206000955414) (lf 1826911) (lf 1826911)) (lf 3178761) (lf 8486529193584326639668)))) (node (node (node (node (lf 1335443) (lf 9371909859828724056118) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 6493893502061884063756) (lf 3691421747) (lf 3691421747)) (node (lf 1843297) (lf 936831191771381782) (lf 1843297) (lf 1843297)) (lf 3522861)) (node (node (lf 1140973581) (lf 1117010363385823316) (lf 1140973581) (lf 1140973581)) (node (lf 12819243169) (lf 8117504218126684389388) (lf 12819243169) (lf 12819243169)) (node (lf 136905372803303) (lf 1044926379994841126) (lf 136905372803303) (lf 136905372803303)) (lf 3457383)) (node (node (lf 499725) (lf 792710506875322380) (lf 499725) (lf 499725)) (node (lf 51132727140365) (lf 990869989521588238) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454063665) (lf 7674737355146901635140) (lf 62129454063665) (lf 62129454063665)) (lf 14630838350)) (node (node (lf 3288670247) (lf 747687706351681572) (lf 3288670247) (lf 3288670247)) (node (lf 102762974726248130400632900) (lf 990873288056471572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781975) (lf 102266661404718))) (node (node (node (lf 581639) (lf 123157785346132) (lf 581639) (lf 581639)) (node (lf 93091568025196665124454420) (lf 8117234002149041668108) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709890896033) (lf 87964957212704) (lf 123709890896033) (lf 123709890896033)) (lf 3227961)) (node (node (lf 14026940557) (lf 1008926177660502102) (lf 14026940557) (lf 14026940557)) (node (lf 55531042086981) (lf 8117234003248553295886) (lf 55531042086981) (lf 55531042086981)) (node (lf 9150666052579047833768) (lf 8560280138883256778800) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3187075)) (node (node (lf 6375612439) (lf 1022425976594284558) (lf 6375612439) (lf 6375612439)) (node (lf 8707854109071898132676) (lf 675621311992741908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 958515) (lf 1117010363385823237)) (node (node (lf 3154485291) (lf 1022431476434206768) (lf 3154485291) (lf 3154485291)) (node (lf 999917328870719638) (lf 999880487445659668) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089211) (lf 1785902))) (node (node (node (lf 1646725) (lf 17047175294) (lf 1646725) (lf 1646725)) (node (lf 93696104730989123407757334) (lf 8191075021639542636556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 130307766132933) (lf 8191237162221244547104) (lf 130307766132933) (lf 130307766132933)) (lf 3440975)) (node (node (lf 98966248267908) (lf 139652339056726) (lf 98966248267908) (lf 98966248267908)) (node (lf 1035937878814244998) (lf 720654009463209998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1663147) (lf 122052099637304) (lf 1663147) (lf 1663147)) (lf 1116987273641295879)) (node (node (lf 123156108083344) (lf 1022438071625023508) (lf 123156108083344) (lf 123156108083344)) (node (lf 1712209) (lf 720657310145576980) (lf 1712209) (lf 1712209)) (lf 1859795) (lf 15436128358)) (node (node (lf 90673421238057828838834188) (lf 124809334456380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1126020867820241098) (lf 747680005273993238) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8523751521) (lf 119859251150900))) (node (node (node (lf 9887797121270329483268) (lf 1117010363385823310) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 137451705688242) (lf 76969840934924) (lf 137451705688242) (lf 137451705688242)) (node (lf 128108608413863) (lf 8560081973902582349860) (lf 128108608413863) (lf 128108608413863)) (lf 3178841)) (node (node (lf 3825410069) (lf 9150621013826612281444) (lf 3825410069) (lf 3825410069)) (node (lf 14027399365) (lf 7305658328797149446158) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 999907975236206652) (lf 8523751535) (lf 8523751535)) (lf 1080963975187660854)) (node (node (lf 8412526040113556504708) (lf 1130525562327777302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1080978823225868432) (lf 792714902304587796) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8121147495) (lf 119859251085356)) (node (node (lf 91277957943850287122169870) (lf 1022438074980466758) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 69825498701903) (lf 990874387568066582) (lf 69825498701903) (lf 69825498701903)) (lf 3293449) (lf 136351522422836))))) (node (node (node (node (node (lf 1138821) (lf 12483739702) (lf 1138821) (lf 1138821)) (node (lf 62125695688749) (lf 1022439175163199568) (lf 62125695688749) (lf 62125695688749)) (node (lf 8523604055) (lf 936831191234347030) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 918828891447050372) (lf 15033172046) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 173726931255340) (lf 76971720015884) (lf 173726931255340) (lf 173726931255340)) (node (lf 9076843046387410583718) (lf 990882084149461028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473761)) (node (node (lf 10268893333) (lf 139653278580836) (lf 10268893333) (lf 10268893333)) (node (lf 5302231115) (lf 8117360104038119899150) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 120952453791804) (lf 7449927727) (lf 7449927727)) (lf 14631256199)) (node (node (lf 88858040197222780681601030) (lf 124805307662368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430134467) (lf 8191147083631627206676) (lf 14430134467) (lf 14430134467)) (lf 8523800631) (lf 1116987273641623596))) (node (node (node (lf 172037) (lf 9150611981338590085174) (lf 172037) (lf 172037)) (node (lf 12148170899) (lf 8117206980551277395980) (lf 12148170899) (lf 12148170899)) (node (lf 6510338081) (lf 1044917583902081046) (lf 6510338081) (lf 6510338081)) (lf 3522863)) (node (node (lf 3288473613) (lf 1080989262411497556) (lf 3288473613) (lf 3288473613)) (node (lf 1441952) (lf 1044912086343942156) (lf 1441952) (lf 1441952)) (node (lf 136905372803301) (lf 855775194571587622) (lf 136905372803301) (lf 136905372803301)) (lf 3441003)) (node (node (lf 6241394709) (lf 1022425976460066828) (lf 6241394709) (lf 6241394709)) (node (lf 114912724082829) (lf 8191210130727875624974) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191877809) (lf 1044943972181147718) (lf 132507191877809) (lf 132507191877809)) (lf 1105998)) (node (node (lf 7046766629) (lf 124805576327204) (lf 7046766629) (lf 7046766629)) (node (lf 52232775721031) (lf 855765298966937620) (lf 52232775721031) (lf 52232775721031)) (lf 8121032793) (lf 1116992771199516718))) (node (node (node (lf 204817) (lf 125358956822628) (lf 204817) (lf 204817)) (node (lf 134152566751380) (lf 675616913946230796) (lf 134152566751380) (lf 134152566751380)) (node (lf 827491) (lf 936836688792485920) (lf 827491) (lf 827491)) (lf 3350935)) (node (node (lf 12013707411) (lf 9371954913417183887446) (lf 12013707411) (lf 12013707411)) (node (lf 1026932878448541828) (lf 675618013189423118) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941731) (lf 5906071608) (lf 1941731) (lf 1941731)) (lf 3408255)) (node (node (lf 516111) (lf 1044959917650018318) (lf 516111) (lf 516111)) (node (lf 8707854109071898083468) (lf 675621313871790100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056437) (lf 1785989)) (node (node (lf 12550758539) (lf 124807320944696) (lf 12550758539) (lf 12550758539)) (node (lf 66526426882133) (lf 7010483406417541988374) (lf 66526426882133) (lf 66526426882133)) (lf 115457101795695841518534718) (lf 15435874350))) (node (node (node (lf 1646745) (lf 117661435084876) (lf 1646745) (lf 1646745)) (node (lf 1107989974220161190) (lf 8191093036038052151308) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003074085041039229092) (lf 990879885126467616) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342673)) (node (node (lf 118209782161559) (lf 16107913328) (lf 118209782161559) (lf 118209782161559)) (node (lf 5436416071) (lf 7674566188674247294990) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 891817184522125372) (lf 7315693645) (lf 7315693645)) (lf 376837)) (node (node (lf 11476983971) (lf 1022407285433204758) (lf 11476983971) (lf 11476983971)) (node (lf 53331750412361) (lf 6493992585651732906004) (lf 53331750412361) (lf 53331750412361)) (lf 8121131109) (lf 16107233392)) (node (node (lf 792728653582860428) (lf 1022431477373730878) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510321741) (lf 747680007421476886) (lf 6510321741) (lf 6510321741)) (lf 211114286514272) (lf 963869282075836468)))) (node (node (node (node (lf 1138823) (lf 963870381587464246) (lf 1138823) (lf 1138823)) (node (lf 11879686289) (lf 127558583386200) (lf 11879686289) (lf 11879686289)) (node (lf 140202833862871) (lf 7674701301061115166742) (lf 140202833862871) (lf 140202833862871)) (lf 3260709)) (node (node (lf 5301985295) (lf 1144040757645852750) (lf 5301985295) (lf 5301985295)) (node (lf 8523341879) (lf 8117423153333391573004) (lf 8523341879) (lf 8523341879)) (node (lf 66527500755045) (lf 990882084149493796) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 270357) (lf 136355548954736) (lf 270357) (lf 270357)) (node (lf 13758980235) (lf 936826793187803150) (lf 13758980235) (lf 13758980235)) (node (lf 16175194343) (lf 1044956066809086012) (lf 16175194343) (lf 16175194343)) (lf 1026932871938015239)) (node (node (lf 819747502366670982) (lf 1022431475360464928) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 981902380672499858) (lf 936830091722686484) (lf 981902380672499858) (lf 981902380672499858)) (lf 17114800375) (lf 14631141420))) (node (node (node (lf 1220741) (lf 136351656640566) (lf 1220741) (lf 1220741)) (node (lf 12550824083) (lf 6493920523659648335884) (lf 12550824083) (lf 12550824083)) (node (lf 53332287299617) (lf 738678303845810208) (lf 53332287299617) (lf 53332287299617)) (lf 3309873)) (node (node (lf 5436219409) (lf 1117019159478976596) (lf 5436219409) (lf 5436219409)) (node (lf 14161584323) (lf 6124985643284297842702) (lf 14161584323) (lf 14161584323)) (node (lf 136904835899561) (lf 96761050234928) (lf 136904835899561) (lf 136904835899561)) (lf 3457393)) (node (node (lf 6241296397) (lf 1044959917515800588) (lf 6241296397) (lf 6241296397)) (node (lf 130306155323589) (lf 8191291195521168441358) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789224625) (lf 8560289163674697580624) (lf 132506789224625) (lf 132506789224625)) (lf 131950455947348)) (node (node (lf 11342766245) (lf 1022421580158320678) (lf 11342766245) (lf 11342766245)) (node (lf 103367511432038939215151174) (lf 8117459186528457113620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905708437736) (lf 1523758))) (node (node (node (lf 1187975) (lf 15033909344) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 6493974566855176880140) (lf 1499191) (lf 1499191)) (node (lf 1892579) (lf 1044923081459990560) (lf 1892579) (lf 1892579)) (lf 3375433)) (node (node (lf 945853788350218387) (lf 125358687682646) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 47834057990211) (lf 7305586271203111387150) (lf 47834057990211) (lf 47834057990211)) (node (lf 2056431) (lf 936853181466918968) (lf 2056431) (lf 2056431)) (lf 3244417)) (node (node (lf 6375858199) (lf 1022413882368851988) (lf 6375858199) (lf 6375858199)) (node (lf 43435743043599) (lf 6125039689778361270292) (lf 43435743043599) (lf 43435743043599)) (lf 2056439) (lf 1080989262411497479)) (node (node (lf 33538393350181) (lf 124809334456376) (lf 33538393350181) (lf 33538393350181)) (node (lf 103971162662587912732344344) (lf 720658409657204758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1148555360443678942) (lf 17046683694))) (node (node (node (lf 11476770955) (lf 9150621000632472748108) (lf 11476770955) (lf 11476770955)) (node (lf 31339772813353) (lf 792710504258076684) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892455) (lf 747687702123823140) (lf 1892455) (lf 1892455)) (lf 3473749)) (node (node (lf 963870385950048390) (lf 8855464099248444571744) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5973352521) (lf 6125057700878335901710) (lf 5973352521) (lf 5973352521)) (node (lf 16175177933) (lf 999903577189630012) (lf 16175177933) (lf 16175177933)) (lf 12080685108)) (node (node (lf 88253503491431971867082756) (lf 1022421579084578838) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 101553901350691461164236816) (lf 738671708655091732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7852433461) (lf 16644104312)) (node (node (lf 1062944631225090188) (lf 1022431477776384068) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123160135155916) (lf 7674638250666331865110) (lf 123160135155916) (lf 123160135155916)) (lf 3514795) (lf 117659824472116)))) (node (node (node (node (lf 1204363) (lf 12214501430) (lf 1204363) (lf 1204363)) (node (lf 16174686353) (lf 5460875833932270125068) (lf 16174686353) (lf 16174686353)) (node (lf 139653010940122) (lf 8191237156723686408214) (lf 139653010940122) (lf 139653010940122)) (lf 3375405)) (node (node (lf 9664848006) (lf 17046683726) (lf 9664848006) (lf 9664848006)) (node (lf 17114325175) (lf 8191237151226128269324) (lf 17114325175) (lf 17114325175)) (node (lf 132506789404901) (lf 8560081975002093977638) (lf 132506789404901) (lf 132506789404901)) (lf 3359079)) (node (node (lf 172045) (lf 1022398488668962828) (lf 172045) (lf 172045)) (node (lf 44535388921925) (lf 891790796243042318) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 990896377800884286) (lf 1974385) (lf 1974385)) (lf 13691314252)) (node (node (lf 1035927981061849222) (lf 1130524463487221792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133264076821) (lf 855765297222090772) (lf 51133264076821) (lf 51133264076821)) (lf 17114783975) (lf 136350985551916))) (node (node (node (lf 122887) (lf 117660227125326) (lf 122887) (lf 122887)) (node (lf 31339638464533) (lf 7231790286609372577804) (lf 31339638464533) (lf 31339638464533)) (node (lf 123710025212113) (lf 747685504979615776) (lf 123710025212113) (lf 123710025212113)) (lf 3473719)) (node (node (lf 14026940559) (lf 16643981396) (lf 14026940559) (lf 14026940559)) (node (lf 1613893) (lf 7231790287708884205582) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 882802289893998640) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424627)) (node (node (lf 516129) (lf 1022408384407977998) (lf 516129) (lf 516129)) (node (lf 121509793800333) (lf 5903633724897170210836) (lf 121509793800333) (lf 121509793800333)) (lf 1085498367919390896) (lf 119861129830486)) (node (node (lf 15637749925) (lf 124805710544934) (lf 15637749925) (lf 15637749925)) (node (lf 122609976631447) (lf 8191291198819703324692) (lf 122609976631447) (lf 122609976631447)) (lf 16712122600) (lf 639022))) (node (node (node (lf 1187973) (lf 16107651184) (lf 1187973) (lf 1187973)) (node (lf 34638307581975) (lf 7674566187574735667212) (lf 34638307581975) (lf 34638307581975)) (node (lf 107598678076773038304280644) (lf 8191210140623480274976) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490125)) (node (node (lf 83572884127876) (lf 9150666042126304673878) (lf 83572884127876) (lf 83572884127876)) (node (lf 127008023060679) (lf 8191029986742780477454) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859755) (lf 1044939574134423608) (lf 1859755) (lf 1859755)) (lf 918828887084204039)) (node (node (lf 794657) (lf 1130507970007253012) (lf 794657) (lf 794657)) (node (lf 100949364644900102929465358) (lf 7010483405318030360596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056419) (lf 15301927012)) (node (node (lf 90673421238059478307651620) (lf 107760394469436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9224371956933029675210) (lf 738672806019235862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9408965512754617893054) (lf 102266661617716))) (node (node (node (lf 909820592747806859) (lf 9372062994310682837068) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11511308765289750265880) (lf 8117360102938608271372) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 108203214782563297027211302) (lf 792723698129174564) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473751)) (node (node (lf 3825410071) (lf 131956428636256) (lf 3825410071) (lf 3825410071)) (node (lf 13490512069) (lf 747675607227482126) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 999906875724562492) (lf 15906480301) (lf 15906480301)) (lf 100064618512438)) (node (node (lf 6641602578041397330052) (lf 124804636803094) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 132506252353737) (lf 7010510426915794632724) (lf 132506252353737) (lf 132506252353737)) (lf 136355885383860) (lf 11543101484)) (node (node (lf 34637904994319) (lf 1044959921273897028) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332690001999) (lf 82467399073814) (lf 53332690001999) (lf 53332690001999)) (lf 3211529) (lf 8855464075059188760628)))) (node (node (node (node (lf 1597587) (lf 14631223350) (lf 1597587) (lf 1597587)) (node (lf 3691405347) (lf 639588116927201292) (lf 3691405347) (lf 3691405347)) (node (lf 6510338141) (lf 8117504223624242528278) (lf 6510338141) (lf 6510338141)) (lf 3408175)) (node (node (lf 2214731791) (lf 1785940) (lf 2214731791) (lf 2214731791)) (node (lf 12752126112) (lf 8191291194421656813580) (lf 12752126112) (lf 12752126112)) (node (lf 132506789404873) (lf 855775192826740774) (lf 132506789404873) (lf 132506789404873)) (lf 3506535)) (node (node (lf 761869) (lf 1022413881831981068) (lf 761869) (lf 761869)) (node (lf 51132458639373) (lf 999877188910546958) (lf 51132458639373) (lf 51132458639373)) (node (lf 7583965233) (lf 8117459212916736180292) (lf 7583965233) (lf 7583965233)) (lf 123154362794062)) (node (node (lf 3825541159) (lf 124805576065060) (lf 3825541159) (lf 3825541159)) (node (lf 102762974726248130400632852) (lf 999880487445430292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781943) (lf 12080021550))) (node (node (node (lf 1171591) (lf 1523796) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593222676) (lf 8191020978444014092300) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709958095056) (lf 87966836260896) (lf 123709958095056) (lf 123709958095056)) (lf 3277113)) (node (node (lf 11879587985) (lf 1117012568717590614) (lf 11879587985) (lf 11879587985)) (node (lf 125907840311491) (lf 8191020979543525720078) (lf 125907840311491) (lf 125907840311491)) (node (lf 9150666052578913616040) (lf 8560289146082511536176) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3219847)) (node (node (lf 6375612431) (lf 1022431474152505358) (lf 6375612431) (lf 6375612431)) (node (lf 8117504253868195217548) (lf 7010438369321756573716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1007699) (lf 14362001413)) (node (node (lf 11611234467) (lf 124806381633584) (lf 11611234467) (lf 11611234467)) (node (lf 1108007568553951382) (lf 8191345242015231868948) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056411) (lf 1080987063388209198))) (node (node (node (lf 1253521) (lf 13690847308) (lf 1253521) (lf 1253521)) (node (lf 93696104730988573316399126) (lf 6125057699778824273932) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 130307766132901) (lf 8191246169420499304480) (lf 130307766132901) (lf 130307766132901)) (lf 3457359)) (node (node (lf 1237015) (lf 15034171488) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 720654009731645454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 127550328864824) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 11543814188)) (node (node (lf 2617548835) (lf 999880487781253140) (lf 2617548835) (lf 2617548835)) (node (lf 44535523156041) (lf 8117288049742616723476) (lf 44535523156041) (lf 44535523156041)) (lf 1859763) (lf 15436144742)) (node (node (lf 97318390292621) (lf 138003473989692) (lf 97318390292621) (lf 97318390292621)) (node (lf 1126021967331868874) (lf 747680005542428694) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 8121098337) (lf 1008908583192756276))) (node (node (node (lf 112709673787531) (lf 14362001486) (lf 112709673787531) (lf 112709673787531)) (node (lf 137451705688234) (lf 76971719983116) (lf 137451705688234) (lf 137451705688234)) (node (lf 131407143297191) (lf 90163980468260) (lf 131407143297191) (lf 131407143297191)) (lf 3227993)) (node (node (lf 5972893717) (lf 126459138850916) (lf 5972893717) (lf 5972893717)) (node (lf 15638012101) (lf 7674593210272011567118) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 114355115524156) (lf 7584211023) (lf 7584211023)) (lf 1116992772072472630)) (node (node (lf 8412526040113757855876) (lf 1044959918186889238) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1080987069898621072) (lf 7010555462912068419604) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 8121147479) (lf 12483657772)) (node (node (lf 91277957943850287122137102) (lf 1022439174492110918) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510338127) (lf 999881586957025302) (lf 6510338127) (lf 6510338127)) (lf 3326217) (lf 9372062981116543303732))))) (node (node (node (node (node (lf 1204357) (lf 9150503894947532996662) (lf 1204357) (lf 1204357)) (node (lf 11216124826914795094032) (lf 1044959922079203408) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8523604047) (lf 82469278154774) (lf 8523604047) (lf 8523604047)) (lf 3522847)) (node (node (lf 918828891648401540) (lf 1144037459110920270) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564735) (lf 990868890009960460) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 855774093315112996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 10805780631) (lf 131956831289446) (lf 10805780631) (lf 10805780631)) (node (lf 5302214723) (lf 8191147080333092323342) (lf 5302214723) (lf 5302214723)) (node (lf 8523735119) (lf 122052099637308) (lf 8523735119) (lf 8523735119)) (lf 1523845)) (node (node (lf 88859811120682653817520134) (lf 137999447195680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134419) (lf 8560081965106489327636) (lf 14430134419) (lf 14430134419)) (lf 7986798679) (lf 11543412780))) (node (node (node (lf 303109) (lf 125356540198966) (lf 303109) (lf 303109)) (node (lf 12550856883) (lf 8190993956846249820172) (lf 12550856883) (lf 12550856883)) (node (lf 6510321753) (lf 8191345243114743496726) (lf 6510321753) (lf 6510321753)) (lf 3211569)) (node (node (lf 5435957261) (lf 1117018059967332436) (lf 5435957261) (lf 5435957261)) (node (lf 4765294659) (lf 8191345237617185357836) (lf 4765294659) (lf 4765294659)) (node (lf 132506789388489) (lf 8560145025396877279270) (lf 132506789388489) (lf 132506789388489)) (lf 3457387)) (node (node (lf 4093911053) (lf 1022431474018287628) (lf 4093911053) (lf 4093911053)) (node (lf 112713566560397) (lf 7305793436785970806798) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856721) (lf 990906273405534288) (lf 132507057856721) (lf 132507057856721)) (lf 117656670355540)) (node (node (lf 3825606697) (lf 1022438072698765348) (lf 3825606697) (lf 3825606697)) (node (lf 52232775720983) (lf 8117423157731438084116) (lf 52232775720983) (lf 52232775720983)) (lf 8121032761) (lf 12214255662))) (node (node (node (lf 598033) (lf 136354073100408) (lf 598033) (lf 598033)) (node (lf 1098977826827436180) (lf 7010438364923710062604) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 843875) (lf 87966836293664) (lf 843875) (lf 843875)) (lf 3547567)) (node (node (lf 14161191059) (lf 8486529212276024311894) (lf 14161191059) (lf 14161191059)) (node (lf 1026932878649892996) (lf 675618013457858574) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941707) (lf 120952453562424) (lf 1941707) (lf 1941707)) (lf 3441023)) (node (node (lf 778255) (lf 1022399588717477908) (lf 778255) (lf 778255)) (node (lf 52232238784583) (lf 8117243013746342936596) (lf 52232238784583) (lf 52232238784583)) (lf 2007267) (lf 1785991)) (node (node (lf 837764100167843978) (lf 124807723647032) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 66526963769431) (lf 7231844335302459260950) (lf 66526963769431) (lf 66526963769431)) (lf 140204310388927) (lf 16107044910))) (node (node (node (lf 1646761) (lf 14631403596) (lf 1646761) (lf 1646761)) (node (lf 1107989974220161174) (lf 747674507984289804) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8707908163813707907236) (lf 999887084515426336) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375445)) (node (node (lf 819738705199775878) (lf 16644784248) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 5973286983) (lf 720654011610693646) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 936853181466918972) (lf 7315693613) (lf 7315693613)) (lf 1089582)) (node (node (lf 12013854883) (lf 1022408384944848918) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192783) (lf 738671706776043540) (lf 62128917192783) (lf 62128917192783)) (lf 8121131093) (lf 16643981317)) (node (node (lf 1062946280693907620) (lf 124807321157694) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6241820749) (lf 8191102048734865047574) (lf 6241820749) (lf 6241820749)) (lf 3162371) (lf 1116991671688134708)))) (node (node (node (node (lf 1204359) (lf 1026920777310175286) (lf 1204359) (lf 1204359)) (node (lf 16174686381) (lf 1022439175968505948) (lf 16174686381) (lf 16174686381)) (node (lf 140202699612375) (lf 855766398478565398) (lf 140202699612375) (lf 140202699612375)) (lf 3162407)) (node (node (lf 79174434898054) (lf 16107044942) (lf 79174434898054) (lf 79174434898054)) (node (lf 8523341871) (lf 8191210129628363997196) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 999889283538452516) (lf 66528037642343) (lf 66528037642343)) (lf 3424613)) (node (node (lf 270349) (lf 139654083887216) (lf 270349) (lf 270349)) (node (lf 14698504387) (lf 990869989521555470) (lf 14698504387) (lf 14698504387)) (node (lf 17114734831) (lf 882809986475393086) (lf 17114734831) (lf 17114734831)) (lf 1080976068271767559)) (node (node (lf 1035920284480454790) (lf 124805307891744) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933972369477) (lf 81369766494228) (lf 48933972369477) (lf 48933972369477)) (lf 16712130791) (lf 123156845821996))) (node (node (node (lf 1351813) (lf 9372062982216054931510) (lf 1351813) (lf 1351813)) (node (lf 1482805) (lf 666609714423037964) (lf 1482805) (lf 1482805)) (node (lf 6510288929) (lf 8560027928508030550048) (lf 6510288929) (lf 6510288929)) (lf 3424565)) (node (node (lf 9731956877) (lf 15435874388) (lf 9731956877) (lf 9731956877)) (node (lf 13624729795) (lf 6493920524759159963662) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803273) (lf 936845484885508144) (lf 136905372803273) (lf 136905372803273)) (lf 3482023)) (node (node (lf 6241624085) (lf 1022399588314824718) (lf 6241624085) (lf 6241624085)) (node (lf 114912724033677) (lf 999877188910776334) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367919587536) (lf 999920069864292440) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 688133)) (node (node (lf 11879653543) (lf 1022424878693253158) (lf 11879653543) (lf 11879653543)) (node (lf 103367511432038939215151126) (lf 8191246162823429537812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905708437736) (lf 139650460008494))) (node (node (node (lf 1253511) (lf 1144037463137697888) (lf 1253511) (lf 1253511)) (node (lf 34638441930791) (lf 720652909951582220) (lf 34638441930791) (lf 34638441930791)) (node (lf 1859779) (lf 7231979448788838760480) (lf 1859779) (lf 1859779)) (lf 3375437)) (node (node (lf 1220629) (lf 8855473100950141190230) (lf 1220629) (lf 1220629)) (node (lf 56630687948871) (lf 7674521152677973508110) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 104459510726712) (lf 1958091) (lf 1958091)) (lf 3277185)) (node (node (lf 6375858191) (lf 124804502323220) (lf 6375858191) (lf 6375858191)) (node (lf 52232104501263) (lf 6493974571253223391252) (lf 52232104501263) (lf 52232104501263)) (lf 2023651) (lf 1080989263955099748)) (node (node (lf 26941055082509) (lf 127558583386168) (lf 26941055082509) (lf 26941055082509)) (node (lf 103972048137830297584074776) (lf 8117288050842128351254) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1148555360443678910) (lf 819754093865517108))) (node (node (node (lf 13624254603) (lf 9150666036628746534988) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136309) (lf 7010555458514021908492) (lf 66524279136309) (lf 66524279136309)) (node (lf 57731273252903) (lf 7231871364596804927524) (lf 57731273252903) (lf 57731273252903)) (lf 3359063)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (node (lf 7047094345) (lf 738668408241160206) (lf 7047094345) (lf 7047094345)) (node (lf 16175177901) (lf 1044939574134423612) (lf 16175177901) (lf 16175177901)) (lf 12080701492)) (node (node (lf 88255274378863047984037892) (lf 1022424877619511318) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 132505178579145) (lf 8117306064141126238228) (lf 132505178579145) (lf 132505178579145)) (lf 16712114405) (lf 17046683653)) (node (node (lf 1062946280693858444) (lf 124807723810884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832845004) (lf 8117360108436166410262) (lf 14832845004) (lf 14832845004)) (lf 3547567) (lf 14631206964)))) (node (node (node (node (lf 1335435) (lf 9150548930943806783542) (lf 1335435) (lf 1335435)) (node (lf 1080961228892078224) (lf 5903597691702104670220) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 139653010940118) (lf 8117459187627968741398) (lf 139653010940118) (lf 139653010940118)) (lf 3440941)) (node (node (lf 9597698182) (lf 1026938369496236116) (lf 9597698182) (lf 9597698182)) (node (lf 140200551866551) (lf 8117459182130410602508) (lf 140200551866551) (lf 140200551866551)) (node (lf 136904835916005) (lf 91263492096038) (lf 136904835916005) (lf 136904835916005)) (lf 3408231)) (node (node (lf 499733) (lf 1022399588180606988) (lf 499733) (lf 499733)) (node (lf 51132727140421) (lf 936826793187835918) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584161873) (lf 999903577189843006) (lf 7584161873) (lf 7584161873)) (lf 9060384846)) (node (node (lf 1384489) (lf 1044959918857977888) (lf 1384489) (lf 1384489)) (node (lf 48933972254741) (lf 936830091722719252) (lf 48933972254741) (lf 48933972254741)) (lf 17114783959) (lf 9372062976718496792620))) (node (node (node (lf 188423) (lf 136351925076046) (lf 188423) (lf 188423)) (node (lf 33538661720085) (lf 7674512144379207122956) (lf 33538661720085) (lf 33538661720085)) (node (lf 123710025212065) (lf 7674638256163890004000) (lf 123710025212065) (lf 123710025212065)) (lf 3506487)) (node (node (lf 10805715085) (lf 1144050653250650196) (lf 10805715085) (lf 10805715085)) (node (lf 46734412161093) (lf 7674512145478718750734) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855486620552901755048) (lf 8117504237917893689392) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3252619)) (node (node (lf 778273) (lf 1022413881966198798) (lf 778273) (lf 778273)) (node (lf 130305886822541) (lf 6124994653782087483412) (lf 130305886822541) (lf 130305886822541)) (lf 1085498367650955440) (lf 1008923973335646294)) (node (node (lf 15637815465) (lf 1044959919260631078) (lf 15637815465) (lf 15637815465)) (node (lf 122609976533143) (lf 8560226080294565445652) (lf 122609976533143) (lf 122609976533143)) (lf 16712106216) (lf 688174))) (node (node (node (lf 1253509) (lf 16644522104) (lf 1253509) (lf 1253509)) (node (lf 93696104730989123407855654) (lf 720652912099065868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 107598678076773038304280612) (lf 882793493800976416) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359055)) (node (node (lf 810731505810817156) (lf 131955757547606) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 127008023044291) (lf 6125039686479826386958) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056395) (lf 936856480001851448) (lf 2056395) (lf 2056395)) (lf 1026915279751708679)) (node (node (lf 15100813465) (lf 1022424877485293588) (lf 15100813465) (lf 15100813465)) (node (lf 100949364644900102929432590) (lf 7231844334202947633172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056403) (lf 1080990363466727526)) (node (node (lf 90673421184014633310388236) (lf 124807857881148) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1126021967399051474) (lf 738672806287671318) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 8523817073) (lf 102266661666868))) (node (node (node (lf 1155085) (lf 139651667968076) (lf 1155085) (lf 1155085)) (node (lf 11511308765289616048152) (lf 8191147079233580695564) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 131407277777095) (lf 792723698397610020) (lf 131407277777095) (lf 131407277777095)) (lf 3490135)) (node (node (lf 5972893719) (lf 136354475212896) (lf 5972893719) (lf 5972893719)) (node (lf 14027399367) (lf 747675607495917582) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 108857557303356) (lf 1957999) (lf 1957999)) (lf 963870384741597238)) (node (node (lf 8412490009117514285188) (lf 1022438071759241238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132506252353681) (lf 747678907909849108) (lf 132506252353681) (lf 132506252353681)) (lf 2023543) (lf 98967589650476)) (node (node (lf 91277957943850287122169894) (lf 1022431477910601798) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 69825498701911) (lf 855766396733685782) (lf 69825498701911) (lf 69825498701911)) (lf 3227913) (lf 126455917625396)))) (node (node (node (node (lf 1597603) (lf 123157516910646) (lf 1597603) (lf 1597603)) (node (lf 12282405043) (lf 7010402336126691033100) (lf 12282405043) (lf 12282405043)) (node (lf 53332690018385) (lf 8191291199919214952470) (lf 53332690018385) (lf 53332690018385)) (lf 3440943)) (node (node (lf 3288473615) (lf 15033172052) (lf 3288473615) (lf 3288473615)) (node (lf 1556656) (lf 8560226075896518934540) (lf 1556656) (lf 1556656)) (node (lf 132506789404841) (lf 936839987327369254) (lf 132506789404841) (lf 132506789404841)) (lf 3539303)) (node (node (lf 761917) (lf 124803965452300) (lf 761917) (lf 761917)) (node (lf 100344827939109294114947140) (lf 7674701296663068655630) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111225344864161882050265136) (lf 8117504248913009967172) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 131950455947342)) (node (node (lf 7046766631) (lf 124805576097828) (lf 7046766631) (lf 7046766631)) (node (lf 102762974708232082422267924) (lf 1044916484390223892) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577650871) (lf 963870381587218478))) (node (node (node (lf 1237127) (lf 1008923976758198358) (lf 1237127) (lf 1237127)) (node (lf 99517816152213) (lf 8559955859918876213260) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709958095008) (lf 999887084515164192) (lf 123709958095008) (lf 123709958095008)) (lf 3309881)) (node (node (lf 14027071633) (lf 14631485526) (lf 14027071633) (lf 14027071633)) (node (lf 918844288368394372) (lf 5903633721598635327502) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 614443) (lf 104457765879864) (lf 614443) (lf 614443)) (lf 3416479)) (node (node (lf 188431) (lf 124804099932174) (lf 188431) (lf 188431)) (node (lf 8707800064226900869260) (lf 7231799298206673846292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 679987) (lf 14362386518)) (node (node (lf 12550774955) (lf 1022438073504071728) (lf 12550774955) (lf 12550774955)) (node (lf 1108003719927611542) (lf 6493974572352735019030) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056379) (lf 15033172014))) (node (node (node (lf 1384593) (lf 963882476215369804) (lf 1384593) (lf 1384593)) (node (lf 105015642742935) (lf 6493992581253686394892) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705812644005) (lf 936836689329520672) (lf 134705812644005) (lf 134705812644005)) (lf 3490127)) (node (node (lf 3691192343) (lf 1144037465285181536) (lf 3691192343) (lf 3691192343)) (node (lf 1035945575462789254) (lf 7010483402019495477262) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194661) (lf 999920069864292408) (lf 7584194661) (lf 7584194661)) (lf 11543830572)) (node (node (lf 11208532131) (lf 1022439171136667668) (lf 11208532131) (lf 11208532131)) (node (lf 53331750412365) (lf 8191075026037589147668) (lf 53331750412365) (lf 53331750412365)) (lf 1728691) (lf 16107044869)) (node (node (lf 95119232770189) (lf 124809468690492) (lf 95119232770189) (lf 95119232770189)) (node (lf 1810525) (lf 7010510428015306260502) (lf 1810525) (lf 1810525)) (lf 211114689233008) (lf 12483723316))) (node (node (node (lf 112711552835723) (lf 123159932829774) (lf 112711552835723) (lf 112711552835723)) (node (lf 137451504287914) (lf 1044912086343680012) (lf 137451504287914) (lf 137451504287914)) (node (lf 9076870068535266394310) (lf 855774093315080228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277145)) (node (node (lf 3825475609) (lf 131956697071716) (lf 3825475609) (lf 3825475609)) (node (lf 15638077641) (lf 8191102044336818536462) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 990906273405468732) (lf 7584210991) (lf 7584210991)) (lf 12214255621)) (node (node (lf 1368103) (lf 1022408385615937568) (lf 1368103) (lf 1368103)) (node (lf 8855446076609772716176) (lf 7674638249566820237332) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8121147447) (lf 112161729380396)) (node (node (lf 91277957943849737030778894) (lf 1044959921408114758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8523620447) (lf 1044917583901818902) (lf 8523620447) (lf 8523620447)) (lf 3195149) (lf 139650057355316))))) (node (node (node (node (node (lf 1335429) (lf 112162400469046) (lf 1335429) (lf 1335429)) (node (lf 11216124826914660876304) (lf 124809334456408) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123710025195735) (lf 990874387568099350) (lf 123710025195735) (lf 123710025195735)) (lf 3195173)) (node (node (lf 1171471) (lf 15301640270) (lf 1171471) (lf 1171471)) (node (lf 4228309039) (lf 999876089398919180) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 936838887815741476) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 10805780629) (lf 136354877866086) (lf 10805780629) (lf 10805780629)) (node (lf 13758980291) (lf 78069352562702) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 127550328864828) (lf 8523735087) (lf 8523735087)) (lf 1523847)) (node (node (lf 127005875314855) (lf 1022424878290599968) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698569923) (lf 81367887446036) (lf 14698569923) (lf 14698569923)) (lf 7986798647) (lf 9150548925446248644652))) (node (node (node (lf 565253) (lf 9150620988537844842550) (lf 565253) (lf 565253)) (node (lf 12282388643) (lf 5534689831825006821388) (lf 12282388643) (lf 12282388643)) (node (lf 6510321697) (lf 8560289131788860375062) (lf 6510321697) (lf 6510321697)) (lf 3244337)) (node (node (lf 3288604689) (lf 15301640276) (lf 3288604689) (lf 3288604689)) (node (lf 13356277955) (lf 5534689832924518449166) (lf 13356277955) (lf 13356277955)) (node (lf 132506789388457) (lf 8117504232420335550502) (lf 132506789388457) (lf 132506789388457)) (lf 3539307)) (node (node (lf 6241624097) (lf 124803965714444) (lf 6241624097) (lf 6241624097)) (node (lf 121509793849485) (lf 8191237152325639897102) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057856689) (lf 999913472794493008) (lf 132507057856689) (lf 132507057856689)) (lf 117656804573268)) (node (node (lf 7046832169) (lf 1044959919126413348) (lf 7046832169) (lf 7046832169)) (node (lf 48934106488855) (lf 8191210134026410508308) (lf 48934106488855) (lf 48934106488855)) (lf 8120901689) (lf 131953878499374))) (node (node (node (lf 79791760605869320014184452) (lf 1786042) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1098977826827436180) (lf 675616915825278988) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 811043) (lf 990879885126238240) (lf 811043) (lf 811043)) (lf 3162439)) (node (node (lf 12013723795) (lf 8855464093750886432854) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 7010438366023221690382) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 122052099407928) (lf 1941675) (lf 1941675)) (lf 3473791)) (node (node (lf 778303) (lf 1022405086275698708) (lf 778303) (lf 778303)) (node (lf 44535523106831) (lf 8191029990041315360788) (lf 44535523106831) (lf 44535523106831)) (lf 2007251) (lf 15033475168)) (node (node (lf 1417261) (lf 124808529051704) (lf 1417261) (lf 1417261)) (node (lf 53332287332425) (lf 7305631311597431685142) (lf 53332287332425) (lf 53332287332425)) (lf 140204310257855) (lf 1144046255204073518))) (node (node (node (lf 7379454317793767374980) (lf 123158993305676) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1107986125593821334) (lf 7010510422517748121612) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003056068993060733092) (lf 1044923081460219936) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391829)) (node (node (lf 963853893275631750) (lf 17047437438) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5436416069) (lf 8117288046444081840142) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 104459510726716) (lf 7315497005) (lf 7315497005)) (lf 1105966)) (node (node (lf 1351717) (lf 1022413882503069718) (lf 1351717) (lf 1351717)) (node (lf 101553310987325458780586000) (lf 7010501419716539875348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7852564565) (lf 16644087928)) (node (node (lf 8707655931444491223180) (lf 1044959920871243838) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709890977997) (lf 792716001816215574) (lf 123709890977997) (lf 123709890977997)) (lf 3416479) (lf 12080283700)))) (node (node (node (node (lf 1335431) (lf 1035927976699134006) (lf 1335431) (lf 1335431)) (node (lf 132503030833297) (lf 1044959922884509788) (lf 132503030833297) (lf 132503030833297)) (node (lf 123160269373654) (lf 8117423158830949711894) (lf 123160269373654) (lf 123160269373654)) (lf 3260711)) (node (node (lf 79174434898054) (lf 16643981390) (lf 79174434898054) (lf 79174434898054)) (node (lf 12819325111) (lf 7305793435686459179020) (lf 12819325111) (lf 12819325111)) (node (lf 66528037642341) (lf 882795692824231972) (lf 66528037642341) (lf 66528037642341)) (lf 3457381)) (node (node (lf 499745) (lf 139654620758136) (lf 499745) (lf 499745)) (node (lf 14698504331) (lf 999877188910514190) (lf 14698504331) (lf 14698504331)) (node (lf 17114718439) (lf 8117450202418946539582) (lf 17114718439) (lf 17114718439)) (lf 13690830853)) (node (node (lf 8486322021408760414342) (lf 87969185333280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734814781461) (lf 990873288056438804) (lf 46734814781461) (lf 46734814781461)) (lf 16712130775) (lf 126455380754476))) (node (node (node (lf 1613957) (lf 139650191573046) (lf 1613957) (lf 1613957)) (node (lf 33538930286629) (lf 666609714691473420) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510223393) (lf 747685502832132128) (lf 6510223393) (lf 6510223393)) (lf 3408183)) (node (node (lf 10805715087) (lf 1117024657037197396) (lf 10805715087) (lf 10805715087)) (node (lf 14161600707) (lf 666610814203101198) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803241) (lf 999895880608219184) (lf 136905372803241) (lf 136905372803241)) (lf 3539313)) (node (node (lf 270359) (lf 1022405085873045518) (lf 270359) (lf 270359)) (node (lf 121510062301325) (lf 1044913185855569934) (lf 121510062301325) (lf 121510062301325)) (node (lf 1085498367919587504) (lf 1044957166320730200) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1089620)) (node (node (lf 15637749927) (lf 1022425978204897318) (lf 15637749927) (lf 15637749927)) (node (lf 103367511432038939215052822) (lf 936830092259754004) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16712122612) (lf 13690830894))) (node (node (node (lf 1384583) (lf 15302344804) (lf 1384583) (lf 1384583)) (node (lf 34638441930775) (lf 720652910220017676) (lf 34638441930775) (lf 34638441930775)) (node (lf 1859747) (lf 855771896036704288) (lf 1859747) (lf 1859747)) (lf 3440973)) (node (node (lf 5704458261) (lf 9150621006130030886998) (lf 5704458261) (lf 5704458261)) (node (lf 98530627489893313900199942) (lf 675618015336906766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 990896377800671288) (lf 1958059) (lf 1958059)) (lf 3342721)) (node (node (lf 10551960982613844475918) (lf 124804502355988) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 100949364644900102929465414) (lf 720657307998093332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023635) (lf 15301640197)) (node (node (lf 33538393350157) (lf 124807320944700) (lf 33538393350157) (lf 33538393350157)) (node (lf 122610379350227) (lf 8191075027137100775446) (lf 122610379350227) (lf 122610379350227)) (lf 1148555360443547838) (lf 9150404814656219037748))) (node (node (node (lf 11476787339) (lf 131955086458956) (lf 11476787339) (lf 11476787339)) (node (lf 11511025036863824265240) (lf 7231916387398939181068) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 108203214782563847118798918) (lf 7305658340891777351716) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408215)) (node (node (lf 1677910037) (lf 8855473106447699329120) (lf 1677910037) (lf 1677910037)) (node (lf 7047159881) (lf 7674584203072756809742) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 936856480001851452) (lf 15906676941) (lf 15906676941)) (lf 100064618463286)) (node (node (lf 99517413531813) (lf 1022425977131155478) (lf 99517413531813) (lf 99517413531813)) (node (lf 132506252353741) (lf 8560027921910960783380) (lf 132506252353741) (lf 132506252353741)) (lf 16712114357) (lf 17046741118)) (node (node (lf 34637904994343) (lf 1022438074846249028) (lf 34637904994343) (lf 34637904994343)) (node (lf 15034196172) (lf 8191147084731138834454) (lf 15034196172) (lf 15034196172)) (lf 3383707) (lf 123157382692916)))) (node (node (node (node (lf 1597579) (lf 117659958689846) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 6124958620587021942796) (lf 1466419) (lf 1466419)) (node (lf 139652943790294) (lf 8191246163922941165590) (lf 139652943790294) (lf 139652943790294)) (lf 3457325)) (node (node (lf 1187857) (lf 1035945568885194836) (lf 1187857) (lf 1187857)) (node (lf 139650796044470) (lf 936825694213242892) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108608659657) (lf 936839987327336486) (lf 128108608659657) (lf 128108608659657)) (lf 3424615)) (node (node (lf 761877) (lf 1022405085738827788) (lf 761877) (lf 761877)) (node (lf 44535388872717) (lf 78071231643662) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161841) (lf 1044939574134636606) (lf 7584161841) (lf 7584161841)) (lf 117656804573262)) (node (node (lf 2751782949) (lf 1022408385884373028) (lf 2751782949) (lf 2751782949)) (node (lf 51132995510293) (lf 81369766526996) (lf 51132995510293) (lf 51132995510293)) (lf 17114783927) (lf 139649520484396))) (node (node (node (lf 319495) (lf 1523790) (lf 319495) (lf 319495)) (node (lf 93091568025198314593337364) (lf 666609716570521612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123710025113761) (lf 8560081971703559094304) (lf 123710025113761) (lf 123710025113761)) (lf 3522871)) (node (node (lf 11879456909) (lf 17046683732) (lf 11879456909) (lf 11879456909)) (node (lf 55531042054213) (lf 666610816082149390) (lf 55531042054213) (lf 55531042054213)) (node (lf 9150634525732254580904) (lf 8191291214212866113584) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3449251)) (node (node (lf 2214780943) (lf 1022424877082640398) (lf 2214780943) (lf 2214780943)) (node (lf 130306960629901) (lf 675621311724306452) (lf 130306960629901) (lf 130306960629901)) (lf 1085497268139327664) (lf 1080981567373705302)) (node (node (lf 1400875) (lf 1022424879364341808) (lf 1400875) (lf 1400875)) (node (lf 1108007568553951430) (lf 990873288056700948) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1040507) (lf 14362001454))) (node (node (node (lf 1384581) (lf 1144050657277231224) (lf 1384581) (lf 1384581)) (node (lf 93696104730989123407855638) (lf 8117288045344570212364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 107598678076771388835266596) (lf 8117450185926272122912) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408207)) (node (node (lf 98966046916740) (lf 136353804124246) (lf 98966046916740) (lf 98966046916740)) (node (lf 963880284776317062) (lf 6493974567954688507918) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056363) (lf 990906273405468728) (lf 2056363) (lf 2056363)) (lf 1080958476085460999)) (node (node (lf 15100813457) (lf 1022425976996937748) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644899552838074382) (lf 7674566191972782178324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2056371) (lf 15435874309)) (node (node (lf 90673421238059478307651596) (lf 124808529051708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1126021967399051466) (lf 8191093041535610290198) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 8523817057) (lf 963872586918969396))) (node (node (node (lf 5167751181) (lf 688206) (lf 5167751181) (lf 5167751181)) (node (lf 1126004372998078634) (lf 8560081960708442816524) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 131407277777063) (lf 8191147092427720228900) (lf 131407277777063) (lf 131407277777063)) (lf 3539287)) (node (node (lf 2214797333) (lf 139653010145376) (lf 2214797333) (lf 2214797333)) (node (lf 15638012103) (lf 7010510423617259749390) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 990900775847247932) (lf 7584211047) (lf 7584211047)) (lf 1035927978913873974)) (node (node (lf 8412526037914533249156) (lf 1022439171270885398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1008921229187940496) (lf 792714902036152340) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8523817079) (lf 100067101294636)) (node (node (lf 91277957880799342247591950) (lf 124807858028614) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510338135) (lf 936831191234314262) (lf 6510338135) (lf 6510338135)) (lf 3260681) (lf 131953475846196)))) (node (node (node (node (lf 7158066364012550996100) (lf 9371954895824997842998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550840499) (lf 7674485122781442850828) (lf 12550840499) (lf 12550840499)) (node (lf 6510338137) (lf 8560226081394077073430) (lf 6510338137) (lf 6510338137)) (lf 3457327)) (node (node (lf 5435957263) (lf 1144037459110920276) (lf 5435957263) (lf 5435957263)) (node (lf 1556640) (lf 990868890010189836) (lf 1556640) (lf 1556640)) (node (lf 136904835915977) (lf 1044926379994873894) (lf 136904835915977) (lf 136904835915977)) (lf 3359083)) (node (node (lf 2214764557) (lf 124803965485068) (lf 2214764557) (lf 2214764557)) (node (lf 100344827939107644646129676) (lf 855762000432054286) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192074449) (lf 8117504250012521594950) (lf 132507192074449) (lf 132507192074449)) (lf 638981)) (node (node (lf 3288670245) (lf 1022424878559035428) (lf 3288670245) (lf 3288670245)) (node (lf 102762974726248130400518164) (lf 7231979442191768993812) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9372063017957162926262) (lf 119858981683246))) (node (node (node (lf 1368199) (lf 1117010367815286870) (lf 1368199) (lf 1368199)) (node (lf 99517749035156) (lf 5903633720499123699724) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709957996704) (lf 855771894291857440) (lf 123709957996704) (lf 123709957996704)) (lf 3326265)) (node (node (lf 14027202705) (lf 1144034166481862742) (lf 14027202705) (lf 14027202705)) (node (lf 8412634141899923931268) (lf 6124994650483552600078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 107756703416376) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359103)) (node (node (lf 516119) (lf 1022438071222370318) (lf 516119) (lf 516119)) (node (lf 8707854109071898132620) (lf 7305586274501646270484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 111830139851395718072385586) (lf 14362402902)) (node (node (lf 11611234443) (lf 1044959919931719728) (lf 11611234443) (lf 11611234443)) (node (lf 1108007568553853078) (lf 720658407509721110) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2089087) (lf 1144037459110920238))) (node (node (node (lf 1646737) (lf 13690896460) (lf 1646737) (lf 1646737)) (node (lf 135802505322663) (lf 738667308729532428) (lf 135802505322663) (lf 135802505322663)) (node (lf 128108474179749) (lf 8191291205416773091360) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 5838921751) (lf 15302606948) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575395639430) (lf 7231844330904412749838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194637) (lf 1044957166320730168) (lf 7584194637) (lf 7584194637)) (lf 9060384814)) (node (node (lf 11476967587) (lf 1044959918052671508) (lf 11476967587) (lf 11476967587)) (node (lf 62127843434573) (lf 8560009907512451268628) (lf 62127843434573) (lf 62127843434573)) (lf 9224480056518695862450) (lf 16107217008)) (node (node (lf 97318390243469) (lf 127558583386172) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332555767885) (lf 7305658333195195957270) (lf 53332555767885) (lf 53332555767885)) (lf 211114689167456) (lf 9150503893848021368884))) (node (node (node (lf 774698310208405636) (lf 1785934) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1126004372998078634) (lf 855760899175579660) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266394278) (lf 936838887815708708) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342681)) (node (node (lf 5972959257) (lf 136354743648356) (lf 5972959257) (lf 5972959257)) (node (lf 1044949476249747652) (lf 792711603769704462) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523735143) (lf 999913472794427452) (lf 8523735143) (lf 8523735143)) (lf 12214902838)) (node (node (lf 30239724199971) (lf 1022413883174158368) (lf 30239724199971) (lf 30239724199971)) (node (lf 5839167571) (lf 792714904183635988) (lf 5839167571) (lf 5839167571)) (lf 8523800679) (lf 11543363628)) (node (node (lf 1450033) (lf 124808529117264) (lf 1450033) (lf 1450033)) (node (lf 69825364418639) (lf 855766396733718550) (lf 69825364418639) (lf 69825364418639)) (lf 3440927) (lf 1008908583326974006))))))
set_option maxRecDepth 524288 in
private def p21914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1196224846488d311242344df5807637d26f2c02d1bc9118627484609b5f16ec6d7469f807e1a7a69bc02f1a6d02260448d728bcb0a342018dea800317940004e0181563802701c0ab1ae538061718dba811b0234037807109b50abe16d844d055e157a6ffca3f02262cca6fec55f019601ca6fdc4d3038607042af838387060e1400f4df99bf2310c2148c449bf310bc2168cfa80e7134c26880731b1134d621983768cbb13fc23843538b6e14141a985c31a6a19726fac0b31be937de15682d89beb01c40474df38a0e1014045864f1aea07f26f8c405080621ea6f7c5b711cd37b602083b89bd7140c2bf85c287f30c0c1ae835287eb37ac1fc83f510f537ae44183ff118137a607182669bcf163c6ee83ba8b6b141c27f87c28b6716cc2a085b49bc7378c4324de5809e003c0bb4bc595be04f45e24bcd979a04f45734de387ca226a6f0c4450a06161c0c084709bbf03e46b94ddd8a8e16ba6edc181193531ae0b4818118d531b62c585e696c331ec5ea825118d5185e3568616933315242d6473d969a044c52546b183fe07d232dc2950bcd0e3e1c78cec8a7f1ab432d438f88a23382024c10b0226293a004c0df0e79001e00484990eb2121c01784610ea2110c0158049000e00b402b86e5031a140c6ed8ddd0dfe161c0c0899918da2d8423886950d7a1ac411f84990eb21bfc2c3802f08c21d4422186eb0ad2086429f838f0e5d37762c880570092002424c8007031a377413185490b5d377614787049bb700ac0168ddb047e1baa6edc02f08c21d44014802d02d21b6c6c3c20d03d935ee267853283f7140c2c381811b0e07ea637c5450a9a16b2532c19713691ad614782628bcf14342e64009801215042d9434b851e0992048c50b08fd0026004876f0b1616b2004c72100120ffc39e858f0b550026004820d0d69002601784610ea21b6c00487590b1a16b2004c4e50006012402980910dca001c02b846b031a00246ec86fe80130164004804908d60b642bf81b90a0a16dc014802d051206041a58d7b03960734532434b8afe14142db828903022bac637834b0bcd37662c885ac88c3112423046b5805200b40f644618ada128c230468f8d5a1a3a237c4ff08dd17d635a85f5008d36ee1b48dbb008d36fe0238dbf02d5375e35e86b10a7d1bbe1a386ee91730e9c38b487d90fa0ffc45c4dd591b6374e43283df1135189e31c86269ba30dd40334dcf8d8a18c635b86309b9b15a4359c6b70d6614fa6e5cdc711cd37262bf84ff077a0eec1f882c70b86362c23746bb8b0a0eac6be846e8bfb1aec2fe4dc7917a0ffc43f4dc5894616b26e1c0bd00cd370629582a28a97152c2a185ae9b7f181c2f94dbb9b7617d26dec36b0cf719ec6ddc6b50cbd182635a86088ce3084c1088066833f067c0b546019b5e0f6426d8389070e06fc0dd801e8bff08ac1148d8c875f18041aa8429085e0ebc0a786710d6e17fa300c6590cb61adc35686710c020ebc216814e9b7316e42c9850f0b9936b62c48dac9b6f1adc3384da39b4617326dac6870cb936ce31986998d5a1a6232ac6c10ca935fe2228d7e9b6302c40474daf89a215641ec4dad81be096a6d5c2cd08dd36a603b82b9063d09fe2de8225051e09fa6d3c2fb00cd36462de8d3104fa34cc114822b1b2117de2fb80469a6316f426c81c1038634c231cc6b50c7118f6340863c9b4b13ac2964da38aa209da352c6a5097d368628685ca9b1f16f42ae82290456363c1ed4d9f8b7a0f542ae827e9b2f365c3384d9d8b7a070c13e4d9b80be366603181588d0b14342e845eb8bd61a121dfc3c107590ee61df854f0771365e35b86c488e711142394d958b2a172a6c9c1af0356118a34fc44b089e06322f7c5ef0d3e12fa6c8c30f1b1f0c3400f4d8d86160c1c00f4d8b8d2e1b126c4c44d089e007a328c6ad0ca11a862798d4c8c4713bc26d461b889213c46a645e7888a12fc35085e70c361a5436181fd08e60d342e145ed8bda188a6c3c4711b0b187434bc6b70d2d360e0dc820303e9360626784c103c9132e26784cb04ed34e669c84be9aff0b342394d7d8d321ab43394d7b8b8635d40fa4d7986fe0eaa65dc51b0a2a32ea6bbc5b70b8635d40fd461f8d5a187a6bac61f0d5a1b1a0c5c03f031535ce13980470c7617de35485f69ae30a9c16c4d6f807e11dc0c64249805a06ac0ae8176847f08fc2a482489adb00fc0d6818a9ad70e041ea40c3818a030c2af4d69843e09da6b3c0e50b3a039a6b2c21d04c9358e015856f01b1358617a83789abf15442ae83b69abb10dc2994d5b889611ec26d4d5982ba05d40b985710485355e0ae81749aab00fc0dd818c9aa706b40d581e49aa313bc27584b49a9f0bcc17a83389a9b16f40de84da9a970c2426d4d4980820bdc0334c618a2e146c6304d4780fe020427981e480ff00a403f46078d76181a6a2c03f035a0642323c6b90c8d07660b4828103b1193e2db85830516170a30ac2fd00cd17a606080d683b30f9415c856700ee110c22b868d0bd2185432781d9097a0c7a259c4b307b5350e2de81bd04f5076627381d89a77110c2b484e51a75350610f82469a7f11242304d3d8b760c241ec41d980ee076269dc16908ad34e635e86a09a6f0a9c179856d05811afe36086be9a6b17ac3644d3387b2157413e4d3187b212ce1c38389003d12c625880650965) (ReplayFast.packedGroup 6 0x1604282830311620dfc3ae87610b6e3a3c41487c50516398c06f808b0d8e1b1436186c906a614fc3168db70c060d6c1b083571cb60eb40a782cb059a03fc087810b120a399c3fb856b043208e411b8dd70342111c6ac43bf845609f216ace9f05aa23cc46a85811d1e20a43e28e950d8a36dc06f83bf11610b5616a815311e50b564798e9f1c9e3a7c47183cf07a23a442c78e8f10521ec436486030d8e14fc14583dd07de22343e288b10a0a022c0a780db0f2217ac16a47918ec61d7c2c785bd04fa367473981bd038202542b7856d0f2238dc3fb88fd02f22bb216ac7630ebe156c10f822b04521fdc2b580d11d3238dc2798d4d05aa14422f5c429077a0b1c1aa42d589e61b242f586c50cd210c41cf835905660cf403e801f05aa0ac274fce9112193a7605a80849d3704140744aed82d22bb274cc0d101ae2abc5a88e97815e024a74ac28d0a0e170a749c13d15b93a461488e889d1f089414782789d1b10341f44e5b9cb622c446a890b1d170dfc72f4e8984f209ec2a884cf0b990a56112829504f13a1e2718e749d0b164472c42578432095a741c1b903f108ee0b3823a9d03016c06946b384321aca73fc21d1c1939f6147829e9cf7089c0c64e79843a090273bc22504ed39d615c84569bf7087c6fd8d688bdb06046d644bf81160c0c0fe85ed097d383e2b88e0e9ce737ec13e44cb8b9e17442a884ca9ce315c469f4d938ada364a737c58b0b9d39b6034801e9caf0a4472b85d09cd7022c0fd4e698b1a1212733c58d1cb139962c78e588f63193c73185070f61398e282864e9cc3162c72c4e5f81be39761e183ac9cb716242be88d29cb315bc2d74e57899e35a272ac0df059a0ec2729c10301c9394610f827c9c9f175c4854e4d82e2118a725c587030237846d9cdb304a9392610f82789b0714246c14e47838609ea722c1ff03f3022c28481f887f3022c28483f89c87037c2c483bf86fe0efa720c4d903d11e9e14387a69c7f02d419e4e3d89de05d271dc05d00c2056271cc5410a92132c2e64e378fee0a043c84e35843e090a719cc21026e2cb2718c10501c938be0b88e2d89e211a2715c4ef058138a60de82769c4f087c2af4e2580de0252703c06b00fd365e1848e069b2716346c946658b26143c2e546619b2e0eb21d5c2b909c6159c1bf83990cd61994347866108a60eac2438e21858e11f26c9c495090711f424184c11b263882711c16102e538860c5815d08c5387e15382d69c3b138c1e0856706fe0f7c15c8399063a19443354e1b8a1e164c242847d035e12ea70cc1af0315385e17b85aa9c2b006c16c4e13837a09f2708c0c301a918ae2fc862b040936ae2458d2f89c636aa66fc5a70b46337a66ccd2f19b1383e0b882409c1b15bc1214e0b890e16ca704c0b3012534be2d28d2e9c0f0f9c1e94e01834a35ca6f9c1b102f537ae0da84b49bd3082c10480669bbb17e43158206870b0ee41db838501c937260da856d096936ae15c84529b4702ec0ac4d878162024a6c1c1b90d1935de15382da9ab300042f843af87f60eba6a3c5b71b9134d601c8e008c0316ec300408d8076023235dc4450d7534ce2838d76896716ec25946cf805a3562360c0291a8d1af61438df283f711140fd46b98b0a36aa35bc5b91b451ad62de8d328bcb16dc2f246ad864234d232ec4450cb91aae2db8dea8d53163c6f446a78a9e377232dc5b90cb511be222846e8d4b13b46c346a3844a1ad2349c58f0779067e012819e8d1713f46c144538886114a0b6c02502d905ae012816a80f3008403c4185806e06120c1c03703050b4601c82d0859f00e41674471888a11c2333c6bd0ccd1a1e35e868a8cdb1b0434946618d8219b2307c6a90c1d182e354860a8c531aa431446498d521982322c6a90c9118de32286368c33191430c46058c8a181233ac6870ce9194e34386528c071a1c301468d8d5a1a92340c6ad0d5518b635b862c8cd31adc334467f8d6e1a32321c6430cfd198e32186628c97190c367462b8d0218aa308c6810c21000635c80008c1b1ae430644bf8d4e12fa2fdc6a3097d0bc632582f0808f17ec02345f98bf2011a2f9c5f3008d17c62f880468b8716dc2e144558886115222bc44308ad076627381d89bef01046fb4c6d8b7231b22f3c5b90bcd36c601d8db08123112c04846858b721a126d0c5b91b4136562dc8d949acf00f46b34e058356062a6c9c4491b2535c60208d709ad716ec6b54d698b7a35a26abc1ab1aad063601f818c831f00fc0c74193807e064a16dc04105b50b7e02082de85b3010416c42d780820b5a16ec04105b9173e2dc85ce8b9b16e42e645d18b7217422e5c5b90b95174e2dc85d2832300fc0c84175805a05d21ebc5bb07ad0f562dd83d487b716ec1ed43d38b760f4a1ecc5bb07b1020e0148082810300a404042b1889a0ac206bc02b01ad034e01580d2812b00ec04a4485889612122f4c02b0bd1039e01e80e681d700f407540e9807a03a2049c03b0125023e01d808e810b00a404240d580560352072c03d01c9036601580d888c7112423144678892119a241c44b09051206225848088ff112c23f447d889611f20b9c02d02e505ee016817a82ef00b40bb4179805a05e215fc02f057d0af601782bc858700bc16142c1805e0b02162c02f058909de2de827684f316f413c427b8b7a09ea13ec5bd04f9)) (q (ReplayFast.packedGroup 6 0x3dfc7c683dd11b6031419d83d30a8e157470d83811f1223046cd8bb9168e0e441e183a7175223d45d683ad1ef9386e06882430fdd0cee1ee8f7f1f1a236c1f288671f3e0cec7ce4d998baa23ca19dc8f50e921d1c6cd8e3b1f0623041e18f911b323e8470d8e1f05ae0cec19c80171f1d386e287844b0b76386c277833f09b602d4035860100fd3e864798883118223d447882dd09720b342468d229f233e0c7c48f011f22153c1ec4f91910623042f3829301261ef47c8881c9f3f0f747bf8f8d11b63e7c2c585af0a8e0f627cfcf7f11b63e347cec3dd1f333e6420a4f9b843e3832198c5bb066236bc7ab4f9987020f627cbc4990b653e067c083389f2b0a4471c4f93844a0a3c7144f89820a3e24073838907a53e4606f808b159d0cee19d833f09de3c427c7c4f31ecd3e361f288db0612219a7bfc3e11efd0d2e112834a9f130414064c0c907b13e0e1c0840d07a5031608380d3018a0f627bfc3dd11360f8c42f83091f063e247bf83d89f17022c3da4f7f916e151c2a78f7e9f130a4441d4f87870e0f627c2c54904c93e0e1ee889b07c6217c18483d91f06226a6ccc0bd1b320dea7c1c3e310be0c24398872f07ba20ec77683d69eff16bc7bf4d21965a349c1a38d209f0313cc03f83429eff175c4594f7d8a9e151c2d54f7b82d231d235dc2cd09161aea33ec5f70cfa0f327bcc4e908c53dde13480809eeb10dc0ac4f3b81723cea0f6c013011d078e0f184c703d93dce009807e9ee30bdc16c4f6f85f60b027b6c1731e2605da7b5c51506d53da605a80809ecf02d403f4f65854e0bcc15e4f6380d202b40404f618182039a7afc1b31a913d76001800b00cd3d6e06180d29eb303546b180c29eaf01ac03684da9e1f06ac787420f89da083a7aac0ad00fd3d4e01480b500cd3d4615582c29e9f016c031837b09d60dda31ec43502b10ece2fc863d04dd03261d980c901cd3d361bd837709d60d027a5c2f31c3d185605f86149e93063400a808e9e8b009c17485f69e7b042c0878a2e9e73043c7a24695874e25ea22ac4550d0f1a1c34a4d539aa60632436c4d310d9270601e803f1d3123ae79e899b138208d44a648a1813624ea436c1eb1e8207a2435c48d114121a6225886911d60ae4436848910d521a6247848b10d20ae44544a659e7229944d34f4780d2023a7a2c10d123d3d0e2fb85a90c7609d27a0c449089e393a753c0ab013a24ea469c4490896234c75388c89e7f040c06080d29e7b3cf44a7822f12913cf6118823313393cee19780809e73068c0ce89969e6f009c012899e9b7f056c6df4f35821e042c4a74f33814202a4492489986660b0a44ac89511313cc6005804b0101255e79780d2928b255c1d38944919b112422588c5119e123c466495d872a25724a8c951072a2782477c10701b123ae224844b115e22ae4528489115523a647588e9091e23ba475c48b091a23aa797c0130101225e0538ddc912b1124225889709162252796c54d0ab2112c22682d907793cae79585a30b4a2722795c9cd0b4e282a107c20f0a653ca6224844d05813c9e19482f9057d3c9612889609e47269c4af823313993c864cd845113893c7e502851b137d3c7605c83769c2f15342a28e169e3727ec50483a712ed3c660d6818c9e2f018c03084b49e2b0bf429580bf06f539362b88e4c8c8b191433e4f1389e234fa788c2a705813c3e0ae81729e1b02dc03f44838aa2152469f82a7090508a611481c104ed3c2e2428e1908f93c2623481b31a7d3c1e52f811316c93b0627981ea8ac7158c7604f058b163baa781ca87191a07346574e3f817a38fa780c4eb06e202d419f4eff8a52148c26d4efd86120f9c1eb4d8f8aba363a77dc4d90382070c2594ef98572114a77bc50b093214b277ac50d1dd53bce2c882648a6f0a446dc45358a6e130429a4ef189d60dbc29646b9888a1ae2777c10501cd3bb62ae83cf1a6209da775c2910b993ba62ca85ce9dcf0a442e74d8f87b60c3c6c74ee587020eda771c4f103d13b862038d6a9dbf06341314edd880e365a76dc59908f93b66249850b0a593b5e2868d949dab168c1cc46138bde184a229c453063a3b4e32986909da310242e54ecf836605ea162c2fb05893b3625185b29d970b3435d4ec9843a157a763c55104813b1620383b69d87087c1204ec1891e114a726c4f11c9937ee2de8dfa84b737840c0869d0c6e096a1c1c4af000e019a070c019002603841c14ebf81863ad275ec0c9018e157a75dc4c1099a0cf2734c4b51cd212ea1a1c343098a0cea75cc337064e136a75bc229038209f275ac10701a53ace27884629d63008405285f09d5f131c26c833e9d5b13a425b4eab85ee11e416c4ea9807200d460b478785ee0b723c1c4c1099a0cfa3c0c78307920f143c047838f060f043c34ea78912233a752c5970b9d09a6191833109b50986134855104c13a8e19680b9002e02020b0c16102ed117622e8176875b0a9c1d6849505813a8603480ad011d3a662ad854d04cd396e03580b90101393e0d881769b4f16441314d77805e369a6acc45f05892bb61c083ba8f630dfc44d479185d628122f5c9f7136611b45054447874a280a1c1c38307750eb61798d7686b7077c0ba42cb8b1e0b2a16ac1810d790b2e2de821f0ade09f4269855e84731b1474a423791c63a4416a83e7080e2434437888d11aa) (q (ReplayFast.packedGroup 6 0xa1481485650d7a219c3de85071ad2220c80b8e6301160c0c36386c50d1e14fc34c863106ae0b1c6ba88ed1c9a23c4222903d0d663782726c50b0b32124c23e4d758aca3eb469788f1090e142c76d46bd8b7e16dc2be82ad050a40a42b28fb10b7a35d446d87bd11da35a435e901711e23a5422286c70d8a1a64318903d1bc2220c359c53d090e0b543598e4d0f191af6224850b0b32124c6a58883012206dc0be86bc9aeb0ab47d885bf0afa40a446d87bd1ad2405c74a86c70d323eb447887bd0a0e16f427585bf050a112c28585991a96220c80b8eb7036e398c0458f0b1aea1b1c16385330a7e0d641aa4d698afa23046b484031b6e08e27d8c5bf055a40a414b46879f5a1a1c6d54ed58aca3b527cec1ff1d053a26276852e9b9f0fc466f4db38a16409a6b4d0411181333e0dd8f9c855b40a440e884b1d120ab23dfc2870f7d16d602d8214855b23dc814884b199e35a43f780d10f7a0a243f782190e8e1d246cc84e90452391c81b801f01ae2e4c140878d1c5208347d882ad202e16d26cccd9911ed333e46d8d6911ee15f442585d511da1fbc479826d04321ef41448db311e2112c2858dcf20220fbc6674dcf8fde23b42de8fb31a961e340e0816902f231f26b4c8f7109635a40db857d0f7a0a246ba829c8b6b15f43f787bd0b6a23c413682890302170c6e78254a08f08347d850458a82179a73ac20d1ce9410e14587fea083100c66f503f9d7a03aa7e0cfc10ce540ee1c083db207635aa81ec57d030237842d28254a0770c241f742d583720b52813c4e9204d40e606b9037845609e27d3c3031f4d36ae2b28daaa06b06bc0c85033830215e2818c10702b140be2cd900b82ba402a816c3c3172d2d960b4828116c939d62718e751a5e059c2438d810a5d3b5615c8ed51a5d40ae10e8262a05340a4147884a9aeb1ef40ff88f71106405c0fc8d751d2940a6810884aa04f124c29745ef8a120c0c2f750258b2e103c2e75023899e07a269fc4e91a7d4086112827885630aec158501f89da07a280ecf93044a35941318f3f0d9d3d260d68f48a03702ec80cc1ad04293d462cb82930bcd0aa61548f5107b5404e2669012a02f23dc2028882a02b017c15e5013870210341ed501187ca219a807c10b172d091e016802b048d174e2a885d288e70604239439b82220e6a806c59b0121402e0d5818ca013005c7b750078b2a10342e746b38fde1acc40e4d95881a3652802c08b08022cb2801c50f08f94006017802d08d13ffe057808c9883293c6218317188139761bf8e5c9ffb0dbc27583e71ff70c2419f4ff983be08fa576c58f15d93fde0898a5693cb0ae47bf495192a227927fac2e90cf93fce2c6847c9fe315247f7c5510b612cc609e8b308737042c1cd4fed807e01042424feb89b2079a7f4c06503191a2e0c0868a9fcf0574133457989ee12342bc84709fcb016c79740c38186035a7f1c35f1efd3f861ca8c629f33142c7cc46cf8d9e08fa7efc3810abd3f762038ee48ac70ae42b14fdb80c6018425d4fd9878623520fac1f51b0a11c27ebc50f0b2611fa7eac02d0052078a72ec57b1cb9352e2758d4a8d6715f43594b7b8b3202420ebc07709ce075a536cb7b022629b27e9c3c311b13e9e273868c9a6b2f2c0a48ae4868b0d1469a4c3d9f4e30f45df814915b13e9e7d38bfb02762b0a7e8c1bd1ca13f3e24681fa9b1f3bec6c7827c9f9b242c7e5c8fd091624125c0c48f120d29ce1cb8ba2866b2e040898a72864b0c9419a84da9f933d5c0404fc7816e02127e2c4c1099a0ce2154c2a90585120e00d80d688c7118c23382f3054e13bc15e42ad8aba1544241845f1f8a11d4156861a9f8b3c2c26682b09f87090c79f8d649b3f367c26c83d69e133c2425c8d3e9f831a642394fbf841a3ef627685329f77187c3194ec78a823b1a7dcc0951f6f01bc13e4fb586120f5a1c3c387061a0f4a7d9c3090d413ec62768faf837a07926d9c1811b663eb62458de09dbb0e0476e4e4f89e63b0472781e88c27080c0dc861303ad3eae03b828114bd3ea6041806b04f5115626e848908aa3ea26e8c3731ba13ea62448de090d7123c43544bf8a1212fa1c1c4ad070539ce2de8e729a8f11146a34e5f8b12397a157c041055d038602a80e084b7161c12d4e8b879e364266fc5891d15336666f8cd88d9f06ac3674dc3807a370a198c32f066135be0d78d6e9f0f0c347c34f4981623d2211bc3f1046d0fe61fd83f89f3b06cc7ce445d836611727b0c1031ec1158e26e856290db130c43646b98a021ae276cc4e91db10d6e0d8835a9cc71014731465d8afe1972237c57f08dd1a8e2c886a28cb7165c32d4f5580d23d52788c2f31e2138be2b88e2e9c0b05747024d7185e635c26abc02d1aad3e9e09b8139161d3e966ba81f89f47162c6d046b785221ada7d0c4a30ada37627cfc1b102e5191605c808485bb0bd416e42cf87461074167864507950b3e1d18345059d39c60b98e7102e905b60ce845102b605b26acc2fb1ab13e7622f81769f3313b42984f91817a05627c7c11314853e3600882c08c2b06d430a4f89817e06d429582149b8704146e14e278b7a389a7c1c0b101193dfe181831c9efb163c35383b69c3f113422585590a9a0edc70dc2f505b10cee7bf833b11390eb67cc83d686773dfc1ee8f8d11b60cec1e9838111820eb42008882875b) (ReplayFast.packedGroup 6 0x14b2182c48b091e2434484850b20bd0aa61fd88808333066441841c9852636e20ccc0cf0a6e21d2067c199019e101441b4199819e0fc40cc84050e421c8c6c74199819e101443f419787920ab2067c0010aee16dc3a98443045a15841828363055a17540cc87610eba214c74787c510520a3474a86c70d8a1a3c32886690c6236dc82088d5039221bc27182b91a5e3a1c24885a50b460f941cf8399111a033c29e83031b063dfc12a8361032d072676e88e283330664423819906c6000418282ad106e14142bb87530ae215842a48541039213ac1b783e71dba0c243d5884106723a541e1837f05663c4436286bb0cd221441ce850b090a03347df86ce839306641b18001060a0ab441b85050aee1d4c2b8854710620ae40e48841080e0f6c154830f0f5602540458b26839320c400087530a820f0c1bf86bb10a2142c1f283aa833300041828363055a15dc2db8753088615c42b085490a823a3c76d86c90d8e1b1434784e51b6e0c4427182b91b5634bc7438199090e072425f880910fe22243bf90410a1611f443d90631e22101c03b8a92897f14fc181808b1b060d5c25f878e839316dc3d9877307ca0722364c64f1d2a1e92272c001060a0d8c15684e510b61e1443f44e59fa23b6c7478001060a0d8c15684e50f5e1e9432786c51b6e41043db8edd0f71139634c853f1db63a3c000830506c60ab42db875308861504146808b0d920d5c163877d09ca360a3bec5770eee1df47d6878f0a16121482c817d03fe34ca364c0010aee3a543628db701160a3430f8e8f060a0d8c15684bd03f2201c3bb878b0efa410436448078a923ee47478001060a0d8c15688ad100e2194820886320c6101c51281cf163522b60ff854900020c141b182ad20b2133c13e47858a8e1f02364cedd0f111aae2a385411d89180e28584ed1faa3eca2f8c08b0f7112fe2858e2086c720ec7e8800106c60f1e2ea88b086c71d4c3c284e5060a227400085770b6e110c3da8e8f0a0e3a5414681b910261b1c346861f0d3222b4285836320b2391443b436390be0c0c43b43058bae0002178c50b0f890ade769903c84030f6c21a83d88393194418181c91f4d06662768e7482ff0e545c94001a0ee15bc000890f0a823bd442a40018ade15043e48001050a0a24415901d10a900062b788e50ea615bc000907d20ee05fc46b887109c61f242db844303321a242f7888e833321c427187c90a0e16dc45984431a5e121c4478303097e1014346817d0d8e2dec355890682ff15bc3a9800110e2138c3e4850720fa16dc221858108063a54363868d0606223a000c56f111e21543e4850720fa151c202908111ae00040fc861f0d8e193c747882a800315bc76e88f510aa15040008583115620aa000c153080a15bc3e4808b10aa141c83e85b711661da43b290770ea6110c2a485411d2a1b1c36486bf0c3e180c7e881fd029e1e4c0be819909ca08043468305115620ac13e8eb705aa05fc06e84cf120e00047858b7b0be20b1c24383c7056e0d8c1785081861216fc1d083db07b20f9c20a507f89da3604299438f871e321283ec56f10aa15240db827ca0ef15bc2a090771156215283dc35301161f2283bd0770ade20ac485888f0516398c363861f10aa1f2447b8fd10f25182e305863a9f833f041d85077a0ee41ec2b7854904f2215283dc56f0522215283cc0bf06f141de2b7890e89770bdc0d984baa0eb0c241ed48cb8a4e136a457cd91086a363a455c28f2039229e2868ed08f830f9c69e47538ae215bc2a088a711fe1d4c15687c1120622ac2f385db11f922ae148884e8f8315c42b788ff114e1d4c2eb82ac8ea715c442785710ea61d443e08d8f11bd20962ea88fc8f830fc42b8856f11fe22ac4818577114e3a3c41287c11d2a1b146db8cdf1196101c46f48ab8ae2213c72b840911bd22a614985ce9147228c457848b115121ae43588aaa0e7123424488fea0e3018c03084b50b6537162b68dc48393072418f4e1d86ba0c0c70e4dc58b163712837c20d203d40961499024a0db16442d7506b835a41a60b1818a9b7f14fc1ab4197832e36fa833c0e901ca163c75e5065845609da831cd9d01054186009805b01a90b3e17282cea0b313ac82c4d4b8b76352a070c04d01c10ffe2c083fe9d0f159c7434aed880e2bb2697c5671a5d417e243848b08fa242282ec05d0975416e275852e9fc7194c7f150038b26400a3c1c36f067e0d0c3c183071ede3bc282cc36f0a65415e2048d96a0ab0f9443a503780c640da829ce0508c541462868fbea09f06c415147f3891a122c3f9504d9eae08347864e5f87ee397a81ec2b92079412e2498464a093016c1bb503d86ba3dfa81bc05b06f140a6287847f200605f416381fd06aa18866da86209daf102c76b42a7854e0afa813c4df0ef93e9e2828fa6a02f0d944374b4582422d12456c8ad1f5a1ed2809c0df1179396e276820d03c636040f28e5b1f7d40462ea88e287ff14141ff85c29f673efc297849d1ba13b6e2838eda9f6329e40868c389dc7169c6734edb8a0a1eca741c36f0a69120628584809c9b08341514d758936166428582d308f935a614b829e91ef080c74148ed837a3b8a35ec5990775075e14081b90406075a156d029055a207212bc26d04ad1ace8098d948acb153c2e542ad855a212c14888f70b7e36642df85b7055a)))) (q (q (ReplayFast.packedGroup 6 0x23a4f0c24d05322782545c55b0a8a090c7a049e58b4e27b237bc44b00a201044e086f7115227a423689f28307066c128818291ff026c0538934904b209447f49a5891612244854969934a04bc098892c8f5b21643d6828509a6156c13b488184a625a23d6c7ad110220ba4e9c44b089e06b40c7497d92fa26024d2c961027a24ba4d0c96512f611b44b7496b938626ac128896a92fb3c944be47ad8f5a134c2ad827c8f5b112c227888103261eb44d58881052d1eb642881810f5925264a489888f231e4417782ed13fd1e463c88a0a932f11242268f26929325f42368994916b27a422889a0915b268c1ca894891573d7403f48a9836a103a364c449089e1b22445c1ad0d3d2206269827f10b1201e14c82628f8306bc0c647af85fa14ba3c2c54d0a8a16ba15fc32d057d1df64cb845113591d86225844f1e323a6227bc4f709f6222a3a9c5af09611b3e225844d1ee11b260d881748d77269422889ee8d6f134422484c3089a0be4348c33f05851a1e0d28e028d073cac485466b846208cc645466985fa103a333c7fb01a222d232dc65b121641cc483465b8bb63f2a32ac7fd01a222da123c001048e37ea1e3c3c71165194e310865311ea176448546538bae3662310c90f0c42176c48646518bae1936156889c8c430ab444f460587c2226a0c4c01d03120b622f7c2810dd5177e2c58ed08af712b425780668ae3143c2c98fec8adf0d1c568456389323fca29dc02d1ebd14de48684051119053e2b68495029d1396040808509da3d5a25fc0c11ca512ee145828d0f4512466748a8b02522e920fecdad1f7607f223fc40b0b9d11f6723808e886304c459142db85ea0b6a1cfc585073d103e2258449096d0fce6dc818c87bf160420185c2878700047028240875f06cc0ba43ab80023b0a1cfc5011afd0e765a58b4d03e22aa21cdc3bf01ad0e6628686b686ef03445a84363843e383a1a8c5bb1fbd0ade00082408333121425d847e829f164c287900320a611fa067c2931d49000600080cf106d02461498d648003000415b835107860dfc04887530a82053c1cc82ad07e6176c1bb885305220e6a0a7c2b7000202442a08199055a053c453865b108d066604885410bce0a4c04885411dea00041b185090a82024415b83510742368420c840f0ea60f0c1bf83f106ee179c142857b10a2200c04580df1cbe0ebc33982c70a7e0fe40cc439b9b72179c482439980020adc1a883c306fe02443a98541029e0e641bb83f111510e661cc840911510e660e488e086ef140435d414f819e0d8c40180cf056e0d441bf80010786158441b828701be022c2008e5d0cde19dc33386050736053a1b4c5410b9d0666048850d0a8a15040fb84850332058c6a5435181220d447ca884086a3024415b80010a820ddc1b485db055a102c72b85410122000415b83510ea60d8c1bb83690a8e176c156840b0cca200c42886871062415c42343778a1a365477a884686d302447ca885286c702447ca87aa86a30244149809100020adc1a882ad0a82173c204840b11790d461a8836306a20da400085db11a90da6048800106c6401c2ed88e286c7411404843618a1a36921a8c29301210ade41d80cf9f2a02460678091116d07de2858f0a8123033c44980cf11ce033c3e5809100020d8415681970ae215bc04581f702a60adc6c38093015e0a8a15bcae51c76366c25b8b2e83ef033c045850906a224343a9809100020d8415682b710ea0fec0cb85710a8a15042858d4b03ee12141638f1106c60d641aa853f0d060f840a9843086c70c242758fbf0a660cf40358f0c856f138c69783df056d07de0678351121a1424045850b03ee150426381630a5e12741b1818a83ef05f406780910ea615142a081ff041a1e5c0dc81f70c3a19fc69788751a9641ac1b1c8ab10b10d862a387c1019e21640488753019e21d469786910ca60c0c27183e51b523f443cb435186a20d8433980010bb60ab4067875309ba02442a3854110b222ac417836310ea415469782b91fc61a421b1cedd1b2e373c46c436186a21d4c34780cf0002158c43a85db0f0a0ab21a8c0cf11cd0c7e275836f063b0c241f38338860b076c78642d389b20ce2048c001019e22dc18e82ad07c2033c47380cf1126000406788b7063a0ab42b885410ea60c1478882c7091e2434243848b12120244285831f05a60d4429684eb10ea0ae41ae85a519a90d4600080cf116e065c15687530ae215141b083fb06a10d8645b852f09da13ac3cb8d5710ea3c7415c8a9119660734647435186b205f40ff80bf06ee352c0db87cb0a12022c1aa862103ed0c7e2a080910a16033c45b80010ea6151446c83f3063e06642758d4b0a5a14bc0b1836d20d60b5c747820d002e071218fc3c30af60eaa18ec54100021d4c24780cf121a121c2458909116e0d4428583610f2e3bc42b883051e221f2c82a848f121a122c484850b090e3bc443a84e3063a1a44329839d1b510c76247890d0916242428584871de221d415c84e30832124474383630cd619441ce831d063e02940e889d30732177c1b486490d990e76181889286c70d8c44983998372138c22183030bde19346d443638a763b521a8c0cf00021d4c247890d06de21d444988b709c60d641a883e513c90d4606787cb0a120c0c2a080010ea60c14163864d0caa022c1a8436189da) (q (ReplayFast.packedGroup 6 0x26c44e3876104a2271c4ff854d0a8a16bc2d3882a857f1144410404580e60acc228877d1e4209444b140438b56029403982b30a9a132426885590892130c225844d00860ef41dd840b0f5a0afc16c86cf067a281470b86b6808716ac051818f00e61ce4403804505a2010c4b0843708721bbc3c8897485a301cc225898d137610dc21c819d11161bbc50385eb06362182022c0730566153426484d109860d041b7843908660f9c4bf85cb033a1eb4637892080871064051818f008601140398449089621744bf8989033a222c15283a712920b4443088c50c8e0ae433c83ca90bb01cc21b84390dde1e440a08a0c900f1ce42d580a5031e01cc15984d109860cf44c5897113ea27fc1d38807086a0504501480793fe01cc500879186360e4442e47398896113416f45ab8b56245235bc52d10d2209234fc0c10cc70bd479645ab812e04f4049891088db041c7ba418f8142063c04d89111c123cca0c7c18f00d21ada0c7c44f031e112c78c809b00d224f415f893900e6063c0ce8943089e11241ad893108a215342258545126611b433185ab11f1198e0ce85a3128510ae2d488f885b701cc15988b508da1df215fc44b089a386a0cec2fd1151063e47f8ea111a501ce0398449089a3dbc0c741958a9a1514403418f80e60afc224844d0d3e063c44c892a831f01cc15f818f0d3e15342a285b105b622844cb8791089211341618f1106220ccc4918927124a247401c85a9085602a40ca8f3f1226008c3314195924600e4493854d0ab20ef448a83a70e7219f20c7c4d30892130c225844f032a063c0d481a3033a266c4d48d5302e9063e0ca844b089e27340d2819b034226fc4da89a7031e2a2c79f87608cc7011c3318f6a8d3f043416d42bf80e61a7c15f46918b4e23d215fc0730892113426182bf09a21a42307c111021e27621a4c35b04810afe16d8073057e0d24088860e86930d2403948d3814e028448d48cd81fe03c44b948c7807200dc4d748a181fe220607e89c88d6f02a4450469594161a544fe448b935222044e1434d91a62334246848b118d0cfe224844f1c7605da16dc6b700e60b6c039834d00e624dc19f854d0992156422484c3089a10d42e587ad069231bc29682c31e22365c1db8920867f1124226833f1ede247a19fc0af1e8e0cfa4aac5151e3d0cfe26184d1067d183e26184c90a5a31bc5008a0f0c1e281a4a7c42911e909ce13988f4927704140ac49378d3e01ca490c449089620946e38a091422168c4d28906923f250c26184c90a5a31bc49e860f1275245e2a684c905321732474c54d0892112c2a2836f0ea522a6224844b0a5637aa37bc40b02b10cfe19f86f690db281c1d38974906b156c2a2824310d91ade03986b705b71f3c15f82da8f9f245c08c89828d6f01cc3e786b7132e20d4454883f1e523cfc6cd84350dde033443d48a9906a15342ac83b7086a0d3241fc83f022a044c48f483f922604644a7483588923c423e7c0730f9e0d246378f2b111d1f3e224844d0f9e0b0c15f8333140204744eb48078b5e1bea3e7c44b1ae20d1c37b833313f204744ea46fb89921124261844b096222a429946f78892113416142bf8892113417c82be8d6f1adc79440cd819a280c1a389fa8ddf3c6c37783a3074a25ba377c9f7075225ca34fc2f91e510d366cd8f28869311242268f6e85b73ca417d8995131a262c2a684c90986151430840cd86920d344fa407380e627bc08e89d080e703344aa8f3f00e60b6c4c3843513e205044b646118b5614b4307c5a30a2a242a306c54d0ab200f402083bc8c0b00ec7364073819a255416d8987020e056405a80af00e624dc09e896c8bf302d40ac42db819a255479f82da88a70cbc1f742e190a220fc166883485b704bc4b642738892112c474418381e609440c182730c1e18ea138c32f0c89061605a807f00263ad2096c60511b50306225844d05b501ce083802b007a030403980af02b104861e581970799033609080cd030a26dc4e2854d0992130c2a2845313de04b44e840cd84e2248405a89c5019a15342ad8449089e151471d81590d3e04144d6824312da3a644f685af02ee09442d382e088a710e44f589ed0b5e14cc28d85a7121506164e280f90896113c09081851e3226b21c1c4e308a504864c3812113a109c609489d0830b27844f2817d0a9a156c2a28a91030a0e0c2d686f7100e27cc26484490986112c37d8827104611b44d289e90a5a0bd4338416b84e2182c0b542e1933e156c2a28955048a0b821c1c99f0a9a156c2a28107020a16c44aa82451d320b8611987ce830b06d42a68545030a018c59741858892112c0c28deb070614ac01d8041138227ac49b86ef13d106161708a91133e056c79b80bb03361534224844b0a8a016417e82f713d627a44f685af085212c4289860d1242061404f8f47126d061601b85f90cfa36ec30881848c1b00dc7588b4b0c1a19f46dd8185859a06121c1c1b501761124261844b081e0e0c6f542e1836a15342a282e1165f16bc2074a918176066c0be803709921124227802d0d9206c41ad8f41151624841168107004209c431d8a91165e35245a58d7305c208347344b4b814a02644f5893700761852597c021033600dc2a6854513e616b423686f713d2019c17082f50bee02944f54a918f0a15342ad844b100e209a034c069012e) (ReplayFast.packedGroup 6 0x16dc014802d005e080c2f781d700ee186452e891914de184c3578169062614743a8848708cd1ade11a823314f1090611782408d3f00a401681bd1d81158e28585628cc713a43314679805600b40008d408cc700b4017904a8a33086428c465b81a21ba2233c56d08cd13be2b6802d005e13bc2344331805a00bc19846118e8e17643af4605805600b411f45b1805e1d44230875e8b5700ac016819716d632241188c808b531d9c2eb87468a6313a4234451988863732245c1691f55073e0e78c7688f72d640898a5488db051409e8bce88b72ba40a08abc879730a411a8c3886a33a4c5e143499fee2d6a19fcc571fc22d6a198c56d1c590cae517810d16a10c6e07e8b8c85b70b346bc42a78dfe1bac1368766816700b401784ef200211942b684b8815b1674000821d06a101c67558479003a0632037c03700663aa45f28ad300de0c6c524833100e213ac2778d5705e62f5c61380ad17de073436b86d505b6114460e832b182502b6058901880e301bc75480ad09d201c40598c1d006e2f94198806f015a13a46ab8bd70636292418b86d30e1607342288bef0a4e309a059c03717ca0cc403780ad09d2355c5eb831b14923aa417a85290a4a0a9c5f78c271826073422886d4815b00cc5698ea9015a30740598d60815b02b461382db067d02b6056833106362924037803315a600dc5f281af08b2116c6098bd7062e1b4c0e68bef0162085219fc3310636292436b80770e1902b6198831b149200dc5f28ea91aae0bcc5eb8c2705b61d2c3868451015a0a9c609433186362924037803717ca3aa427984ed09e20bcc613833105ea02b460e82db0e190cc603784f109da13cc0198ad31d520a9c6098331183a02cc1bc43319d5200dc5f2806f09da13c41798c2709e60c6c52482db062e1c3218dc0331d422b4a179c1af05ee11e425a40ad85ea0bcc60e8317182501c660982f3054d01be0198ad300de02cc60e80ad149202c45f7805d006e2f94754807103160644702816308f611e45eb81e7184e14c40e682db0dad01c60198ad300de017402f803717ca3aa44bc8071006638945694071831206346ad8071012901be0198ad3006e2f94754897900dd0b6e16d851917dd01be0478017002a01bc0388d5b1fd20b6216dc03315a600dc5f28ea912f225dc16d8513006e2f940198ad3035a02c410a8ea909e614546b08c1c85b73d2423d8f82857f06b414c826084e7076c703424184662e720cac29308fd063e2718ef880d30fbc83a83e88087063c0348961008606541208273125a3d8c7aa82bf12ce02ac4b8832f067625d215fc54d0892112c2a2820d0ea509ce034809f013a25c40ce8966848306540348043048225c404f80ab125a259c7aa897b0a9a11242258545041a16b432d827284830654021845300d225d40ca818f067625820cac18f00d225842688559057e01a40ca897b0a9a1324261854512e218444b94195831e01a44b08043032a25c404f8ea1125906562688559086e10e447483d31bc625d2034c4d10ab201a40ca8241057f1a7c21b843907a61bbc2ac854d077a22f2120c043032a0904322832f1eaa0afc16d809700fe1324198812c857f010c0ca82410c8a0cbc04b807f002601a4224844f06b606743b089d30c8e3ad406082bf0636272c08b894c84830d240ca8069008615342ad8449089e151432380c10676281c4fc886d067e0d6c0ce82410b62283c47783cb11290cfe03480970986134c0f2855b0a8a40c4121833e86930654229804285b726f404e893e832b010c0ca8073056613442ac84c306723d8c1ec8de31402027c49f419580d213442ac819507de08041f64195869201a4021855b0892113c2a282db06b609140ca8435088f23ac3f382990857153426485cb0f5a01cc15989510b822574504419580d2025c0ac82db00860d2404b84c90986018c030842b032a14b410a442b809a156c014855900fa032c6c442db8086025c7a382da869301a42ad854511de090402180690692025c00984c309a201cc15980810672041c2a684c90ab21124225844f0a8a0d6c0ac8201086a41641dd85af09623cac48588bb12aa111c4ff4349820e156c224844f0a8a011406a834905b73a9c49a809f137101a6021818f00d2063c02182db00263cec168c2d113210b6e021804512d10b4608e898280d3262c04f8069125d0116014844f089a1812021c5ab00860114051818f12fe025c81880a30226252a022c2d1033a191c0608043031e025c3b089d3008a0b6c2a685450b6211b44c042db8ec2274c2a6819d0a8a16c432380c108563cac224844b1046209c40a82db0d2911b6225898d132a25242d4882688572a2c3b0854d033a15142d8864701823cac40a846d0ddd01163b089d30a9a06742a285b10c8e03044be848b008a1b2479588f5085609441278299135510ae224844b12f6083432d40458a9a15142d8844908960c6c4b9897b13420114215431b8a9a15142d886630635122e3b089d30532122a331c0730566112412889af136a1df41d385a91191191e2a685590cc60ef21e5c073089222b41ca819712be251422888c88637272412889b2857f01cc2a2854d0b62112422583cb115a0c6c2f582bf14150f2e2ad8545048a1124225880d101e1f3416d8f22863701cc1ca8197128a2052168c5ab014602944b889b91116))) (q (ReplayFast.packedGroup 6 0x2862407c76b0baa1dc2077c0f701dd203625c857100cd201e1718d228ff700cc56547e7813a028c50a40ef81f603bc5e540f181e203fc5a147cd85de3d0a310c1ef03e62aaa2bdc51b1539091628986210af609123cac51b17691e4615b835b03be00547b347838232295211ec001047a157a3bec231046a31f22bdc4190bb21882271c58109c5049602481251e790956136818104a911b656d813d17810cae08a811914510126024832a86a30d440a18133027e2af21a8c351026204bc563445b88b611b4097813515a5116e236845a863328640898aac862b0d6418a857b1a350c5618c8315151d1dbe7eb885083fb060420082cd03f91db606f8bdc8d4312c417b8d711e11184e000844b0b363b2225ec6130d4107f604585091b5a07f431984bd1b7d1d9e0af81728ebf03ec07f8101169d1d7675e8eee8eb320a4136890a88db04c423645b580c216d23abc37f0b1239523a9cc5102162e923a8c0db025e2f323a7c113021a2d4a38fc71f10fa23723a5c74b154a045c51d474b8226046c5dd4747807a00fc1304743807e06bc03347419d9e16ca0e8c129024a2d720e7cf03039e072c0e88a74839f073c531435381160d4a39dc42f085a349a39ccec71cb11cbe2c684b48e5b33cc5cd83951a091c9602f806504291c8628b8cb68e3f0ff41fb88be804b009c012802114c11c46821884c84ab160c12a470f802e00740e2470d990a32f41198b928e1708840ba470582ae055400185b28dff0a4423f46fda09e05d2239c50308e51bd65cd823319191bc617d82ab85560b02375c4e7056e08840c5432d865a0af20eec0b903ba1ba67ab8f768bef008405185f68dcb131426683271eae3da2371c4490ada157a2d6c1b1056d12562c684950ada16b236dc1010765061e0c3849d20190df617e837c8daf020c04286d580263a02369c29118d913fe05c837888af115c3b2874f0ada13fc3b686618b1616ba271c40301be198427146bf816e085227fc7570eca115c3a785b30d7e1cec2b684870b5e164437e84ff09c61b1c34c8de10dc51afe2b6858f0b5d1a261668401165119b610c8e4a873f0a241cf445788ae1d922f2c58f1fb9115e36984570ead138e201864e88af179437e84570ace1cb222bc4e3004e009422b86e30d1219b4355ce0b1bc11796012872d1d0e1d0434486bf0cda17943b68409052639ba2f2c5b3090e16442d786e308de0b1c2f286ab0e751b4e3ab87650e1e1b8c3a086d30eda3b7439d85e50d8e1a6438f8e0b0d711b4e01284091cde3e8c149872d0eba1bf42b384548af7347c18b8a948007000c2bd46af800622ba352c0031b1d1a7e0018dd08d1b000c6e1467f80063bea30ac0030c2919e60018eec8ce3000c7454667800639ca331c0031bf9196e0018de88bff000c2ff464d800634c2300c0030c0118f600186708c33000c6c8461380063632259c003096518460018d48803f000c00f40678006019a302c5510b5d180e70685511cb10e7e0c0839e8bf71ea41448800873f0e7c6c583fe8bdf06440d785b28ad3110c2b482191bad17b6287818c8b9b0834301435780020d5a2d8c2870bd9060e0cd8182848f087c12345ab855a20e2016c35f005906562ca81948b530d644aa4573820a18f223fc59508fd02462cb809089f7000471a44ef8002389a273c0011cf1090e0008242891300042b9406f806a01ba22ec00108b9119e2c9902886af08747e1434f89d61e0a18fc7fb0cce1e545b289008627193447a42a782622b42122c5d511e9065e020803d07021a4a059cc17068e307202cc0410076317c574834718b5015e000824480ab022c27e835706aa12f428d81f880a7098473d8264805f2e9c5588149167500b618184fb069d00ae0f181e902be05da014cf1904cd0026275850b06da126c29640058982133c0f540038c0a1b9402c8467005236e402b800900061bac00287110eb202cc3a884b509120c7c18986da8053119c148870480071c84372805300b2001418883790006023c375802b005a00a40458aef156a08d458a402986be0026002875e800f136419e4005800a001c26080090ede3c1438240058ece1bac2338f51005200b4352802f1dae065c02a826d0009015601586f10dea196c8164005800a0154073802b170e2fcc06886f101be1c920cbc5ef0db500be017802b054e1cbc2d58197046a2e32017c2a7005600bc65f8b8719860e54397446780121dba222c445085210b45ab4445975e10bc5ac43318b2e0a4c2e642418482332411a8b90863f014c0168057038e080c0b4821518f1075e0c0839e8013075c388872f00120c0c390400980121d7c014802d063e1a9436d431f83ae1c4419882b909c600243af831f0dca141c2db81b90bf619fc69d86050dd50cc60eb87110dca111436d81b909ce0cc2222c02d00121d7c01486a4866300243af85b1063e1b9428385b70d1a1b1c3b385770dca3a542028720863f110c22287510cc61d620ebc0090ebe00bc27580070b520c7c3a140098dca144c0eb85d50ece014c02b821506621d4423387110c0a1bac30880550056001401787051f261bfc3978743057203440728b3d15da0022233c05300ae0854189c69f0e09075e2ea876703ae1c442778751005200b40f186db04061c1433c86eb0bde3dea0ebc60503ae3f5436d41d78dd6137c2ea876709f2) (q (ReplayFast.packedGroup 6 0x303409e8b1e93df04fc0a18ace8e771cec4f749e593ca276c09f8ad2939b33fc08a8bb28e771cec4e649ef8e7631942108c5c93db06cc4b749eb8f2e175c3c944a7894e129403349e999f604545d748c39186313c461814315c9148e29485231f0527960a189da93c32ee408a8d0493b72c8c09e8c1093af12643e049d58b2216bc2a4826693a3087412146f38de6037c3934431826610c24e6c429083e317a4e4c429179125ee098812f1589230e0998131163d108e461842307e9230e20a897a910b06f483746519d0a35a2156c8f5055a19421fac3f51186100444249c78b6616bc2b682c4938b046c52749c38f1a0a043f7434b8b220d2a433c86707ca22724e0ca731a1926fe05c86451c0e09a24dec8530bb221624ddc2a30c2a16ca4dcc05f20b926de0008ec8936b29ec523825114d11f3608087cc9363153c13349af9b8216ca4d6c28b1005108e20a837088370a343d543718836108a1b6c37106da019a213c0632091108e213841f0846318a212c1bb003d106e20d8424884f34b42168c68884b10942138c6492bf12b44af49ab974e044c546497f84d214ca2ccc5d710b107de2cc81f68c4326ac5ae811314b107ce54d8113176507be310897f03de07cc50b497f92fe2872310c1130c422dcc0f88ab09357042c0868a3a935322cc2eb88b6934f132426186fb0a5926862868fbc913f2cc461246518ca2227a4cbc4eb132d267e26284cd0a65266e275853286430c8429949979d7614ca4afc4a31f1a000a441c8830bb2224a49ac14515b921b643689968dcb1b94570813d178d1b96098812f159517e681d83e8815302a449a431b870234f207bc0f7063501c60da807089ab02d44af432d820e17e2078c0f701e10cae17c832c860f135437242b1860e0ac20d5c1ab0655119e284846682d706840b54997960204fc5604995905e176440e4991815a0a5a154c8db07fa0aa24c5c7bd131317643e54987817a0dea2d5c5ab11e925fe0f88a668e931d243b8472199761c8469545fb8bf6215a4becf0f1c46098a4bdc97b021e0474634497b98920444684497992f225ec08e810f16b525ee08a897992f22d440888b9892f3045c0858c4692ef043c08889da844338140c98221056d25ce0d8896e8fcf2e645c7822f16d9049609287e70236045c51449718046377a4b7c70b02f525b655c81131445058e00a81630d81259e6a18e0704f5258e51f814114b1257e7978eb4926724cc08d80a492bb196c7864241848203445b749558f2a045c49949518522132a053c12f148502660538098929b04340858a2c91bb232428d873c91932324085810d1469232646e8b568ff71fec4644935926a2faa4a5c5150a3632c20fec28703f9246e09682a68e7b246c39e47fb8ff62ddc1178b628cc715142ad85590cc51f9e0888124814f029c3f349498226045c08a8a84928b13cc0f447518ea204c40978acc92872b34585825115f524fe0cd8c9e924f24fc4938acc927f050c09e8c0a927b176c42a4939956a04f45a0493795fe04f45f348af816e22ba413c82710392446601813d162921f6798865b1f8d20e6581813d17d9145e48e8911188d0d2641c812f069202a628d80a8869320e443e8517069115ee087810b1739029605285170af524d628b8c1e904f176c4154795904e145c3ca4933926a24ca497cbc5026204bc564492d925624bc49649358a36145465c4933996a145c69448d39922234c5d849318366388a497c131025e146c566492d8a361d42495c92b026204bc560492b95ae04f45de4751979204f45714349825e307a092c12506910a9e3a882a71799249e09f8b1c924b128403345a99e3e16a428b89b892472ec40898a989073318441c484d80322132003c4c7000d247e10f9062923b043c088810d1509246e085810d145524665ce81131511245626184d10671244e26184d106811c2e121870b047d1fee4648235046231ca2f6c0350ff50cae0ae85ec824b042c0868a388093049419580489223046452b49019cfe0584124826691ff076c0f084da91f7130c26981e891f33e0404048eb82162e52474c4c51c811306260902291bb044c52944f789f213da464cc75195608cc5bc47f397e632f41298c948fe313147f5448f8a261fcc24787f087970f2c5a48b4f045e2d4245fc8c9117e2e541198c8691a708cc66b48c9917e08c41178b6889c3138481348c5a0e62e0447d48bf98fe2e2c11a8cc0807300e401b803315f122ee0118027004228ca050c0a111751fee01c87fa8143029c05048bb814202ac0518a52916b22d46658c0b04a2328245ac8b517ee09345f048b5849e094c64b42d3898e0b4a454c035115122b601a88ac915f06d440648ad807200dc5ef48a9806e00cc55f48a1834206a46164861806a218244cc03f035a019a44ac89517a608d45f943cb879608c41198c2a912b08c41198bd490fb30d40978bea90db050c09e8be88e77108c39d48698f92176c3de486180662af23e6c1a90f990c6e3af831a8e9317643a4485d90ba04c40978aa690bb2ccc09e8aa8904305bc11f40a98a2a2fc2052ca770a2a29c2050c0a5014202a453840a59496029461a409990422b5c04c8a4a8137026c42e80a5013e285242eca5301322b8a04dc0a10152026c50f484d82ea015a41ccc350a2a30da413cb850a2a2df2410c0a10136) (ReplayFast.packedGroup 6 0x2ec49d8089053238ec6cd820d1f8e381c52380530a1a245c6a5405380fe00540b98fc709d616ec59b82710666269c54884150a161484029819108ca16ac3f98a630b320e3c4114089811201e41bb8795017624ec14c8e3b1b36068c6dc8093130e12e40518a3d15c2145449341a38ca6022603c83770f2a02ec49d82991c7608340448f511b72291c0c88a750fe6169c400408980f208341bb879501760564076893b053238ec6cd88470b76291c58e8021014629d44fb883f0d5a3e2477f85230f7a169c53189190ece2c84019824b05de068c0444427841a194a1bbc079108e012416e89790b7608347e3827109d61d7c5238a051522143415689a9149610bc1bb43c594ce2b6a18ccc3f025e2ffa172c41b10b101e603c82dd862624f4429417b820a28b2061c5a30b4e334a03cc2a31b3638ec4238b0b0b76143403c80b502b20134061878113422b5c74e40c38b7636bc4fa84e509d6180456b4079853a211c58582a3081a366c061850d1ea2171c03c8aa5134e352c1f740a396461e5203cce9707a23a6c71d85bb1f22013407681071e9e109c33184db065241a403c8a4702f629d41e2831280f30c443ca8513038e00ac6d982dd00f20c643d5808b106d01e60d28079014602740f4ca13022a2c8203cc8a91176377410386250bfa1eac41b807901160ba41728b2481870a746cd85c703d2291c58e810701863e444cf41e98a1a268447484ed13e207a405e8f4c94d30254830809280f301e451081f114d12d160d79068818736bc2dd83d90a8e030a5a1c5351d5a14ca5a0cb11027a2ffa59ec7bd055a292c4d480d116fe2adc0f88b74966f36bc4fa83ac9663253c4934781865e3c721e2c781078a0a040e687fa965f04f450e4b238d6e29d44a7c5a7129d2c86557811314352c7e08b811b145d2c7619d83f296170ab4581c8590bae2152580c4eb1ff5201e29985350a1612da176c2ed05d6201a0bcc1b31a7e05e257dc15308d92be66cd898713de249c214884a95df02ec8184ae78b6a0362536ca6d0f07043c3c14ae585320122551c5a51546043463347a78f4e20a2436c86d0a36249a571c297031a16741334ae19216169c4f747598eb21fda0f4c1e3199e07a256ecd4f05b12b5e703905b081e0c92311c01301ad05ee3b3862302f528b607380e90032031c76f4795945a1e5254ec14315cd0f361758dbd07991ef654e87bc94c71c442cc85fa82bb05740c649c5938a047453147c183121f02565cb93022e33a2549c1bd1c0d1fce54987f317fe094464d47498e921d8a475cf7d0c2216ca1b2c365106d11ee475847a952f10bc216810d152d2b262ea8858957b163c35383bc955b270c4f5828114952a962638d7a953b1f242eb87ca953707344f54a958a6614d42859034927f06a449f4a91816e2a42516c119022a28b251ec115023228f20d1c1a9034631ea549c7f3049e09345ed4a3f821e046451f4a9184e63f223e0c4790f812a3e06c80d700b63dca545cbbb02522a92543ce191f32064a374c0b90dd1199e1dd8a090aba199a526c10f02322932542cb3716e2094c5c440538b3a014a53dc10101f22e5a08fc09d01562c52078ca93023e2ea2077c0f101dd257626889f48537257414d4a098a82151c1dd43f387e62a124e2ccc5022a2e3a48ecd2517620e5468e45178a2e247408e89c493e7045c5a9412793e6049c0918b3893e72d1460340ef81de27cc07a8b3291d7042c0868a368ebf282447540f781ee1d7c53d4a7fa01e3112536ca6d188929e61758a7894f730ec07c80fd16b119ee17282e91a310d9e17583670cf60f3253cc2e919dd00ce01a8033158929de61f810b1725249624f892494eb2a0c0898b9694e70bac1738cf094e300dc0198af491d723ac6214a6f9f1e2ce24c1cf39130529b60868a8294a72a040868c428efb1df45b3822f17111ade5ca81131501073635b81cd1e0d058e08c8a5282bb05740b14a09821e04545ab457b941215ea533c10b155d038606c80e101ad0f3617583cc94c7331408b8b8694c334141d38c0894bf2e6c0898a8684e702dc1398eb887e7044c5cc41658b2e0984132816507e529760838e1094b32de40898a6a805713cc0154a57820e3d6252ac113176d0b6e2c282da949f347c1d38c1a86bb0d7480b4a4b8ffa175c3fc4a478fba0a043bd4a338aba09f21d4c3a307523012515c08320c20212514c86f0baa21c211dcf890b6501d603a811f0476079a511c7fd05021e5a3f5c7e105021dfa3c4c7eb05021e22462c8c51f99287e3e587c50baa1f2250cd01111c90e9667c8cf5074a300250bc5d511ad0e0e15c830306be0e0a50ac88d0baa223a0d5c1ab00ad063e2b3818e9423168c2d28ccc940701a41ea494d929a280a192c08500fe26fc75c832509d601b419c4a09821e04545af457b8af6312a502cf3513051bd637a8cc68e9f1d3c528810b1461280e5a78113149928067fc804893fb29d40898b8293f700047f7824293ef2e4c0898a7e8f2b29e40898b86814b1e5408980a483df07bc53649f58b76131426683091f9127ce07880ef16b127c61068e888fd300044db903e8fcb27c45a946798cf20f62010c023004228ba3f1c55b0d92015a35bca2f0d6e297a1e4c3c9164204f460743c9828604fc56843c5878a0f241e087e8878b1f8c1e287e493e3050c55449ef93de))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee03d80370f0a014a03dc08900f600dc3c2855b056e1b2448b842680f700dc3c280530112156c224844f014601ea044c0890546041c01b8f910172130c264852f0f0a0ba205cc089054600dc3c28449089612c408384c90986175a044c0370f0a156c1218052806f106401b8439086602e40ce808901960dcc106863d0d92033479581030181032e01b80b9033a13242a684330b961eb43c280ca818306743c28073004e112c02186470ec203044e9829b0dde29944678ff50bd5022601b84390111032e06583e71c3e2482065c43309a215641ed83ec817300dc21c82a281470d6c15b4057904a0f1c15c8a28808b1e14224844b10d60e3a01bc0371e7e015a01bc037086a0114269855b04fa028c19186c905320adc52384c90a9a172c05c87ac8147134c2ad827d0a9a13242e587850892112c47d87611f7e0a6425881931e5617ec4f3851513c5015e0228037086a20d419187e30d92111a022c0370ab6112402280570bd21e44191405789a6156c022827d0ab200dc08284c90a9a10d42e587ad00e60acc261844b089e11340518f670026039c1db82d90d9e01942968e7100ae291c3c28449055a209205cc9dd0b82273a051c4c90a9a172c3d6878506463efc14c842b078d011601b84350ab215341dd8045030a041c3c2807305661324224844b089a3efc25883230cb60b7c17f40458ab215341dd84c90b961eb42ad844b089a032c02282df0dde02e443d403780f60224224844f006e17a425f832306b6139a01bc089035210643c2854d0992156c2a984490986112c22785450086028c191835b0ec20adc4e9803708a214b479580d9151e018c0e3816d07420abc462869488a31e1437d806301b10e3e3c284490896228a191c78509921124261844b0a6612c4174c5a90d050b46026804b02b10ab6039899d08a2277a14dc88b118d05b6039802714ca17cc33e8607134626cc0b68a0a847b0f9c4ab40a3919a028a066c0cd110226320d4c07305ce0ba44ff415f8c1e0b4207fc1b3056d033608080ff130102e606684051281028e4c680f512c100de01b803512c902265028f35022a251a03dcf390f9d01e6029807900be16e479f8979048615442ae8e8d0fd101e602f805300f23cfc27d407980be01e40298f3f047e2744121822301ca016c044808503be01ea044c05f1e7e01e44bc832f014616aa03dc05f00a63cfc4e8838e80f33cfc024405f80be01ec28685b900f202dc27284eb209901e603d805f0a1a02244cd85b907de25e403c86d6811301ec2dc805f1d42143405c8089137e13944bc84ed064603f4300891a81fb0034291407b80be014c03d80fd043e3f4413e84cf00d626fc7868aa480f716ec1f4807a81fb017c7508351055a014a044c0b9065e1392019c033021e218203dc977132604744c2405f853e0a8c108820d0092014c289822d00be16fc2dc85c70a2e0ddc03d823d14da03f404486eb0b4e3e240d482750c7e192c2ee405f8546145c1bb861b00be022653680890d21017e108820d0a523e2414d8e7102be017c1f4461b80a6139c15b821f052d175e7c88532881f0144027840e832720a4225844f03261e9c4b54523809a034a234c01901a50efe29088ca871f0a5c150432189d60c8426d41a98352066c0d08c7085f3084c26784c70c7a129c29682f91a7d0db6175867a866f0db45524329905e175c4154319904e20a2102c1a5040a189c13742ad8826264420a429b86520fba07ec0fd0631058652a8a9e80f70f3c1f4405f8b760f4477f40538a460e3c029807b0522350c4b3805f1f5101ee1c7807b0ca62a3c1968e4c80f7194c0b0861b071e01ec19780531d6e0a6c05b8f9f12ce0a643af82ad085e0f2c525429b82c2186c1c7807b066e0cbc19980531d1e16f47508aa5152a25fc29a827d0a1624c42a482ad08d20a6c6cd8e3b096d058632980531d1e01ec30d81bd071e0ab41978eb7041a2a1c823827d1d4214d40d98161094a0a6c1df89a9167a292c06884291271198e7e382a2873b31740858bae85371ef44d48a4b02a603441ce407b87de186a02fc05f0096016c03d80b50535186e0298e910b32186a312cd431f51186e0298e91071e014c7988619082517f67e382a08b33104c18d8414871f0e3c291c55b00a6134c13e438f80a63a441c7865288cb02ec10a44458982078c474861b02ed0e3e1c78e9100a50e3e029838f088a2bbc08380d51f2208ac552827c888b014c75b8885071e38ec0b98e8f0316111413c829d0a92084c6c3893b08c911160298e3b1d1e366c14c8445077f1a340828aa5077e0392222c053110a0a6475b8e3b02e60ab474b844488cb0ab43ca89ef0b4e2cc45568a4b13d614ac3f98f0702d23de44114445955a24dc54d8a4a871f012453685e900a622142de82a306ee169c47a80890a462ab457d4377949a3ec218cc0f302022f2a177c2ef15b204f45df42ef826204bc56142dd8b4e2a8a107cbb102522a620d1c319026604fc5e040a39bf20454222407989da14347e480b9041d014e02980a300f22b9c423805301462a3c03c82132062145c1e885bb148e260c06b83ef0032004c27581c509b63bfc2868089055906460b185a71991058e2d285a31985028e03c820d05b902265368df9152e10a40b1405380a60ddc03c80bb12760224750829915f1014e423837700f2) (q (ReplayFast.packedGroup 6 0xd7c1ce41a9847a07140d481db1a8609520edcae502f23f1c0ed827c83cf018c15e4167804a08f40b382fb058a356415e845903cd08f62c889c683cf006c11e80eb0212196c49682b31c4a079a11ec0491f8e0aca0e2c5b305f60b1422f82bd00361ce406b4025804a039e21f840907d9032e29e804480732c2457b8251158d00960128039087d00a601b8d87077e0b74177402587da00a40658419087e0f3c1e88024806709ac23d40259c9a00940198a47014e1b5c11e85fc814f1e0c42a85a7149900ce0c882d11d1e1fac5118789050a06841ff8f3f14560e6c53486c705de1e0c51f82a3036e187c2d380df03fe07e43d140258b76029c019802514fe01247b18083010a0f14009805b01ce0c8c7c58876804b00dc79f8a2b01b2035c0ea8a6d00c6018402d80ed0036006400982a306ee29e40b982d7011e0a5c2d380250bda026c0e2824b077e35cc4bd88a08067029c42c803303aa17f423d874f051a1ea4135c5a7129900ce05385bb006608f64e8829680673cfc36b803281273cfc2d382ef012a1b54049403394da294c53982a3006e08b46c38297013600cc4978377049626dc12f80270db6066c6188bdb026e2bd20eacf3f0345029e0c882d10a2606841478f3f1456036406b8a6900c203b400c822b01361d44177892f0316009c17388a914da029c2d387df06d6201432f826b0be906863318048832300dc73e84ef043e3adc2cf8ed90341058e0b181911a0d068637e82b6805310fc0148039880e0fb2014c0cb00723934230823d0b6612640d08029148e26b414b82a08343068443a40398196393406581d508323e5c01c41a192061e5c3fe81d9116d00e617f85ef08c21d042d982d10f0e12b42d0851302f20a8c8318fb90c7a2b945368377013600e40768f3f0bc60db4174892f0d9a3d14324819b03420dac18b8a5a8053164414f817905463f1c5728f3f01ae006401442a183463cfc53b423d9d0a152c2308e590aa216cc11e8297006e0a841a885210a4e3e0a191c85d072a24ba17fc6a3051e16cc11489d685a340e43128048814f3ee48318911125e310418b80a683ab11840ea423d806e000479f906701d6018442641d59fa21ce475b86fc83a70a2c3cf40cb81960b4209dcf3f01b2035c02d8013011e116a065c1d3047a032c0ea843e82730bfc69a813b02722b3a17fce3318c9075679f83ed08120bfc1a481d505d10bfe79f8a29142a0d241af82e99b0e1d4211ec23d05a310fc11b8852847b032c0b341d3819616ca0cec1930c41059e2bd85150ebd032e0658167033a0fb421f84070812074c11e82d105bf0abc53642d1878e29b414d82ad9fb2242a11ec6d71c5e26e47ed823c83a73cfc06c80d700b6004c040808f03a61d441778a6d0b4e242c439835f1121074e5148a150ea20d7c429419d87da10fc203840901833cfc060821f1fa21b5c13e8a6d1c4a0abc5148a15046e0d7c3a8416782ce032a086ca49021a2f3a0b3c3ed087e10240b386511e7e035c06c801300b6023c0ce875082cf00dc1f6843f08120f3c1f88f3f15da0b4406084ef043e3f442ba858d054607fc6ce827904fa0adc6d88285036e059c11b875109ee074c0eac89306be21d20e9c4e10b860ab4363861705be074c08c81d485bf1dfc3bb8773073e1e3a060cf3f01b2035c02d8013011e03041cd81bd0b690b4679f834a81970fb40658407087d0ae62028878855b218c1af887a819b03340a380cd0862050c57440cd819a04d449a40cd8862314a065c0cd07da10fc20480cb00920ab44e88853056628047e342ad9fa2247a065c0490196040e1568858819700dc7b183ed07a216ec747810301963f1c0da80b711fe24bc42e810900ce144424b80570ca90ace7b180cb12590abe4878fd3116d0ab6429829b8baa215212ac5b51b0e03a41a841a9846e2374081cf630205064e7b180cb08b5033602480cd0546057e0f08fc6819b121c1f685bb07ba10fc20480cd0326057c14f419d90a620dc1af88308327133c0c2c27d02f31524302416d8a3638da0afc2970a22164424a85af0ac220c4429884f10760e0c41b410381960302066c03715220a8a065c0e91fca03aa060c92d046d02e60bc8172814719e46cf4073843201ca044c3f71c8501ee2c8890080e70a2412a40458b0a3f02021c4010ead00de01b80a3067601ea01bc037140e028c03d8073004e03040448a0f008a23bc79f822d008625d401a87cd1395011601b8a0700e625641ca8045141e0acc489878509921124227905b06b6168c35d88a4811301cc1598037122a01ec3c28088814702e403d803700e60acc2a684c9122a10dc1b785cb01461eb205cc037017236bc6f140b980f600dc03982b309a2130c225844d0182245421b836f15ba02e2060c037018224a408c89d8818300dc03d84d512b2045401b89d8817300dc5068785089611242588a0f140e15342ac83b713f20e8c1a640458f0a112c22484b1006e01cc5038a0f12b20e5402240a38f0a112c22484b100e6028c05c8391118a282a05cc785078d028e3c2844b089212c401b88c5141d01ee0af803780f6028c168803680f7028c01b80510f0a15342648439086a172c4d3880f00f5028e01b803b007a25a203dc60d0f0a103c020803d0892112c39b874d0eaa269434a4037806e0fa403d84d10ab20f6a044ce3b0cd1) (ReplayFast.packedGroup 6 0x2b9416881e1016e214c3d588550e4a16d43bd88af1132059c3b7423b897e368403c802512f1017e1488855052208ec428805f0cca214c42384090bb6212a02fc299052208ec4288665108e102402f423b85221eac148885503020a4c2358d45053207fc1428137010e07ec11d85a5025e2f6211dc5a5185d04de0c081ff0476169c2d281fb186604dc5f1423b985e2bcc09b8bd8840f0a4438341d9886a00920e9c29f05460a1435841d1807a37b2075c1a901d506ae143876c812302442cb8293066240ac10e8f61035506fe0128440833b0a2c7d28e6281e303ac06380f08327274479f809082cf06042bc8d850d15054670286ea827706fc212413982722d740a28aa8827304d40988aba821b402c13340f1897e090a060c4ed02cd02e614681d2813334546888395174d02362be825680eb08ec15140578116100480285a7161d00ce1d283a914c1009602b83e7004a10cc01685b90832382403a80cf0d6600a4046837506e614346d082bd047a15042a783db098a1a1428685130d66033c33285bf033a3cfc07480eb00661784572873d00c203b400c894d0d961b3404c852f034a18e431484b704ea081c298822d038e02e2046ce09206e03a422d4075804a00b421980570bbe133435383da80af00942198e0908b63cfc1f6832f009100ce7b08032805b009417680c10276009417683ed005a10141778836805b009421982ed01820434016805707da0dd42dd84331c9a336413885250a3e023409c8f3f0c4101ce2028a1480af0fb43528192805b0fb4012843306b221c4447802d00e60762016c871111e0c0c20285050ed222cc3b283ed0b6e0d6481b890b09be0764125859d015a3b9406c87f9058e0bd47b2856b01a200b41bc907909fe03c402b8a3b16ba256c5c186590cae025c15a807703a2054469c862d0f2638040db84f100e9076618184051056160c145907a821b03041768025021a04ee1f3836f1431043608680c105da0094219813b06ea0fb42dd83591be2076466c851f047a0b8a0eccdf110e2235c44787c90b020c0c173413b87da04ec13f81938baa214a09dc27f10a90436176802502760f9c6e3810c827700941f682ef1ad103061768025086603040c983e715da0ba42f282f5135e2bb41c085bb1cca40dc1bc907909fe0814072805d0ada0f6c00c81770fe204ec43b885b0fc2221c0ec877e8327009406084331cca163c07082ed07da0cbc170887e818300944d7802501820f9c2d982fd20f20a8a060cdcb021a3a142c8889b0fda03440608846821b22f4219881b01be064c19786211e7e0432039c02900e50bbe21986a485db239c01284330d4a2162174c0e3137501ce1c083730b3a3b941dd82d901c601ca173c28d06a50b8e1718f3f00650b8e704813884ff19fc13f42b988060ae209cc1390b4e30f209dc13b05c31014310419d87b637d422d40f181e231620c9c193033a3d840864037806e0efa16fc0370dd10b7601b832085af00dc7ff405f806e017a03cc03700f109ce01b827285a300dc54842c5806e295a159c03714b90abe01b8324854300dc47f426d806e26fa135c037136d09a601b84bc84bf00dc3ae41dd806e077212ac037060d02b601b80ac847b00dc2724205806e419a0f3c0371a95076e01b84ee83ab00dc7ab41c5806e3d6a0d4c0371d79064601b8ebe830f00dc134408d806e02320b3c0371a99039e01b84da81a700dc2af40a7837a0e6a039c1870d3d0096039802507ce211a039c073004a0f9c21f840b117a1ec421f840b117a21fc1f88291052a36e440d88e120261404166804503021ee204ac26d0cd9010e0218d7d0d7101ce0538095004a0f9c47285770baa10fc47183f110fe1ee41468e950d8e1b1430f86990c62034c267850b11c2211c3dc887f00e609fc40d40d38f723efc82c8f9d0f1501ce16a80731f5a1e2c46f83630fd9025604a858f014e00941f38def1cca10fc42387ed1136034406087b910fe14141f8881b0c9e1b1436386990a7e187c3f6828b0b06226c04586ab11c2028411b88f700aa1e2c16381bd1b263adc727839b11be0ccc750851915660e3455b40c18b7a1fb41a586a3051e08947c986a71e7e3c3c3c586e311be05a45a4813316cd029e01283e711cd02862758ef6812b00941f38417087d024e26384cf0a59009607380248107241c16688d6804b009421f4029802e007418684b2804b0304012819107da0f3c1e88029041a14d46ac8e5a8053101c2dd83f1005201240418085002e4052014c0370dae059c05381d5038a3cfc14b824b136e184c2ba825f03b600a40d48f65115a092c1168d8705d2026c1778a6d09ce040417585a71ab2115c0f340299e7e3d9445681d5050a059c0e2822d0a2613d42e186c70d3200a429a80a1090e0bec15e801700360254069875112560bbc07681a5040a09bc31d885108de11c417182e103e217dc0498a208053133c45685211b0e0ba401482ed01360bbc53684570202079e49f83b283b71b5c16f41a98a6a14cc22c82c48323030401283ed080e06a40c8820d208e356429a419183220fb20d0c28d0f9106461e781910342071606b80d90036079a0d4c0250182059e76682c50b65030621f80c102060304429802507da101c0e281668183009421f83ed080e08dc0d480c103b628a450a835f0ebd076e43a8893055e))) (q (ReplayFast.packedGroup 6 0x46006803d0356010455e873e801b15c4007840b00160c84176400b801e00c4026804b001a00440288435086e03f400580b30ae21bdc1c581c7009e01642d98dc90cc1013e2b885b9001e00c4026804b007600f4027805110da25542e3880d096a05e43714059807600f402f89ef00b22712059c1ab001e010401e8abd082d002e0078437086a1024203873f01fa012c020800b002201440d581f501661cc438083e50e2603541848d9305823e0206ac0df008200f41778117167d02ce0d5804b0082002c00880510166257447c82c11b26010401e82ef05b21c02059c01100a202cc1a18e2b1ff502ce0088051057a1c4c06a80b306be1c8a06ac041007a293c69240b381fa00c4020803b007a1cac38e86f9123a037c2b7831480b3169c3b5400f808200f41dc8031009a012c028800f02b20dec02c80b30e761cd2059c40107ee1c6a02cc04b00a200c4007837b009a0564020803d077201640a9873501661c6a007c04b01aa069c005800f0102010401d803d00660464524813d144902ce020803b007a348405983a7027a2ca206ac1a700a200c4025800f06f2010401e83b900761c2438b873706be035459541a7808200f41dc873f08021c8a007c041007a0ee477e800f0e66100438c400f9dfa003c38140d581161b82007c00f12a206ac2c681f6801f013401e803b08b600c4006800f009e3b9c0d58e5901aa0b243a581a708720a640f989fd14be11140b642c980960a26549818483ef03f4020803d077207dc5d68b4717720e9c39f41f783ee034407e8f9b0dd907de020803d07721c9c38a872905ea022c36f41c780621d8a0d5c031101e1d8a0d3c03b007a279202cc041007a316c5e78c6500b222e206ec03d0076116c203804b0016004402883e701fa0af4040885d125e11ec08583950de637fa01fc50d01cd00c638381ab1f261c0401d86e7037a0e643b882890b0622143918f31041a411c0e386d10a260134025803f006200f404584051cc61b1c34c81f70eb60c1c2398de11a662afc1648487034e037444b8e8302b22b520fbc3171fa237920d5c7070dce00fc01e81f70ae23d4477a8291060e1c042ca81ab0e7d07de38381f7051e1d1a0fbc7710dce0a34192876b0a0e01040078701064607dc39f83df0d8a36dc820873086471c0436e86e706461d6a192c6dd0e0e1b9c020803f0ac61b4c351875b0ee21c04191c2d50e450c8639f82ef85de1c8a18ec5df12150c5e020803f09261202183c6e70eb6060438042f5808200ec344403981160a1c01c42ef859a1d6a176c041007600f437242e9870216ec2c786e285c7101447342e1942a224a16cc0df18290b4619984d4856b051c0a08bfe854326b442c4273815e40c209cc45b1e7e04e20d4ce311d3616540d4425b820a088e25f80e50446090a12cc4750f0d095e2c785af1a6e3df211dc2fd0e8502ce0598ad283c310a41e641d182ae055403341978a561102050c0a10b65038e0718abc8143074403f83ed095a028424c84af0e0a399472681bf0c8a1a7c0cb8f3f0249074625680a10932179420382d9070e1c140124197957a0426084848305b102860cb87448137161c0f0407f84760dbc050858f00fe10fc22083e7082d01fe382809b016a16cc251836f001601fc7df820d099e03f430180b50016096a050c09b06de02840df800b0096393403f40a184ae026c2d9836f0142152c05a81d1086a09647e282d320b208341574259894635c44af86f1020a1a4a0e8c25703a21c1212bc36f04b20f9c11d8417087e026c19385b302aa02d42a584ad095e128c7a98f5d1156095c72c8aa504b73794360425989d60dbc11d843b082e0c7404d8441016a16cc0aa895e84af148415041fb8b16017c2f3409b8b66128c2d0834f07ce08ec04d87050b66128c1a785a106de0f9c11d809b086a004407e81d11ede001c75d89971b963efc14c860304f603be5238a5e81370dbc0df843f01fa0dbc01d809b007a03bc18885130832105c1d081fa8477162c28685e700be41620fdc47b079a23220fac03d007e27520f0c503030207d20c3c42f179505a606f808c82a3022c4a140db89e6061c0f5405f85260a44401815101b6017c1038291053205a405b8409108d05a60b485b31e2a212c39d81d3881a211a0b4c58b03fe214c2d785b30ada121c41d884110960dfc2c48089078219cc33786810f56213c3ee84fd09ba15a428e842f131d0546730805e81b7017c1038299041a054473080da82a3009409bc0750881036e106805f1b8a37cc14882931f2e21446a285b90b6612b406d84bf02a22af46fb813705b105460a887990fb61f5c3ea818101be0f045f140db8426017c10385b300060a64084805f0b66121c1488f9710a20a1406d81ff02d2086412d87aa82d31e6473587d282a31dec3d5884f108206040b480df17a104de3878036816f009421e4087835a054202fc29100be164c42885950aea0a641428087041a1dec42a87ab108206e40c0850301be074c30e86310d2e09642d28470810f0a4402f859310a20a4c6a28299050a02dc0ff88550f56214c09b848d010e07ea05bc05f0b8a0a4c14882990b720a1425f80b680bf081c1498291053207fc142805f04760784332885110aa1eac429883701163f3a0f0c05f0b920a4c25f85b902bf0a644bc8ae505a209cc0af40b792f2) (q (ReplayFast.packedGroup 6 0x10e40a480d9000a0a640208db9093608546a182a10132010414c8db905f1010605d81b502aa1844026843902920364002829905ea010474d8d5f04f2034e1508263013303ec675404185ea00146a280bb036a0554308804d0872052406c8299077201043f980331032202c3ce828d02fe0262020c00505ea02ec0da81550c220ee42cf8299060e05241068a47036a074425280bb02aa013421c829912ce16f4293848901a603541f6804106790c1e10a82ff9a860be60a4826285eb001405d81b502aa01340a480d9053211fc26586850b9e361c74d82150962150471681df10061eac143802e84c7291c081c20d020509861468008827f04fc5118e37143e175414680090ff104fe09f81f984f208ac71841ed948e05ec23f8e9b0fe6058c400417b8542002465e8ced0b4a1fe201dca471d3a09a2004c77d0e1900160aa814902f607b405d8299000a07e4106803b04223d9c74e8e07002a004c1858009148e06341308d671dde098c76e8557006e058c42241f983da05ec002815505320bd4081859703f10bd60f6815500ca082415f887d1ece004c7778edd108d05ee14c815302f61644232901b036a26646d341ed85324082002c1550292036414c8005041a3d440f681d90f2a291c52f89f714ea17042d3885683db00140aa820d0292036414d400583da05240aa80d902060cc4067800503b20a6e5238269963e0fca0f6c1550292036414c81b103da25f4106817b1f2607e40814253972632f40688ee30ff107f614d885883f311fc6dc8a2d02c907b60a480bb053216442ce859b0b2e402c1308eef1d1e00640f68f9f041a077c0fc81d903fa047458f41f985ca26ac42988590806285a0a4c29904a6139c1ab89d1205e09a2017c1f9005e04a45468a1d02922912179ce970391094e14c825304b6361c0a3c1c9028e2792167cde30791094e12d80870532076472482cf1d2e094c2048039903600e443f425384b60f2408e8252859f0a6472487aa844f242c113882884a70a845a04227916a089c28a87a71421089e11380c30b4e32641298bfc856b12a42d942a5878e22da0bfc5c101f7339c6728b9319c6338407d817f054a0b3a09fc2b5181204fc67542ef9c6e288c2ea87f905021e4a16dc5bd0b76211a117cea10a2e08bc16cc0af03da3ad2164c54f038909be54f81191a0508be1f98949023228e20cdc19b02b608bc0cf860b04dd0ace05a857284ff413c15b42399d460caa105c4391f2101360da804c83f333ac5ff81491621068e6688149161104ce0838d631cc2162c159410f826607e43a784bf034604640878a5083f304cc1058f3f1d3604140ac80af03f1082e10580af206208e4518811513ed08e608c89f68417082c08c8b4084172cbc52241339d4208e41058e3b1b3602d403381050266259c5a0883d0ffe045406f8b3a84173a8411c820b14ed08e625f832d06a107264ed814502822b1a099c1c903f208e409988c30fca22741ca8393153a0fbc199814315bd08e60e481f911860b6411c87e5113a0fbc1ca8333189908e608581311561082e08782c883f3072402441db83b60a2c3df41db8f420a3440f41c98626072444e833b03f20f241f483ef070208e405a833312ce27bc0ed817f04161c420bfc17f19c108e619d83c907d20e040e481db13ee082c388817904f1082e0bc8ef283b7163c42581db1a86270a0fec491028625b20fcc93b01760a720e4c6b311b5032e0fe80df08020b34065417b841616cc106817b037e0bf401286a7039234f41bc41c9841a16442d7856d0b6605ec0df80591e2e07240bc8025087a07e4354841683f316442d9820d02f606fc02c8025087a16bc2b68f1703920bcc071841682f7082c10485b3090e16442d78179048e055414c81c70c220b6c6d3817b02fa06542f28f7d07e221243d588510afe197434b823883cf03540ec803083a710e401241b79516342203fc83710a614343d581d3106201fc42588471b2a079c42081b7107614247d183f10b16179c14283c106fe07e424384991d9621420fcc08b0a1a416c1b081ff06b207e4233861d04fe21420e9c2ef10a6074c7d142ef90a63714427850d05de177c42342ef908220dc4258e1d10750bb608a8c4885b715047c242d98ea604444f942c9822a2d4a113ccdb1952094461141eb891e1fe20f2cd55201607aa0ddc1bb044e3f9c0f242bd93e20bf47df426b8b3a09aa13fcdb705b509a681582610b3a3d82123cf930d460bfc73e828f20360a7205bc2130005002e00580b6837f002c0df41d1801607420ecc00b03b104ee005813a805b002c0164207801609fa012c00b004900a6005802883ef002c17c41f580160cda0e3c00b124906ae0058666834f002c25340a38016028a0c3c00b04d1054e00587048007002c0014127801619fa07ec00b0b99037600586ae81ab002c35240b380161a7a033c00b1ea50166005861480a3002c123404f801619c2026c00b1aed012e005865a8083002c2ff403d8016193201dc00b0c7900c60058618803f002c00f40118016019a007ca931d5d0036006842d139100360c38c188017002c018874900760134025800b02b200f41038350801700441d0800d001e105c00681ab03ea0044005803d00820f7407e81c70ee21c0439884f901be0dfc2718393024e2cca020c1f5001600ec01e80dd054d) (ReplayFast.packedGroup 6 0xa6a01dc02d0546054c7cb85910a960b1471d82471f422a944cf803b00b604144ea807b02ba41fc14d403b9c76366c0ac80671e0241bc01d407f9d0a00b4151803302a6012c14b84fb043e041c13e8f911549012e369851300fd00b60fd802c806f0a5c019402d805a001401b841500961a9c03440b78b7204ca04cc22f12d9024e2a382c8810f16e40d44075807a1ad2019c033053901c60ee826c809b1c2c25189fa8097001401b802d084500de01281970b6500b6002829f0b6600b47cb84ad0a56083473280a10a960014025873b1bce3df412b889d0bd20a5c01b81270552270c39640379bee00da025c02d0b661a9c0258693097e152c03a404b842616cc0018f97095a399400283b5021100b6109802d20da15242d9800301c601c4354402d80663a142c8854b0096013401682670a92376403ac52102bd00b6109820d00663a14025804d042200140168075031a142c2a5815e80eb0054047841508b5013606b85b30032275c4ea404b9d0a17a40028213041a00b41238e85148e152c2d980750a4237e420a804107ea1882016c02d026d00ce002829e801313ac19c4005853200cc0268179000a3bcc082804a800b0a64019804d18da02640048005017640c42d980930f4a1f44130882e809b00cc04c80050532013405b8009000a3a3c04340b7800a2c2c0198099000a0a64026c0530d0900ce00280bb12760a640028009016e00cc026831880670a6405b8db90cc215b48388032816f002400280bb053202dc0bc8159020a3bcc061c995105102de00286528133001405d80992062274204cc009000a02ec14c8099016e021c2f385512062090a05bc603020e012a04cc001001202dc04c8828816f002400283188133002400286611329021e194881c809b0afc0b2404b816e16ca017c0590b65002600481070065002614c80090452092c6b68009005e012c27d804d0532092c0fc87f3010e2fd414c8005017611f402981a2810f08c43fc85a7010e0944606404d82f202640044039920a23c42ec890880131eac02580050532030c026824b001236e46a28ddb10a1002612580bb0fba00240d88e050fe6326c06981050302194c01c885081a7092c3f98c9b020a3a6c0c080111aea2142061c115005d02ce4de884a812708342518972810f169c651404b8532001402584fb05160a1c04387cb09961b4c02940878126021c4c587c6812721a43e240879c721982026c24b0532096c04387f280970a1c3d54039838e16ca017c02f020a00ce0028da2805f0a64017804b049600cc043829912a62e24835800501762e8c2d380390b6605e413b8a47109608342148e051a8a2e8423b80db06f900e602988f5083e2e9a019c2990096092c14c8033045235b2019c2991a8a36e4150402f970e2e4c1278b38800b02ec14c8005005e076421b803308fa00e2025ca8500962dcc1288b3a8097093c1268b34807309e413d80dd0456003c71882ce806700bc002829900661eac172847f1b7210246c38e9b1a8a00e2019c02f000a0a64019847f1b7210246c38e9b1a8a00e43d54033806600bc1f8815502920014523804b041a214c02685b3090e127c40187ab10b213f42c185c30d8e1a646f08850809b0be4019c02f03b205540a480d9053200cc56540419c0e0aba019c005005e0a64150847f1b72102474d8d450fe6206a017c155000a0a6401781531cde00cc23281791c520a8405d88eb1d360bca019c02f036a16ca017c155029203640028299005e024c0198209036206b402081ec806700bc14c80330996173c2e8854f099a0f4c42340338066119414c8149000a055406c8033005e024c17f804c8127016421d404d854a287c0b18253051a0a1c41640418532052400280330996055406c82ef054a287c129828d050e20ba019c02f02aa0844059843a805f0a64020802f006601343428092809b00cc0178041053201340618eb306d2024a061c033005e010421c81550292036400282990912024c2dc8db90352351411380d300121fe40f580c31a2d034e3d582871005024e0aa814901b2001414c826302f50136019802f008205540a480d9000a0a6480d81ec806700bc0a480050532013423f80331c6200640818f9e80670a6423f8d870065013674b80051d360a640a34033805e001414c82a1039100be0498299009a00140208033013208ac71883bb0a9208a46b684cb017611f40aa814901b203ec72383e7010204fc7cf802f08c6034a09fc299045200cc0498041000a013421c8099045638c41dd8f4b0a92132c05d847d02aa052406c8209041a3db409f814b029b37c43fe414b8012052c0a68895154d04fe66c87f912160a9445f8515048103ee04980050532013404c822b1c620eec2658dcb1a8605240208cd90ff2024c14c804d000a02641158e310776132c05d847d0452055406c8f9f12ce00bc37a40d382c61fcc18f84bb04a6204204cc29904f100ce01980938aa2024a019c299017611f40268005045235b4265804102aa052406c83b71d3600cc6a18967005d00ce0b187f300662052017ca230f1200bc2018cd90975024e00282990872132c114804102aa052406c8e2904ee3e7c049813e809b157413c4041853201042ae8279036a010414c854f0b9e02ec0aa8611009a10e40a480d9000a034a020c1b503a202ec0aa8611009a)))) (q (q (ReplayFast.packedGroup 6 0xfc420380910816239c3dc80a111ca15dc0468535090e14142e186c70d1e21940df80d711be34bc44d408d86b20dbc173830310c901562038847080e0234039840b080e0fc42c7834b0f72024447388e30172206c73186c70c3e14fc47b80550f160b1c0de8a330779023602188e280e73cfc0398091080e17c2039c08d03b2101c04a8437024a3a8444d8239014a048c03940a582222aa204ac08d03b2110408b811b012a3a5c5094095822e04747508aae811b0764117808d1572045458c408d81220ed40ec8407011a10dc092889b047204c419f408d811a2eac08a8cf6811b0d1c0464091880e21fa046cbb1022a33f2028c2b500a1020e11480ed04ed01d60e9853280e7058419f8c5507262d52032c2e310fd007629a82f708f206bc7558b43003a35ba028c4ab03a1010e039804310aa0a4403288d70dfe1654774805100a50196021888f0742010c03988e500ca100403a882a80cb033c048806480eb010c3e48287008601cc42a82911b720e8404189070f9202540eb4073808601cc12288e500ea215203bc0ad015101ce021851301b201dc03988d705c20d7c18181a108061604021907a80e7010c28980d911ca091420380a9015a16743fc80e1054a0f940688077048a144c170807306be03c203bc90f0087175402180770ffa058c125816511ce029446c80df0a26036c50f8287011a18d433a8cdf054901de0218ac90baa010c2898a1f02c6059412588e7014a236406f81391fa21e5c101807501b2247c03b8a4101f600c203ac30907ce01d20b1c0430baa20bc747885881e32ecc0e98bba812b1a6c6da816280af077c35f404382ca010c078847f00ae205c14a884080af059402180950812033c00588090f4a3a5c02b40f185260a4440140958086206c14a88468087059404a87ab0dfe0a443db8db90f661f0c24680430f6902560b280950cca164c28784091dd6211a04ac2870496059404a88510dfe0a4446880df1112022c07887f5011a18cc30f88f71a861e3a078c21f01e23ee45634095850e092c0b28513091a060481981670d3a18dc748877b012a1f7411081750a72085c10d8e0f109e12c422a8ca5193e017c1418c930c8218240cf4175849616c442080a9108d05962ed831282c7022c27e835500aa145430e86970d71058619f8391072e2d62054c0a9014a101c1c08d6b07b6074c01284c5099a001429988528153101c06a40a5880e35ac012840707020f6c26285131ad6029457686bd14120ee435081d3000a1c840a080a8814b101c35980a501aa2162052cee1004a101c25f85131dc2074c1c08edd07ba1acc0b083db061e3da471880c7020a001405284870602058c43b81650a261acc170851b1cca055c2f287e10a761fea0b2c18f05c20ba44434163880a0d7c0f94161880e035476e883082bf05d4234896e82bb0bf405e801082971d2c6e98161083a248a0a4c141028a2b420a3cb0f027a2fea09fcf671d3a005471e81d482733d844e880f0826f0f8c1f0885e80cb1024029405d80ca017407f8010813706e404d412183660042084c21f04fa042410f8001037a070409085ad03ee05d415b4121843e133c26381090f5e0a8c05e8011099e131c15b81b30a5d042627d8107019a0a8a076c1c3003d011e19e8439068100d60828107006a04f4023406185d619f42008dba806b041401a8107008f289c08a8a42806b041c03080050f2a04dc08381e9020e00d45178e09146a253c214860313860424425403581da011c01a811514d638240558a80808f0bac08a8e09150100d608a8023006a29ac70481a50b4e2a0402389710852190c06f8120826f041c51b811515050186030806303a104ce315808b1b7504ae00d8e3082532bfc28d8b14821710dc7c8407b885201ea053c66b190608d4662407d837a0614053807d037a09f42a88f93045638c40d580d504f60a4475083ed021501f60de827d0aa23e4c1158e3103563f442a480d50aba09ec1488eb7014e13cc03e81871f5e007c094817705760ac412c8f12825306cc6e58cd911c9049e66c87211215042e6e58de3113d04260f181bd1d6e3f4413e844503663fc2053c1bd030a029a06ecbbb04623372053c1bd014e154413e40a79fa2029c7c981e311da13040de901f09f609240cc84b101ba231453e8cc902522e4206ec4fb037a407c3ac84fb03c623b426081bd203e09240cc88c509f6078c47684c1037a407c1248199096203743298a3d15122e744a5812b1a02074c68540dd89820a442e98e28807f16e401f40cd800a00b406e8079019a11041b7820d0c8a145a06ec0cd005a001421e837106250336002802d01ba361c22d8f3f000a00b406e8d87019a040c07d820d15ca09c43af84210625040e09c810b05d903ee002802481bb076403c40db80e60b8420088d881b328a443a40d782aa055c00281a70a69034e4d0841681770184031872f0b65025e2d387f880f71c44087403b8076091c3d5403b82f2164401682a30a9601fc1628153006638ec6cd8247009616847cb86a7007601a420a83a100f627545718189157901ee01982a307de3a5c1888e3b1b36144c082825d0ae61a3415981f5012e41bc523807b0f2a29d453d81e080f7327465681f1162900ee03f85b31f2e164401682a30a960b140a98e3b1b36091c01d8525017a1a344ea815d03ca) (q (ReplayFast.packedGroup 6 0x17629a801e80b304dc433405797de04f458240458396066a012c153004900e62869058805f1554049402d80660034151402980ba057200fc8e30052007c01688f30152065429b402d803e0fec446401f805200bc446840711e600b44868853046e007c1d6831b06020d7414788290b060b9c3e2402f805a24340148381111a141401788290152193c47986c70a7e0f6c184886f07f21f12017c20710a500b642980290522401a014c02910523a3c4294029849600a44868853052236e406c402990a6235420185890f8a3a543628db701be22c41bf83b1005a16fc46a888d00520b34482402d91aa242c3e284030b123a5436280df1b6e39744584029911a243473186c51b6e22c42c688d501be2234200858904960dfc01683b1058e364c24288fd0886159c014402d91aa223420088b106fe20a406f817d005e241401688fd0072243428284e3092a0ab201cc02d11fa235441480df11620dfc446840102fa00bc4828039008a053c485404582fa037c72e86770c6e36b40b4821707861fda016c829005a00e614387c4805b2354458888d0ace110c41480df06fe10040be802f120a00a42c4802d1b5a18bc31a8dd70cea238c2db808919be243418e88f2805f0b342808044805b3a7c41482190fee000446a888d11620dfc28284e3055a16342d7402988020dfc4148589099e143c178890d1d2a16dc3618dd7042e09f2006c0cd00be01a4329802d000241b402f802d00d2015c02c85b50ca60a1400281ff0186088c0178e650b66399c01484870072037c04d800d0f1901a60348059000a16d401781be80d301640168005037e02fc04a821f04fe0852031c9d109f60a5a02cc02d0002017c02c80630ca641b40614063805a017c00280631d0a399c0df829701b600bc1b180ba80c701640218829051e214a02cc02d00be092c7e8829680af033c034402d805a015c02f812280af015c2f48005004a25e202bc005037e00947048073023a03d2016c00500c6020c01680f51d42009428b402d81060164031802d00be00142f480491d4201244bc83c500ae076404f814d0205020e031802d00be001404880830bd2012475083c500ae027e09883ca8107018c00280f501623a84047862315c90166031800500b2361c07a405980c600b42d0805f000a17a404181bf001605e42d980bf076a06d402c80e3042a384c14b4083874201244bc8ea108a60fbc1e2875f0622027c07b8a7f1bf20d9c045806993161eea031c06900c606f40c24063805a017c059805f052e00b400281bf005e002c0bc85b30106018c08884168107074c072903680d3291c034828f03fe020c3e887750f3606e40ce87e0810701a4147808303fe0284140877681431e2c3dc81b9033a21fa041c02d1c6e01a42ec81e7138501a602f8a2280af06c402b40679e2212546b8402991aa23042ec88d8802b00cc00a8d9b1c761a3479f802900ce0c4c210841f13d1019e0148015020a1a9c50180670e3e40940744067802a1a9c50180691e7e180c6cd8e3b020a019c3468257068602840a5884a805300546cd8e3b020a019c79f833b00521a9c03481b68053005479f8d9b1c761a344e683130852278200acd9b000a00cc09a806907d20fbc2a385550aba153c014838901aa064412185af029200543c0812f01dd005606a8e3b1b3600140418151002a194c552850b05b900561218d5109722d0c14b82671ade00540dd8f6701dd05463328da10971052609a85f900d2151c2a785af06260fa406a83f707f620ca09ac33b026904ee5658115174904d611780ec825f04ec4a240a385b23cfc75081190145049e7db808e810714d42d98126802f02bc04780170026020c1128e30824b06043c74123819a194a079c51b183632446538cd711a603cc128815b0306080c0b541219be221d41f288b6822f1e5c484882f12061ff463587ca81e31dd43e8879b05aa1fd2050c2911d6e38ec002844504d200c451189c307fa104c3a5400785223adc71d8005088a05cc19d800704d2028407889c2800f001475b8e3b088a05cc14881171d1e194c003818b1b360fa406a8e97130e030c11b898b0a36054444141178ff6024607887ee800f16f40828eb709f602447188005040a366c71d8f91003608ac222856d058209f419d8aa5000e0fbc134892302da0cd2048c0911d35044635487c101c503ee2d98741056a048207ac97b08d903c63fb85d90ff903b60a4889e81cb1a9c69e40e18b3600042dd81c481b716cc2d782fd1b91036646a88290f8a223448280cb8302140c06540cf93121f1205cc50d00be14ca051c963026a04bc524403d807a028c6878393173d028e1ca8391174900f64e08d12803f00f411480a304ee0c34187822b003d02b608080f5158502964e880a5099e3934053c107065a368c80f40a582de274472681071f7e05744f840a1814e1f9a04ac04310a501ae552806b0609024602a858f001605540ab83851bce23ac2d982f701ca128470a408d9c123a5c2204073845e0a9a02ac40b00aa0a1403980910f960a2c20d808d0f49024602a828500e6102c1468287105e2164046c59d044a099202ac055019a0284039840b03b2101c1f8809111ce23943dc85050aee170c3638699011a14d44cf8487012a13ac82c83390a160bec4708de1103616740df8d4701ae0aaa04ac055019a) (ReplayFast.packedGroup 6 0x32c41b4017813e15945014015823226d2009caeb046a2aaa005c0150282051400580cd000a005c0888013008a2b0456780ad158606942d3801b000603544a880648037106411682750c7e192c2f085bf057201dc032401380663cfc06680170016001400a8145004e000c06a801b051e38c400980c71ece09f426384cf00ea03bc6f18098802f002c00b800300423cfc01340218016005c0018005019a055400a8141028a010c02285b302f200a4566851b1581005e4a880d500ca005600580cd00423cfc0828005002e00d40ab84fb01aa006c14789511d3638c400980c71ece023c13e84c709b2005402180fb04ae073c02387751bc60fb406e86f4802b133c263807501de00546f18d08806b008479f800b0006009e4e8825a802f008406680170006211c03b8138802f008479f800b002e009c01d81c3037a044c7b38a2502862a32013ce77006900860138c09027a2c6c75080210015011674b800a804f002c00280cd02ae05540378071083201ec02b81470b4e009c08885b30a36071c22b8045183a074c08e80ec808b040409e807d02ba08ec0d98afd008a2bc2013c057034a169c080806f0832010c08c8115023a03b40e98085027a01f45128abb004e0b44593408580de2b4c5248c1d168e027417582d11826009c099407d834a040409e8b2b05d602ac33e80df0d0d01ee08c8ea1022a028c51d407180e2308409e8d05165a3a8408c8aa080e33cfc4f0400b80160332030ce611d22000a02dc2471d0a000a01dcba702862aea01bc0af00b603a405e892713de01ec02d80e9015e27bc05e89271d2210a40ed810e806b4194718402583ce020a011c21d021a139a00ec003003a007c04a8d9b1c76008c012803b047e090c0b8855702a601c404f8036804b008c00f8095025e130426b82d7004a3e443d58837011600d40898119155d00ae14b82a103de1eaa012c01f0982048a011c01f020e029c7c884cf0245007605284e6803701f40164015800600b403e8a23002a270c08887eb003210140458b0f0036025c596401b961e08c455d40158fd6005400cc79b05021dca00ac3fd0116045455d4003805a001400c81450056006400a801b160e2bfc0d28141158a17a40828aaf0416008c07c8113023e04a458a8a1b00ba108405a8003068a2c4c58b801d0b4e29c40304019802a006c00c802b1636331c09e8c090bd2041452f8005041602d46578cff02b2146c68280250103169c42a4015802a00640158ea100430b6452f4015800a020400a801b00563a8416c802114ea1e5452c841f0b4e04040d288f50ff210e40a4805d01ae1adc09b80ab00c227b40e686d8810300540578019005616cc7508003020a041c52f814114dd005600d8ea1003200ac00a8439000a0b6409a401b9d2e006a01cc1310185006e42380190b760f546b583d71f6a151c2a7801511de131426c84cd1da2097c21d82df01da04843a540198166015421b802b003216e401984090b9200140ab82931d363a5c06d80c901ae017401c80411d9e210c3bc87d9091620c200cc0b3005607640198297003223bc134401980aa076421b8ea10012010c8368543003100260ab800503b210dc06480d7026201740428f672012002200cc157000a044435385b302f2164483686e301b63bbc00d801900263dbc22e808105a61b02059c053007600140158033016616e42e382c501ea04ac09ac6b70a362962095c005016a3a8449d80da81eb366c09a40b3816600ea033c5b300ce3dbc0958abc81cb2fcc09e8b0681b724dc28d89108057291c015802d01b60324029803b8076012c01b40c9812a007c0aa80bf086e076402a80f5099a027c6c0803301a603241ec8297201615744d840db805a00ac00f8a47019a055407a8033108e16ec77e815b01b6151c2ae854f0702402c12f826701ca0a5a066c015005900ae015802c8107104c02a84168057033400a8053067623bc4238d9b1c76212c0028a470166162c2d7813506ca15b4041820f00560fba066ca47019a211c002840902c2056a066c0cd03f9056e0ad8200819b001452386a702c60334100884682c71a9c0b183d5108d058e0ab81d902c623bc08c8847023a045451c816592ba0802022c2510089058e35381fc810700b405a895d010608040b0c6a70085020e75087ab005a02d46cd832d106e020c04581151569056e1ea80cd84aa23a2003c513000d02ce28980b2803f033400f40098012007a05cc0b9003d029e053801e814b029400f406b80d6007a00ec01d003d054e403801e80eb01d400f4025804a007a084c109003d00fe01f801e807300e400f403b8076007a025c04b003d034e069801e81af035c00f41519ffa007a026c04d003d01fe03f801e829f0af400f40c18182007a0a6ce4d003d052e580801e80f301e400f4149954a007a09bd01f003d04d628989868083010400f4131933e007a097d06f003d048e7de801e8223054c00f4103a08e007a07ed051003d03de11e801e8007000c00f40f581fa007a077d059003d0396453801e81c73b5c00f40db9cb6007a06ccf51003d033e6d9801e81873c0400f40bf9aba007a05dc4a3003d02c624e801e8153126c00f40a18932007a04fc50d003d026e285801e812b13b400f409389d6007a048c4e9003d0226257801e8107144c1bd406986de007a02fc375003d))) (q (ReplayFast.packedGroup 5 0xec0168009002640c40068003001e012c7328297006d003e006800e800b00b400b832d0026004401681070016001408580550262031420b4025802601e4005401780260094004800b097e009c00b8107000a40c47c88038802f005c0394027802600440a88082802f002c0098599002e04b2012c02500b2009400484bf00e6008e00680230005009600580130022145c01480828047004c03f800e8037042400740199596047409d4015801a00b2009c043005a004c0048033001a02dc14b4013805a003400d4009802600b44e881070326002400a800b082200bc16d826a802b004c01689d1020e038479f80150b22008a00ac0091d1e003a004c013005a274408384e7043a055c00581d9086e015409c805b0012038480582670a9e0594021814b005100260168e8f0016016c00a804300110056009802d0016016c02a843703b200144e8810709ce087400a80ff0086035c069815e802b24cc02e40139d1e000a007c31316060006021800b00f2005c00780030002021c019801504e640c419680bd0172024c1f58dd50026009a00ac0030086002c03c801d1c76005c04f85b9047e04fc3ca83e9025a004e040826e801f010c06c8b0a800f001c00784150199001e0668013000e0c4c7328002802700340018e65001e0034581400f80c20052006c00b000f3a440128033000e00347488053043e13ec13e81071f2209140a440078b66002c0078033008a23bc00980350512001a009c03d008200c41e8800f1d1e02ec1f78093002624ec0338e3e80273a447478eb71c32011474b88ef014202ec04481770206004c0728047022e0064068823316c2204a023cb39027a2aba00cc0f10fc1004e3f58a230032022c0788281002604943bb403d801e00f2022c041009e003c74882cb08290106748800f082500d605a8006801f00cc75b85a1001a3a3c0ab80350222079c0bc85b3024e002c13e8b4503b210dc02a81bd001e3a6c1d783ab11de378c0798838807b3a4420a403b83b2002a01ac0510b6500a60f3800b086e035c41d800b086a10dc01480c5000a04c2014c00b086a000c7c382c3001610d420489d100c60a8401e401b8c06000a00ac043002d004601982931d22012c0718033002e027c2dc8003001600040ec85c701d600a421b801f01fa055c0aa805d011a010400890350036200c42a80150b4e0474013401b8036039447285a702362a0a014c44100be01a407b8516804f2fe409e8b0c8037301c09e8b18802302c40548010802f005c204800a802f00cc00b80d9081a3a4402585b900f2171c00d848900a600740c880219c761c2a00dc01f019e1eac42888411006) (q (ReplayFast.packedGroup 3 0x6200ac005000e01240108002801f004c00f800500920034728800905b6039c04d8e9704420092003c00b001a000c7288005002600240168e9d1ece024c036803f10062164145800f0032076400383e8801f002414b4003802a000a006c0050026135c267800d002e003c0244017801a004c0a6400d8036001426c84cf002600340608016801b00740068002803b00740098110803b004c71d804c8037004c00f801d0016014c00d8148804b0014004802a803b0074009801f099e131c05f800a803b004c00f84cf098e0014012807512f1005e0018821099e004c00b814f03a1005e009801c801f09b40354005800a) (ReplayFast.packedGroup 2 0xb0002000c7e88013000e0044002800903b20a5c00b4007804600b2000c00d000639440048007052e004c0004007801a000c7288013000e0006008804b0001001e003800b0006004c00c81d9002a024400783d10105006600680031ca2001400480178542))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21914 : (runProg 6 (evenMask 217) (s21914,get4 s21914 0) p21914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h14 h15 h62 h64 h78 h79 h87 h92 h94 h96 h103 h106 h108 h126
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u9 := (R u15 (R u14 (R u13 Z600 13) 14) 15)
  have u5 := (R u15 (R u14 (R u13 Z601 13) 14) 15)
  have u29 := (R u15 (R u14 (R u13 Z602 13) 14) 15)
  have u45 := (R u15 (R u14 (R u13 Z603 13) 14) 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21914 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R Z5428 u29 29),(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,⟨Z1185,Z6658,Z1185,Z1185⟩,⟨(R u15 Z2419 15),(R Z7250 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3464⟩,⟨⟨(R Z276 u78 78),(R (R Z5731 u45 45) u103 103),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u14 Z1517 14),(R Z6842 u94 94),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2662,(R (R Z7517 u92 92) u108 108),Z2662,Z2662⟩,Z3756⟩,⟨⟨(R u4 Z566 4),Z5861,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1871,Z6973,Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R Z7757 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z935,(R Z6306 u92 92),Z935,Z935⟩,⟨(R u121 Z2121 121),Z7114,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3011 57),(R Z5148 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5494,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1270 121),(R Z6726 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u64 Z2462 64),(R Z7284 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3542⟩,⟨⟨(R u4 Z345 4),(R Z5774 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z6875 u108 108),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2701,Z7599,Z2701,Z2701⟩,Z3803⟩,⟨⟨(R u14 Z664 14),Z5998,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1952,Z7005,Z1952,Z1952⟩,⟨Z2892,(R Z7824 u108 108),Z2892,Z2892⟩,(R (R (R Z4546 u62 62) u103 103) u126 126)⟩,⟨⟨(R u4 Z984 4),Z6374,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2189,Z7139,Z2189,Z2189⟩,Z3052,(R Z5215 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5557 u29 29) u62 62) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6752,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z7445 u94 94),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3601⟩,⟨⟨(R u65 Z415 65),(R (R Z5800 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1762 u106 106),Z6905,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2737 117),(R (R Z7691 u92 92) u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3881⟩,⟨⟨(R u15 (R u13 Z718 13) 15),Z6090,(R u15 (R u13 Z718 13) 15),(R u15 (R u13 Z718 13) 15)⟩,⟨Z1975,Z7047,Z1975,Z1975⟩,(R u121 Z2930 121),(R (R (R Z4641 u45 45) u62 62) u126 126)⟩,⟨⟨(R u117 Z1067 117),(R (R Z6494 u92 92) u94 94),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2243,(R Z7192 u94 94),Z2243,Z2243⟩,(R u64 Z3221 64),(R (R (R Z5301 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5675,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1388 u92 92),Z6798,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2607,Z7477,Z2607,Z2607⟩,Z3692⟩,⟨⟨Z523,(R (R (R Z5830 u45 45) u62 62) u126 126),Z523,Z523⟩,⟨Z1818,Z6939,Z1818,Z1818⟩,⟨(R u53 Z2757 53),(R Z7733 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4220 u87 87)⟩,⟨⟨(R u65 Z845 65),Z6174,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2034,Z7082,Z2034,Z2034⟩,Z2946,(R (R Z4715 u62 62) u126 126)⟩,⟨⟨Z1118,Z6570,Z1118,Z1118⟩,⟨(R u14 Z2361 14),Z7221,(R u14 Z2361 14),(R u14 Z2361 14)⟩,(R u64 (R Z3289 u32 32) 64),(R (R (R Z5371 u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5462 u62 62) u103 103) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1219 96),(R Z6678 u108 108),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2430,(R Z7254 u94 94),Z2430,Z2430⟩,Z3491⟩,⟨⟨(R u15 Z289 15),(R (R (R Z5745 u62 62) u103 103) u126 126),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1571,(R Z6846 u94 94),Z1571,Z1571⟩,⟨Z2667,(R (R Z7526 u94 94) u108 108),Z2667,Z2667⟩,Z3775⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z5868 u62 62) u126 126),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u117 Z1905 117),(R Z6983 u92 92),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2822 53),(R Z7763 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4480⟩,⟨⟨Z958,Z6322,Z958,Z958⟩,⟨(R u121 Z2128 121),(R Z7119 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3015 57),(R (R Z5163 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5504 u62 62) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1279 121),Z6733,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u64 Z2471 64),(R Z7400 u92 92),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3548⟩,⟨⟨(R u4 Z352 4),(R Z5779 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1692 65),Z6886,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2706,(R Z7625 u108 108),Z2706,Z2706⟩,Z3823⟩,⟨⟨(R u14 Z669 14),Z6014,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1961,Z7019,Z1961,Z1961⟩,⟨Z2901,Z7838,Z2901,Z2901⟩,(R Z4572 u106 106)⟩,⟨⟨(R u4 Z990 4),(R Z6406 u92 92),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2207,Z7149,Z2207,Z2207⟩,Z3072,(R (R Z5232 u29 29) u87 87)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5565 u29 29) u45 45),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6761,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7450 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3647⟩,⟨⟨(R u65 Z428 65),Z5804,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1771,Z6909,Z1771,Z1771⟩,⟨(R u117 Z2742 117),(R (R Z7695 u92 92) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3885⟩,⟨⟨(R u15 Z723 15),Z6114,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1986,Z7068,Z1986,Z1986⟩,(R u121 Z2934 121),(R (R Z4668 u62 62) u126 126)⟩,⟨⟨Z1082,(R (R Z6514 u92 92) u108 108),Z1082,Z1082⟩,⟨Z2254,Z7196,Z2254,Z2254⟩,Z3257,(R (R (R Z5310 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5698,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1392 u92 92),(R Z6813 u108 108),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2611,Z7483,Z2611,Z2611⟩,Z3710⟩,⟨⟨(R Z544 u79 79),Z5838,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u4 Z1833 4),Z6943,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2780 117),(R Z7737 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z4254⟩,⟨⟨Z882,(R Z6190 u92 92),Z882,Z882⟩,⟨Z2055,Z7089,Z2055,Z2055⟩,(R u57 Z2955 57),(R (R Z4723 u62 62) u126 126)⟩,⟨⟨(R Z1126 u94 94),Z6602,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z7229,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,Z3333,Z5387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5470 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1226 96),Z6702,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2450 u79 79),Z7262,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3505⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z5751 u103 103),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u96 Z1583 96),(R Z6858 u108 108),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2680,Z7553,Z2680,Z2680⟩,Z3782⟩,⟨⟨(R u14 (R u13 Z656 13) 14),Z5954,(R u14 (R u13 Z656 13) 14),(R u14 (R u13 Z656 13) 14)⟩,⟨Z1924,(R Z6992 u94 94),Z1924,Z1924⟩,⟨(R (R Z2857 u87 87) u103 103),Z7773,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,(R (R Z4506 u62 62) u126 126)⟩,⟨⟨(R Z968 u87 87),Z6334,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2147,(R Z7126 u92 92),Z2147,Z2147⟩,(R u121 Z3029 121),(R (R Z5188 u62 62) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5530 u29 29) u62 62) u126 126),Z88,Z88⟩,⟨Z1300,Z6739,Z1300,Z1300⟩,⟨Z2476,(R Z7413 u94 94),Z2476,Z2476⟩,Z3575⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1706,Z6892,Z1706,Z1706⟩,⟨Z2713,(R Z7650 u94 94),Z2713,Z2713⟩,Z3835⟩,⟨⟨(R u15 (R u13 Z707 13) 15),Z6046,(R u15 (R u13 Z707 13) 15),(R u15 (R u13 Z707 13) 15)⟩,⟨Z1966,Z7031,Z1966,Z1966⟩,Z2908,(R (R (R Z4584 u62 62) u106 106) u126 126)⟩,⟨⟨(R u68 Z1008 68),Z6426,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2215,Z7159,Z2215,Z2215⟩,(R (R Z3102 u92 92) u108 108),(R (R Z5264 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5579 u29 29) u62 62) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1349,Z6784,Z1349,Z1349⟩,⟨Z2576,Z7457,Z2576,Z2576⟩,Z3675⟩,⟨⟨(R u14 Z459 14),(R (R Z5809 u62 62) u126 126),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1789,Z6913,Z1789,Z1789⟩,⟨(R u117 Z2747 117),(R Z7702 u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z3966 u62 62) u126 126)⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z6134,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z2000,(R Z7072 u94 94),Z2000,Z2000⟩,(R u121 Z2938 121),(R (R Z4686 u62 62) u126 126)⟩,⟨⟨Z1093,(R Z6538 u94 94),Z1093,Z1093⟩,⟨Z2323,Z7202,Z2323,Z2323⟩,(R Z3261 u128 128),(R (R Z5325 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5705 u62 62) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1418,Z6823,Z1418,Z1418⟩,⟨Z2635,Z7499,Z2635,Z2635⟩,Z3719⟩,⟨⟨(R u4 Z551 4),(R (R Z5845 u62 62) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1839,Z6956,Z1839,Z1839⟩,⟨(R u117 Z2786 117),(R (R Z7743 u94 94) u108 108),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4330 u106 106)⟩,⟨⟨Z908,Z6210,Z908,Z908⟩,⟨Z2072,(R Z7096 u92 92),Z2072,Z2072⟩,(R u121 Z2981 121),(R (R Z4732 u62 62) u126 126)⟩,⟨⟨Z1135,Z6618,Z1135,Z1135⟩,⟨Z2401,Z7236,Z2401,Z2401⟩,Z3351,Z5403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5480,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),Z6719,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2454,(R Z7278 u108 108),Z2454,Z2454⟩,Z3534⟩,⟨⟨(R u4 Z335 4),(R Z5758 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1640 96),Z6870,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2697,(R Z7586 u92 92),Z2697,Z2697⟩,Z3789⟩,⟨⟨(R u14 (R u13 Z660 13) 14),Z5981,(R u14 (R u13 Z660 13) 14),(R u14 (R u13 Z660 13) 14)⟩,⟨Z1939,(R Z6997 u94 94),Z1939,Z1939⟩,⟨Z2878,Z7797,Z2878,Z2878⟩,(R (R Z4524 u45 45) u103 103)⟩,⟨⟨(R u4 Z976 4),Z6351,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2157,(R Z7133 u94 94),Z2157,Z2157⟩,(R u121 Z3039 121),(R (R Z5194 u29 29) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5544 u29 29) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1313,Z6744,Z1313,Z1313⟩,⟨Z2495,(R (R Z7434 u92 92) u94 94),Z2495,Z2495⟩,Z3583⟩,⟨⟨(R u68 Z373 68),(R Z5789 u45 45),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1729,Z6897,Z1729,Z1729⟩,⟨Z2717,Z7683,Z2717,Z2717⟩,Z3866⟩,⟨⟨(R u15 Z712 15),Z6074,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1971,(R Z7043 u94 94),Z1971,Z1971⟩,(R u57 Z2918 57),Z4609⟩,⟨⟨(R u53 Z1027 53),Z6470,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2237 u108 108),(R Z7164 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u121 (R u117 Z3142 117) 121),(R (R (R (R Z5290 u45 45) u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5586 u29 29) u62 62) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1366,Z6790,Z1366,Z1366⟩,⟨Z2598,Z7465,Z2598,Z2598⟩,Z3683⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5816 u62 62) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1814 u103 103),(R Z6935 u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2751 117),(R (R Z7724 u92 92) u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4179⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6154,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2030,(R Z7077 u108 108),Z2030,Z2030⟩,(R u121 Z2942 121),(R (R Z4702 u62 62) u126 126)⟩,⟨⟨Z1101,(R Z6554 u94 94),Z1101,Z1101⟩,⟨(R Z2346 u77 77),(R Z7216 u92 92),(R Z2346 u77 77),(R Z2346 u77 77)⟩,(R u64 Z3272 64),(R (R Z5332 u29 29) u45 45)⟩⟩,⟨⟨⟨(R Z251 u5 5),(R Z5722 u103 103),(R Z251 u5 5),(R Z251 u5 5)⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z6829 u92 92) u94 94),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2649,Z7510,Z2649,Z2649⟩,Z3725⟩,⟨⟨(R u4 Z560 4),Z5854,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1857 68),Z6964,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),(R Z7751 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4356⟩,⟨⟨Z915,Z6224,Z915,Z915⟩,⟨(R Z2079 u103 103),(R Z7108 u94 94),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u57 Z3001 57),(R (R Z5107 u29 29) u45 45)⟩,⟨⟨Z1153,Z6638,Z1153,Z1153⟩,⟨Z2409,(R Z7244 u92 92),Z2409,Z2409⟩,Z3357,(R (R Z5415 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5429 u29 29) u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1186,Z6662,Z1186,Z1186⟩,⟨(R u15 Z2420 15),(R Z7251 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3465⟩,⟨⟨(R Z279 u78 78),(R (R (R Z5736 u62 62) u103 103) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R (R Z1522 u29 29) u32 32) u62 62),(R (R Z6843 u94 94) u108 108),(R (R (R Z1522 u29 29) u32 32) u62 62),(R (R (R Z1522 u29 29) u32 32) u62 62)⟩,⟨Z2663,(R Z7518 u92 92),Z2663,Z2663⟩,Z3761⟩,⟨⟨(R u68 Z574 68),(R (R Z5862 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u53 Z1874 53),Z6978,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),(R (R Z7759 u94 94) u108 108),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4392 u29 29) u45 45)⟩,⟨⟨Z938,(R Z6310 u94 94),Z938,Z938⟩,⟨(R u121 Z2123 121),Z7115,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3012 57),(R Z5154 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5496,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1271 121),Z6727,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u64 Z2464 64),(R Z7285 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3543⟩,⟨⟨(R u4 Z346 4),(R Z5775 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z6876 u108 108),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2703,(R Z7600 u108 108),Z2703,Z2703⟩,Z3805⟩,⟨⟨(R u14 Z665 14),Z6002,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1954,Z7006,Z1954,Z1954⟩,⟨Z2895,(R Z7825 u108 108),Z2895,Z2895⟩,(R (R (R Z4548 u62 62) u103 103) u126 126)⟩,⟨⟨(R u4 Z986 4),(R Z6382 u108 108),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2194,(R Z7140 u108 108),Z2194,Z2194⟩,(R u64 Z3069 64),(R Z5219 u87 87)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5560 u29 29) u45 45),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6754 u94 94),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7447 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3613⟩,⟨⟨(R u65 Z421 65),Z5801,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1763 u106 106),(R Z6906 u92 92),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2738 117),(R (R (R Z7692 u92 92) u94 94) u108 108),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3882⟩,⟨⟨(R u15 (R u13 Z719 13) 15),Z6094,(R u15 (R u13 Z719 13) 15),(R u15 (R u13 Z719 13) 15)⟩,⟨Z1976,(R Z7048 u108 108),Z1976,Z1976⟩,(R u121 Z2931 121),(R (R (R Z4642 u45 45) u62 62) u126 126)⟩,⟨⟨(R u117 Z1069 117),(R Z6498 u92 92),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2245,Z7193,Z2245,Z2245⟩,Z3237,(R (R (R Z5305 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5678 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1389 u92 92),Z6803,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2608,(R Z7479 u108 108),Z2608,Z2608⟩,Z3696⟩,⟨⟨Z529,(R (R (R Z5833 u45 45) u62 62) u126 126),Z529,Z529⟩,⟨(R u4 Z1825 4),Z6940,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),(R Z7734 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R (R Z4245 u62 62) u87 87) u126 126)⟩,⟨⟨(R u65 Z849 65),Z6178,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2035,Z7083,Z2035,Z2035⟩,(R u57 Z2948 57),(R (R Z4716 u62 62) u126 126)⟩,⟨⟨(R Z1123 u94 94),Z6578,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u14 Z2363 14),(R Z7222 u108 108),(R u14 Z2363 14),(R u14 Z2363 14)⟩,(R u64 (R (R Z3290 u32 32) u62 62) 64),(R Z5373 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5464 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1222 96),(R Z6682 u108 108),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2433,Z7259,Z2433,Z2433⟩,Z3493⟩,⟨⟨(R u15 Z301 15),(R Z5746 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u15 Z1572 15),Z6852,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2668,(R Z7527 u94 94),Z2668,Z2668⟩,Z3776⟩,⟨⟨(R u14 (R u13 Z653 13) 14),(R (R Z5869 u62 62) u126 126),(R u14 (R u13 Z653 13) 14),(R u14 (R u13 Z653 13) 14)⟩,⟨(R u117 Z1907 117),(R Z6986 u92 92),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2833 117),(R Z7764 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4491⟩,⟨⟨(R Z964 u87 87),Z6326,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z2131 u106 106),(R Z7122 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z3026 121),(R (R (R Z5170 u45 45) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5506 u62 62) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1280 121),Z6736,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2472,(R Z7401 u94 94),Z2472,Z2472⟩,Z3550⟩,⟨⟨(R u4 Z353 4),(R Z5780 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u65 Z1694 65),Z6888,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2707,(R (R Z7633 u92 92) u94 94),Z2707,Z2707⟩,Z3829⟩,⟨⟨(R u14 Z670 14),Z6022,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1962,Z7024,Z1962,Z1962⟩,⟨Z2904,Z7840,Z2904,Z2904⟩,(R Z4576 u106 106)⟩,⟨⟨(R u68 Z999 68),Z6414,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2210,Z7154,Z2210,Z2210⟩,(R (R Z3099 u108 108) u128 128),(R (R (R (R Z5233 u29 29) u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5570 u29 29) u62 62) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1341,Z6781,Z1341,Z1341⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7451 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3652⟩,⟨⟨(R Z436 u77 77),(R (R Z5805 u62 62) u126 126),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1776,Z6910,Z1776,Z1776⟩,⟨(R u117 Z2743 117),(R Z7699 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3889⟩,⟨⟨(R u15 Z724 15),Z6122,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1990,Z7069,Z1990,Z1990⟩,(R u121 Z2935 121),Z4679⟩,⟨⟨Z1087,(R Z6518 u92 92),Z1087,Z1087⟩,⟨Z2264,(R Z7197 u108 108),Z2264,Z2264⟩,(R Z3258 u128 128),(R (R (R Z5312 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5699,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1396,(R Z6819 u94 94),Z1396,Z1396⟩,⟨Z2613,(R Z7491 u94 94),Z2613,Z2613⟩,Z3712⟩,⟨⟨(R Z545 u79 79),Z5839,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u4 Z1836 4),Z6946,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2782 117),(R Z7738 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R Z4306 u62 62) u126 126)⟩,⟨⟨Z885,Z6198,Z885,Z885⟩,⟨Z2056,(R Z7090 u108 108),Z2056,Z2056⟩,(R u57 Z2956 57),(R (R Z4724 u62 62) u126 126)⟩,⟨⟨(R Z1127 u94 94),Z6606,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2398 u78 78) u126 126),Z7232,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3337,(R (R Z5388 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5471 u62 62) u106 106) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1228 96),Z6713,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7269,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3527⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z5752 u62 62) u103 103) u126 126),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u96 Z1586 96),Z6860,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2693,Z7576,Z2693,Z2693⟩,Z3784⟩,⟨⟨(R u14 (R u13 Z657 13) 14),Z5958,(R u14 (R u13 Z657 13) 14),(R u14 (R u13 Z657 13) 14)⟩,⟨Z1925,(R Z6994 u94 94),Z1925,Z1925⟩,⟨Z2859,(R Z7787 u108 108),Z2859,Z2859⟩,(R (R Z4508 u62 62) u126 126)⟩,⟨⟨(R Z969 u87 87),Z6336,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2149,(R Z7128 u94 94),Z2149,Z2149⟩,(R u121 Z3036 121),(R (R Z5190 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5533 u29 29) u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1302,Z6740,Z1302,Z1302⟩,⟨Z2482,(R Z7418 u108 108),Z2482,Z2482⟩,Z3577⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1712,Z6893,Z1712,Z1712⟩,⟨Z2714,(R Z7662 u108 108),Z2714,Z2714⟩,Z3837⟩,⟨⟨(R u15 (R u13 Z708 13) 15),Z6050,(R u15 (R u13 Z708 13) 15),(R u15 (R u13 Z708 13) 15)⟩,⟨Z1968,Z7038,Z1968,Z1968⟩,(R Z2909 u128 128),(R Z4592 u45 45)⟩,⟨⟨(R u68 Z1012 68),(R Z6430 u108 108),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2228,Z7160,Z2228,Z2228⟩,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R (R Z5266 u62 62) u87 87) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5582 u29 29) u62 62) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1358,Z6787,Z1358,Z1358⟩,⟨Z2581,Z7458,Z2581,Z2581⟩,Z3677⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5811,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1799,Z6914,Z1799,Z1799⟩,⟨(R u117 Z2748 117),(R Z7703 u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4143⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z6136,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z2001,Z7073,Z2001,Z2001⟩,(R u121 Z2939 121),(R (R Z4688 u62 62) u126 126)⟩,⟨⟨Z1098,(R Z6539 u94 94),Z1098,Z1098⟩,⟨Z2342,(R Z7204 u92 92),Z2342,Z2342⟩,Z3263,(R (R Z5329 u29 29) u103 103)⟩⟩,⟨⟨⟨(R Z225 u77 77),Z5706,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R Z1419 u32 32),Z6825,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2639,(R Z7501 u92 92),Z2639,Z2639⟩,Z3721⟩,⟨⟨(R u4 Z554 4),(R (R Z5848 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1848 68),(R Z6960 u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),(R Z7745 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4332 u106 106)⟩,⟨⟨Z911,(R Z6214 u108 108),Z911,Z911⟩,⟨Z2073,Z7098,Z2073,Z2073⟩,(R (R Z2998 u106 106) u126 126),(R (R (R Z5071 u62 62) u87 87) u126 126)⟩,⟨⟨Z1137,Z6622,Z1137,Z1137⟩,⟨Z2406,(R (R Z7238 u92 92) u94 94),Z2406,Z2406⟩,Z3352,Z5404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5486 u45 45) u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1250 57),(R Z6721 u94 94),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u64 Z2457 64),Z7279,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3538⟩,⟨⟨(R u4 Z339 4),(R (R (R (R Z5766 u45 45) u62 62) u106 106) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6871,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2698,(R Z7588 u94 94),Z2698,Z2698⟩,Z3791⟩,⟨⟨(R u14 (R u13 Z661 13) 14),Z5982,(R u14 (R u13 Z661 13) 14),(R u14 (R u13 Z661 13) 14)⟩,⟨Z1942,(R Z6998 u94 94),Z1942,Z1942⟩,⟨(R u64 Z2879 64),Z7799,(R u64 Z2879 64),(R u64 Z2879 64)⟩,(R Z4528 u103 103)⟩,⟨⟨(R u4 Z978 4),(R Z6358 u92 92),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2159,(R Z7134 u94 94),Z2159,Z2159⟩,(R u121 Z3040 121),(R (R (R Z5206 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R (R Z5549 u29 29) u62 62) u106 106) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1314,Z6745,Z1314,Z1314⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z7439 u92 92) u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3585⟩,⟨⟨(R u68 Z377 68),(R Z5793 u45 45),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1744,Z6898,Z1744,Z1744⟩,⟨Z2718,Z7685,Z2718,Z2718⟩,Z3868⟩,⟨⟨(R u15 Z714 15),Z6078,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1972,Z7044,Z1972,Z1972⟩,(R u57 Z2924 57),(R (R Z4613 u62 62) u126 126)⟩,⟨⟨(R u117 Z1056 117),(R Z6474 u108 108),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2238 u108 108),Z7167,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u121 (R u117 Z3148 117) 121),(R Z5294 u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5661 u62 62) u103 103) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1367,Z6793,Z1367,Z1367⟩,⟨Z2599,Z7471,Z2599,Z2599⟩,Z3684⟩,⟨⟨Z493,(R (R (R Z5821 u45 45) u62 62) u126 126),Z493,Z493⟩,⟨Z1815,(R Z6936 u94 94),Z1815,Z1815⟩,⟨(R u117 Z2752 117),(R (R Z7725 u92 92) u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R u1 Z814 1),Z6157,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2031,Z7078,Z2031,Z2031⟩,(R u121 Z2943 121),(R (R Z4704 u62 62) u126 126)⟩,⟨⟨Z1105,(R Z6556 u94 94),Z1105,Z1105⟩,⟨(R Z2347 u77 77),(R Z7217 u94 94),(R Z2347 u77 77),(R Z2347 u77 77)⟩,(R u64 Z3281 64),(R Z5333 u29 29)⟩⟩,⟨⟨⟨Z258,(R (R (R Z5723 u62 62) u103 103) u126 126),Z258,Z258⟩,⟨(R (R Z1497 u77 77) u94 94),(R (R Z6834 u92 92) u108 108),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨Z2658,(R (R Z7512 u92 92) u94 94),Z2658,Z2658⟩,Z3727⟩,⟨⟨(R u4 Z561 4),(R (R Z5855 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1860 68),Z6965,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),(R (R Z7754 u94 94) u108 108),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4358⟩,⟨⟨Z916,Z6226,Z916,Z916⟩,⟨(R Z2081 u103 103),Z7109,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u57 Z3002 57),(R (R (R Z5113 u29 29) u62 62) u126 126)⟩,⟨⟨Z1154,Z6642,Z1154,Z1154⟩,⟨(R u15 Z2410 15),(R Z7245 u92 92),(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3359,Z5416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1207 u32 32),Z6666,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u15 Z2421 15),(R (R Z7252 u94 94) u108 108),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3467⟩,⟨⟨(R Z280 u78 78),(R Z5737 u103 103),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1553,(R Z6844 u94 94),Z1553,Z1553⟩,⟨Z2665,(R Z7522 u94 94),Z2665,Z2665⟩,Z3762⟩,⟨⟨(R u68 Z577 68),(R (R Z5864 u62 62) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u53 Z1883 53),Z6979,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2820 53),(R (R Z7760 u94 94) u108 108),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R (R Z4414 u29 29) u62 62) u126 126)⟩,⟨⟨Z941,(R Z6312 u94 94),Z941,Z941⟩,⟨(R u121 Z2125 121),Z7116,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57),(R (R (R Z5155 u62 62) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5497 u62 62) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1274 121),Z6728,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u64 Z2466 64),Z7287,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3546⟩,⟨⟨(R u4 Z347 4),(R Z5776 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u1 Z1663 1),Z6878,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2704,Z7603,Z2704,Z2704⟩,Z3806⟩,⟨⟨(R u14 Z666 14),Z6006,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1957,Z7009,Z1957,Z1957⟩,⟨Z2897,(R Z7833 u108 108),Z2897,Z2897⟩,(R Z4554 u106 106)⟩,⟨⟨(R u4 Z987 4),Z6386,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2196,Z7141,Z2196,Z2196⟩,(R u64 Z3070 64),(R (R (R Z5220 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5563 u29 29) u45 45),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1338 u92 92),Z6755,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7448 u94 94) u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3620⟩,⟨⟨(R u65 Z422 65),Z5802,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1764 u106 106),(R Z6907 u94 94),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2740 117),(R (R Z7693 u92 92) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3883⟩,⟨⟨(R u15 (R u13 Z720 13) 15),Z6102,(R u15 (R u13 Z720 13) 15),(R u15 (R u13 Z720 13) 15)⟩,⟨Z1982,Z7049,Z1982,Z1982⟩,(R u121 Z2932 121),(R (R (R Z4644 u45 45) u62 62) u126 126)⟩,⟨⟨(R Z1070 u87 87),(R Z6502 u92 92),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2248,Z7194,Z2248,Z2248⟩,Z3255,(R (R (R Z5308 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5685 u45 45) u62 62) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1390 u92 92),(R Z6808 u94 94),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2609,(R Z7480 u108 108),Z2609,Z2609⟩,Z3707⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5835 u45 45) u62 62) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u4 Z1827 4),(R Z6941 u108 108),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),(R Z7735 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R (R Z4246 u62 62) u87 87) u126 126)⟩,⟨⟨(R u65 Z851 65),Z6182,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2038,(R Z7085 u94 94),Z2038,Z2038⟩,(R u57 Z2949 57),(R (R Z4721 u62 62) u126 126)⟩,⟨⟨(R Z1124 u94 94),(R Z6582 u108 108),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u14 Z2366 14),Z7224,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3317,(R Z5379 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5467 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1223 96),Z6690,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2439,(R Z7260 u108 108),Z2439,Z2439⟩,Z3498⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z5748 u62 62) u103 103) u126 126),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u15 Z1573 15),Z6853,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2671,(R Z7528 u94 94),Z2671,Z2671⟩,Z3778⟩,⟨⟨(R u14 (R u13 Z654 13) 14),(R (R Z5871 u62 62) u126 126),(R u14 (R u13 Z654 13) 14),(R u14 (R u13 Z654 13) 14)⟩,⟨(R u117 Z1914 117),(R Z6988 u92 92),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2834 117),(R Z7771 u108 108),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4499⟩,⟨⟨(R Z966 u87 87),(R Z6330 u108 108),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2138,(R (R Z7123 u92 92) u108 108),Z2138,Z2138⟩,(R u121 Z3027 121),(R (R Z5176 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5507,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1288,(R Z6737 u92 92),Z1288,Z1288⟩,⟨(R u64 Z2473 64),Z7409,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3566⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u65 Z1698 65),Z6889,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2709,(R Z7646 u94 94),Z2709,Z2709⟩,Z3830⟩,⟨⟨(R u14 Z671 14),Z6034,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1963,(R Z7028 u108 108),Z1963,Z1963⟩,⟨(R Z2906 u128 128),(R Z7843 u108 108),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R (R (R Z4581 u62 62) u106 106) u126 126)⟩,⟨⟨(R u68 Z1002 68),Z6418,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2212,Z7155,Z2212,Z2212⟩,(R (R Z3100 u92 92) u128 128),(R (R Z5234 u29 29) u87 87)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5571 u29 29),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1346,(R Z6782 u92 92),Z1346,Z1346⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7453,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩,⟨⟨Z440,Z5807,Z440,Z440⟩,⟨Z1782,Z6911,Z1782,Z1782⟩,⟨(R u117 Z2744 117),(R (R Z7700 u92 92) u108 108),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3890⟩,⟨⟨(R u15 Z725 15),(R Z6126 u92 92),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1995,Z7070,Z1995,Z1995⟩,(R u121 Z2936 121),Z4680⟩,⟨⟨Z1088,(R Z6526 u92 92),Z1088,Z1088⟩,⟨Z2267,Z7198,Z2267,Z2267⟩,(R Z3259 u128 128),(R Z5317 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5702,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1398,Z6820,Z1398,Z1398⟩,⟨Z2623,Z7493,Z2623,Z2623⟩,Z3716⟩,⟨⟨Z546,(R (R Z5841 u62 62) u126 126),Z546,Z546⟩,⟨(R u4 Z1837 4),(R Z6949 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2783 117),(R Z7739 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R (R Z4308 u62 62) u126 126)⟩,⟨⟨Z887,Z6202,Z887,Z887⟩,⟨Z2068,Z7091,Z2068,Z2068⟩,(R u121 Z2974 121),(R (R Z4729 u62 62) u126 126)⟩,⟨⟨(R Z1128 u94 94),(R Z6610 u108 108),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7234,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3339,(R (R (R Z5395 u45 45) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5478,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1231 u87 87),Z6716,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7274,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3530⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z5755 u106 106),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1592,Z6865,Z1592,Z1592⟩,⟨Z2694,(R (R Z7578 u92 92) u94 94),Z2694,Z2694⟩,Z3786⟩,⟨⟨(R u14 (R u13 Z658 13) 14),Z5962,(R u14 (R u13 Z658 13) 14),(R u14 (R u13 Z658 13) 14)⟩,⟨Z1935,(R Z6995 u94 94),Z1935,Z1935⟩,⟨(R u64 Z2876 64),(R Z7788 u108 108),(R u64 Z2876 64),(R u64 Z2876 64)⟩,(R (R Z4516 u103 103) u106 106)⟩,⟨⟨Z970,Z6342,Z970,Z970⟩,⟨Z2151,(R Z7131 u94 94),Z2151,Z2151⟩,(R u121 Z3037 121),Z5191⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5539 u29 29) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1305,Z6742,Z1305,Z1305⟩,⟨Z2484,Z7428,Z2484,Z2484⟩,Z3578⟩,⟨⟨(R u68 Z371 68),(R Z5787 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1723,Z6895,Z1723,Z1723⟩,⟨Z2715,Z7674,Z2715,Z2715⟩,Z3854⟩,⟨⟨(R u15 (R u13 Z709 13) 15),Z6054,(R u15 (R u13 Z709 13) 15),(R u15 (R u13 Z709 13) 15)⟩,⟨Z1969,Z7040,Z1969,Z1969⟩,(R Z2910 u128 128),Z4596⟩,⟨⟨(R u68 Z1015 68),Z6442,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2233,Z7161,Z2233,Z2233⟩,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R (R Z5275 u62 62) u87 87) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5584 u29 29) u62 62) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1363,(R Z6788 u108 108),Z1363,Z1363⟩,⟨Z2582,(R Z7463 u108 108),Z2582,Z2582⟩,Z3680⟩,⟨⟨(R Z490 u106 106),(R (R Z5812 u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1805,Z6933,Z1805,Z1805⟩,⟨(R u117 Z2749 117),(R Z7706 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4167⟩,⟨⟨(R u96 Z803 96),Z6138,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2002,Z7074,Z2002,Z2002⟩,(R u121 Z2940 121),Z4696⟩,⟨⟨Z1099,(R Z6542 u94 94),Z1099,Z1099⟩,⟨(R Z2344 u77 77),(R Z7205 u94 94),(R Z2344 u77 77),(R Z2344 u77 77)⟩,(R u64 Z3269 64),(R (R Z5330 u29 29) u106 106)⟩⟩,⟨⟨⟨Z228,(R (R Z5707 u62 62) u126 126),Z228,Z228⟩,⟨(R Z1420 u32 32),Z6826,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2645,(R Z7502 u94 94),Z2645,Z2645⟩,Z3722⟩,⟨⟨(R u4 Z555 4),(R (R Z5850 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1851 68),(R Z6961 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R (R Z7749 u94 94) u108 108),Z2806,Z2806⟩,Z4334⟩,⟨⟨Z913,Z6218,Z913,Z913⟩,⟨Z2076,(R Z7102 u108 108),Z2076,Z2076⟩,Z2999,(R (R Z5086 u62 62) u126 126)⟩,⟨⟨Z1151,Z6630,Z1151,Z1151⟩,⟨Z2407,(R Z7239 u92 92),Z2407,Z2407⟩,Z3353,(R (R Z5410 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5492 u62 62) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1265 121),Z6722,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2459,Z7280,Z2459,Z2459⟩,Z3539⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z6872,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2699,(R Z7591 u94 94),Z2699,Z2699⟩,Z3792⟩,⟨⟨(R u14 (R u13 Z662 13) 14),(R Z5986 u92 92),(R u14 (R u13 Z662 13) 14),(R u14 (R u13 Z662 13) 14)⟩,⟨Z1945,Z7003,Z1945,Z1945⟩,⟨Z2882,Z7804,Z2882,Z2882⟩,(R Z4540 u103 103)⟩,⟨⟨(R u4 Z980 4),(R Z6362 u94 94),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2160,(R Z7135 u94 94),Z2160,Z2160⟩,(R u121 Z3041 121),(R Z5213 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5552 u29 29),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1322,Z6746,Z1322,Z1322⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7441 u92 92),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3586⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5794 u45 45) u62 62) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1760 u106 106),Z6902,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2735 53),(R (R Z7688 u92 92) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3875⟩,⟨⟨(R u15 (R u13 Z716 13) 15),(R Z6082 u108 108),(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,⟨Z1973,Z7045,Z1973,Z1973⟩,(R u57 Z2928 57),(R (R Z4614 u62 62) u126 126)⟩,⟨⟨(R u117 Z1058 117),Z6478,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2239 u108 108),Z7190,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u121 (R u117 Z3149 117) 121),(R (R (R Z5296 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5663 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1384,Z6794,Z1384,Z1384⟩,⟨Z2601,(R Z7474 u108 108),Z2601,Z2601⟩,Z3686⟩,⟨⟨(R u15 Z499 15),(R Z5822 u45 45),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1816 u103 103),Z6937,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2754 53),(R Z7727 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z4184 u62 62) u126 126)⟩,⟨⟨(R u65 Z840 65),Z6158,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2032,Z7079,Z2032,Z2032⟩,(R u121 Z2944 121),(R (R Z4713 u62 62) u126 126)⟩,⟨⟨Z1108,(R Z6558 u94 94),Z1108,Z1108⟩,⟨Z2348,Z7218,Z2348,Z2348⟩,(R u64 (R (R Z3286 u32 32) u62 62) 64),(R (R (R Z5338 u29 29) u62 62) u126 126)⟩⟩,⟨⟨⟨Z264,(R (R Z5725 u45 45) u103 103),Z264,Z264⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z6837 u92 92),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2660,(R Z7513 u92 92),Z2660,Z2660⟩,Z3729⟩,⟨⟨(R u4 Z563 4),(R (R Z5858 u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1863 68),Z6968,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),(R Z7755 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4361 u62 62) u126 126)⟩,⟨⟨Z917,Z6298,Z917,Z917⟩,⟨Z2082,Z7112,Z2082,Z2082⟩,(R u57 Z3003 57),(R (R Z5136 u62 62) u126 126)⟩,⟨⟨Z1155,Z6646,Z1155,Z1155⟩,⟨(R u15 Z2411 15),(R Z7246 u92 92),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3373,(R (R Z5417 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5452 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1208 u32 32),(R Z6674 u108 108),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2428,(R Z7253 u94 94),Z2428,Z2428⟩,Z3489⟩,⟨⟨Z281,(R (R (R Z5741 u62 62) u103 103) u126 126),Z281,Z281⟩,⟨(R u15 Z1570 15),(R Z6845 u94 94),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2666,(R Z7525 u94 94),Z2666,Z2666⟩,Z3763⟩,⟨⟨(R u68 Z583 68),(R (R Z5866 u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u117 Z1903 117),(R (R Z6982 u92 92) u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),(R (R Z7761 u94 94) u108 108),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R (R Z4416 u29 29) u62 62) u126 126)⟩,⟨⟨Z952,Z6318,Z952,Z952⟩,⟨(R u121 Z2126 121),(R (R Z7118 u92 92) u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3014 57),Z5162⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5500,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1276 121),Z6731,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u64 Z2470 64),Z7290,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3547⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u65 Z1689 65),Z6884,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2705,Z7619,Z2705,Z2705⟩,Z3809⟩,⟨⟨(R u14 Z668 14),(R Z6010 u108 108),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1959,Z7013,Z1959,Z1959⟩,⟨Z2898,(R Z7834 u108 108),Z2898,Z2898⟩,(R Z4556 u106 106)⟩,⟨⟨(R u4 Z989 4),Z6394,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2198,Z7142,Z2198,Z2198⟩,(R u64 Z3071 64),(R (R Z5231 u29 29) u87 87)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R (R Z5564 u29 29) u45 45) u62 62) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1339 u94 94),(R Z6759 u108 108),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7449 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3642⟩,⟨⟨(R u65 Z427 65),Z5803,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1765,Z6908,Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R (R Z7694 u92 92) u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3884⟩,⟨⟨(R u15 (R u13 Z721 13) 15),Z6110,(R u15 (R u13 Z721 13) 15),(R u15 (R u13 Z721 13) 15)⟩,⟨Z1984,Z7050,Z1984,Z1984⟩,(R u121 Z2933 121),(R (R Z4666 u62 62) u126 126)⟩,⟨⟨Z1076,(R Z6510 u92 92),Z1076,Z1076⟩,⟨Z2253,Z7195,Z2253,Z2253⟩,Z3256,(R Z5309 u87 87)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5691 u62 62) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1391 u92 92),Z6809,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2610,(R Z7481 u108 108),Z2610,Z2610⟩,Z3708⟩,⟨⟨(R Z541 u79 79),(R (R (R Z5837 u45 45) u62 62) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u4 Z1831 4),Z6942,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),(R (R Z7736 u94 94) u108 108),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R (R Z4248 u62 62) u87 87) u126 126)⟩,⟨⟨Z864,Z6186,Z864,Z864⟩,⟨Z2052,Z7086,Z2052,Z2052⟩,(R u57 Z2954 57),(R (R Z4722 u62 62) u126 126)⟩,⟨⟨Z1125,Z6594,Z1125,Z1125⟩,⟨Z2376,(R Z7228 u94 94),Z2376,Z2376⟩,Z3331,(R (R (R Z5380 u62 62) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5468 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1224,Z6694,Z1224,Z1224⟩,⟨(R (R Z2449 u79 79) u103 103),Z7261,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3503⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z5750 u62 62) u103 103) u126 126),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1580 96),Z6856,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2677,(R Z7541 u108 108),Z2677,Z2677⟩,Z3780⟩,⟨⟨(R u14 (R u13 Z655 13) 14),(R (R Z5872 u62 62) u126 126),(R u14 (R u13 Z655 13) 14),(R u14 (R u13 Z655 13) 14)⟩,⟨(R u117 Z1917 117),(R Z6989 u92 92),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2843 117),Z7772,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4505 u62 62) u126 126)⟩,⟨⟨Z967,(R Z6331 u108 108),Z967,Z967⟩,⟨Z2145,(R Z7124 u92 92),Z2145,Z2145⟩,(R u121 Z3028 121),(R (R Z5185 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5508 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1299,(R Z6738 u94 94),Z1299,Z1299⟩,⟨(R u64 Z2474 64),(R Z7412 u92 92),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3574⟩,⟨⟨(R u68 Z365 68),(R Z5783 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u65 Z1700 65),(R Z6891 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2710,(R Z7649 u94 94),Z2710,Z2710⟩,Z3832⟩,⟨⟨(R u15 (R u13 Z706 13) 15),Z6042,(R u15 (R u13 Z706 13) 15),(R u15 (R u13 Z706 13) 15)⟩,⟨Z1965,(R Z7029 u108 108),Z1965,Z1965⟩,⟨(R Z2907 u128 128),(R Z7846 u108 108),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R (R (R Z4582 u62 62) u106 106) u126 126)⟩,⟨⟨(R u68 Z1006 68),Z6422,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2214,(R Z7158 u108 108),Z2214,Z2214⟩,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z5256 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5575 u29 29) u62 62) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1347,(R Z6783 u94 94),Z1347,Z1347⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7456 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3674⟩,⟨⟨(R u14 Z453 14),Z5808,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1787,(R Z6912 u108 108),Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R Z7701 u92 92),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3892⟩,⟨⟨(R u15 Z730 15),(R Z6130 u94 94),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1998,(R Z7071 u92 92),Z1998,Z1998⟩,(R u121 Z2937 121),(R (R Z4685 u62 62) u126 126)⟩,⟨⟨Z1090,(R Z6534 u94 94),Z1090,Z1090⟩,⟨Z2322,Z7199,Z2322,Z2322⟩,(R Z3260 u128 128),Z5324⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5703 u62 62) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1415 u32 32),Z6821,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2634,Z7494,Z2634,Z2634⟩,Z3718⟩,⟨⟨(R u4 Z548 4),Z5843,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1838 4),Z6953,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),(R Z7742 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4328 u103 103)⟩,⟨⟨Z901,Z6206,Z901,Z901⟩,⟨Z2070,Z7093,Z2070,Z2070⟩,(R u121 Z2976 121),(R (R Z4730 u62 62) u126 126)⟩,⟨⟨Z1134,Z6614,Z1134,Z1134⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7235,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3341,(R (R Z5401 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5479 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,Z6718,Z1235,Z1235⟩,⟨(R (R Z2453 u79 79) u103 103),Z7275,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3531⟩,⟨⟨Z334,(R Z5756 u106 106),Z334,Z334⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6869 u108 108),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2695,(R Z7582 u92 92),Z2695,Z2695⟩,Z3787⟩,⟨⟨(R u14 (R u13 Z659 13) 14),Z5970,(R u14 (R u13 Z659 13) 14),(R u14 (R u13 Z659 13) 14)⟩,⟨Z1937,(R (R Z6996 u94 94) u108 108),Z1937,Z1937⟩,⟨(R u64 Z2877 64),(R Z7789 u108 108),(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R Z4520 u103 103)⟩,⟨⟨(R u4 Z973 4),Z6350,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2154,(R (R Z7132 u94 94) u108 108),Z2154,Z2154⟩,(R u121 Z3038 121),(R (R Z5192 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R (R Z5540 u29 29) u62 62) u103 103) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1311,(R Z6743 u108 108),Z1311,Z1311⟩,⟨Z2489,Z7432,Z2489,Z2489⟩,Z3579⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1726,(R Z6896 u108 108),Z1726,Z1726⟩,⟨Z2716,Z7675,Z2716,Z2716⟩,Z3861⟩,⟨⟨(R u15 Z710 15),Z6070,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1970,(R Z7042 u92 92),Z1970,Z1970⟩,(R Z2911 u128 128),Z4608⟩,⟨⟨Z1023,Z6462,Z1023,Z1023⟩,⟨(R Z2236 u108 108),(R Z7163 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z5283 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5585 u29 29),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1364,Z6789,Z1364,Z1364⟩,⟨Z2585,Z7464,Z2585,Z2585⟩,Z3682⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5814 u62 62) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1813 u103 103),Z6934,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2750 117),(R Z7719 u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4175⟩,⟨⟨(R u96 Z804 96),Z6142,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2003,Z7076,Z2003,Z2003⟩,(R u121 Z2941 121),(R (R Z4701 u62 62) u126 126)⟩,⟨⟨Z1100,(R Z6546 u94 94),Z1100,Z1100⟩,⟨(R Z2345 u77 77),Z7212,(R Z2345 u77 77),(R Z2345 u77 77)⟩,(R u64 Z3270 64),(R Z5331 u29 29)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R Z1495 u94 94),Z6827,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2646,Z7509,Z2646,Z2646⟩,Z3724⟩,⟨⟨(R u4 Z557 4),(R (R Z5852 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1854 68),Z6962,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),(R Z7750 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4352⟩,⟨⟨Z914,Z6222,Z914,Z914⟩,⟨(R Z2078 u103 103),(R Z7107 u92 92),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u57 Z3000 57),(R (R Z5100 u62 62) u126 126)⟩,⟨⟨Z1152,(R Z6634 u108 108),Z1152,Z1152⟩,⟨(R u15 Z2408 15),(R Z7242 u92 92),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3355,(R (R Z5413 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5493,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1268 121),Z6725,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u64 Z2460 64),Z7281,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3540⟩,⟨⟨(R u4 Z341 4),(R Z5773 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z6874 u108 108),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2700,(R Z7595 u94 94),Z2700,Z2700⟩,Z3801⟩,⟨⟨(R u14 Z663 14),(R Z5990 u94 94),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1949,(R Z7004 u108 108),Z1949,Z1949⟩,⟨Z2891,Z7819,Z2891,Z2891⟩,(R (R (R Z4545 u62 62) u103 103) u126 126)⟩,⟨⟨(R u4 Z982 4),Z6370,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2162,Z7137,Z2162,Z2162⟩,Z3050,(R (R Z5214 u45 45) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5556 u29 29),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1335 u92 92) u94 94),Z6749,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7444 u94 94),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3587⟩,⟨⟨(R u68 Z379 68),(R Z5795 u45 45),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1761,Z6904,Z1761,Z1761⟩,⟨(R u53 Z2736 53),(R (R Z7689 u92 92) u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3880⟩,⟨⟨(R u15 (R u13 Z717 13) 15),Z6086,(R u15 (R u13 Z717 13) 15),(R u15 (R u13 Z717 13) 15)⟩,⟨Z1974,Z7046,Z1974,Z1974⟩,(R u57 Z2929 57),(R (R Z4616 u62 62) u126 126)⟩,⟨⟨(R u117 Z1059 117),Z6486,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2240 u108 108),(R Z7191 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3211,(R Z5297 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1385,(R Z6796 u94 94),Z1385,Z1385⟩,⟨Z2602,Z7476,Z2602,Z2602⟩,Z3691⟩,⟨⟨(R u15 Z512 15),(R (R (R Z5826 u45 45) u62 62) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1817 u103 103),Z6938,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2756 53),(R Z7730 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z4216 u87 87) u106 106)⟩,⟨⟨(R u65 Z843 65),Z6162,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2033,Z7080,Z2033,Z2033⟩,(R u121 Z2945 121),(R (R Z4714 u62 62) u126 126)⟩,⟨⟨Z1114,(R Z6562 u94 94),Z1114,Z1114⟩,⟨Z2359,Z7220,Z2359,Z2359⟩,(R u64 (R (R Z3288 u32 32) u62 62) 64),Z5360⟩⟩,⟨⟨⟨(R Z275 u78 78),(R (R (R (R Z5730 u45 45) u62 62) u103 103) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1499 u77 77),(R Z6839 u94 94),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2661,(R Z7516 u92 92),Z2661,Z2661⟩,Z3732⟩,⟨⟨(R u4 Z564 4),(R (R Z5860 u62 62) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1865 u108 108),(R Z6972 u94 94),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u53 Z2817 53),(R Z7756 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z928,Z6302,Z928,Z928⟩,⟨(R u57 Z2086 57),(R Z7113 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3010 57),(R (R (R Z5146 u62 62) u103 103) u126 126)⟩,⟨⟨Z1182,(R Z6654 u108 108),Z1182,Z1182⟩,⟨Z2418,(R Z7248 u94 94),Z2418,Z2418⟩,Z3463,(R Z5424 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21914 ok21914)
