import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31558 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 981902372551442460) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 1022435872064864268) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 990899680496353306) (lf 7449927759) (lf 7449927759))) (node (node (lf 5033287691) (lf 119852807454725) (lf 5033287691) (lf 5033287691)) (node (lf 401449) (lf 918833286473154612) (lf 401449) (lf 401449)) (node (lf 5704933395) (lf 1022413883576811558) (lf 5704933395) (lf 5704933395)) (node (lf 16980549861) (lf 120960776110168) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 1144026463994478599) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 9371873843126332932172) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020867820241098) (lf 124809335324742) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195139)) (node (node (lf 12819030159) (lf 1144040758115811430) (lf 12819030159) (lf 12819030159)) (node (lf 125907840311491) (lf 1135033558256894036) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 7969786151448175050766) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473717))) (node (node (node (lf 1597579) (lf 3441003) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 139646433230876) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 140754333843470) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248919729) (lf 140752253648932) (lf 17248919729) (lf 17248919729))) (node (node (lf 42334217805837) (lf 138546786828295) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466515) (lf 1135006070466150452) (lf 1466515) (lf 1466515)) (node (lf 12544308436063486509076) (lf 1022431476434206768) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023639) (lf 990910679236673616) (lf 2023639) (lf 2023639))) (node (node (lf 1252047976952643590) (lf 125353386082388) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 102816351084699) (lf 1144026463994642508) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 127558584336488) (lf 69825498701911) (lf 69825498701911)) (lf 3178765)) (node (node (lf 2885984291) (lf 1135001672419213340) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 9371972927815693402198) (lf 113812943986883) (lf 113812943986883)) (node (lf 1049465172316979368) (lf 990876590349172756) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178821))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 918828888426643500) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 1022407285433204758) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 7969885249331675054128) (lf 974947) (lf 974947))) (node (node (lf 13892706443) (lf 918833288956182580) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025301) (lf 927843785873408058) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068102) (lf 140752723574840) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2072701)) (node (node (lf 729113) (lf 1144031961552699399) (lf 729113) (lf 729113)) (node (lf 516155) (lf 9298140911126400680014) (lf 516155) (lf 516155)) (node (lf 811075) (lf 1153006176397639692) (lf 811075) (lf 811075)) (lf 3227927)) (node (node (lf 88255274414891845003001860) (lf 102260219002908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 9372081016405773746266) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 103364025892884) (lf 2056429) (lf 2056429)) (lf 3178833))) (node (node (node (lf 1187973) (lf 3539327) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486564) (lf 981879284820557868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 1022435873004388378) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056403) (lf 990906279579484216) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 102263641866298) (lf 14026940557) (lf 14026940557)) (node (lf 12416508055) (lf 981886981401952314) (lf 12416508055) (lf 12416508055)) (node (lf 103971162662587912732344344) (lf 127558584074344) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9445872513900345131196)) (node (node (lf 12550627475) (lf 139646433230853) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 1144031961552699476) (lf 13356277955) (lf 13356277955)) (node (lf 134705543946405) (lf 1153025967607234572) (lf 134705543946405) (lf 134705543946405)) (lf 3309861)) (node (node (lf 6912532515) (lf 1144026463994478620) (lf 6912532515) (lf 6912532515)) (node (lf 15638077641) (lf 1144052852273938552) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 1153018271696814102) (lf 7315693613) (lf 7315693613)) (lf 3227993)))) (node (node (node (node (lf 548875) (lf 3424613) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 117655797940252) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 140752723214348) (lf 14698504387) (lf 14698504387)) (node (lf 909391) (lf 1153012775078117412) (lf 909391) (lf 909391))) (node (node (lf 11476770955) (lf 6442680327) (lf 11476770955) (lf 11476770955)) (node (lf 97318323159184) (lf 98962489638964) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698602707) (lf 1022424878693253158) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 17181671612) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 113258758144078) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 963882476886474828) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 1022435876628267088) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326211)) (node (node (lf 12751913102) (lf 139646433427463) (lf 12751913102) (lf 12751913102)) (node (lf 1026930679425286276) (lf 981902372954128470) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498665) (lf 972880883135217678) (lf 57731273498665) (lf 57731273498665)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1144039658134208540) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 1022418280415428628) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248690353) (lf 972880884745830438) (lf 17248690353) (lf 17248690353))) (node (node (lf 81000834017453136398098436) (lf 810742499852582956) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339638464533) (lf 9371981916323250487348) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 140752723509296) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164280) (lf 140751447769168) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642899) (lf 139646433132549) (lf 14429642899) (lf 14429642899)) (node (lf 9224218816401005428890) (lf 9372081008709192351820) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 17181728862) (lf 69825364451407) (lf 69825364451407)) (lf 3293453)) (node (node (lf 12013838499) (lf 927840484519739420) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1135024762164019286) (lf 118211393151171) (lf 118211393151171)) (node (lf 893003) (lf 1153011674492731412) (lf 893003) (lf 893003)) (lf 3342661))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 981879282807242796) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 1022425977131155478) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 1153035865627951152) (lf 811059) (lf 811059))) (node (node (lf 139279) (lf 981883683739484212) (lf 139279) (lf 139279)) (node (lf 134702322458773) (lf 1035930175722389562) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270018969750) (lf 124807724630084) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 208915598884972)) (node (node (lf 14563877015) (lf 119855827910746) (lf 14563877015) (lf 14563877015)) (node (lf 1564859) (lf 1135020364117311566) (lf 1564859) (lf 1564859)) (node (lf 1859779) (lf 990888684440387596) (lf 1859779) (lf 1859779)) (lf 3162395)) (node (node (lf 125906229436579) (lf 1026922976333217820) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 126451891093600) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 1153025968144105492) (lf 2056431) (lf 2056431)) (lf 3375445))) (node (node (node (lf 1253521) (lf 98959536390149) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 94566053838892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292496) (lf 1022408385884373028) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224480056518695862450) (lf 140752253812792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 1135009369000722437) (lf 1812111379) (lf 1812111379)) (node (lf 12819161239) (lf 102262635233338) (lf 12819161239) (lf 12819161239)) (node (lf 14564376728) (lf 1022424880303865918) (lf 14564376728) (lf 14564376728)) (lf 14093884496544902529118)) (node (node (lf 14698373275) (lf 1035953267547095140) (lf 14698373275) (lf 14698373275)) (node (lf 14161600707) (lf 1135026961187029076) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1153035863212032012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326247)) (node (node (lf 1035920284480454790) (lf 113256140750876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 1022399588180606988) (lf 5302231115) (lf 5302231115)) (node (lf 1941733) (lf 1153029266813255702) (lf 1941733) (lf 1941733)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 1035947767908483100) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 103363623280654) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 1153022670682914852) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 126450682527749) (lf 13624270987) (lf 13624270987)) (node (lf 3959840803) (lf 963869282746941492) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 124809335062566) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 1153040264614051902) (lf 8523800679) (lf 8523800679))) (node (node (lf 83572884127876) (lf 1135020364855738446) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909018) (lf 981896875395989580) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16913244378) (lf 140752723771472) (lf 16913244378) (lf 16913244378)) (lf 3547567)) (node (node (lf 237585) (lf 837764092583575580) (lf 237585) (lf 237585)) (node (lf 56630151028807) (lf 9298140915524447191126) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738601) (lf 1153030365788028942) (lf 66527500738601) (lf 66527500738601)) (lf 3522875))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 138546787581980) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 1022425976996937748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153052362329948336) (lf 882808892869345328) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 7527046280383705464964) (lf 1026915281966759980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363716797751741415444) (lf 8043699252721969889338) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 103367511432038939215151126) (lf 124807187726392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024123) (lf 1153049062452035672) (lf 1024123) (lf 1024123))) (node (node (lf 1677910037) (lf 117654187327495) (lf 1677910037) (lf 1677910037)) (node (lf 139100906021037) (lf 1135020364117213262) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690018385) (lf 6493920523659648335884) (lf 53332690018385) (lf 53332690018385)) (lf 3260687)) (node (node (lf 1351717) (lf 98962489376796) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 119854821277786) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 1153018271562596372) (lf 909355) (lf 909355)) (lf 3260743))) (node (node (node (lf 335897) (lf 3506557) (lf 335897) (lf 335897)) (node (lf 103915728511117) (lf 1135001672419541036) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 124804636852246) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056437) (lf 140752253747248) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 1026919680013271092) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 8043744288718243676218) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 124808529936464) (lf 66526426882133) (lf 66526426882133)) (lf 141304224719037)) (node (node (lf 972878684850667668) (lf 125353251864672) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228325425) (lf 9371981930616901648462) (lf 4228325425) (lf 4228325425)) (node (lf 57731139018789) (lf 855787292689154060) (lf 57731139018789) (lf 57731139018789)) (lf 3375389)) (node (node (lf 125906229502117) (lf 1144016568389681180) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 1144052852273938528) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 936830092662407188) (lf 1859755) (lf 1859755)) (lf 3490133))) (node (node (node (lf 1646745) (lf 102258473926661) (lf 1646745) (lf 1646745)) (node (lf 4228177935) (lf 9371972904725949218860) (lf 4228177935) (lf 4228177935)) (node (lf 14027448521) (lf 124807187562532) (lf 14027448521) (lf 14027448521)) (node (lf 8121131093) (lf 1044939579771912254) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 112156629106693) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270038) (lf 9298185936127558189114) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1794139) (lf 1022431477776384068) (lf 1794139) (lf 1794139)) (lf 115457101795695841518534718)) (node (node (lf 1946378261) (lf 1144039658134208517) (lf 1946378261) (lf 1946378261)) (node (lf 55531042021443) (lf 8053850196) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 140752253452300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457325)) (node (node (lf 3825541159) (lf 117653516222492) (lf 3825541159) (lf 3825541159)) (node (lf 5302214723) (lf 1022413881831981068) (lf 5302214723) (lf 5302214723)) (node (lf 16980484325) (lf 140747555454998) (lf 16980484325) (lf 16980484325)) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 3020251171) (lf 125351037239324) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301387) (lf 1022435872199081998) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040927409) (lf 1153025969217847332) (lf 16040927409) (lf 16040927409))) (node (node (lf 1155085) (lf 8926461980) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 9371927873127721943092) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 103365904982064) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783959) (lf 1153035866970128452) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 6443139077) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 1026932871938179148) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 140751984681048) (lf 53332690034775) (lf 53332690034775)) (lf 3227913)) (node (node (lf 794641) (lf 981879282806915100) (lf 794641) (lf 794641)) (node (lf 98531217785703672605851654) (lf 117655798022230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 1153049057485979662) (lf 15638257865) (lf 15638257865)) (lf 3522881))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 11068532859376786292748) (lf 7527109346167288709164) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 124804502634516) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 1153025970023153712) (lf 958563) (lf 958563))) (node (node (lf 5301739535) (lf 1135001673158066220) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447573) (lf 9298077849736501100602) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 1022431476971077688) (lf 135804250415303) (lf 135804250415303)) (lf 2072827)) (node (node (lf 204821) (lf 117655797940229) (lf 204821) (lf 204821)) (node (lf 138551150198964) (lf 963883578008715342) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585320401457315920) (lf 8559955859918876213260) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277077)) (node (node (lf 55528894308389) (lf 1135006070465789980) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 9371972930014716657754) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 855787293226024980) (lf 614443) (lf 614443)) (lf 3457357))) (node (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 130304812884133) (lf 963864886311043116) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074416656526) (lf 124807187480602) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023651) (lf 120958897029176) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 102263507550266) (lf 9731956877) (lf 9731956877)) (node (lf 12416606359) (lf 9298122885732774887482) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769429) (lf 15235514556) (lf 66526963769429) (lf 66526963769429)) (lf 139104664527069)) (node (node (lf 50031738724379) (lf 126452897726560) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926021652528) (lf 1026938369496236116) (lf 175926021652528) (lf 175926021652528)) (node (lf 130307766132901) (lf 103363489021964) (lf 130307766132901) (lf 130307766132901)) (lf 3277089)) (node (node (lf 8412526040113556504708) (lf 112156629106716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 9372081021903331885156) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 140752253517844) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424599))) (node (node (node (lf 1006739467) (lf 112159112134684) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567661928462) (lf 1144008871808794668) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 941365585509941392) (lf 1022435873675477028) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566517) (lf 140750643232836) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 1135019265209892940) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 9371981919621785370682) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 1044959921273897028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1148555360443678910)) (node (node (lf 1279038238836817932) (lf 126452763656294) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926090784102505085681668) (lf 125352379449428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 1153002877996924942) (lf 135805324288199) (lf 135805324288199)) (lf 3457327)) (node (node (lf 7046766629) (lf 126450682986524) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 1022421578413490188) (lf 6107521035) (lf 6107521035)) (node (lf 16980484269) (lf 972880883940524058) (lf 16980484269) (lf 16980484269)) (lf 3318163))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 117654187327516) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 124809334849548) (lf 13893198019) (lf 13893198019)) (node (lf 909415) (lf 990910675612794906) (lf 909415) (lf 909415))) (node (node (lf 5033385995) (lf 119852807454727) (lf 5033385995) (lf 5033385995)) (node (lf 401425) (lf 9371864822732938641460) (lf 401425) (lf 401425)) (node (lf 6107619411) (lf 1022418281623388198) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 118759873036376) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801122323) (lf 1144026464598868044) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622761) (lf 112156629172300) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820241050) (lf 124807858077766) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3227907)) (node (node (lf 10335993998) (lf 1144040757645852679) (lf 10335993998) (lf 10335993998)) (node (lf 125907840344261) (lf 1144040757645852756) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1153018271159943182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 1035953265466703900) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 1022407285298987028) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248886993) (lf 1153018272770555942) (lf 17248886993) (lf 17248886993))) (node (node (lf 80999653353768227677749252) (lf 139646903238684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 1144013269855109172) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 124809335144496) (lf 1761367) (lf 1761367)) (node (lf 66528440295513) (lf 1153040265822011472) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 118207768879251) (lf 126452763508820) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150620029098) (lf 9371972922318135263308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701903) (lf 17181728988) (lf 69825498701903) (lf 69825498701903)) (lf 3195149)) (node (node (lf 3422855203) (lf 1144008871808172060) (lf 3422855203) (lf 3422855203)) (node (lf 118211393167559) (lf 1035945570093285462) (lf 118211393167559) (lf 118211393167559)) (node (lf 909421) (lf 1153006176934510612) (lf 909421) (lf 909421)) (lf 3195205))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 9371864818334892130348) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104534031) (lf 103364160151574) (lf 52232104534031) (lf 52232104534031)) (node (lf 974931) (lf 1153030368069730352) (lf 974931) (lf 974931))) (node (node (lf 927820697673220230) (lf 918833285130780679) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996881045) (lf 9298086856935755857978) (lf 103915996881045) (lf 103915996881045)) (node (lf 972895731106496662) (lf 104466221916222) (lf 972895731106496662) (lf 972895731106496662)) (lf 1711436586065756268)) (node (node (lf 5973155865) (lf 119853210615813) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 9371927887421373104206) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 1153011673955860492) (lf 811043) (lf 811043)) (lf 3277079)) (node (node (lf 88255274414894044227608580) (lf 963872580610506780) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028807) (lf 1035953265466703968) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 1044938477575929876) (lf 1941707) (lf 1941707)) (lf 3244369))) (node (node (node (lf 1253509) (lf 94560953008133) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 9371927868729675431980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502292552) (lf 124809334964250) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1859795) (lf 1153035866164822072) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 1026922978548154426) (lf 14027202705) (lf 14027202705)) (node (lf 16577405095) (lf 9298140900131284402234) (lf 16577405095) (lf 16577405095)) (node (lf 103972048137830297584074776) (lf 17181409379) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 9445872513899808129212)) (node (node (lf 14698111123) (lf 139646903238752) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 119853210615892) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 7969876222341210996748) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162407)) (node (node (lf 10847144904496058220550) (lf 113255335444508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638143177) (lf 16845865059) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 1153022669743390742) (lf 8389501005) (lf 8389501005)) (lf 3277145)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 1135024762163740700) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 1022407284896333838) (lf 14698504331) (lf 14698504331)) (node (lf 1958119) (lf 846773497975144484) (lf 1958119) (lf 1958119))) (node (node (lf 13624254603) (lf 9060483100) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 98964100251700) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1022425978204897318) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 17181409374) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840614172431630340) (lf 113258624122958) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576115739) (lf 963882478497087564) (lf 34638576115739) (lf 34638576115739)) (node (lf 139103053766861) (lf 124809335406672) (lf 139103053766861) (lf 139103053766861)) (lf 3416479)) (node (node (lf 104463940632718) (lf 1144052852743716988) (lf 104463940632718) (lf 104463940632718)) (node (lf 1026932878448541828) (lf 8412697199984778100822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755017) (lf 140750105985038) (lf 66527500755017) (lf 66527500755017)) (lf 3440955))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 837764100167843978) (lf 126451891093532) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960629901) (lf 103364025933844) (lf 130306960629901) (lf 130306960629901)) (node (lf 1153052362330144976) (lf 140752253665318) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 112711552835723) (lf 918828890909671468) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716797751741530148) (lf 1144013269855305780) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48934106488855) (lf 140749300523056) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466033208) (lf 120960775340120) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14429642899) (lf 139646903238740) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 963883575726997582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 140753059471464) (lf 69825364418639) (lf 69825364418639)) (lf 3162383)) (node (node (lf 11476983971) (lf 98961684070428) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 1144031961552978006) (lf 127007486173379) (lf 127007486173379)) (node (lf 892971) (lf 846773496901402644) (lf 892971) (lf 892971)) (lf 3162439))) (node (node (node (lf 204817) (lf 3416479) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 94564443127852) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967751) (lf 1022431474689376278) (lf 131405666967751) (lf 131405666967751)) (node (lf 679987) (lf 990910677089189936) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 98962489376773) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 102262635135034) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 108864268427334) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711436586065756268)) (node (node (lf 12416393365) (lf 1135026961187028997) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 1144027563506270286) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 1153018271025725452) (lf 1859747) (lf 1859747)) (lf 3195163)) (node (node (lf 99517413531813) (lf 1035930175722176540) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 1144040757645852768) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 990899680093700116) (lf 1958091) (lf 1958091)) (lf 3391829))) (node (node (node (lf 1384593) (lf 98964972404764) (lf 1384593) (lf 1384593)) (node (lf 4228259879) (lf 1135001672419639340) (lf 4228259879) (lf 4228259879)) (node (lf 12396644407632502259728) (lf 1022413883442593828) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007157) (lf 882809993186279486) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 1135009369605242938) (lf 1812127763) (lf 1812127763)) (node (lf 16577257623) (lf 1135009369001033786) (lf 16577257623) (lf 16577257623)) (node (lf 119311374549144) (lf 124809335259198) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902529086)) (node (node (lf 120409073868947) (lf 125353252028516) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 1144034160575987796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 990910674673270796) (lf 1892455) (lf 1892455)) (lf 3375405)) (node (node (lf 1384489) (lf 113257751363612) (lf 1384489) (lf 1384489)) (node (lf 5167996995) (lf 1022401787203895308) (lf 5167996995) (lf 5167996995)) (node (lf 2072813) (lf 990910675344359446) (lf 2072813) (lf 2072813)) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 119854821228572) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 124807187382286) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 855787294299766820) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 126450682527751) (lf 11476885643) (lf 11476885643)) (node (lf 3959840787) (lf 963869284357554228) (lf 3959840787) (lf 3959840787)) (node (lf 981902380672499858) (lf 1044959919260631078) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800663) (lf 120959030509630) (lf 8523800663) (lf 8523800663))) (node (node (lf 810731505810817156) (lf 1144027563506122759) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957843482) (lf 981896877006602316) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138553297944780) (lf 124809335472216) (lf 138553297944780) (lf 138553297944780)) (lf 3383707)) (node (node (lf 6509797393) (lf 927836086473162780) (lf 6509797393) (lf 6509797393)) (node (lf 47834057990211) (lf 9371927891819419615318) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282128667113555558440) (lf 990910674807488526) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3350935))) (node (node (node (lf 1155205) (lf 3539315) (lf 1155205) (lf 1155205)) (node (lf 11068262641749675245580) (lf 139646433427484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132620) (lf 1022431474555158548) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153052362061512880) (lf 972880885416919088) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 918828891447050372) (lf 1035922481221517356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447603) (lf 918836585008037946) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511405016791359471638) (lf 1022421581366280248) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040507) (lf 17181671518) (lf 1040507) (lf 1040507))) (node (node (lf 204823) (lf 117656804655190) (lf 204823) (lf 204823)) (node (lf 139100905971885) (lf 1144027563506171982) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338137) (lf 846758103201513484) (lf 6510338137) (lf 6510338137)) (lf 3326223)) (node (node (lf 55528357404707) (lf 1026919677798285340) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486430125394151096454) (lf 1135026961187078234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 846777894947979284) (lf 811083) (lf 811083)) (lf 3342663))) (node (node (node (lf 598057) (lf 3539325) (lf 598057) (lf 598057)) (node (lf 130304812916909) (lf 1144008871808499756) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 1044959918186889238) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007267) (lf 140749300285488) (lf 2007267) (lf 2007267))) (node (node (lf 401425) (lf 98964972961844) (lf 401425) (lf 401425)) (node (lf 9002857884217955877012) (lf 963872581281824826) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 118759873077336) (lf 66526963769431) (lf 66526963769431)) (lf 141304224653533)) (node (node (lf 1269787) (lf 125351037239303) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 1144027563506466894) (lf 516153) (lf 516153)) (node (lf 107598678076773038304280644) (lf 936852085981970444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178785)) (node (node (lf 6641602578041397330052) (lf 112155823800348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 9371981942711529554020) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 1153035863748902932) (lf 2056395) (lf 2056395)) (lf 3539285))) (node (node (node (lf 1646761) (lf 102258473926663) (lf 1646761) (lf 1646761)) (node (lf 11142112670088564097038) (lf 1035922480349102124) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 14027448465) (lf 1022424878559035428) (lf 14027448465) (lf 14027448465)) (node (lf 8121131061) (lf 140750240579646) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013707411) (lf 112159112298572) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 9371972912422530613306) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12765696389844703002698) (lf 1022435875822960708) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1153061709118619886)) (node (node (lf 1946378253) (lf 1144039658604183652) (lf 1946378253) (lf 1946378253)) (node (lf 46734412161093) (lf 138546787385428) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 140746884366348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522861)) (node (node (lf 7046766631) (lf 119852807913500) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 1022418279878557708) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 7010555466210603302938) (lf 15906676941) (lf 15906676941)) (lf 3162463)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 126450683084828) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 124809334865934) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936145) (lf 7969876235535350530084) (lf 17248936145) (lf 17248936145))) (node (node (lf 42333143932939) (lf 8053293063) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148170899) (lf 1026919677798645812) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 124807187660848) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089207) (lf 1153040265016705092) (lf 2089207) (lf 2089207))) (node (node (lf 1252013892092182534) (lf 6443139079) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916399648923) (lf 1035940071327137868) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034767) (lf 140752723837016) (lf 53332690034767) (lf 53332690034767)) (lf 3260681)) (node (node (lf 1297089471120080912) (lf 94564442800156) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 98531217821732469624815622) (lf 1135024762163822678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 6789077440436839301140) (lf 15638257833) (lf 15638257833)) (lf 3547567))) (node (node (node (lf 122887) (lf 3424633) (lf 122887) (lf 122887)) (node (lf 11068532857727317475340) (lf 837764095133827116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784583) (lf 1044959918052671508) (lf 52232238784583) (lf 52232238784583)) (node (lf 958547) (lf 7969876242132420296752) (lf 958547) (lf 958547))) (node (node (lf 5301723147) (lf 1144008872278605868) (lf 5301723147) (lf 5301723147)) (node (lf 134702859493557) (lf 9371864826031473524794) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441649815) (lf 1022435875017654328) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 3825410069) (lf 117656670634070) (lf 3825410069) (lf 3825410069)) (node (lf 138551150198956) (lf 9298122896727891165262) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859683) (lf 1153002877862707212) (lf 1859683) (lf 1859683)) (lf 3326229)) (node (node (lf 55528894341157) (lf 1144013269854748700) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1035947769116541018) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 936852086518841364) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490125))) (node (node (node (lf 1253511) (lf 3441023) (lf 1253511) (lf 1253511)) (node (lf 130303739076749) (lf 9298122878036193493036) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071970524325265550) (lf 1022424877887946778) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023635) (lf 140750106329144) (lf 2023635) (lf 2023635))) (node (node (lf 11879456911) (lf 102261024309253) (lf 11879456911) (lf 11879456911)) (node (lf 12819308711) (lf 9371909862027747311674) (lf 12819308711) (lf 12819308711)) (node (lf 66526426865737) (lf 12617277534) (lf 66526426865737) (lf 66526426865737)) (lf 139104664395965)) (node (node (lf 50031738707979) (lf 8926462048) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 1035945568885194836) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644037) (lf 1044938477039058956) (lf 134705812644037) (lf 134705812644037)) (lf 3326241)) (node (node (lf 8412526040113757855876) (lf 1026932871938015260) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 1135033558257041510) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 140747421237268) (lf 1941613) (lf 1941613)) (lf 3490135))) (node (node (node (lf 1812045835) (lf 112155286536199) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567259275278) (lf 9372080991117006307372) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1728595) (lf 124809335046180) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 140750777450566) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013756563) (lf 1135019265344110668) (lf 12013756563) (lf 12013756563)) (node (lf 8120639541) (lf 1144016568390189114) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825607806998102042) (lf 140752723673156) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249067261)) (node (node (lf 10403111055) (lf 1135033558256893957) (lf 10403111055) (lf 10403111055)) (node (lf 97926681079912863791333380) (lf 1135032458745249876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1153003977508569102) (lf 128108608413863) (lf 128108608413863)) (lf 3375413)) (node (node (lf 3825606697) (lf 8053751836) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 1022424876948422668) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 120958896783386) (lf 15906480301) (lf 15906480301)) (lf 3375457))))) (node (node (node (node (node (lf 155655) (lf 3375461) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 1026938369496236060) (lf 12416524455) (lf 12416524455)) (node (lf 14698537163) (lf 124803965763596) (lf 14698537163) (lf 14698537163)) (node (lf 8523735119) (lf 1153040262198132762) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597722763) (lf 6442680325) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 927840485727911988) (lf 11879686313) (lf 11879686313)) (node (lf 6107586627) (lf 103365233893414) (lf 6107586627) (lf 6107586627)) (node (lf 16443547829) (lf 140751985410136) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 113258623828046) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 1135019264605585484) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820175514) (lf 1044959921408114758) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3260675)) (node (node (lf 12751945878) (lf 138547391594616) (lf 12751945878) (lf 12751945878)) (node (lf 918844288368394372) (lf 139646433427540) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 990893082621181966) (lf 1908841) (lf 1908841)) (lf 3277113))) (node (node (node (lf 1597587) (lf 3506539) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 125352379449372) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 1022408384810631188) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248886961) (lf 990893084231794726) (lf 17248886961) (lf 17248886961))) (node (node (lf 81000833945388945089052676) (lf 139646432673799) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 9371972909123995729972) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1044959919931719728) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 120960238469200) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429659287) (lf 8926462036) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 9298194953222417596492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938767) (lf 17181925596) (lf 52232909938767) (lf 52232909938767)) (lf 3244301)) (node (node (lf 11208532131) (lf 837768490630152220) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 9298194958719975735382) (lf 127007486189767) (lf 127007486189767)) (node (lf 893027) (lf 846766899831537684) (lf 893027) (lf 893027)) (lf 3227973))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 927836087681400876) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104501263) (lf 124807187447830) (lf 52232104501263) (lf 52232104501263)) (node (lf 974899) (lf 7969930285327948841008) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 98964972666932) (lf 1187857) (lf 1187857)) (node (lf 134702859460773) (lf 102261024522298) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270019068054) (lf 124807321976894) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1711436586065756268)) (node (node (lf 10268893333) (lf 119855693693018) (lf 10268893333) (lf 10268893333)) (node (lf 1040447) (lf 1035941170838765646) (lf 1040447) (lf 1040447)) (node (lf 1876195) (lf 846773496364531724) (lf 1876195) (lf 1876195)) (lf 3293463)) (node (node (lf 99517413499043) (lf 981886979388424220) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416069) (lf 125352379449440) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 140750106034196) (lf 1941675) (lf 1941675)) (lf 3260753))) (node (node (node (lf 1384581) (lf 94566925828124) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486540) (lf 1026915279752134700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 1044959918455324698) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 990910677626060856) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 102263507845178) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 1026922976333529146) (lf 12819259559) (lf 12819259559)) (node (lf 14564376776) (lf 17181728956) (lf 14564376776) (lf 14564376776)) (lf 9335178535360133824700)) (node (node (lf 12550627467) (lf 139646433230855) (lf 12550627467) (lf 12550627467)) (node (lf 14161584323) (lf 1026940568519524436) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 990899679556829196) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211559)) (node (node (lf 15503532199) (lf 963883575726948380) (lf 15503532199) (lf 15503532199)) (node (lf 8560262142083443769540) (lf 1022395190134030348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389500973) (lf 103364160110614) (lf 8389500973) (lf 8389500973)) (lf 3342681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1144031961552699420) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 1022413881966198798) (lf 1679437) (lf 1679437)) (node (lf 2089199) (lf 7010555471708161441828) (lf 2089199) (lf 2089199))) (node (node (lf 10403045515) (lf 125353251864604) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 1144013269855010868) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1022431475763118118) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 990910678028714046) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840616371656237060) (lf 1135020364721520718) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 32439015923739) (lf 9298122895628379537484) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944780) (lf 124808529166416) (lf 138553297944780) (lf 138553297944780)) (lf 3449251)) (node (node (lf 237593) (lf 1144052852877934716) (lf 237593) (lf 237593)) (node (lf 1026932878649892996) (lf 8486484176279750525014) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500754985) (lf 1153025967741452302) (lf 66527500754985) (lf 66527500754985)) (lf 3473723))) (node (node (node (lf 172037) (lf 3359091) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 1135033558256893980) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 124807187431444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153052362330144944) (lf 1153022671488221232) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 774698310208405636) (lf 94566926155820) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363716797751741530132) (lf 9372080995515052818484) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232641372183) (lf 140754334122032) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543862660726840) (lf 140752254074968) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1761431) (lf 139646433132551) (lf 1761431) (lf 1761431)) (node (lf 103916399665325) (lf 113256140800078) (lf 103916399665325) (lf 103916399665325)) (node (lf 12913153249393756520526) (lf 7674485122781442850828) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3211535)) (node (node (lf 12013887651) (lf 963869282075574300) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 9372081014206750490710) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 7010555462912068419604) (lf 909411) (lf 909411)) (lf 3211591))) (node (node (node (lf 335889) (lf 3441021) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 1026915279752036396) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 1022435872735952918) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 972874282844225584) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 139277) (lf 98964972765236) (lf 139277) (lf 139277)) (node (lf 9002857885867424759972) (lf 1135009369000935482) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 124807858847814) (lf 1777753) (lf 1777753)) (lf 208915598835820)) (node (node (lf 14563877013) (lf 1135026961187028999) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 9371972923417646891086) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 846777894411108364) (lf 1876069) (lf 1876069)) (lf 3244315)) (node (node (lf 125905692598437) (lf 102262634922012) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047094345) (lf 138546787582048) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1153029266679037972) (lf 1958059) (lf 1958059)) (lf 3424597))) (node (node (node (lf 1646737) (lf 98959536390151) (lf 1646737) (lf 1646737)) (node (lf 3288653839) (lf 1144008871808598060) (lf 3288653839) (lf 3288653839)) (node (lf 12396644407632368042000) (lf 1022418281489170468) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389599349) (lf 972881985733853246) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422773267) (lf 1135009369000722439) (lf 3422773267) (lf 3422773267)) (node (lf 855785096216887446) (lf 1144016568389992506) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311374549144) (lf 1044959920871243838) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902398014)) (node (node (lf 120409073868939) (lf 125352379449351) (lf 120409073868939) (lf 120409073868939)) (node (lf 1613893) (lf 125351037239380) (lf 1613893) (lf 1613893)) (node (lf 65428391796839) (lf 1153040261258608652) (lf 65428391796839) (lf 65428391796839)) (lf 3391789)) (node (node (lf 2751782949) (lf 1135020364117164060) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 1022407284762116108) (lf 6107537483) (lf 6107537483)) (node (lf 1941709) (lf 120956346155030) (lf 1941709) (lf 1941709)) (lf 3473755)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1135026961187029020) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 1022424877082640398) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718415) (lf 972880884611612708) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624369291) (lf 126452897726492) (lf 13624369291) (lf 13624369291)) (node (lf 1482931) (lf 9371909858729212428340) (lf 1482931) (lf 1482931)) (node (lf 48933972369429) (lf 140752723427366) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 140752253861950) (lf 7986798679) (lf 7986798679))) (node (node (lf 98966046916740) (lf 117656670355540) (lf 98966046916740) (lf 98966046916740)) (node (lf 11585104749883086422042) (lf 9298140910026889052236) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 138553297944780) (lf 124809066037336) (lf 138553297944780) (lf 138553297944780)) (lf 3178761)) (node (node (lf 794653) (lf 94563637493788) (lf 794653) (lf 794653)) (node (lf 56630687948871) (lf 1026938369496318038) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 1153040261392826382) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375425))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292772) (lf 1144052852273938460) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 1022435872601735188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153051262549885104) (lf 120958896963632) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 918828891648401540) (lf 94566926450732) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740197) (lf 8412634134196832010298) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 1022424879901212728) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007707) (lf 140753059414120) (lf 1007707) (lf 1007707))) (node (node (lf 3825410071) (lf 1026938371845161046) (lf 3825410071) (lf 3825410071)) (node (lf 103916332548268) (lf 8043744299713359953998) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510338129) (lf 7231790286609372577804) (lf 6510338129) (lf 6510338129)) (lf 3178773)) (node (node (lf 55528894275619) (lf 1035926877187244060) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466154191170060422) (lf 1144034160576036954) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 990893083023835156) (lf 811051) (lf 811051)) (lf 3375437))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 8043744281021662281772) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656582) (lf 1022407285701640218) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007251) (lf 1153049059767681072) (lf 2007251) (lf 2007251))) (node (node (lf 663569) (lf 98964099989511) (lf 663569) (lf 663569)) (node (lf 9002857885867424645268) (lf 8486466146488078221370) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882121) (lf 124809066807384) (lf 66526426882121) (lf 66526426882121)) (lf 141304224653501)) (node (node (lf 32437539397651) (lf 126450683084805) (lf 32437539397651) (lf 32437539397651)) (node (lf 516145) (lf 9372081009808703979598) (lf 516145) (lf 516145)) (node (lf 107598678076773038304280612) (lf 972880883000999948) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211553)) (node (node (lf 8412490009117514285188) (lf 963882476215304220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 1135032458745413732) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 1153040261795479572) (lf 2056363) (lf 2056363)) (lf 3359063))) (node (node (node (lf 7379454317793767374980) (lf 102263641554972) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11142328850567661961254) (lf 9298194935630231552044) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14027432137) (lf 1022425978070679588) (lf 14027432137) (lf 14027432137)) (node (lf 8389566565) (lf 972885284268736580) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161191059) (lf 112156629106695) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287171734) (lf 1035930176930496570) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12765696389844703002650) (lf 124809335308356) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 9445881521099734106302)) (node (node (lf 15944730714125) (lf 1144039658134208519) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 139646433230932) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 1153049057351761932) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359023)) (node (node (lf 3288670245) (lf 6443139100) (lf 3288670245) (lf 3288670245)) (node (lf 5302214667) (lf 103363489062924) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 990888685379911706) (lf 15906676909) (lf 15906676909)) (lf 3244383)))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 483371) (lf 8053850140) (lf 483371) (lf 483371)) (node (lf 112713566560397) (lf 1044959917650018318) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936113) (lf 990910676283883556) (lf 17248936113) (lf 17248936113))) (node (node (lf 24740957921293) (lf 138546786828293) (lf 24740957921293) (lf 24740957921293)) (node (lf 1532083) (lf 1035926877187604532) (lf 1532083) (lf 1532083)) (node (lf 102762974708232082422267924) (lf 1022421580829409328) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781975) (lf 140752253911108) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777027746147745798) (lf 9060483156) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399583387) (lf 112158239883340) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 140754334449752) (lf 69825498701915) (lf 69825498701915)) (lf 3293449)) (node (node (lf 1335331) (lf 1026915279751708700) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1144031961552781398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241481) (lf 1153003977911222292) (lf 15638241481) (lf 15638241481)) (lf 3457347))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 11068532859376786243596) (lf 8486340038001930223660) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523106831) (lf 140747421278228) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 990899681972748336) (lf 958515) (lf 958515))) (node (node (lf 9961593089371192508422) (lf 837768495663366196) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973625493) (lf 8043708259921224646714) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 124809335210040) (lf 118211661586583) (lf 118211661586583)) (lf 2056411)) (node (node (lf 5972893717) (lf 117656804851798) (lf 5972893717) (lf 5972893717)) (node (lf 138551150149804) (lf 9371909873022863589454) (lf 138551150149804) (lf 138551150149804)) (node (lf 827491) (lf 846761401736445964) (lf 827491) (lf 827491)) (lf 3162391)) (node (node (lf 88253503491431971867082756) (lf 918836583665713180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 9298194960918998990938) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 972880883537870868) (lf 1958125) (lf 1958125)) (lf 3440975))) (node (node (node (lf 1384583) (lf 3473791) (lf 1384583) (lf 1384583)) (node (lf 130304812884109) (lf 9371909854331165917228) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 1022425977399590938) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 1153025970560024632) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 102263507648570) (lf 14026940559) (lf 14026940559)) (node (lf 12819308695) (lf 981886979791339578) (lf 12819308695) (lf 12819308695)) (node (lf 66526426865689) (lf 15235252318) (lf 66526426865689) (lf 66526426865689)) (lf 139104127525053)) (node (node (lf 10404224881745549475850) (lf 9060679776) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033746499) (lf 117655797940308) (lf 5033746499) (lf 5033746499)) (node (lf 134705812644005) (lf 140750105968652) (lf 134705812644005) (lf 134705812644005)) (lf 3178789)) (node (node (lf 1368103) (lf 1035940071326973980) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1144040757646000230) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 1153011674626949142) (lf 8389501029) (lf 8389501029)) (lf 3178841))) (node (node (node (lf 2885787659) (lf 117653515763717) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 837768493180338228) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1044959919126413348) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 972891881338503248) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161240211) (lf 1144026463994478597) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 927853679867445324) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 1022431477910601798) (lf 121510733439131) (lf 121510733439131)) (lf 17249059068)) (node (node (lf 12819062935) (lf 1135033558256893959) (lf 12819062935) (lf 12819062935)) (node (lf 97926681115941660810297348) (lf 1144039658134208596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 1153011674090078222) (lf 131407143297191) (lf 131407143297191)) (lf 3391797)) (node (node (lf 7046832169) (lf 138546787287068) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 1022425976460066828) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 140750106083354) (lf 1957999) (lf 1957999)) (lf 3408225))))) (node (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 1035945568885194780) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 1044959917515800588) (lf 13893197963) (lf 13893197963)) (node (lf 1040495) (lf 140752253567002) (lf 1040495) (lf 1040495))) (node (node (lf 10403029131) (lf 8926265372) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 963869282075836468) (lf 11879686289) (lf 11879686289)) (node (lf 6107586579) (lf 124807187578918) (lf 6107586579) (lf 6107586579)) (node (lf 138554908639412) (lf 14765490270) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 83417800140907063963435012) (lf 113258623926350) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716906541208) (lf 1144026463994544204) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224362949183415074970) (lf 140752723689542) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293443)) (node (node (lf 12751945870) (lf 139646903238776) (lf 12751945870) (lf 12751945870)) (node (lf 8412634141899923931268) (lf 1144052852273938516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1153022669206519822) (lf 66527500755045) (lf 66527500755045)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3539307) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 1135032458745249820) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 1022413882368851988) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638077617) (lf 1153022670817132582) (lf 15638077617) (lf 15638077617))) (node (node (lf 81000834017446539126980612) (lf 139647037456412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 1035926878395613236) (lf 1482805) (lf 1482805)) (node (lf 65427317923927) (lf 140749300326448) (lf 65427317923927) (lf 65427317923927)) (node (lf 13872496543863466164312) (lf 140752254009424) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237139) (lf 8053751815) (lf 1237139) (lf 1237139)) (node (lf 9224227824150619963546) (lf 9371981929517390020684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 127558583386206) (lf 69825364451415) (lf 69825364451415)) (lf 3260685)) (node (node (lf 11476967587) (lf 918833285130780700) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 9371981935014948159574) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007725) (lf 7231862348601457147924) (lf 1007725) (lf 1007725)) (lf 3293509))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 9298086849239174463532) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 1022424877619511318) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811091) (lf 990906279042613296) (lf 811091) (lf 811091))) (node (node (lf 1140973581) (lf 98961684070407) (lf 1140973581) (lf 1140973581)) (node (lf 134702859460757) (lf 1026922976333430842) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076770979996205891734) (lf 107764756799556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 208915598884980)) (node (node (lf 12416393367) (lf 119853210615815) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 113257751511118) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 7010555458514021908492) (lf 1892579) (lf 1892579)) (lf 3326231)) (node (node (lf 125905692565667) (lf 102261024309276) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 1144039658134208608) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 990896381558767636) (lf 1958115) (lf 1958115)) (lf 3342673))) (node (node (node (lf 1646725) (lf 94560953008135) (lf 1646725) (lf 1646725)) (node (lf 8707709974640019669132) (lf 1035922479141093420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 140752723329050) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 1153040264211398712) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 102263642062906) (lf 1543675923) (lf 1543675923)) (node (lf 12013854871) (lf 1035930175722487866) (lf 12013854871) (lf 12013854871)) (node (lf 119311374549144) (lf 17181925564) (lf 119311374549144) (lf 119311374549144)) (lf 2089087)) (node (node (lf 14698111115) (lf 139647037456480) (lf 14698111115) (lf 14698111115)) (node (lf 13624729795) (lf 119854821228628) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 1153029266142167052) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309863)) (node (node (lf 15503515811) (lf 981897974504865820) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1022398488668962828) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 140750106050582) (lf 7315497005) (lf 7315497005)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 119853210615836) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 1022418280012775438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 1153018272636338212) (lf 1958095) (lf 1958095))) (node (node (lf 11476787339) (lf 125351036682247) (lf 11476787339) (lf 11476787339)) (node (lf 3557187619) (lf 8043744285419708792884) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 1022435873809694758) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 972881979425620030) (lf 8121147479) (lf 8121147479))) (node (node (lf 810731505810817156) (lf 1135020364117164039) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909034) (lf 9371909871923351961676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832845004) (lf 1044959922079203408) (lf 14832845004) (lf 14832845004)) (lf 3514795)) (node (node (lf 6509797401) (lf 810742494416699420) (lf 6509797401) (lf 6509797401)) (node (lf 1630279) (lf 981902374564741206) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 1153029266276384782) (lf 66527500738633) (lf 66527500738633)) (lf 3506491))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (node (lf 24741897609229) (lf 1144040757645852700) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1022424877485293588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071986469257216176) (lf 855787295105073200) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 918813498284261508) (lf 94566926254124) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716796102272647188) (lf 7600977394952135344186) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038939215151174) (lf 103366441852984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496542763149099064) (lf 140751984640088) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1253401) (lf 117654187327493) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 1026933971449708622) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288357932668993614) (lf 6051198665889813790732) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3244303)) (node (node (lf 8338730055520019054755) (lf 981883680853491740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 1026940568519573594) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 990888684977258516) (lf 909387) (lf 909387)) (lf 3227975))) (node (node (node (lf 598033) (lf 3473789) (lf 598033) (lf 598033)) (node (lf 130304007577765) (lf 1035922479140995116) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 124809334931478) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023669) (lf 1153040263674527792) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 98962489376775) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 1144016568389894202) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 114361826566224) (lf 53332287348821) (lf 53332287348821)) (lf 141304224719069)) (node (node (lf 14564139161) (lf 125351037239301) (lf 14564139161) (lf 14564139161)) (node (lf 2089151) (lf 9298194954321929224270) (lf 2089151) (lf 2089151)) (node (lf 59930430971941) (lf 1153022669072302092) (lf 59930430971941) (lf 59930430971941)) (lf 3277083)) (node (node (lf 125906229469349) (lf 1135009369000722460) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159881) (lf 139646433427552) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 891794096388620308) (lf 1859787) (lf 1859787)) (lf 3473749))) (node (node (node (lf 1384601) (lf 98965106622492) (lf 1384601) (lf 1384601)) (node (lf 4228259855) (lf 1026915281094344748) (lf 4228259855) (lf 4228259855)) (node (lf 14027448525) (lf 103365099675684) (lf 14027448525) (lf 14027448525)) (node (lf 8121131109) (lf 120959031279678) (lf 8121131109) (lf 8121131109))) (node (node (lf 10134659219) (lf 112159112200268) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270054) (lf 1026922977675739194) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14564262040) (lf 1022425980218163268) (lf 14564262040) (lf 14564262040)) (lf 14093884496544365527102)) (node (node (lf 981886983751221386) (lf 1135032459349426276) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55530505150531) (lf 126450683084884) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 120955675066380) (lf 57731273252903) (lf 57731273252903)) (lf 3440941)) (node (node (lf 3288670247) (lf 1144027563506122780) (lf 3288670247) (lf 3288670247)) (node (lf 5167996939) (lf 1022408384273760268) (lf 5167996939) (lf 5167996939)) (node (lf 1941677) (lf 140752253534230) (lf 1941677) (lf 1941677)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 368683) (lf 1144034160575987740) (lf 368683) (lf 368683)) (node (lf 12249124496039062568972) (lf 1022431474152505358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248936169) (lf 140750106165284) (lf 17248936169) (lf 17248936169))) (node (node (lf 7453250302387237781643) (lf 8053293061) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 981883681256456244) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 1022418282294476848) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 140750239809598) (lf 17114783975) (lf 17114783975))) (node (node (lf 98966248267908) (lf 119855693643860) (lf 98966248267908) (lf 98966248267908)) (node (lf 105016045559979) (lf 9371927886321861476428) (lf 105016045559979) (lf 105016045559979)) (node (lf 16913244364) (lf 1044959922616074328) (lf 16913244364) (lf 16913244364)) (lf 3211529)) (node (node (lf 794649) (lf 963864884028997660) (lf 794649) (lf 794649)) (node (lf 98530627489893313900199942) (lf 1035945568885276758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 140752253468686) (lf 15638257893) (lf 15638257893)) (lf 3408193))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 810742497369554988) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898083468) (lf 124809334915092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 140750106263600) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 1135001673023848492) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 918836586618650682) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 1022425979412856888) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 140753058463838) (lf 1007675) (lf 1007675))) (node (node (lf 5972893719) (lf 1035945571099918422) (lf 5972893719) (lf 5972893719)) (node (lf 1135011022429913260) (lf 963883576398102606) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510288977) (lf 990873291277369356) (lf 6510288977) (lf 6510288977)) (lf 3195157)) (node (node (lf 55528357437477) (lf 98964099989532) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489772093574) (lf 1026940569861783642) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007659) (lf 1153022669609173012) (lf 1007659) (lf 1007659)) (lf 3440973))) (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 963864884700430380) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781587041621250719886) (lf 103364428587034) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007219) (lf 936852088934760504) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 1135006071070359604) (lf 5436219409) (lf 5436219409)) (node (lf 12819308723) (lf 963872582892437562) (lf 12819308723) (lf 12819308723)) (node (lf 66526426882073) (lf 14765490275) (lf 66526426882073) (lf 66526426882073)) (lf 141304224522429)) (node (node (lf 32437539397643) (lf 126450683084807) (lf 32437539397643) (lf 32437539397643)) (node (lf 466993) (lf 117654187327572) (lf 466993) (lf 466993)) (node (lf 107598678076771388835266596) (lf 120958896668684) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244321)) (node (node (lf 8412526037914533249156) (lf 981896874993221660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 1144039658134372452) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 120956211937300) (lf 1663147) (lf 1663147)) (lf 3408215))) (node (node (node (lf 1138699) (lf 112155286536197) (lf 1138699) (lf 1138699)) (node (lf 11142328850567661961230) (lf 9371981911925203976236) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14027432081) (lf 1022431475628900388) (lf 14027432081) (lf 14027432081)) (node (lf 8389566549) (lf 120959433932868) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403111059) (lf 112159112495180) (lf 10403111059) (lf 10403111059)) (node (lf 1107989973884518550) (lf 9298194943326812946490) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12765696389844702937114) (lf 124807723860036) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1153061709118619838)) (node (node (lf 1946329101) (lf 1144039658738401380) (lf 1946329101) (lf 1946329101)) (node (lf 55531042086981) (lf 1035953265466703956) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 666610816484802574) (lf 131407277777095) (lf 131407277777095)) (lf 3408175)) (node (node (lf 3825541157) (lf 125351037141020) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 124807187365900) (lf 6107521091) (lf 6107521091)) (node (lf 16980484301) (lf 1153018271965249562) (lf 16980484301) (lf 16980484301)) (lf 3277151)))) (node (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 352267) (lf 138546787385372) (lf 352267) (lf 352267)) (node (lf 121509793849485) (lf 140752723230734) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040730801) (lf 1153040262869221412) (lf 16040730801) (lf 16040730801))) (node (node (lf 42333143965709) (lf 138547391594524) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466531) (lf 98964100350004) (lf 1466531) (lf 1466531)) (node (lf 12544308434414017740820) (lf 1022424879364341808) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023655) (lf 140750642462788) (lf 2023655) (lf 2023655))) (node (node (lf 1252047977019793414) (lf 125353251864660) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 105015911211163) (lf 1135019264605683788) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 15235514462) (lf 53332690001999) (lf 53332690001999)) (lf 3326217)) (node (node (lf 2617548835) (lf 94566053412892) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1026938370838528086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241449) (lf 846761402273316884) (lf 15638241449) (lf 15638241449)) (lf 3490115))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 918828887621337132) (lf 97318390292645) (lf 97318390292645)) (node (lf 61029271347279) (lf 140752723279892) (lf 61029271347279) (lf 61029271347279)) (node (lf 1007735) (lf 1153029268558086192) (lf 1007735) (lf 1007735))) (node (node (lf 13892722831) (lf 918833285130780677) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025317) (lf 927843784262795322) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 1044959920468590648) (lf 135804116066455) (lf 135804116066455)) (lf 2056379)) (node (node (lf 466969) (lf 1135024762163740679) (lf 466969) (lf 466969)) (node (lf 1564735) (lf 981897974907617358) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 990876589812301836) (lf 843875) (lf 843875)) (lf 3211543)) (node (node (lf 88255274378863047984037892) (lf 927843783054671900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 9371981937213971415130) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 120958896734228) (lf 1941731) (lf 1941731)) (lf 3457359))) (node (node (node (lf 1646727) (lf 3506559) (lf 1646727) (lf 1646727)) (node (lf 6936768500368374268044) (lf 981879283209945132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 1022431474957811738) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056419) (lf 990899682509619256) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 102261024309255) (lf 11879456909) (lf 11879456909)) (node (lf 16577454265) (lf 8486484160886587736122) (lf 16577454265) (lf 16577454265)) (node (lf 66526963769417) (lf 127555966140515) (lf 66526963769417) (lf 66526963769417)) (lf 9445872513900345131228)) (node (node (lf 10404368996933625331722) (lf 138547391594592) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 97322144410151951708749891) (lf 1135024762163740756) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108474179749) (lf 990896381021896716) (lf 128108474179749) (lf 128108474179749)) (lf 3195173)) (node (node (lf 6912548903) (lf 112158239719452) (lf 6912548903) (lf 6912548903)) (node (lf 14564335817) (lf 9372081023002843512934) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 1153012774138593302) (lf 7315693645) (lf 7315693645)) (lf 3211609))) (node (node (node (lf 1812062219) (lf 117653515763719) (lf 1812062219) (lf 1812062219)) (node (lf 401453) (lf 9371783757939645825076) (lf 401453) (lf 401453)) (node (lf 6107603027) (lf 140752723410980) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 140751448539216) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 1144026464464650316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 9298086866831360507980) (lf 8120639513) (lf 8120639513)) (node (lf 121510733373595) (lf 1022435875957178438) (lf 121510733373595) (lf 121510733373595)) (lf 3162371)) (node (node (lf 12819062927) (lf 1144040757645852677) (lf 12819062927) (lf 12819062927)) (node (lf 125907571876035) (lf 126451891093588) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394310) (lf 1153012773601722382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424565)) (node (node (lf 7046897705) (lf 139646433132572) (lf 7046897705) (lf 7046897705)) (node (lf 14698520779) (lf 1022431474018287628) (lf 14698520779) (lf 14698520779)) (node (lf 8523735143) (lf 1153025968546758682) (lf 8523735143) (lf 8523735143)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p31558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cda809d0030e2d4046073811c967b404428c851b0a3a2cf2808d011169614945ce50118a4e14a459b4b3f967e14ac5c44b439726147c5a14b358a42148c59a4f3d97a22ecc2938b9a8e473cf4391500f808a011c17b4831907a20c4326477d90961df2806c72f0fc320d43f0500b8ea61cae421872aa013066c803c7e1200b20d43ab4fefa00a3fbc5c850058a4e14ac5a05003908a1c8a800c12d05e53ffe19f82ee9ffb011402382f2971714745c54ffb86da12627fcc0030e2d1c6e02a871b0fc53fde38c88350f853fd64b9897700e93fce06e80749d8f3b1c1ac4ff1829e01d27f7c52916753fb6128833a9fd7086c1894fe9826a050c2584f159d9619dc78a4fe783ea06f27ebc6bd0a0a140c2e58fd69fcb08840144fe38bca1b227f0c7910f361fc2377c6b50a3a1bba3ecc83d0fb13f7e07180749fbb1e6c3c848179056205a7abc5bb1eae1e327edc27f04ed1bbe1a186ee90ab21543c386eb8d661bac322830e9fb33c2c4234fd78cb61be27eac4830a3213ca7e9cf6d0bb13f4634885ff0dd13dbe2e786630a0d20064008f6e9f9f083c1834fcd90ae1e527e5c46f08ad3f261ee80749f8f11742c2862a9d831afc75f83291d820a8c1528f7c8e93210c3a44fc58e36015275fc6bf0bae089c1148ebe9f87120c2584fc18af61682389c7130ed53efe2f6862a9f7b1fa43744fbb82e608e2411c8230b753ee630686f29f6f17bc2028f989ef31a6437948498d7e199c15182a51ef21422385c70b10913d4e14e8f5e8fd31ad442a88590e261c2c42387e91ea616a43644fb582a63ea27b2c6b507da178c7b24fb390ae1f9a7b7c6b509ee13d42d78f6e9f631acc3774faf8d7e08a40b683289e2f181437748018d62215442c87130e16211c3f48f168e1f1c3c4004f6b86923daa7d6c6d71d2d3eae26784b09f531afc14e834906493e9e2e68fa289d30d1476c44e589ca01c42744f8b8d7e3e2a7d2c21105113e8e35f834b1d753e8635f834b0df13e7e35f81691da93e76350812d05ed3e6e35082f6899304b4261c4c90cb6130a7ccc60f0bb13e5e203840300511b0e35986c31eba3e5635986910bfe1baa2bac53f0ae93e4e2a38613075e1a742c14f9187f63d9a7c7c67715153e362f186cd8cee1b327c5c1691d793e2637d86f49f0f081c10085649f0b151c2a581e8903b1c4c40e85ba9f0716ec423885710393e062f78f2f03d11fbe38787ee8f3314a43598f810d86211c38987e710aa1e627c0c52907e6181435986370c761ba478384f29eff212c3f44f7d88163de27bdc09502d63de620480289eef088c7aac6bf053a3d527bac40107fa00a27b9c6e91e0f3c1c3f44f71902a216a7b7c6430dd13db62a4854b00513dae35f829d06553da6349852b0dd11ee641587b89ecf17ec7934f6590b21c2c3f488550e26211c361863b09e53d8e35986ea9ec3151434085f10ac93d7e350812d05e13d767a488549eb31acc7ac4815907a20527adc21d04e93d6610b834504fe1bc47a282749eaf20ac4114f5586920c8a780cf010de13d4e35a84f30c761b1a7a8c47d095d3d3e24486a1025a132a374c6b30dd13d360a783069e971f9c7a4c857108d1de641587789e8f1acc10e834704f61bc47a2c779105621727a1c0ef02251c6e414871a81f30a8433480f905e13d061b083b285ab00dc10081a503ad0b2e165865705a902b6019825101593cfe39b8f3d908a1d5207ac4890a0503ce07a80f30cd13cee14b83229e730a541784f37806a052c03a4f358a8e15f42ec4f33834a07521b3c04906ce0fec1d84f31808e08840f44f2f840608041304f2d863e3cae0d5822a9e530f441e9842c9e4f1afc11185d89e4b184c1fd85d89e47011c1028074821f03c40874f2181e2052c0874f1f87fe176278ec04907ae01d278dc2570ebd3c663af80af0bf609823afc0330159000e422875e80030024001800100aa0e5c38a87ab90861eaa365c713108e1b2a78bc4f509ee18ec78ac5a90d951c360dd870c9e271ae42f886810dc13bb61f080749dcb169436588470e261e1c416830f0b6a19322d2c5a50b5619341878831107a1e2a3dbc0ef02291dbe35e8eec8e1b0ddc33d80a10a7a155c404870d0ede1edc77285b9082d3c4603484e6904b1eec2dd870f10493c3e23e84cf095d3c360b1816700513c2e42b87869e133bcc29c4f078e16216275ecebd0a113c161d480289dcb179c7724f038d660d1c303821d0dde3c0677383129dc314f433e85e11dc13bfe09684c49dfb0a5c1694efb899e14e22b1c5450ac53be635086689def1af41ff85068f331acc30283f30dd2190c27947118e221e6277ac29d0cd13bce76287fa9d871acc7614ef1870200a2777c6bd09123bb620285009daf1af476b4eeb8cf217943624ee98d7e0a741914ee790b21e2642587889dcb028411d4ee3851a0c3a770c1bb0aad3b7e22f85389dbb1acc3f387e90e261c2c42388590d86168c3744edb8e56210c3e04ed98d661bb442c870b0fd20fb42f38ed30c8e13ca76bc4051dab12242844ed38d66181c10b86eb103f16ec42c884b103d3b4633685e30d893b3e269868f1d9b19cc17d86aa9d971ad423f84f29d9309fc303834506b21bac763c7951d8b215c42a4ec38c0e0d143774ec18a0e199c1944ebf8a0e3af6247849100513aee34d86f89d73147c1f48395088d) (ReplayFast.packedGroup 6 0x208283cc55320ef126483ac7d1101941ce2f186c4a0e317dc28586de907b117c41e50298bc640a4837cf4b0d8941b62fb86e0a0b3134c757505189b214e2827c789105940a6241901d87da13ca808c3f309e53fae24c8fe78f9a1faa7f1c67109b21a9a7eac4890a013e261bb85529f03134c35347bd8f7a3d663ec84ae9e93085c40c4f4786c20ed278cc5870d4d3c5626886a69dff0fb47654ee5805640a2771c6b11dc93b262a2904e9d7b1ac478a4eb9808e3e0242bc6bd1d79169e0198f188b4b169c2d2484b8d663b22422c6071eb1210e3038f46907b180475c483b8a7e416241ac6b320a120ce3508efe905b1adc771482b807a4042414c53f2039209e3598f4890471adc7f548218d6a3f5240dc02f1fcd20463588fe2900f1aec7c443138d6e0c4a2a9c53d0aa5041e01681068ae314fc2b841bf805e06fa0e0c02f038106f601781bc86f700c41bd437980620de21bec03106f9029e01580a6814700ac05140a580560292054c02b0151047601e811c824300f4090411f807a047a08dc03d0235042e016810a817b00ec05e41e3807e078a086c02d0219070e01781c2821300b4084439980820e621cdc04107350e5e0208396873f01041cf439d80820e72376c6b30dd915ce29f85728edb212c3b647cb90961f2a401c84b100d1e7642b879c8fab215c40847c590ae1f52382c8290e091c9e41487268e6320a439847b190521f123d7c8290f611c0e41a87028f4b20d43d24741906a1d023cdc8350f5d1e0e3cd87828ee71e6c3b9471d90061c723edc8030fb51f4640187d08f77200c3dd48199056208a1afc82b06bd202641e883a8eff20f43bf47cd907a1f323d4c83d10111e4e3c987a88ff31e4c40d47e58f261f923e3c7930f8d1ece3c987b28fe71fe440c47678ff21d9a3b0c7f90ec11c0642287008f4721143d1474b908a1d2a37fc8430dfd1e7e42187f28ec7210c3b1464d906619323cec82d0c9916ee41385ba8e3f20842dd435f8f3a0d7a38ec79f06bd015638f80548e2f1c7402a47158e2e0152384c71500a90036384800c8e0b1c1400647078e0e0032381c70300191c06380800ca0d70ddc2ef867b082e026413381b10aad3c061a386070d66056410e8f008f231e443cd88610de13c5e3598f16861f1adc18743118d6e0c4218ac6b706291b2635886c89da31ac476846f18d661bc227bc6b509ed13ee35a84fa89e71ad427944f58d6a13d227cc6b509f1155629e85548aaf14f42ab470d8bce1c32825c5ef209540962a390249b9711bc6e5504d8bda41327dcc6bb1f713de635d8f78815b037c0564f878a8a3e1a7a1c0351e853d060248f409ed318147b44ed58d7a3b5207ac6bd01e93cee35f8f3a9e6708047994f2d81263cb2790c0351e41043e01a810ea0d3021c78d41e9808e07a21dac04907690ee602483b8876701241d943b180920ec21dbc049076d1bde35d86f68deb1aec37a46f38d761bca37cc6bb0df13aee35d8eba83ab00dc0ea45058d7a1412281c6bd0a050cae35f832a8a131af428445018d7a1402283c6bd0a0d02ce01980b2815f00cc05741af8a9606ba1b5c54906d5045601a8114822300d408840c38086030a2c1c5470b051ede01a87b6816300cc05840b5806602d2089c0350225045e01a81168acb15142b245818a8e16022bfc5470afd074e01b81d283b700dc0ed41d7806e075a0ecc03703b10e1e01c8386870b00e41c2438b80720e2a1c4c03907110e3601c838c86471afc19143258d7e0c92193c6bf064d0ca635f83289dd71ac477545678a8a159a2b4c5450ad11b9635c86e48dc71ae437146e18d721b8236fc6b90dbd3dbe35e8f6e9f0b011c7c246ff8dfe0032048c0910bb1419e02a81070e6e1c5a832c3b50a920da433450638cd203fc82e50618ba208a4113866920bf122c2468028a0bb17442e780971ed9416e72d83571c6d41662ff8572a0af17840dd8234a0ab0a741a48f9ca0a7012426150518c061a44378504f8a9617440eb8262a0970a1c8254e018d221a4c5d24dd79bae148c2908b3a9baf2d242958b9a9ba337dc0b98d4a9b9f101c06080969a7f05c40bb8d3e9b97183c1fd84589adf375c0bb8d6e9aef37446bb843d1b9d35961bb8dcb1c0205d46b2504d8c1e11bc318504b8c1e11cc31850318f221e6c81846cb8d621b2a824cec51009411e33a9045843a39c61a386070f0f1ac473847138e261e1a821c6750bba1b1635886c48ee320ac3b850419c2e37141548e5aa07f0fcc7654fcd872a340a3bacfcd0ee91b1e35886c69dc70874771503d83ba09f413a503b8c1618b27a4c4830a4e13d2738c6c510ab3d2442a4e6b9cd639c23dfc82b0f7d39ae2a88e6aa073149c3744d3d82e205dc69e46cb8d961e1a81bc8530e220d6281ac4b50cd140ce14682aaa06321847ca480b85561e06405882b0f0140be19d82d2a04309fc810502d8672099a815c1ed1925404e8098054a053015480980a8a04f018403282889a7300cc01b862d0b9a098a69ac035006600e469c85511a6940963058580a0473c2c3ca5021842e09d23f3c7e710ae1fec29c501f9056202a80ec5ff0ae11c6641a871900a91d6e3e3819b0f261d6a80dc46b1fef3fdc02a4ff980aa3fe40de5019901220f44265017828e01d280ac7dd0e7b210c39e482f909620bc3265005833640143a04737908a)) (q (ReplayFast.packedGroup 6 0xc40178da688c7118c027846897471a7c2c14b8b87f611bc30785470a8a2e2c10985a107ae11525c5c6590cc617442a3854b0baa11bc2f683fb229e183c317820f1b96010c8a980c102fe060422a91670a123d1c1a7843104a23d545c58af597762f745d18a2b15ea1a4c780c5271e012e2e21c840d08de151c30785ed0c5e0b6c2ea8dcb03020fec22a914f0086152c32c80c122ce3d1c8a683bb22be083c8a9843104a2036c1a7807102fe2e2c183515f9a12323c68b8c4d19e600fc0f980d50266457a5c5c3fb0cc61424237860f171611528bfc5dd22fb181c10e8786971711bc30785ed0c5e19942a38653171613442698b6ea2f70f2c68751778a8a152421883d10711175623783fb0c1e175422a517199fe323c2b78d169c8f1d8438b45d588de0fec723860f0baa45c48ba46bb8d761bf28bac34f0df945c62f6856b09463d1c216833f0d721bec28586d70bb215242a283b507ae3d5467091711f2a21643c48cd522ea45dc50e8ae9176205648bcc21d062545de2c384d116d945d626784d322e706544fd51718a8a45a48b88b85099e33528b8c5450b0e45b60ca8a28a2d32f3c2c38bc68bab11bc1fd860f0baa11628adc06b00d20c1a771c6cf0df917562f6846f07f615ac72384a31e8e10c404485d10baa1a54024838f229e183c19f82f901b205fc1a78f290c5e161410983d71e3a3dc41da802706d20b7c16b8349060a215c8aa86690cd62dac8b48be115f63b8c5554b6b890611f45b54f29841e456a723c34f1c8d1dd63ba83589c8f0cfc1c7846f0c1e17b4794862f0b0a3dc41fd856b07ae084c2d084590a8a01248a782f905be0b5c37e86b90d0245542ec8669011e417c11080bf1e3a3cdc182916f22d245b472351698d1a45a43544e4794f22f3c13f8e4b0a6e391a8b7d16f155619fc5c2516d9ee21b5c8b6868d22d21aa48b7c6710ce62a328b6ca7915562e14519916b84fe04146d55169907e205c3018570a2cf417c26250ab8cf242aa7b8c6911f2a3dc44144f2988de0fec3078f2922bb036c22c4f29869e3ca28acc21d04ed3d1e1e88f468747083c02483fb229e0ea41d18075028e131432a86670cc645648ae9163871210c28abc80910b53ca637e86b9041e1894024846f0bda0fec8a7860f05ae0b748ab83050d0601d41e88f290862142c36b8b8b0bb2090c1444b8b8bda11bc1fd914f009201d41e8843107460e0c1dd840d0a964584169811101ca334421c9163171604743a187b101aa119a8b2c19f03792e2e6208c4718a631442a88b8aa2c7012c23387c30e8204840a08c4ca2c309340ea515785ae0b7c37e86b90ad6083c312846f0bda0fec8a7860f060e01c48aa83a922ae45641c48431229a45728afc0311fed45762ec845922b7090c8a95159809215142b285d90cd2069c22c808f20bd455e3678681071210b28aac6b9009241947a386cf08592e2e5d08b8b1729454e06d8288a2a319d4361514f807200cc218514d8a92198c1da8459030213128a5c6bf053a3be28a4c14d022d451e32b8328a28b3d74364514387d23d228a0cf5d0d8d44fe23e849aa27b184c0f38582a2771cdc39f513981b202d289bc76d0f2d44d608282aca26719b436351318cee420a897c29d06960c92896c5df220944ae1468310a2530fb420b5127820a127a3a8cfb30ea1449634586eca247178c36451218c8616bc279511f90be21447d886ed0b4618dc36246f58d360d2c37a511d82020be4167511b8c261a741d7857ea23306ec33e8554a22f11fc34590b6a22b181c7d851138cee1b1a888c6830dc1443e17c82f0a21b1a34418510b853e07a2884c6850cd10aae0dd82aaa20f11fc27a510586ee155a881c1d105a5440614b90611e7543fe78384f69f2f3e5c2ec50878d0a421a87ec6c51eba1bb2864c613219143ee3428562a1f316cc27950f7810a00a287ac6790d8943ce26884b0a1e307442b250ef852e0c927a4c6091e9143b61148326a1d719e436350e98f3a211a873c0731fa701bc2774fab88fa3eaa0b6c5d704c905ae0b6816b063e3f4a872cf4b09ed096612c85d8a1c707442fa8568a1c30cbc37250df851a0c5286ec8090f15436e26682f90d55436623e8498a1af088c19150d5879a07fc7fbcff708cd434e345866d1db9434633a86c4a19f088c79d50cd81121d7a865c47f216d43261d78454a18f0d941c250c58d2e18443794edd9dba13cc2d485af21871b147ae86e8a18319fc41850b78cee3af476e84f310b242da85fc79b0f851ff63fe87fb0e163b1485ec6c52177168c37450b99d8a13cc85bc5af0dd11f3e1bb85df0cf611f424c87cf0f92407c3e28553095e42d62c2838f0afd42ce3f784f4a1631614857c4cd0d4d42b67ae86c4a157041424f86c521531f4442850a786c20ec2852c5df099e19ec23e90a386ee126420987b90f9d4286337848309a242226edc4971bb5427e0828dc0a13b3dfc279437986f21e4c02a509b8be21a0436f50998cde154a74cc45f06ee3a623eac7d5106d0e0e2f983830ac5425e17c82cca12b17c483e508986ee4222849c70b107142460a784eea11f19bc2c386a89dc70a34771508d895e1f643f5508b8b0e3e262ef8f88a1133fac77f508783a20b32842c8591efe3bfa841c5e50d893af67bf870b1d794206380872ca0ff047439e8708a0fb1a042b1507b87da) (ReplayFast.packedGroup 6 0xc8a90ec569041a158a087c14d021d486e06f80e30861062e02280430315485e0b48849242d486690a8328a42f05a490a832a9093199c42452158bae089c1148856a427120c27d52118c1a3e8a8e6c377239942de23f8529216d483e19f91f6a41b0fec23790c8a1e343c441b520b8df63de2904c14909dd481e10191dea40b0d2473652038b0e425a900c32f222118d641b86aa8c6718d42de8632a3ff1bec37a51fd8d8a3d2c80847e78fce404230ac6151d7547ee30a8fa0909314242058848a15b42b47b151f9875e1a7426050398d2640e28fbcf9f02d2175c19551f586964682792c16906493a7e2a38f249bb73a7c6ed8eae9deb1afc77a51f39fba21847b151f187fe3b528f7c6eb23db211c36351eb82d22a9a8f4c40508a9479e37d86e0a3cb1a6c8f1c60d069e201a8dac5e105f606ec8da51e182d23ea28efc0e3051147767b185b1061d12563bf880910620ab424a86aaa3b70bec819430d8b6a0c3441751d985f61aa28ebc5970c1618aa7bcc60d1ef147563528498a3a7455c7b151d1a18e0e141b084c0a39f407c3f651cd8aa6104c8e5c7bb101947261ee838ca38f0d0c57a51c58686086c56a51c38fde21443645023a0460d628e0c21b061d46fe30891bd869e3aea84bc85d10b6407c40485550d5206c484b51bb8cba0b328dcc2971dfa0b348dbc14b02212a1e543885aa36b15543548803900620e2878cec50dd117d62fa90f0a2031afc88041238046007409191668e671ecc39951b3a35a1c228d8c0e7021510de2de85cb086110be21b85c3085d10ae215841f0bb11d6e06a875b08c946be06a8757033546b639e811aa35717142eb8432a35305dc08451a781d205c40844113857a044a8d2c6850ad1468e3d98746a343184437c519f8a6e3aba8cec07300de139a7dcc69b1f71466e0f98ee4a33316f42e58432a32f03bc088519587861c628c9c5f90d061b92213c41b084e17628c8c1f7005e00f409a8fc485eb0bd432e82eca31712ac08e5187889a030a8bac0fb0cd145ae14a8668835306a40eb51638aba075a8aac4b909d544ee08380070145434e25184e6a15703c4088509f8abe0e227e4c6a109893ca621083849e0303a40ba81088fef1cc43fb4ee3810e02ba700c73d105536960e08bdb83c61d8c3ae4bbb80f202f405290030e592e36083913b02392e2e150802896ff02f457ccbbb0e5d1e5e075815f023a1d043a646eb9d8a3c2c37547958f2e1e543c48ec50dd52bde332865905e52bd635b8adf10321e3442e86ea95bf19043248ad59ec62b26773830e954f10142844a93a0be459c26081291e092a2e10481d694eb082c0ea4a6782664534075872f0e8204722b5c19f0382078c2a6856b0b4128f601c8fc88bab0f2c29b80d5203515e62af838c87470e8c35c9174874711bc30785ed05ba0fec22a804908b22e2c8a785d9011e15e416f83a3086610b406c8f471516459a1d1c3a30a1645d21d1c60f08de0fec2f68b8b0bb211541d1862f07ae15e41a482df042a16142ea833f05f228f41a782d722aa2bd45338a7508fa11fc5c64a7594ea2b7c57b8af9170a2b5253aca9317be2e945de8e011e0228b2533cb8115262b22527c7cb107128f6307846f0bda0fec22a8459074618bc10983d7171617642bc85a10692023c10a82dd0b0a01242ea914f067e0be48b384c5034e088432a847b0ad20db42148ee3069e0c1c0a58a3d0dae29d45538a4f16fe299a553caa71e3a2e0a553cbdb154e2dfc50d4bdb953a2dfe26c8b92954f04146d58da5046234ca53aca73154e2dfc8b58a2a947b28f45ed8a73154e2dfc51585e5215528f653a8a93147a3c7457c4a7597be29d478ec68b10953b8e307846f0bda0fec22a8459074618bc109914f060a02fc78e4a938cda3ca43634a8790121aa22bcc60f08de0fec22c85ed171617640478455074618bc1eb82130b0a01241c7914f075e0eac2bc859722c6036478e8f3702fe0e242168a9306922a1a5c2c52721a52a4e42b8a8b84421d7a543c33f05f22a2c5438a930dce461c3498ee30dda0b5c42d86690fb2202423d84af15b6134c5b686710d512b6e5e284cf16f12a4e5438a930c722e12549ca93069e2f5a549ca87067e0be434786a910721e241a78305154a20b45794a87973e2a1c1a78ba0950f0cfc17c91910ce219cc1828a8695170cfc17c8adb0dce1bf436b83051516462c8c88b8f17322d745048a930a3a427a8c8c68b0d52463e41b918d9d8a46228c5d18b151719ec33e866f1515462e349918b231e462442d885910121e243548ae9105a2a7a8c5c6932316216c40486a913f606545b8518b8d2646263038f6295b714f456d8b85a3122e128b7c68f09a614642574b8585f21bf436b830516d645bc8c6918b179e2e148c7c4cf1725462e35b868f0d5220e4417828d23162a8a8c6caed15f6462e2698b9295b72b6c8c48baa95b705fc56d91898df614425c9ce830a6a39f256dc6fd173a2e4c56d86d716c2283426c81591bf1461e2908527175d46163ce8836a26f44dc1ac4f29909a211c4048f0b0d521aee322830e8747183c23783fb08b22e2c2f686250d76176479484310c1e11bc1fd845901b611542f682df23060e8c7a346bb8d721aea8c1c2df05b640928c0c0eb0235457e0a582b9060d453603f80bc9b4f0f2c1e28e3a97771d0408d4469805a))) (q (q (ReplayFast.packedGroup 6 0x286263dcd7f24892a1e543925492af2a1c135844306620ccc2fc825704a23b2492a85c7036a1b5c31641b58a8a194c36f81b50b0e2b9437d9169068635f20dac5450a8e2b9c4aa895717862a7450d858f0b2206340c887170df61d9c5e5834318f633ac0da82db03c632427e9cf0b0ef53b264c486d71b0d2a1e13584430666171c2e785450a8e17e454385a100e20f841ee83071d921b5c318825108623f4c91d8a809fa7344467d841118113b2632986df0c4a361a543ca870dae48b2543c2112479299e17d8a871f2909ae2a28547206209ac1ef8a671fa616826c7c9b50b0e26ca60dc2d515ed299e818826b07be0ccc2a2854b0bf213bc8a4806f029e075c53386d70b8e15143168251198230fc63f922b18120aa40bb89b294cf0ccc2a2854b206209ac1ef84ef00de075c27284a3029e052432985f90dbe15242a283890b9e299c6c7843496b3010401e8c4894cf3b242e884790c5210e413180af010e02146518c63189e306c0698a6684d740c4221833304d601c403983e1060e491a135d031088615142a3826b16b2188c91685a096b313645ac86291a352d662e385f9249d09ae2fc833320623b24221924d24a2134c929925516b2492492a86a500de01942e385f9050a18b436b8cbd19463c8c16e8c9104d633aa92acd210dae34aa929d2532061494681892511a2e494e311922ca4a3171c2fc8585050a493e31686d71a2549362a485450712151c2a581d70b4249346798c791a2e15440ca89f6a49b151c2a285a109a6493436b9243060e051c9248b591a55493626985470a8a168469086a5197a2d64183924b828e49225acc5450a8e2d6c2c38b58a493196433184c4a48f491c36b9242a48f3484922cd130d4a32f2921cd2b247f346c3528cc0a4770bec66050318bf248ec81885c70a8a151c3158631050a0f8c2d05031a476110c19883330b8e15142a385f90dae48fc69086fb0c5e09f41288d7f206228bc4da89cb0686181c17d821d0f2a0d62818c5870d1a26cc51489c90bfe0d0c8188f62a48302fc22c523f8a8a151c31283e30b4248f61098d86a47748bc36b92399a1614dc6895237862a16e427c52358a8a152c10681d6a0f3177c1bb9078a46733ec24b8d1aa463146424184f4a17f041461f4fc18a8a15241c44ec980c201ac07080e31d9121be435886f00e9110e7e086d7088615142fc90bf144a15142a3922b245a16841f183e1245f346c29b8d10a45b0a141098988a457171c2a285490c5618b4695824b18fe154467d92298842489e1ec8386a17f0654221504b850a084c3164fc188860cc419986530bf21b7c37d81950a8e28cc4db89cd1f8228aa818d04f10b13ff632c86651ff914ee01a853a9953196433285470a9632a27e6c14b022d3f061a39031105936566018177186d364665f83571949363e1288d869b1b15142a483db0711361e65e8357194535fe601817702e630dc0878c629afb173c33185450a8e2b9454d8a1917863e5442c87892256054c0ac8507175d35ee0a78075041e082c1314d7981c211e2681c6590cca151c2a5806f029e32a60f482f298a325642e7866315a21424610c16702c63db24acc6590b8e173c3318547008a010c02489590996116c4998d7912112cfe10581d695a31b9c59e8b3e931333041ab8ca89027340c68a84ab18a115c610181e88a7703c40438f6c88870cc45748a1d06662a7c2a38bc90cb2173c331834123c62f3c22186d71f2a140442c8bb10f12056489544438a8e2f2432c91e3179e17fc348833115d20d0435b8545178a0ccc54f895d12b6171c2e7853b0bf21ae42b885850c5a18ac13e82850496038c7c2821d105a1e347ee877910c209dc13a86f1016e15bc409845b18ea2d1c2a784431031204e32c86630cca151c32983d320ca01d409284c5029e0bca2b8c547179219648f18bcf0bfe1a441988ae906820ccc54f85f913122b441c78571209e204a568c65923c62f3c2a38bc90bf22b445a38c21173235e62958fcc9843196433184cb09820f8c9044ad18b8e173c2e885450a8e412c22d84550c4e0f8423785a1041a098c04280ae9313151c5e485ff0d22171c2e7862d1a4e09f4416878d0ef2205c8ac8829016e0e3c222845b168d25b634086e48beb1a142fa49278a4e147456948d595a2148456e48c787ae235207cc03d01f235ea38dc71b09c112fe1e5853108760e5c85f846485931ebc3f140f9807e35fc0208d9101f20b846c384bf0d0a124c6ca88c707ae0f446cc82c91b1d231e342803f1afe01046c885611b1e23546cc82c98d4a1bdc4938d7d092e0b246bc44bf8082364425f84931b2912fe3db8d79007e35fc1708d8701f201046c888c7092e363c1e884be918f00fc6bf88c7055235f416a855d1b321a9449344bf8f6e35e407c80411b220d842b0855b097e366246ac2071f811bde352855112d915861b08388897f03e401f8d7f05c2361c352892711aa125c1548d8f1afa15841c440f98082364407c8493829212ec1ea84ea86d3101422c40f99b2a00fc6bf80411b2201146108c1f05d20bac17382e11b1a03e433484bd1b0e0da424986f7097e41941dc83d3080a183c22c44bf807e35fc0208d910af636643528345131112f625e84bf0cd148963aa8737020d488e0d281d2a443037c3af516f890645ba90fc29d0d3e0bc2191c2a3044e) (ReplayFast.packedGroup 6 0x30d20a8cfc50e720422086c1b5021a331425f86650ba206d40a883290a92151432981c30712333408685cf049a0b344ed8a23196245246708c5918e2332466a85510d4a2bbc0ac8bb71daa2b6c5cf44bf82a206d425f8c5902e62fda25fc5f9036a17444ed826482a306d42e885f902a212fc133820904c912fe2fc81b502a201ac32986e5199a171c7718425097e082431744bf8ba20a1413041518bf2194c0da86e503860434370815100b2016c50d8ee3084a13bc37d84be9437016c00c85f90ca606d42e886650a8a152c1338c2703ad12fe686895912cd05462a285f90ca606d408685d10cca152c50d815100d2037c85f41518bf206d40868a1b0a92151432986e503860e2466685d1190e01d409784bf010e14ec7b680f702a213942518ee3084a09345a2853b196233846168cc9188a33440ff83c9007a03547008708897f04bc2fc81b5021a15242a2865303860e2466685d1190e19942a5826703ae0a9c16780f1029a3db40468cb119c233245fb8cd518260f3c0ff8031019a1a9401d84be990f00dc01982668387333408685f90ca606d437285d10cca15142a5805f00ce01b403880730776321c50d81c31ff242fe13381d721560b3a7fcc24d0a76199432982cd1b1f3384658888f1b1d070e50d822d19c232c40ff813f1ff209340438ee30a7631c47b68429084a42fc44780f719923344622855101aa00f40e14ff9a15640c250dc5d10cca15142a5865304ca098429d8a1a990f04340da8cb1190e06d47fc8a2300e20434329866518b205cc5fb824d059a045a7fccff913b706d466685f90ca61b84670862913b6334429a8cdca2e3033489dc07b01453fe60da810d1989333608685f90ca606d43708625198b32c4643c35719352a2e2a2854b151531460a684ee984f04441674a1b859e075a4abc145232d223e61682a918e112fe7e28785060104364ab810d0a8e151410985a107ba0f8c32985f9036a1b8454385d10c4a098415e826507ae01b4033805f0df6188c25f888f0cc6196416e84c70b8e173c68684551442314466e44bf8cc619643328a23010e3b8c7b6840d01ee0bdc26383a3097d255e08686530bf206d4370862505b6223a25fc957184e30cc6188c2f186a30e4069835b097d255e6688cc919aa333466e849712ad223e64d83551989063e21280ae821b04342fc8653036a1b842e886e50b8e151c2a5822d111e286c317820f049a0a1c75c818f13b6065c0cc8c87054e0c1c0a78d0c9b1f15142a38d8f136d31a62a2854924552f0e0fc81f318d1070e72381c2968b00c40178c7283270f341e48cf0831f15142a48b45029648ac18382a71786063c0c98c8798e23344643802f03f20f3401f8d77833e3fe25e1c5450a8e31c46438cc91aee154463d8bc30ade33326bbcc7119a2321c66a802f03f203541e6803f033e05047fc4b458df6196433186650a8a151c2a4865305a6288c54383071dc6053c0a3850b05ee0e8c6bf83b3098e343489d8b4522d22b4466e4b45972e2d145e58b6f0a5604146bb513b8a8a151c54f8a9b0b0e2a7250dc5d10c52109407082611dc630a415e82a71436288e616817118b1286e07080af010a3b8c4ed8197033230b464d8c59182600b40fe80e90076041c39a87390e563f148a683bb087235e2447c1b519c1077e0a590aa821b17e432981b50dc21744116826704ca082c61482bd0c520a9c0ef854b0bf206d42e882670416151c32986e104ca07a461482a70c520af42e785450a9208b4447840d22ee0e241dd83db2062043467089db19d604e44ee8a1b0a6e13645ff8c8d1136466a50dc54722e2323c60088932335223e2a28549071504368188ce113b633ac0168139021a1ce439b888f13bb033406a8bfe911f15142a389dd144a223c511858d1f8927764ee8a2b113616247e249dd8b0e1644449871493b7286c50e41df8a96151c0f485cf086240c44ed8c3b180e33e46878c930272033420883c5007e3b940ef89dc93b740c44ed90bf186633c45ff8c8d02720f24066913a93b740c485f80d5079a276c6178bfb191204e489dc03f03e61c6438a872514331cdc89d49dba062151491d8a1913b614d42088c04a4770f3406a8547247a2874515889b13be162491d523d879a03542a38a1b0b0e164444989dd2477065c20883770e2a2f9c39b810ca45b0074088522b88520e2a85fc02d006230ba818cbf702ee30b27a1c2bd18513b2668785371a2d35fe04280c29afb334429b8cd49a1b35f468485331a1935f629b85351a2933ae61a8537186531ee0a78c2387aa13ba5b3cfc50eb2066a595c74302392b2e0b88c5a950f01c4039830692af10ec2528b2a92a727ec5b38159159512fe25284be929f03c408a47238e46066a234c54b05aa075c0378f4315ed110e1ec8fc084d715142a382130b4201c418341b584d6110c19883330ba215142a3854b0bf208b44ab8a87143606340c8894f1852098c0da820f0dae457c18380711f8211a463d85870b16163454d895316da1c54082800303d2308c61281e1037d31ee2a38a9d217e2dba614c5450a962cfa4a7c44304d62a1c50d8191031a255c199854718f61b5c91f89892292092c4a78a9d05f62fcc0bb8c28929f15142a3854b045a161c2c5858d1536254c4a78715050a0bec00181e918da06fc0f08c82943715142a38a1b0b0e)) (q (ReplayFast.packedGroup 6 0x4a3a96bc3d725b1475e10692d68aef0f5c2bb5163841a458a04bc401012d45960f691649a070524681517182e645c2089c14b022546862f491d6a27b1a7c89e51618412458241dc691107520ae098882a90531a4441448078c1a201a227c085089d40ae06d902a81f300ec07c456187a215826bfc0d91afd18561a786148d2f1a5c8d050e38d0a438a853c3d1214d3d061e88f409e6700dc799481f8a7e207c7ca52c385364b0a6d9c1771b654bc61988f54a5df1e3c8ffc7ef09f1476e33991daa0470d048119252a3e73f7442986c6a3df3c2c18743838b3a0e0a134c26922bb2dd4888c60d237941c6199911085db18348ff426993ea0bb42d185ab20e22b14134915d0c8a0a3437a8a8916c647bc5b9850b232547be1a185ab0b46457431e91eea2bb0d0c8ae4269a0e22b141a1826915120a348aed2eb0d162dc28a0d2810afd09a658185e316e6177c5b6868120e22b141a182ed0bb6464c19985f503a2438c78985970b3a1894134838516de09840449287004a1a4403492eb02220a2c169507185da41c458185e309ee2dca838d07116e1426e8a08f62a0e31afc176822320e22dcc2ee8b6d0a8a4afc59685a30cda1a2c8a092eea0e30bb427bc3311eed0bb62d185ab149617942f385e116e62c0c5b6868109ee1bec5b88b750d1627d413f834510963d8c17c82fb10ba2a243bc829504ea07748388ac506920cbc1768957059d41c62d18f6310b21e242d586f506262d8c0a983ff106b142c28246f5868605648f9831289ef13dc5ba860d1496179c58185e116da17945b9868120e22d8c78988350dea2b1241ac9f5149617845b685450bca2dcc35c85a90b560c240ac8341066a0c4c3c787ef09f211ec34d910889ef176c52585e7160617845b685e516e61a0484d92f116de27d48388b6309ee2b148ae883516594bc62cb91d70842158a41ac3450bca2dcc2f38b030bc22db4340907116c614a42d48691106a211442c81dd1efe13cc241905516ad457652585e7160617845b685db0c1e413423783fb0c56167c8ae828889ef16a42d185ab06860564189878d0f1e1de43f784f70a522cb46e5904d016e09f413b52ef8dd23da42948b5716c60ffc7cf43159fc20c52976cf070de14bae2d185ab15a94ba62128630a5cf0f8c27752e5868a181c971c21d0dd6211c7b188590f120c3c31e86c69fe3083c7f842c182960b02953c385254e0e22970c0e101694b7e1ef84eaa51f0f7494742c185820afa164c4a50a624b7c16484e0a5bf129421d8396a1f7074c87d81d4a5bb07cc2a892db833e06fa048c0db018640ac04852d98af60eca2bcc3dd0af14b5e2af81d6a5ab07fc969c1430e314b462f7862ea59f037c95a4edb818e01e4220853524b63b6c23252cd8b9a175c22d52cb81c2109477152c988464a02963c0dd0185498607092609ddb084477652c5812a024c2ec45778aee112c1d9529981c24a62961c29900513ca61b08f28a583037423c52bf8c1e0fec2f685d8a57b0a349298fd305594aee2f183ed08254ae61f4841295f315242a386630cb21304320c3d3076518fe8a680eb15f116ee320863f0b7525b62f8896ca56f21847d852b5810e1d7a04bc0ab044a025a959c60b0afd4ac67628f68a55f0f141ad843b05bd4ab67e287e309c54aae1c2928106c61152930c423016145d61d89261076903f607e9174a55301e406380a4a54f17cc2b252a5848e176293bc35b24ed4a8e21380aea54300c41e28fc4a53f0f7c03a529d87aa01d292cc07f24b14a5e01580d502664a5a391c72301494a6e3aa819aa533108c0575297807a46ca8c3c0dd230d063e070818ea52b05c40cd51ada35a041a12fc25f0b8a09a28d4c07902ee013c8018737014a0dcc8d4529389460472948d1a307354a3e2af85a0a51b00743af5225a44a066a945c3dd07114a261eb83b4a50f10a40575285829e4a0e1f184eaa35b46b439a5109852a4422940c36107a20e1293fc42308f149f61ed84e6a4f7034420880a4a4f301ec0525277877e0e5a802c133200a047293ac21300e949ce03c9271818e02f2937c5e90c5949b604280d9015d0b7e256839685af0b7c16b86688b4f021c2d3526b81e2465a8cac041232949a6007801700e90afe0798110856b0afc15a8668a4cf0efc21d84649433400c50c526580d201b4277437980820d6c1bc526384261682930c6130b01469e09c91a6a4bf0ae4790525d8112022c2ec525b888202f284fc3dd213d488e1009222a4b310f405e525780d601cc0588021070905460168150a4ab0d6c2b78398889f03643af44498892113c2ec5253868220b2928c66d0d89493e1a1821b0dd5464e1999192a49b0d941c5445188a2114c2ec524781d20aa4083423d80d201c42f68478846708cc2d5823ca00f066c80384e0a48b157416a523d807e0f0c2b7871724771d9c0f1519b826603ac802811aa32f05340884f1180da3c428bbc1ed033e070285fc5ed086940ae04780c29e7f066c79f81089ddb038c7764ff9803e030a797c031078e3f12794c3d91e510b061608fcc9c03098413380df015d349e2558c52999b3cbc0f44c459a2e14cc6934bc38e6a1d240af4bb7811a3db256dc50f0dc91f9e23f87e6911f223c6584a1b8192305a4edcec50dd912fe09880e70235064e0c98cf9078a343a0e1cbc3205631f20dac1410272) (ReplayFast.packedGroup 6 0x42b2a09c839264950462688e84a81f09fc727540d820a502e7348fcd1bb150266ec81771ae14f6623793d8a80f091478f540588fa13443c1540388de4c229d9d3b3105d4e76569939d14f950062688e6ca7ff17b4237934ea7f719c48ea908ea6d311bc420c3fb08611f4e08c93fa8f0719c417d810509361f4c3e8878310824da29fec6d71c9548de0ac847f0ce20a3491b9134a5e70cc497953fb85f23ce28d6c0e7026246b29fcc2cd05820b4a9b2d2c526c94fde2728e8ca6d34da4355538b82b24db43f687f10ee23f749c553f58766130a9f9c3db0719209641292b8a7e31a042f88568a7df00e401b8568839307249a853ed8a3640fa7fdc6710f9a202435786ab0b0a190c7fd8562a11311fc84453eb950e42429adc47d26b548960b89224a7d3444c4238f0b02a645e2879c47d21e54f9e1ff8432a7cb088c9d747518bca420c13f82170ea2213a9f1c6c7108e3c2c8bc412b8256123407f51d59f120ddc8ea53e183ba4092886c53f22194f7e2688f15275b4eb424c53dd8d4240029edc7cd0cee1ac429e8f8906ee20c43518498a7b30fec30785ed09a24c9478a849909360be42c2836d02024b442188251049a0b2a9ebc6610cc64afa9eac659053a0d247b58165201e05847b653d38d4241829e8c44f08ad4f3e329854526094f360a38fcea7974ea499a53c7842e4f1a9e4d25d01654d8e4238fb3266a11fc42687cd109e1ee49b153c784fe4d2a9e2c4db09ba2d9a9b1d36322514f0e0508d570632357a9e0c0d303fa2d9a9dfc5cf0cd14ef61a49216a7773ea4111833ca77309f4130429b85320a6a9dbc47f02b213e29dac6130afd4ece2da8649061d0c9e1958327052e0cf29d8c3cd0e314ebe0b48f6aa75b16141b68562a7570f3423253a982a63daa9d3c60910314e960d88234a74705649ab53779e163ecc23f815926ed4e860b8849a8b07011c0248582a73f01cc0f4474b8e7e1d2c0ae539d85f64c929cdc377093d4e660d281e8a72f05a47d353958696433a72fc36d1cbd402e805819a8e4701ec06681730e454e4e0748106a44b03a409c92248f8300b4018849e8f3f14bc3cf87c09f4f0a747d34ee986963ba2079c0f302294e462028504a0eb41d42ab538f859e4e36080849aa2f30d048bc513585f644d29c5c21b26960d5441153898e0a1d0a8e5d1cb22514e1e0508d56a70b0d0410e9380a70713344195185a30a4c929c0c15926da3f84189537f891219a2300c60110394df619f8186a61f009c1c0930e9e2b19c478a537b899a4bd29bccf7f0f124dde27c93758b720c4a992c67126494c4e3389312a46f48dc3bd5135851a44d29b9c08702dd37d605a80b300d2007404381111be94dc6189936f82a6141291bcfb31e1648da9b6c15926693c563478f14a6d70cfc1ac53698c8a0ab29b3c0d520094d9607e816e8ea31dc411c4179a66a1d440bc4315862a4cd29b1c175093d4d860ee82f905dd4c4e29f868d26254d7e3b08706a6bb16142fa535b89a2126a9acc215103112563388494a6af11fc1f984f8a6ab00dc019825ea6a346949a88564a1e71a3c8795353a1c617d49a8c3dd07094d3e1fd8432a2071a148814f1f8bda3c7a9a6c69d20494d2e05085e704714d261a48324a68f01bc0348288a68b0d2486753439b7e05dc6ab53418bce206299fc20f05114cf61028306a677088c14b832d0651433e19690cea6730fcc27d4849a42a212419453378d0a3bc27d3c34b1f4e0caa996c67b06ee4cb499ac47f26614cce80f87b920d54cc61f684f8a65f49740574e019c02021c133532da39e155a995c0df01690d8e1b1838a9de317cc2b18ef10ac907260e48028a6530f9c2ec532780aa1f1c23253258d1e13443554df59b5e05c46fa532380920eb401453218b961422732c95705a1397e22e842e9b6b39946da84971cbd4c7e23f84f8a63b01140218188a63701a40615319824e00a298bc29d0656175c11382290a0e4c3c32d8491091e00e48078028a62b3e1c0f44ee99dd2173475d52a7804a4a9a989c6b508fe20ba988c5a909f13bc60e48ef0a61f15a490e81d2a61b1a2c3498b5ca61717b430783fb1b961154227856108614c261fd85ed1b96113c219509da072120c293909d10b14c1e04380b2a60b0a5c98280f11dfa29d41675305852e46e40ea806f0416309a81ec60b0c5e40f481251bb8c9e46ea90cc16924314c0e1ff85ed02d54c062ee86750aa93df62f08fba8537199c14d8f7d0a113eee13f8fba8a07140c2828491081600a20d7c1e7035d4bfe24784090a014bf61ff8f66a1cb0fb48729042a5f717ac403864f0dc14be60dd92d51fa73f4c8ed52f784fe085c82b51ef908e16c48f752f5891220ca979c2231dd128fe2ef85e1147d4b6600f82211c0143d687a8fd910594b5614691c0a52f1c143a7815e8ad707b42b5416b8d7e05aa40fc6b3103d46a609c91a89e7f04e479f4379877a0de291ec1f3247946d633e91b48bab05042ea50618d7e4182832c04920c94a561e792d4a1b319dc86c500581d64012493c0eb252d235609992948b6f249c46a412380c6048a186c5b706192b7e2d68adea11319ec84452478276491a92cc0cb24b1496e065925aa4ab0f2492a51098a8a44228c5c1372315412e2f7904a9777031c5dd515587c64552847c68d211d0d7e2a0835e8e3b150438e528f841a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c9d088228a0b444404884e5173a251c5108aed0bee25945da850b0d0616141ff896312ce140428292ff0cb612440b380291de245a45e581e72049259634184d108fa0a54338815926f24ddc41c87c9264a3c5424d849905f21614080836d059e0b442b183331e6645a45e589618d3e40924a3d11109a211f433886fd17a23a1468d8d1d0d8e0cec756884d0a221f3440484991e2a0db48718bc722d215445e58e1f0c16501a4a2c46f27a24ffa4a1ca910b6a2b4a04bcb9b2106295a048d1110ce202441ff80971f3e3f542858943068650924a1c09107fe3f542858ed502a63e7c04b868b222219c4a128907920e21648c449078f1245e2445c5450d023bd23fac9c70b6a26c2326c2171ef9025e888809107fe19c47cf8ed51faa2bb40a9850b27c62f42048c097053a02443fa868b11160d247af82f91f9a0d141a492f3120e19344704907909628da470c84b1335221e17d88869117025c04885f70d060cbc14e86a120aa0d247aa8fa9008e433c191906127de4c123fac097012244443fa8aa314420414445833f25e629b414e90551ebe08148ad8fcd051209fc6d88dab11bb1b5c6d7488b8fea28845518105053a0d247af92f322b63f34536933f04fe36b2443d2f704fe44da3fac96312ce0a743508683065e41847aa4097812e02442fb8671120e1a2c3fa8add14fa11fc17d83450c0e3d8c42d87cd0efe20243548585138e0414158849f03620db42a8856715c91fd634585b5152e087430386f5136119360828dc91b721b5c6e345b586861a2c35982fb051a078424a83f78f160fda297c1e10c9a20c47ee83f790b64772160cf95262621620f0c5b515bd025e888855b22220244096867103c22b74576847f0d16181c7b1885d10b621643bc881710123dfc16083f7012e054c0bf93571b962afa1fbc68b05f21aa42c2918315ce161c57285f5109628ea04bc6070d160a5435082f303ba025c2a3854515ce2b942c38572812f181c34186b90cd2025c10a85b9257e5064279409783ba2374470868304ea09ec13f80b71476025c199905f034a0b32160c6071ec621647bf885d0ef211fc14a86b90d423e747af81dd040a0be47c282c107ee4d5c27c8abf0b72372c05b827a87ef181c7b188610e220a9c1ac884b050628ec91283331b71078609681e10d1614bc1fb877788fe05649bc88591ec616c42d792ef06250fde34582a7012219c44a18947043a181c3758f630f2a1f2441b885d10b21de43c49179061e054c0ab81550c960a441fb82f90d521aac1ac884b0b0a137426d82810506297c91285f50e2a127c5d783710e010fde4a289490d060a5435c86a105e6077413a827b04fe02dc1fb8a5e8a5f02440f0868b0c0e3d8c42e885b10b221843bc88090f121c448bc821d110a222433881530a5e0be435486ab06b207f414193c48a5f222c4438683052a1ae435082f303ba09d413d827f016e266c1fbc097066604341668669038a417a0f0c6b709464444338896512c22ed4510847f043a056418993790f161e3c3bb87ef2746441c27c8b4b0a5e16bc1fb83f91b961fd490680b7179609ec0f0910d05261c0a3eac587211e1f5441d4907a2222bb45da85a5954648dc510455b86820d1457640918122444437e86a1120e04b42d2829d20aa0d247af8047040a456c7c2904f08de183c1fd8f670ab5413e1a4882d8312061404680c28d0f144474a45a5a22219c434383fb0b491a1e2f691110dfa1a1c237860f209a18ac864827d08aa16141c7882d15da2b9c1a28f70905b0d044168a9d85f6408a416caa31ee22a72343d1110ce21696a0f83410b4a413c34391f3105916963388bb315422f445a4847f07e60a343458605043a169457a504fa6121a2c37690cb10b2413c54b5309976a2d2c551903f1fc220b2343ca97154614a4542455b8d7e17b42ec862b0c62418410882890d0e156c90d50538a22029e1a28e948123444405382950dfa128c20685ed120e14446918d25025a37bc98485d70b960feca0f83491eaa3d7c15c83050606376441587430f623acc8298090a613444437e8511014e04b46f78d251a46241c2f682950d42128c338942506923d7c867830506060b046ec882b0e861ec475990532612508aa12caeb15da5086345909b8c0e0d1484d541f95ba2bb488b94198a522afa8c6c5e52159445e56e8aeb222e2bb2753c68b068638ae3638463a31a211a053c2a722221bf435084a3025a50642e985cf0a2237bca0f822d1c56444437e8511283e08b40968def08020fec2e785cb0ba617b4251840d1cd20bfc759811f0e7e1d0c80187b1012211dc20d80c31ae2365c03c80c7014d02463188ea70122118aa0cc12d054e444437e86a1094614446918d251bde507c11694191c570b046ec882b0e8a1d8474482b71c42459471582db06823a52a0cd1110dfa1444a0f812d1bde349469189070bda0a5435084a305e639a417f811f0e861ec475994210c1e508c30f9418a84710342198ea71afe118e23184411b2d508602385ed0d421764112822120be132c8848561118e10d4121862ca83f0c2419d8e88a83b0f6c277541b898a130c24583b2a83339a4a0bc3571ca1414e23a847709de414c03a50b79afe060a4afc2030511180629f83f30c01049609292e6920f17b401c803326d2258c4af8945120e1a2c85b54158c0a) (ReplayFast.packedGroup 6 0x1c5c9e28ae70ec2041416093fb066a0ac4147822d037d1fd626487f5038e1694303809115660ccc51d89c70d163d8c4a1c85d0ee24f1a264c5a5068a071c4a18a3b0fea024456e85a5169629f448382fb0c0e17e455983ed0d161acc3388f6310ba216c56f880915ca1aa435586810b0a13342b1928109912d2e2fc80910d161a0c370860715660fb43598f63149e21742948abf0c1e2b7c572837fa6a6438c2fa837f0c464aaa56fc7b9203e14f42ef935920d5293e7b98efe9287071c2d2868b1286287e53e89d985f6212a4a1cf550feb071c0488ab30b4a1b9c3388aeb283e2d2c2f186c5109e407c1a286c315ce446c2c285971f122b920e3c5a50d160d0c2da8a1f13b2071c54b847f149e1fd20e3c1c70b4a287c4ec83430d160ccc4a18a5f133611fc527c15927024de42d88ade92870d0c0f0868b0bce250c1f68ed29287283c186c607249e1dac9e341c78b4a287c7aa86070ce216943458a1f21f211fc1a18097051616d489b8a3713b2232c46785eb07da02447b1909d10ba216443089430ef23dfc3c493790e221a8409689b126da0c345428af50c1e177c54d8681221a293c17c82f303ba3e1c98a82751e62071c9dc51418b2e446a89bc5a5143e43e44ec83ed06861a2c2f381e11da5445e29390a0a21b165c8a08562a1f302442da8adb152d43261498291209f1bfc3ae81bc9deb086c303884b04fe493c17c876b274a0b324ecc5b506861a2c0488a81162211fc77a833313b229040ac821b10461bd43c785af23fd40fe2f586e09deb02442da8a8115b71a0c2f58ada9c57181c345884b04fe493c17c82ff0ed60b340d887230465287e2d286711c563bd41f68343043a181c9c28af50bc6287a77ac343176638be2f1917c9c5702441a1868b0ce238ac58f45a5812238bc77a8b21176a2bb481f85a5066628849c58a6ca07f2ed47aa85a49cef2c844b68e59178e2a1c1bb838d1ced3d562f580910d062b6a527c21d0ce20c3c1ac864505020a0c91293c50d56293c24d4ef5a3ca38ba778c6fb0122143c7444ebb8fde3bfa717c0910ce244445908bb515da2f4436388471f664db45104dd789a23ab26e4c37726c5276e048850d13b636e637e8e8893b7276c6d6c33f1a33183475d49db812214341a78e6e936314a481f48358a161b92343c8311efe43e2297c60f08de18ba04bc6b30a5d024604884e50d0e0d244ed8d1909a2025c1a28e908eef0ffc0b48834812f276c1a291110d0e024427280971a321ddc1a484d11cda1b5c74648e18d1626c417d88e08eef134437e8777275e05a49dd4d1993b61a2c3438349012e024454882fb1a324bcc4258a569a3302444ed867128422e6a4edd111012e2a8c0488b9d09a211f43c18a208d0f1a1c1a28097012213948888b9d15462bb41a885f712cb0a3435b82fb0d1e134423e8671264a20e43be882f23b614f429f8d1919a606c45e38bcb0da2165c2b24687812e0244343868b12ca463c9ce49658d0e025c3fa80911286134423e868b0ce236e2483c68b273a16dc4ed88368d0f025c04891110ce22e745518aed08fa1a3c17d828d2826141635b87892765118e29390ca86a31bf42728671173a2a8c576847d09a21a3c17d86b7051a34648c2409786a20d142828349219e0d4404884e5222219c434381691f520cbc37e8e9109a2118c04b46878a0a0d24867809109ca444434385f70d0648041978f551f520c8c1148161260a4fbca00893314ae3bc413f86251c5d1a1e37e86868a0b0d441a289070a0a134423e83510d160a540488965138e36b428591931476181c10b827f10963d8c17c885d10b61de43ec880904ea3c546e4852b28062afa6e4c1dd096212bc08c856f05e61a7c5734dad8d06134423e868b0ce22b742db86ed10ba216c42c87710f9a20247bf849b264a209c279810102ea0be42dc85a9059e0b4419981b1047628ea4b2c90706a21a2c4b28dac9b8f21643c49370910b0784268847d0d161acc338888513360874303884b04fe3d8c37582ff10ba216c42c88370ef21f6441887891e2a3f6c13a829122f2032491e919b096536b6483850509a211f41a8868b052a19c46d68db9843a181c7b186eb10b21f243c493a122f136b634184d108fa1a2c3388a0f0c0e149c7b1885b0f9a1f6440484af264a3c5417c82ff1b5a0ccc9c74dad8c0e3d8c42c878910ba1de410e888513360c3c4228fdb0522032491e490786a20d144834b4b8b6e445a483d1110ce2509404884e50a0a134488886fd1d0a0cec1a8868b120e0d4423e868b0ce22d2c41c8837061a347630386ea96970244272835109a2444437e847d0ce2087430386eb0f92211c9ec86c71bae3aba56fc8591ec51dde2888eac8a0b0d44345809115a60d0c2828a030eee25961ff850b0c0e3d8c42c878926de45e23bbc3430d1602443bb8b888a0b19c404883510686118c3638b9a88c71a2c2314351812213948888b9d09a214141a490cf14da0d441a490cf14da258c4b385f70d0648041978f551f520c8c1148161260a09fc77886251c650d46510834909a211f433886fd17a23a4436385e51d5a213c42685110ee21f3440493af02d2126c99282151c0a05d41a88238928f45a45e54505a2222bb41a0809109ca44445ce89470bee288457684d108fa19c44b28bb50a16464c5368adf0a0a3c5256fc8390f12)) (q (ReplayFast.packedGroup 6 0x127e268847d0d1602443388343110a127c5208607043a1bac3e4883709323c541b683770b0a158c532449f8686181c56f8607249e1f249d0430d94062c24569830d14ad0786927876a813f122435088cb025a3d3c48385490a96256426283d502c6059c0f080288137237c0e3833b014e024452784e5093e4c1c04d8ab309b628ea04dc091260e054c272868b0ce20d0c4788a411336295c23e84d11d1a35ac04b817d02fe026c04f82931d5637ac6c9852b02662dfa478c3430d16208c7ee88612311127e27280a72722127c52b8a4509a214ac755449f814e4e442728671093e2b4c4e38abf08fa13447b48e0310b61f349d0449f814e4e44272868b012219c41a18967093e11f4268809705260a4447880a11ad64cac13f8df491e3134423e83430d16024447888f515fa18147b4852b249e216c42c88370fb21e2499284b1095e208c17f811b0726055c9c4449f84362c2424f8b3692cf0d0c4428a0291bf071c19d80a70122237c9838d0314da259c59089631442028461088cb09ca2e742688d6b0dae35b2681c1c723ca0cea26dcad3138e028426d4c238bd61bec36f4a4f9196173c7ea48df838e0cec053809111b629b45908a210142237c36b890709ca2e742688d6d2656503a483c8cb0b9e3b5246fca6d01222c8451080a1014e03d42728b9d09a235ac995827f1c95236e7dc834f0dae3f5a467c3571c9d221e2f38343110d222e17d8f1c8f071e0c590488784362b7224fc5e715b907269f781c8892b0f6422a41e180c613ba0e3c1c7014e237c4438a6d068a078427288db14ad078604880a7038e078446f888714da0d1434586071ec6216c3e686b31482266c33884890d42233c4458a3714ca0bec082853d06ee1254325849e910f071c053829d110e0cfc7924887814e071c14e80911f5e02cc44389070692293a58dcec50ed5293e2728e6d1aa213440508a02920f13940488b0911b713449024887814e071c14e920f110d1c365908bc714421c345514887814e071c0f0890701220a747d7848901661a8444588df110e236c3c188e1014235745fb86cf2295241e14e88cb0a9617449e7832891b702440e380a7053a3ebc05981e105621a0c3c1938711c1221e0538091120e2f1c4438aa283c307840488671148229ac83988471d8a236c5368a1f8d161fd246dcee9038d07860e380a70ce2237c37e81e10d16236c2728e8509a22e6c1a286072319276628b8eee91bf05a489741e1838e0244338921116422f443a880a11441071e0f08a3b012227640e388df09ca2b4c2688a3b1566271c0508d55016a02cc9838069003a37e408881711b79237e34580a70122287c350848915661af446591090a92237c57241e1838e16d41a189d90d16029c048867103c228dc3418295119e295c23e84d1043a181c37587c9106e126c88e86aa919f290435e84890d42232c884854911be2992465c6bd09121a8456d41e18436071c1a181e10b6a27643458671149e139458d85e718462a4446588cf08fa1344303827f1da6025c742924f1c660fbc1f5829305221dac3e486290e064d2c11c84991cfa1c9493d4c23838e276458d85e70d161a0c14a8ef4969700dc01a82d2963716d41a1868b01222a0434182950c0e38ac56fcf631dce208a527c9d90436071c1a181e10b6a1a2c05386bd012219c424486a1149e179c56e812d1e9e131494083d509de340c9a38adb150a09fc7698ed71c624c1c2078d4495bb18141f48af495b71a0c8b54a4f8d162a043418295221219a458c85470bc22c6c9018f9493b3071c37386fd012205e246dc4890d4204b47a784c518f60f54277934720b5071e0e389d911b60cfc4edc69b100d27660e380a7012247945908aed14da27645518a210142241c2728b9d09a23554995827f1c65241e35e84890d42241a4ecc67125aa1e2c3bf91351441241e5908683052a44243348bc70a92237e1bb838b1991236e1a08aec838f44440538a6d0dfa071c13f84890d4204b47a78e37098a4d1c611481f869e13723d4c2f906ee19c43d487cd220a3e240d886a50596040425044dd8c1a1be20e3c4e528222e720bcc5171d11029e0e3817904464bc405342c18a1e464a0bcc4dd02f21a2c40f82c102a64cd43f7885f0feb0d148c442c182f2137440f83ed0122071c05387f50a1e0a7416088e106923dac11480b3068a181c74a8d5f213a1b44050818b115e4f4c52b481f81220b043c181788feb05e40e380910692143c1a28e6e8f071a2c52089d9150116962ff881e8a1b421437644dd82f21a2c52f82c113b22a5a160c0a7038e0244147c32f15b5029e0bc80910a1a071c37386fd0692029a0bcc28f038e0b04888896712c62ed423f84dd065e0cc45108aa314da0284082870d0f0605e45e384d102a60a743408b9d27a63daa26ec28f22220b040e380910ce2143437e8bd120e6213c42687711012137455182fb1cd24c9454393eb173a3ab435091d11d3a125ca0544dd865a29b49e38a2089b713446b544c98c164432160c2c10992276c048850f15460bec0488e7689933bc44ed42c19eaa276a158c5eb0dc90a3e04891111641071e2d283450992071c56e85a50fea241c3038a7d05f611fc0488ab311be236c34586711ec6293c42e885b10c214a480f87cd0efe20243888abf0d521aac1ac858509ba136c0fe80d32236) (ReplayFast.packedGroup 6 0x397288cc5ed221b1bf431651099f120ddc8e5510587f611bc21650ff8c3a4972164c3c105913efe237860f1f7d43e62418525202143a69169220a0334c0480c90429f8f134c28f85391f8e1a9a85ad01322e142c61f688188c031ad43005097869a485a56dc6b915b5424e2f9930e9e3f1af478f412380b6048a127c693049d422e33d912c8aeb1a442ba50858bda4da283ec5d127a93e2633d8f88835f0a7c0d750718df64bea835c5850b0e15fc5ef480b8bc244640dd880a900717842c391191006423a81ec13902a13f9e34e8ae49faf0f7c23c450187fe17dc2804faf88de11527cbcf7f10413e1e3e6880914753c9679290429ee717c49f74f3b86ee3cea7acc5970acd3d562c38ab310063f8a792c5871e4920961f488249e77117c95c4f25a1263f8a77ac5f10d02136433887cd10123bc69d68fe2971b039c5c64ee9843a0c3a6cbc69d1b2d3b7e5b9851d16d13a9e80c86c486e707441b99353059601a401281109cfb0d841c344578c1e115a73bc517272139d63028abe9ce31ff429c4e6f8c1e3e5a734c02f26be45da72bc53d0bbe392e35b8607043a2062717c1c525b138ae40483f69c07364c29490fe9bf317e483846f19fba21843c787ef0906149c3788df58b5e13ea6f5c1592661375e2918ede9b2f0ebc2654d938c0a14a4378424f8c0a14ac378423f847e093c2ec4d6b874e15fa6b2c38f096528ee3388a3a9aa34b1482f41c98bd21a140e44d03a5d642b24a2c3fb1289097e0e890e30852097a280c50b0a021b7a613cf5d20851b2e365830e91e7182c479409b8c16026a5e3c67126b52e2e7d9931e96ff083c79b4b19852e0b4c07891b895fb14f4874904295db0ea41b5400d8f660032280c6550a01201e327880695cb17ac34084c895bf122428480f507fe145a479c5e911e52b561978f3b0b8a4802569c3ff0a163f5255fc3e926812ace338908a954304b435086550cae254254dc607150b209c783903894fb1a0c19791008d0f1ad4374885b0d0e2162536c46f2615293e34f93b4947711f49ef499ba0be131a4a2c60f08de25142b0842c906b17dc41a49678d4203ca4b2c60b0d3e026a4acc3470c0e087456a4951814e3d7a498cf0709e9241e41887eb09e523d624d8fe709e523ce2cb862c91e318241f4881c91c30fcc9d348df8d3e4aca46dcf5910b5232e2e68264910b17a42b1438187020daa41dc58710751e0e88d90b123f115d62ff857486a3086c2f28e7085af0c8c0f440a7898a31ec265409b8d1e134423e87d9101212bc85a8f148123026c04893e5014d024616b878306a22b4c347809115da4e74386c8370a0f3b143fa409186a202448f28aea812302441a88ab30f060b5c338907321264e721a8d1110f06139404d83510bf2141c2da89651739141e04d85f90a0e0b5c5518a910d160d0c23e84d10c0e3d8c42e885b203e1f3440493251e2a1614338849923aa0db483e8a9a86a34444283878305ae19c41a883430b6a1c323c1c2d70f0629f417d80a70ce24444576868b068a181c7b1885b10124dec35547838682444428386a1014e0b5c04d86710f06043444282fb0b6a4af40828a20910b122435e8aa3043a181c3458f6310b21e248bc830f02a60a2c76b8669150a1a0456e85df15351ea614f8b8a8f070b5c19c91110dfa141c35080a709120b5c338812d098a4fac72d82fb0e1b2a847178aa28a0f0b5c0488b210b6a2a0226dc6d71cad0dce2fa935303a2189401080af04bd0b5e04d80a727ca44442ad83730a0e026c19991110d06136c1bb8091014e1c3408688cb09ca0a5411686bd05ae13443c18ad285af0a547368e7507160e34926802500e20b5c61347838bbe0a9c338892f12622e74345821d0c0e3d8c3758af510b2425c40283ef07d61e242c8910521920c3a26dd11106e6026c19980a7021a232c34180910e1a0a543388ae5178e136c5ca470d852a4d4c8439103004a159618281108a0f029c1b9809b021a232c341833322220a54048867116422c2455984db88fa13441a1821d0c0e1bac3e488370936447499243738136029c9f291110dfa0244338851706e6139475684d117362e747538ad286e7024428b80a71dde1a8424484db22221bf414a86bd0ce2141c7448d230cd20b1c15d8dd91cd200b417e82ff025a3d3c07a8f5f1bde4a040bf803d097e3a746cb874306e603247e2450796422c6458f8ab315fa1a2c2ee83432829136e04885170136029c97f9352893f161422e903c838f177c3d4409f8d02159204dc09b013e071c4cd8a37280a295a0e3c09f038e026c19a80a70122127c28384db275e0d241148783016602842728d6d1ac213441a28b9c8a0f127c0e3809b066a0cf405380910dae1b4436a84db275e05a41a48229262e1e0c059870d01420d146af44db893e026c4708a20893f029c0e3809b067a0cd40b488da813f029c0e3809b067a0cd4244809f0db6452c2e893ae813f026c0e38335013e029a186d2e1265618c204fc16901e9026e0e380a701220a5404d832f0a2e4ebc0b483490b8a175c11480f51a32141c05986fd0caa196c2478491013e403c0e48ebf249a00d44798d6512a1027e27285171bae280a04dc2a7038e029c048833b0d06237c04d86dd0dae027c272830d09a2127c5598a3b138e02846b680b501664c1c03480c5003a381408892251ba9))) (q (q (ReplayFast.packedGroup 6 0x1204387849f15722b8c57891170a1b13344198ad8893f1c3c2408463127e1a2c0ab86830cd6195432783430dda216c404850d093e2c942c38f150d4e4e0c586449f8d0624fc327815708c6120438783430d16143410e8b150dda216c04d8b0d025a181c231868b0dda216c404885d0f7e1de449f86b302ae14f4341866b0caa193c3c18b6510662bfc1c784cd11c20fcc22386a70bb6127a286c68b0dda217480f885b15662b0404d86ed10ba407c7c4850d0b0a2e4488d8e5707d22d02560cb250a1a2ef2387c48108c624fc34581570a7a1a0c5828acd16d2177c1f683430dda392c42e44819582118c34583430dda217449f81570a7a1a0c32a8a6f09022c1459885df07d2392a240c6550d0629bc2318091102a0654231866b0d160d0c376885b10121aac17f81571fc616442c3858f0b0a217c387885d0ef224fc34182a70c9e14e40cc835709022c9457f90250c0a07747ad448190b61f3442e87b9203e177c1bb8f3b15de12045a74ac1927e1a0c4e78683127e065457545078a0e211a49fc4630d164bba487c34521f9205626c80908fa73f4442d8809102a118c0ab86570c9e20ec9b0908e8943118c268847d0fa51206976890f0e2a3fdc39b837723aa12842408106921f24fc88d890e91cf182c3078b4e88c719ac5be81570bba2c4c8228b1308c61a1434186550ca6193c75385230a3a148456f88e711ca2b045708ad70c1e2cbc5378aa709963c7c536809302c63c9e1d48fe495bf118c5898ea70a42147429186830caa2b7c5c78ecb86922a8256fc16915be2a9c59c4ea796fa2c4c0ab9043108e3b147614e6b868616c270cc69314112dde267913e96274444231819514652c2e1f3850888c7055c5be8c271c32118c5744a4d9d961fbc88f44639cd62c2c0ab86850cae0d143fa86071f621a4c294846316720d2482a812d1ebe433c7998b6505762dda231ce6b16262c2c5b8865316fa183c0ab9043108e3ecc52686850cd6195c32a834914da493482185dd141237242314e6b97622c4e70c8ae90caa05a428485d7275d2c2e8888bce949b17bc99d8f2702a60f9c98f46bb949a055a2d8cfb10dda16c435d44639626118c5854e19a222055c5be85dd0cd641145e74e138c1a3e826cbc21d11c12ee655391d114dd2bbe23e8aee96fb1a0c5e6819514612dee23f939a96f309fc119456b8ece1d842b54b778ac2231c7358e1296cb195432784ca965f2a9c0bd8dcb14dd2bbe2678498958f0ddc8e5908a94df145c3b744638d26118a526c3430cd645fa490c47f23f91b2e7538f888c03133c727434b88fe146c8fe41578d0a055c1a5881f17ad0d2e3428157068a181c1a58aef16f22dec33586550692433c5128a6f0d8e1d448c6884d02ee190c34987cd09364e0c5cf434b8d0a055c5bd885516f1055e0ab868516f619ac32786cb165e2b1c4908b6525e22df41a59395149a085c8fd86009243055c3428b2f158e1b2c490891f212e2df41a28b7b0cd61a2c5a6c60721592cbe36581570d0a2dec3358b2f208a2df2597c1570d0a08743658b7b0cd62d345b28615069e180659786c5108e180434b8b76969b2d340a98655264246f25a6cb7b0d962c8e8bc8fd924a11b2e342815716f619ac8f685e5149a3b143658ac7272a287c5be46cb8b4616ac1a086eb22222df22b9c84d1012213c40b868d0cd6195c327857326c21aa20abc6cb108e3b1450f81568f0719ac32a87828d972dec33586c68c9310c428b4157a2da46fc0ab4125a23647e40928d9682d70c7c0b58e01038a3dea0abc15716f61a141a48af327d22dec10e868502ae0cfc358866b0caa2c8c2f18f8d0d96211c32488f1169a2a9c5dc938514512c8e5bd868502ae0cfc3358655164638645dc8e5d87fe142270cc6c7108e4ddc5144c3da66a3d2c7c64ba186821bf47394157987a1a145798a2916f6444c426821d108e3c2c3ec897112ea1a0c15386570caa193c37e91790682054c0ac81571ce60c3c5dc82bb058a0cec3258645154e0bc47af8e5d1c3208b45a6811917420bf486484d1072612ca61ecb7b0d0a1a0c3358657219e29c484188471f661bf497d82c714e2420c4238fb3109e17944bb89730d621d4490b8771145229c49e38b23042e2ee45368b4d26ae23840ba8c3ca5f70c94744815302d214545dc935714da2d32978c68b16f64bbe335909a90ab181c10e834710aa444a8b6c09122224bbc342916ca5df1a145bd911125de180c1a2868d25562dea977c66b28422f4a2bac041007e15d2976c02d0062128296cc3a909954ae613e8f5aa1b73d7c86d88329d23139474852ab9ec62f567ae9112903f193c40f4b7b8d0a1a0c5ea8b7b0122065451347d38cd6193c3ec880909621f4c355527b8fea3b9c8bc52758c0a14a4374524d9ebe04b482a82bb0606365c16b523d8a4e4bb4413520387e6480a578cae3159a2bc48448ab8a14b117c1f490a4a46f3bfc8e7908aa45b1394755520f87aa0ed2837c5e30c8618dc837901ca41b0f8493a520585f619cc35452038c0a4272900c6d71d0547fe22f851f1df547ce34586e8a3bb17ac36f4ae78a3a432a4e5c9cb15cd47460bf8dcaa3733ec475e8858a30b13bc97a5169803e008c0b749cb832a272a89bc62f0c6617ac37e4d7783da35da89ac251259d44be33480fd09fa05ba896ce4f1b62125c71f511d86aa) (ReplayFast.packedGroup 6 0x193c0d78f5f05762e820d7cb0f08fa1a3c268884d0fb2202478a93250b0a0be4305857f0b6e3ce205cc6830172193c04d91f5165102e61a4809b088e2c1c0d784630d06433c5218369161e02e44f08515058e44c4983884d1abe1f340bb8bc686d3026c223865506d2049458043698136111c583815706d22c5c1f99043058e211c0a98b8a888f193c8fa41af8136193c0d791f5160d06be223833f0136055c34b8903162e23fc82188471f660b1c0a9816102ca4c7c9ab83e7160215cc014822706460b140d742c78cae055c04d90cf1486410c42787710bba1a0c1958325042a0b1c28a89e104fe1bf46ec8e0702ea08e2223c33f06d3026c32791f50173240c47f9216813702e404d8463088e148c04840b981721a0c32a86bb093e24fc3df816906d22c3457f8ab9024a0d0c2508b2486d31b9c34186fd0fa60d1423184470172195440a868306d22ee474847d38172059c0b181690d761a0c32b86530c9e24345618b3b068612844738b4f25ea3d3c0968aa11e3e31ec99182f304423cb23dfcaa70a120ffc57f449f88c6111c345849f0a0e3e3224fc6bb093e0d140ab85df0172118c345853d0d06195c3df890d12222b0c59d92191f3e0cb41f38ed3148d1efe20680b90d061954537449f881a02e4341865514de055c23184470686127c2ef86bb01721a2c359853d0d0619544868911169e2cec7a783ad0c0e1fd410e885d1032407c1f38f890a12161478681e726991aee231844701361484048449f893e3e522b9c6130d0a195432783ab06d647242bf44a188c6055c2c3868b0cd6195432784a08a1b13441f4c3771f1a42a486c40b987d21aec05c43e987d2026c23184470a3a02421f4c68307d22c5405c834308c61a2c37381570c9e181c3fa885d10b61de440485730b0a161c2868bbc8ae71a0c23184470d1619ac32a86a71e2a4e0c5c8450d8c16409488c848183ba4ae21f4c0b90686118c341894b129a111c34581570a7a0a9c335864f0bbe181c3fa885d10b6216480f87791c9620247c4908b15660fa41f583ef0b0a16445de8b41204a1e0c0ee8b911eb611f413f90c90a0909ee19f85728173118c0ab8607090202e41a2827a8173143404d852708c61a2c3fa885b101221743b8809b0d0a1a0c05c8fef0692433c5058a5b14da4f1c586450d888e026c231868b02ae1a0c32787f510b61f64404850d0946134423e8f15264a3fbc2c2858705f2183c5de8349243e15fc2dbc1191ac91436231868b0fea216c404868301722e42240c4470136118c34581570d06195404885b70a46147455e8ae3024a3c944e544478902118c345868316e609a433584468903118c34581570cd6120404d85210a461434341865516622d7c1b48a6e8a1b026c341893f1dbd12867b88f95071e216c2608809215d12062ee84478c0e0d14856427b8d16309c7b1409b88c61a2c04d82798c0e1ba205cc3490171026e0ab8c271076118c13c88150c9e055c231883b01360d0c892885b0d16202430387cd10ba1de433586a70d5616142c7859105fe4f8413d437187fe3c3476a427b8686210c7ad803b05063c0c4ac80ed00fe192c148827b005a00c424e427b8e2a1c041b8849884f309e4231809b0686449442d88090f9a21743bc883b09021a2c0ab8683054e19ac32b86550c9e25f44bd8447174a04b49c186a70d56163c2c882f905fe181c179821d03ba09d413d82831f8a1c2478189590e72054c076807f0c960a448f886ff177a0dc437a81070939111e341827912f625f4231809b0686449442d88090fb221743bc883b0d161acc0ab853d0cd6195c327847d1e2a4c9487988311fd2163c2c882f902320a4c30382f3023608740ee874304ea0a0c7e2427988c6026c1a1912510b6202441d868b02ae19ac2c388150d4d026e41d84630d16055c341866b0caa026c13c89cb0b0e3f4442d88090d4e3c54286427988c61a2c386868308c60d243e9883b0d1602e45d284a110b61fd204dc83b08c61a2c34186570c9e0d14892885b1012026c1a490cf094202e452d884526c2212a05cc66b0cae195486d409b88c61a2c1a2912510b6202442e87bf0ef220ec240840d0dce055c341866b0caa194c32788ed11d2181c305809b15b24e0c35386ab0b0a163c2c882ff0b0244642bf911b03ba09f41c78ac304ea09e410a85b901723c7c223871915c61f0c2ed846c9077118c34587f50902118c34586e702ae1a0c327885d0ef220ec2c285871702182c812911903ba09f43038345108a3d6c5289345159920ee42d880910ba118c34586830cd6195c32786a70d520be441d82f3025a22e241dc683102e0be44708349159a0d1430384cd0ef2118c24086e702ae1a1432a864f03ba0ba441d8f5b170209f43059119118e131c45c48e18d06118c32b8f5f11732d7c2698b7286d30ffc76a816702c617b434286830caa194c328864f165e11bc95f860f06d229b4265914f00863c9a387cfb32171176e9f68f0724e9127e8248ab2890324fc231868b0d66055c34186550c9e120424f816926762a9c30386e910ba176c45c870f11f623e49de470f8d16181c374885d203e14f47c48ab30b0a1c3a45cc169267622dc45c93bc8e1f1acc422821703ba39d48128b4e8bb714f45828a3f14a2450c598449f89021a0c1a48515068a3a4a240c93f08c6055c34286830caa)) (q (ReplayFast.packedGroup 6 0x10ba09ac463102a056c0ab85dd0d9a03b4427901f1f1219ac42687cd25da2024357930103ee154c1b683750d4e190c24d81b105f2040416580b9011217b434186fd0ca6194475a81350bb21064315413581da1a0c37e8463102a056c75884e5034619ac0ab85dd0d9a213440486a7109e407c98081b10d5e0be43e686430936040416580b90bda154c1b685cb0c3e10c412881350675068e23188150cd6056c07681570bba1b3442688090d5e1a0c37e81a306ae39520d1c463102a056c0ab85dd0d9a03b4335884d10121abc17c86830dfa06ba044c6830dfa17b407685d7011210b475a8627282d02262eb85cd0d061bf40d185ed027603b40448431043e40ac31380f91aea36640bb92a9019a404a10fc6830dfa0be488c81af835e139446741af8d0a195c32a864f025a0bcc46384ca811317342f68089015a4ba20d1c6530ca24afc842904d011202b20adc46302b602420d0c6fd0c61056e04d8683032a28d205cc1570bba03b404d84630cd6195436580b9164e4944346884d10123c543539383161d04d633586570caa193c9c1812d0692443c35740ed813619ac153815708c606bc1628273088e02e41f480ed026a439428d8b74826b19ac153815708c6026c0d782c504e6111c05c83e90a7a1ac42ee83ed2086213c0768153058e2b3c0ac89fe81db055c0d0855104e619ac231809b035e0b1422380b906de410c4238fb3109a20243ec884f0ee21ee415383e9125a24a41f6864f0c1616142bf838f09e2177435885911666446c5b0868f16d62bf427c80ed02a6068c20a821f159e056c2ea8134843f4cec529821704fe08da0d1c2c504e619ac0ab8463013606bc22380b907da410c4238fb309e20a9c1f4858522362d845b584f90d621a3c57e80ed03420dbc4298711109a20243ec864f0c1615fc1c785910b1e01ec09a86a509ae01ec0a980ed125a24a40d18acf05220c2c37f835905061c220d1d33b14a602844ff41358136118c347892d125219ac32b864f09661aac08c813505f2046c178873f06921c041488ace83430b140d782730cd6055c231809b088e02e482188471f66213440487d9109e1ee480f82a707d224b449483ed0c9e182c2c2857f071e177435885910b1e14f42ab92bb082e03440d181a1043e2ccc88d8b610d1e208425986ab026a406a10fc2c5035e09cc335815708c6026c22380b920860a9c1f4884f0f724aec22f8b74834324b449484f116d612142438b6122362ccc478821f034208bc82741a382ae06bc16282730cd6118c04d844701720a9c1f4892d1252193c30585850afe0e3c27885910b1e195426686a303462dac4198b6083471774821884f0f720fb420b92bb01a2407c2ab88471f661ac429e835f09e613e457e853100f603b40d187070e061d843e181bd093e11aa1f4c5dd0d6216442c785850a7a11fc1bb8f8d0a1a30f4427884d108e372480f87b90f9a3ecc84593db257644a45bd84990f823bfc07680d100f604f41f4810712821ce488d87271226028c24fc43f045e2afa223c5910b0e163c1538b27130625fc5c183e986ee11fc2ee8f8d187a213c4268dc9203e1ee43e693db257644a45bd849901da034409e9066858b09cc0ab81af0bba118c2c3809b0d060b145938bbf17062f2c40a86cd07d2213c5d387b91e7627645a8416b82d6433a162c6830dfa09cc342864f0c1616142bf856102ae1a0c28b8e9d0aa238841628e88875b18ac31680e308f10e9e2eb842c86971bf47df42738b0a09cc0ab81af0bba118c04d86830cd61bf47df837101220d2c0ca8a1686e32dd40ca89fe869702440ca834b13dd0da671f85511c1d0b1e99d8f4914a509ce0ab84630b0e026c13982bb9796065451742738b0a193c95986850ac20ffc2c286510c9e17b430590251e6a09cc31784312436090c4af42738c9e161481283ff0ca217b479a81ab08ea09cc15d806323090aee1d6804906e109ce1ff86550a121a0c2c2860b0c9e40941ff86510bda3cd42378475076200540a9802109ca11dc0d5804902ae06bc2ee809b08c63e2c88c86fd12be090413988151d0909ce5918ace847b147c4f741af8d061bf4231809b0d062e1c40a809102ae161c5ef860b0b0a06bc5e0823d16aa146c9f690891f6602e43fd85ed0c561174828423da2363efc5d68b290a3242820d7c09b0d06161432a81af16aa3efc53741af88c6026c3418b87102a0244342864f02ae06bc2b085850b0e2f7c812860b04e60eb41d3823d0c5617b474c8b28847b10e4231809b0d062e1c40a81570d0a194c15d8b870c5a17bc2f6823d14f63ccc5948d7909de0ddc6b18e3b0462386a15dc4391316263407184791e3e06ac1b84273871e193c305809b0d062e1c23181570cd62eb4347847d0a3e12bc13987d90f8a02e43ff88370bda3f1a139c4d10d1e1f3a0d7c58717be182c83540b9813646fc583846301722aec47e89010d062ca40ab864f2086213c42688470ef21f644048f0b035e0cfc10e830f0c961914149860b05762c3c2688f15264a16142c7859105fe16042bf81dd071e12cc08d87431f8a0a0c0648272857719540ab8463013646fc3418b292086211c78580b9157606bc19f821d061e19142ee8b2302a62134404884f0d6214f43c18b010c12365c40c8b0b162d06be0ab8463013646fc58386831652410c05c8abb0cae) (q (ReplayFast.packedGroup 6 0xd2435084dd02b30d247a982f9053a47dc76581590f221efc530868b14921f0633888150e1a1aaa3dfc1590d420a741a4900f20aa14743df88b520fa4f4c8a58f6b08f6054c0b284f520be1fbc0f3885f1fa229ca3dfc15920aa0d247a982f903ba1efc8a5847b0c6a06544ca46358d16147433888150e1e18d23dfc5470a8a41f445887d51165056614e834923ee297c0ac809114951ee640a86aa8f2306544d1478f8f523be23c3c48317091e0e02f805b09cd1c4e307804900860fec7e547078d1a3c62381c60523e51bc61f9909c8d97183c8f44503a5fe3c3428146c5842e3f6a361c5e5068a45148c446bb8d1a3d52341c0450092132a328d0810179186633b909a853f1a8414f866889b7136c7304581815e02d42f7925c8acb0d5473944d780924a72250c5f90dc9127e1a192d488c7494c38992f687ef181c28643e98bf20cc411191470dc9093e177817d05e50746241933881370fa45b8849f179a07440ac8bb10a1616045e7809b15d2093c31e867f153e464c53491c11fba2b4ca01886109ad093e04d8ae90b022f3c0ac8bb1093e2f340e883ff0a160fdc54f919314d2086c569940317322d1c6e3824e87ef05645d8849f179a07442c08bcf01362ba4146846315a62e620e8c1d1153e2dc433f809b15d20a34250830f1fba218458e8581179e127c5e6815917623e542318bc917321a7c244812515ca2d1c5e285df15b90dce3bf83f683a3026c574821d03a219445a341d181362ba424f8bcd0c3237e41998089163a16045e78add0bbe2f149a981d106e60a54012856505a5194604d8ae9093e2f3430c9193021a17ac2c08bcf02b22ec435e895d12b6101430785d90442089442b815309fa0c4c56d8fdd0d1221843fa46198b022f3c04d8ae914d2086c30c8d1d0ed5186650e93c71639027e2cb809e8c1b0f4c1da45818b02127e24f860d237a127a27cc6bd277e1422231c47d0d26025a20ac1e717450c4696a8ee7049d05660ac86190829056604d8ae9143a056423187ef0621105604d8ae9143a056420a8bcf08c61fbc5b8847f09f216e42d786f48c3f11fc8604619882a2f3c2948b470c322e644ae895b0d222f241d7913d0c26049482f8407880e030422d4619882a2f3c23187ef01362ba450e85d58686149c349848302b213ec37893748b6f056486f4581a3ca2f3220ac4630fde026c5748b71143a05649ab84148ae714f42ee8f832085155e2a385450b41127e5e7809b15d2155c2d585a306861bac423849e8aaf2f3c04d8ae906862f3c3038bcf01362ba410e850d8f0e143431e8ac88a1b3d8c31b878689af2d1c7b48b988943026c10e8ae888c7217c23184a1179a135c54f8df90df62f3c28686450fe9143626b8a9f09422f342318df90df62f3c04d8ae906861e3c77444d781362ba43c792528943214424fd11316e112162ef90d088c729a4231878f01362ba442f83411dd219143fa8fb9179d118e04d8ae910be1e3c42883411dd218f432290830fea2f3437d8bce888f1fbc42f87f11fba39aa20cc20d03a90a8e15182270655026e1a4809a86eb4974056409b8832026c534827f06ea0fa42318bcd065e2874223915b1ed64cfc1148df30ebe05cc6a344478832118c5e6832f153e28742238bcf0c0e026c534827f042e0dd41f4895d12b60a747b58f5f0452089c5cc86930fea21743b8877925ee4d2c13a8bc5163a0774340909326320bd2231c447013629a413f83e90d821bf471c83e906ea37fc04d8a1d064e05cc11492211ac1111e1ba8fa688333ea41bac37508322f3c1a684191a322f3a20cc4f1083214a42938b471732111c287895b12ba05840b28f6d0d7e0fec30792bf08de089c7828454888f10642948b47088e026ca014447943a0fa404d8a69163a4c1c9e1441987d2445442c8f7f02a60c4220bcec51f66120c2938df520710fa61a28dad179d0abe24185270d263b72082c67f020a0aba04dc09b09ee2f3204dc09b153e19e436082230d7e0d247b593af02a634645e786fd17621b1c4238fb30d82426c1a2864326220fa220ac615168d0fa65e68bb10f322d1c3618e951792144c2fd8e9e86bf0cb499d82972206077c843431f810e00a204dc35f12ba17bc196895b063e026c5d88b1d2676088c70081d1178a054c0d885df265a2dc21afd33b06be0dd60b48bb086bf18345e7860b17921a443078b47219e0cfc99d81531b2621647bf935716e10c7e867831f069a2f3a18fc5ef12b62574196933b01121afc18f86910d262f245cc8b190a8e452c0e28d50863f0d7c5e6810d063d0d7e867833f063e151c2a28bc9178a17748a8431fa19e4cec4ae895b26062ec419f815304461afc95f8f67168e0f9c7014311a20e2dc2185c6bd26fd0b2e3258643068e1e4418842c78c96190c31d834325d6340c8f786c4858b0614046818884e7022401b803505a108de59e8b42845f02249fc421fa7fa38ca0d7c1532661068e1fd8fae82d700fc6bb4089903e02220adc31f2429026e0b5933a8113026c044837082af1a3c7c0413587ae0eca076cf89203e20fc26c8fe30c8641e205cc1a704550226076846302ae1a0c33586530ca220540ad85dd0d9a213c426901f0f9a20247c493010aa64bb435386af036207dc1b683750c860be424d8101059602e42f68089034604d431386191e3e17642008511015a) (ReplayFast.packedGroup 6 0xf8625f8c52866f063416b85d10b7e30a4135902d066e3382177c2ef00c241f2177c18d05ae0bbc116933f04fe171c2a285bf0a8e329410983e10b410bbe0c685d10b7e41f401b80631176099c131832d1f9d06462088b06831b174433285bf0b220bbc662818d04c60cf419d827320f906361778cc5006606440c6822d121906461778cc500660a9c47f418d80660bbc662890d05de361c17789890b22331416b85450a8e15249158b45031a28d451489bb145e177433a904320320cb4427884d13a2407c3bc88090aa636443118191211e28ca0c8c547145e0d5c09f8353194203541e2816b0c063d6a0c6c2ef0b220b5c5a289891b2206440c686231252325c6368cb9196a0d541e287d502d6233c64149299312188c5a2835706a631ac6508c9f0faa0f140b58c81119f0ba41038ca885df0b5c49485910cb21994496825112020bbc1a488ce92830f8c2ab48cf8cca24b42c888cf04e60ce249fc2031f0924b647085910cca194c732833c92533384489c62519c9240e10381e891cf01b403585568b23164454592351255164601b86590cca239c1048f850b220bba473ccc50b8e15142df854b1172239c20c910c91cf22e416b8d91039622e42e385bf0aae0f861f081a0870f108c1c348538a8e152425d83b48b23151c2a5857111c23ff432c86650a8a194c54588b922c20b3c0778181049e417216bc58505ae24aa2c7ccd50d4a32c216bc9030a8a163c5eb866d0a8e2f4c2c6858b12261964332827d11ce29c484188530e220b5c101859105de1a949b542d7922615142c78bd712e6152c47381d505ae243683e833a91cf239c2a2858f122625cc5eb89290d4a2434658492999aa243645c88ce91cf15142c78bd70a8e161448988e117a616342c589030cb2199426681490b2224347fa82871f0a3ffc473490d8b8e16fc1ef86fd0c55239e2a3854517a6180c13e866d12ea25c453882890bca420c10b80c5121a213c17f82fb0ee21de438b823520421d848bb459184fa151c2a28bd30d1a19b44ba89710cb21994142820314e20bbc2f290830ea2085c301833f109e21343b887791012033411a90210d563b348bb82ff1c8d163e48989030cb219942a385dd0cea24b413e894112fe260c5ee858f0b224944427877111ce0a14101892905de1d4410b833f046a24442a881b30d4a0bfc06687170ece078c6448d8d191d239e2a3894117ba1614489893f125a3ff4470894b0b8e16fc37e862b11ce48fc0718145253d0b5e33285450a8e194c16682d705f632c24a5c8b90dfa3392467cffd0cb2199414282511f0a233c1774941922624b447086fd0b0a16fc2e3862b0b0e151c2a28549025a2eac67288b918fe154467d83d9070e3d1c2378d07072a2d4a49fc9810b0e261a496c585125716fc2e3910c925329e42c38a76922716142df85c7221a1bf448985850b7e171c3158ce5117231fc2a8844319f5244e2c285bf0b8e1bf4315820f0a8a151c2a58bd31226341c2b781e91929244e2a2897712e6038c10786590cca197c2a3865307a63fd47f8924b20c924362a2897304fa0a1c538908310a61c441ac83411219244681b9042921b41f457949038a8a151c5ec8bdf0b0e2f82470c5470a9615c457b48cf8cb2174433285bf04c6240414282f3119e049c47049018ba216fc13182851f0923fe83e833891fb0aa463c48fb8182116247cccfd19de10445fe48f198fe33041548c3e91db081c7c248e98a8a152494541358a8e152409a48e78cca194c16885450a8e34ac63f8cc1187e0aa416b48e183024172467c6590cca151c2a581e9049d22e62a2854b049622ce10481d4908710cc1c5483b97f6316c06681392169207e07b8bb68fab32cc1ab8c9c853b0a7404d47918b3235aa3bac3e10aad0b5e5558aa50b0e2aa2151ca331452161c517429d81222dd210fc3df1fe505660ac821f06923d4c0a5814f0f7e415410286a1053a403c096832b054604ac11482d6843f0d247a98159029e01c43df90550d420a7480791f7025a05940b082d70f22087c3ba86fd20a51dd682a87bf02ca1a8414e8349201e3d4c0968159029e058416b821f05f2077497987748fa7024404d42d78d42079c991899a843f0d247a981590296053c182807120aa081414e91f7025a1a8416b8791043e1b0419e85110dfa1f4c6ec8ead04a235c40bb89ff102a28ca3c8d1fb2835087e82a83491ea6081416b81590296053c182806905f20a748fb87d525e64ad43c8933f043e0dc413f8e4f1b62207c6a5421f8dae09fc1b8821f1b5e352440fc81502ee28ca3eac6fd0fa905663df905506923d4c10286a1053a403c1838a7d103e05647098a35032a2f420acc6a106921374350829d0692403c3df90551ea60814183808922020ae48678a7d054e47dc09685110dfa05646ec8def0bca20448d6884f0ee2085c13f8177047120ce2f29250903f41541a48f53040a207c18348318d22186240fd0550692433c7a982f903ba1dd63ba87908fff1d0c08f47d38fa639423eacb87155a1444a068a348fa70d5474a42a3854607a23e7c035006600dc6d481771a851efe1a48f5305f2004c82a820503d21a5c14e8063060e433c3df8061267e02245a5832f006a07743c887751146261c4c586fd04fe19c43a881771b611dd6303834504fe1dd481047bf925622b478e89248f23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec0fb8c9f12e631ca002c1a119e2064c65a813b000a311c07381bd17f607d4083800b01ae238464f41f5832632d42a2854b054e0aa46398cc904ae07620dec005188e039c0d08cf1032632d409d854501a2002c08382a70552306c639400b81ce00f46788193196a04ec01685470a921cd439c873d1f8a0eec1df8cef25260ed2002c1a119e2064c65a813b020200b433285470ca6011413783370f0a1ce406a8005182a00ec38a800303ea31cc16882a9248e041c62d80e5001606f40e0831f17f608c464f89b5060225c44bb431f8a961524019831e83eb068467880d5005a09bc0c98cb50276001460a803b0e2a400c19b8739008a04042a2854b0a9200dc4b98c9f10360a9c08380e5000e03a40148c5b010e2fec051822d1e6607d240dc193020225cc64f854505aa07d61368c88800b068467880d5066e1ce41378045032632d409d802d0a8a152c40d8c9f000a31cc01b881f18b603a408382a705aa48d40ec8cc9191233e4116825712fa2fec80181f4800b0cdc39c881b193e068467880d504de01140c98cb5027600b41549247020e316c002800b103e1c54019800317f608c40de481b832632d4080897318e6491c0bd8c5a866f06844c681a119e209bc0c98cb5027600b47e2803f19120cdc0398f84866f00b40d08cf104de064c65a813b1f8a010467787b10a8e15241d98853087233cc67b853108d509be1dd83cb077e25d467941f580f6033c05141a1832632d41ab826e832725fc801819303ea327c19b80d3117604e40d080030e6e0d546748cc90632243495a9069045a04346398339054e206c0058106921b06840fa8c9f19920d54674831901a60cdc09c897f0e6e400c2e885bf17f6262c0518a19000e0a9c4ad8263066922ee07080dd17f630544c5883b80f2028a19bc1a1032605dc5fd92cb19e90b6e89a8cc883eb07d40c941a198b606845fd819312fe400c8b8898b04df327c0fac62919f5068662d80e912f6064c4bf8737159604e408382a7185231cc0d0826f03ea07e464f862719f106860c985470a920eec02781a119f222ec1e1898719de1d0c1d98731087211348a68c1484df064c0708cc904de0cdc64f426f90763054136826f19120b6c674483b805a04e406987190eae2b2c01981930202198c332854b0a92010c042802901fe051c67b819b0a6633cc102c3df09dd064e08086630cca152c2a482051912252c64f835519d209b460a80431336064c0198085121a00a20c9c99b040a32244a58c9f03de00fc0c9802d17f6262c41d499b9296327c1028c8906aa33a4136817f1829262e2a2854b045a08c453a8c729297262c60a899b17f601e44bf82051912263401f819319e2400c0168139129605dc63992a903da1c643ab872f13b302f422f819a9337083c06f8cc904a20a224a6c0e91299262e4c585cf0b7e10c44cd810d0a2e33d24cdc0db267d263667880d70196034464f8c1517f6262e4ae8cc8840b08147c241938776064a4c3cc470a8e15241dd8193034233e41e18cef076a260e251882a925b0eec32c86650cbe151c3298cf30782492449641938a8a151c931819292ff25fc16e8ce90cb2171c37c8345031925fe39f897e9303128c2a38549095212b4679920f19dd25fe25f8c4692fb00fc0f9871492f700fc01e8c8905c2311a4bbc58719f122ee1dd88bb078625d64298cee92e7199432988b9059e2a2a4b8c62519f5257e1dd83dd0325257604280ac92b73d0c6148c2f054e05dc4a6c139020d252e45c8cc8928f01e42a3854924b649c46788439088a1904677492da0ca33ba495c0c901a63032494c0350a96152404680f1005124360c080fe920324041e783cd1a1124068bd8d1691ff15142a4922891770f241e78cf291671b5c19e459185723f32177cd2b19f6154463f419182c205947b6418d83220f840c681910b220bbc08689a31166188c13f8ca49167063451085c70b7e18bc45992390dae35f2459c6590cca15142a383e324c6155c0378207200213b23eac3e307b91dd64ab88e08b23065414e43e18b8e16fc316863113120686109877483230bbc0c886290c4e34aa0c8c2ef031a171c2df819103420f76108855683230bbc2e385bf032218ac1f1859083230634312819085df151c2a282a3032a15142a3894685af15142a588b2834318ac0c8cd210dae33820c6c18d05ae064417782130eea457c48985c70b7e0682177c5c70b7e0bbc107910c85df457c670419185de0f840c8818d1256037c19bc251267d0bbe0c8803320fa063410981910b8e16fc17787750dfa3fb431842ef831a064410985c70cca15142df854b0ca609ac3ba82d322c206820c8c18d0ba215142df85470a960bbc19b830307ba0af40ea82b704ca1f5494781908fab0634177833707ba0adc1f0c2d719c106462a285470b421dd431283e303210f760c682ef066e0c0c16b85450a8e0f843ea915f19c216843ba83dd1175233e5fb8cc90822334245dc5cf0b7e10c46388bf7199233442088a430462244c64d47d587c20bbc19b86650ca640ba0c8c5cf0b7e10c46888c0919f6154c0c843e1831a0bbc19b83030ba215142df854704c60f842d083e30c4a189c2c8d22f0539154e9198c3e87c317442df82ef066e099c0c682b9120208b415382d7180e31f46498c3b22ca1d7439e83e105ba33b41a0817713a1) (ReplayFast.packedGroup 6 0x2fb44098c4118aa14dc054c1732009001e68b81f918f100060fe8005015a23fc48085450a92000468480072456052c60090ab18c2249c4ab8c4c800f00042218cff000e001405688ff1a12035468b85450a9206d461a802d232a1d5c1c5842908ca3002003c0050a8a15840fe82f9060216240008c01000a02b447f8d0901aa24043fb8337081a3f040038c61124e210c62687250e32255c0da4007800a02b447f890100020c0460081fd05f216243fb8337081a48bc68480d500e242ac0da8ceb0e2a05dc8018737014a02a4003822d020e0a9c4598d7c800325fc00047758e2a400c4214001800a15142a48929000a02b447f8775015a001447f890103fa110c00087f702820be44b9897b0b1223f438a805520061f1c42189811862077c62e498191fe26040a5846d130d2606619843b187123f63fb814105f2162402a87c711f925ee634800492e702b400288ff120207f422187f7028215142a4802d00aa1c643e3875708ca48ac47ec00511fe2ffc5fe9267180911960bb819a80031fdc0a082f9000a23fc01c85450a923f041c5805f00e210a44ee85890e2a015480187c708ca33f45ff8843130e317c0bb80a52552000460b84ab103e312a421c17324f11626016802f005616245f347f792f60b845ac415182e205423bac0c512b6277404292868603001463480ac83fb001405685450a9207f418087752456301a0a8c0e902a11dd600280ad03fa0c044ba88ff120215142a4838b0ac210342148bfd18022ffc5f980410d4a14dc06a877512ae2f9c01689888eeb2ff40208c010cb2198c2638be9095624e495641fd8ba215142df85470a9607ac3ba81fd03fe07e40f98c9718da320c0ea88b919991dd665f81fb03ee329463e877512e50c064bf8005015a23fc48083011a2e343c65f80cd005600142a28549071615842068d050082206c3e1846c8a5b00140bb8173187614b46324301800a02b447f8843197225fc066802b12ea24043fb8cb7232a1f0c2a2854906020e2a421c97f019a00ac4ba80050a8a152447e8981186a3f041c5856100e2103467f90ab232a318439281731085262602a87c708d9261e61990ab18bd23f64bf8975000a02b447f89010fee23f44c0c6a5013523f667f81ff02ee0334015800500824654392802b0e2a1cdc2a2854b0a923f041c58073081a02947728007045a041c0ea88fc92ff001405688ff1a19110e3fb8004815b001422180ac91d3084c51e4843814a4aa403d8c1904de3182409cf43038631d425582e1188116265f68f4317e502b600285450a9216fc05685cf10850e1e0ff81f919723d0c63b40ad800a0e1c05680d51a1502b647480ad1a4113864f889f9072a278a056c4e10a8a001433180ad0ac206d41c388e9120248e432c8d13186e3404016804112fe318c07b84c7102616224bfc545000a02b42b08d01008230dc0168d13070e342c27081b5247225fc8d79195252a07cc65e82e1192116262a28547140e1624502497f989e204c80244e1800a02b4474838709c21e166318171186d16262c48587255913862e385bf19b244d431740ad8f0a045c05682b919b102b64bf88e9000a0e1c2e386650a8a16fc2a586530c5e458416680ad003a13824bfc1170f0b1e14002497d81a603345f8497b808200fc6454977902634024bac141027e32ea4b8c1eb1f0a070a4adc0d51435252e5b7858716d9251e0488a88925f31946878c5326ce345c6938d0491d323a4002492d8686272a494c40d071524360bf82f691f7171c2df862e9177084c79b485382622e3240dc3c125a5204e68984ab189d1fde2a285608f0b01c47e043878a8a15241ec83868c1b347c68084ad189d06361a3818c8b232cd4568431f90260c7c25284a918910c7e67f84ad189903de02280f7063d14b607884e19f8201c408843378a9200142a2838a8603103423641f5808643da0dec26306790276212851680171094970400599ea002c0028c2f013a064e1ef8c50813b027467b853319e5027667b800b032633cc0de8005185e196433186650ca6027427884f925962fec13781f518290b6e03790aa84df010c49441bd894612940de8cee83eb33dc2a3854903ea2be459b83b9088a33ba0faccf70872251c3fb852c837b151c2a4860c836f295c0508b08813b064c679800b19ee001461786590cc615142a589570a2207d4623892d098a04345fd803d130204dc09d892f14062e5452b87e3013a3f140f581b703aa31ca0c9c00b000a30bc32c86630cca194c93584f9000a30bc0fa8bfb029a0f7c27384a324d6316c0c980cd200a06f20fac4250a1d064e0b9850f084a2fea005ccf7000a30bc32c86630cca194c678826f01aa002c62d84f905b6311c099898103ea40143a381730fca2fec664819319e6465c2888591003a043436b922113110b6e0028957185d002e1378cf119ee0014617803501e249ac67981410016064c3ee872b0e7a0b6c022881f1eda305403b925a85b733cc0a0811f188d09be678853519ed07d60758981023906f64ab8c468343400c89d419399e233dc0028c2f079604ec4c0800b01de311a09dc4e1102a138a005ccf7000a30bc01a85c70b9e151c2a484a3130212946238cef008a0ee447d8f6c800b064c65a800506ae327a002c00b000a04ec0bb8bfa8277002c00282db1595002e0c98cb50202)) (q (ReplayFast.packedGroup 6 0x462227fc27b051a256434588ff01350d4627f816e84f721ac0ca88cc8393019403183070bd611943038033006e098c69c82150b0a07241a386eb100a09ec468886b11a61a2c37a88c9124e2304462427b80660a344ac86370d16226413d803506ae1f3c1548db084f74af411dc1771a9d072600888e50b1222f4345866f05f61c343544057866600564328195115d00461a885e30c3200dc01c86750022143400a85e90ace24fc4628925115a15a42c289231dd61a2c303827b2159005633a8619115a004430c891f042e181c1a886b300c601840328067208615cc427901f002a02842078ee110dd0056821884f0ee20d4410b85e30c3208ec0dd88c4802319d41a8840d00221e64360860c8023015c008800f002a07223ccc29704e60be41a887991162223442580a10c6e1d423ccc345052e09cc17c8619122209fc4564675806a00dc3cc80890cea0cb477e46758f3200e487183510bc61efc4718607068a19d4856868b11c91efe1a885e307ef0d141fb479986a2178c30c83450a1a45f430c850d0c0e0d141a885e30f7d143633c88c486a318641a8850d11de22b41a288ab006e00e43cc85dd118a19e448f8567127e24942c289230d16299a3ccc8c50cf22d340198039210a1a44482892321ea1e642a3860b11b24bf448b450d86a2186401b8039115646944568443065a14342ee891e8a1b247c82388d887ef08741fb43518c32143404488ef125e247c33a827f068a0d4448888d905f20a5c139450d8bca18644628607042e19e41a2850d0f7f42b446c86930f7e245230cc8f70c32215447249518b0a34d469746198d16186247bc03300720d14889884f108e407c76291891f2a1a2c4bc89510d26242c49d90852236450447b85851f1225aa4a8cf690f7e24ea49fc03700723d62455c5ed0bde22aa460cf89118124be01b80390be615a2495cec71f6124a601c8e3d0dae38c2493c5f7006600e41ff850b086924061a192f891ff065444c48fd87da42722bfc2f90afd22ce01e907e903f1fdc7ae8ed09027375c77987028fef148c38147c78bd215a23c8cd3302e6367a36cc2fb1b6919061ca8f508c1b0cec221458991c61194475457f852a09ca2a9c53d103a1dac82b452d8cf641e2268c6a101120a5418544cd86ee3b82232c6811ee5110e044829516950f461ad80550f66434c1cb43ad87a239f21c5c0cb25410afe8a48089057d0d2e0378073022e044404492a683eb1ae435f833883871f4c4fa40ed938e44444e881f5137e070c4e1834b0a3a271477780ed0a2e0d2c0fa89bf138e44444e8851d138a070c4e186551dae195c3278dcb02f605fc4a8434b938e44444e889cd0386270c0fa89bf011226941a589cf01da270477789c508fe0bec31a434b83ea26fc888866b0d820eb442c838b0e161614839834b13790eb688889d1139a1a2c13c438ba22227444e6868b01122694335885b101247620e1c9cd2222070c4e841f583ea273219bc243219907d60fa89c7222227442918089134a1a2c381885b10123b320fac9cd102a27020e1c68b0112269417d89c10e1a4c92076c1c301da27344e088150d9e1a044e480890c9e3ac42c389cb0c1640942bf82d50ac2387c2a88e9a838703b436c86cf139a270434089c90cd6193c4e384e51ef2274434581c30b0e272c88d860b0f2226fc1d685db0a1627120e1c3370a3a3ada076c6cf139a270434089c90cd61954327858503ea3de44e8868b038613341f189c725ce01bc0a486a701da16842658837137a0ebc762850b137e49d44e241c38d021b3c2c281f51ef227444e689c11392022433586550c9e130426285610f6e070c04843878bbe47320e1c1c3066f03b44e2850b137907d636789cd13821a044e4866b138611f42689079137a142c4e384e5138a146475741c38a3a376a0c6c5171cba1442083c00106da154a027c0330a9615240fa404b809e000406680c9020e012c4ee8be50c4e24fc6038bef03862ff41ad856f031a2fa419b8beb01d60e1c1cd91a302410e1e0e18bfd095a301219bc00103862ff41ad826f17ce30142568301a52220aa0c6c0cd0096041c4ee8627180e03245f2893f17de070c5fe856f0602010c40f818c860300042a28547006e25a42a88bec831b012c066810701922f9449f8bef13ba189c60381c317fa15bc0c086590b8e1744332854717f20cac4e586f90319012e08380d50096256c4ae8cd083fb067c026923a8097041c064804b0c52307a0e1c44d01c9012e025865901ee041c332893f121903962a385490c81012e042804b0386060407241c3831e313a072c085008600cc7b681270309012e042804300663db4072818f009506d61ad83968097031406181190096013c0008439089a1834680811d06b61d0c3d78396820f034c06a892b12fa3284042818f194502b60748f3e800f0efc7e2400587863f12000c0051b1a00142a285492516151c2a5800103d6001c68b81f303d2323a003c005015a15142a4922b000206d40f9800703fa001405688ff0386323429b8106838700040f58f84820f014402681eb0a8a152c6128bef038605dc61481d5054e08b408341b5800207f44b88c29056e3382083ca192535001e00081fd000a02b447f85450a9248ac7a1814b0ac2070c85582e1000e041c7648c070a5a24ba083cf4303860b8402681f9070e) (ReplayFast.packedGroup 6 0x101a2eac4470ba9249e09981410961008e011801d0455247e3738927123e297a494ca030a4e283a493c9270a3a148452a492794c6146452e492581b601d2491c2c502dd1256022804705e9081e023820700e90e361d6849507192486836850e923f149c52b4917922e14742908a8e922f2a5c2938a90922b2a8c54c85191529244633d867f1549242e293852913c9241e8cf8ea88f0335640bb8dc08027004c3c08ee091d715444754905846235522c8c5350a663a8a11bcb3d0b2208dc5da48ff88320b3247bc5a90c7613ca477c68b240923ae4ce819514c923962728e4c91c7022419782b091bb3b3486e912a91b30a940b083248f7319c43dc48d788fe0fb41bb908b246e234c40685310f76104a469c37720ee422a2f1c5e3238641ea442c597110923461a18f631dce44aa1c2c4230709233692e92a291931a2c28e86e89027148c40948c589120492460c0d50d561a9c23190d48b5b16bc2d68906917b22ac28e90b2916f22ac28e8eba916b147445586ed1f621fbc89048b1852a0b32457c14d24f922b61e9844d258122ae28e885f22290aee88882ba880f136477842bb8a3a101c15d420184024e62203c4070a3a146c0ca89ee8c271ae430585eb0bb1101e28e8519080d166e16287a88b0711cc92041e583ca166c4b04407875e065450643af8d3e184c2c18f93075e04b40f384070f7e132a454c6b52161228e1fe836a913f0d0c971489192aa0654448421f82ca00a2007c00f043d0646007819089af003c26b478f801e1e3a281c00f0a05056e007815a9133003c7374849801e21223d4c00f0f5122360078f0c90f3003c99b486f801e485a14dc00f053521ae00792c290cb003c7f84857801e485242ac00f1dd9210e0078c209037003c6bd480b801e2a4a3e7c00f22cd1efe007905e8f33003c8304795801e418a3bac00f20b91cd60078ebe8e63003c7604729801e3dd236fc00f1ed91b6600788568d67003c7914029801e00a203ac00f00e9186630386188d130c6419c46858c0a1a4c28f86e91de647fa1a5c00f07be3f7a0e6c0730846495c0e6838c839f0d2c03780730222045c01281cf0711001e0208006806f0f2c01b461f8d6a187a33ac041103505ae017816a8c331a4c91e460d8cee24820cfc03f033d02b60b880ac871700ec1c5429f8a960a7a165c607059517a633d8b7a8b13177c884457f8bbe2b1a2b9c5df265906d61de81b48ad705c44a642a189162bb2095c2a102550b3604482cc85a7022416942cf81120b3a2b4c0892609067e0cf8e688acf17b44a2455d8cfa202a264c5e90991154e342935086f300c41bc450da4b614d4805436586ca4a2a27fc0892489093612692ce800f03540034465882204da004c13101ce12b40048b2a806f14c401b4463828204fc35544439dfe473c7c442d181120b42220c07f01921cd439b872b0e921d548a6815f0a36066a207d00902750c1e00787a91f390afe2cd903a856b003c90642ab80561dd2056c0c90159002639887af017a00241cb42838cd20ad48b1855d24c6182c20a427b819a03546b4427385ea442c17841c98cda19e47c74137819a210a040c14d057d019e6e281771ab90196010802502dd018e1ab911c80c317ec11280ab04c5015e09b811c807316a43644037827a12a409d9015105500d60078045202d00ce0ba9246801f444400740158dbe17e419a40138cfa0aaa007c00f114606544b14011851a2562007c0150022015c007868b0026235c2bf884a80270d143038015001e1a2c3fa885d0ef21b1442c878900ae08b4813827f002200d40198465006e2344221832f111a16240ca8013104603249128d30806f0d143038015001e1a2c3fa885d0ef21b1429e85e11da602042f5821704fe09d43b88057045a409c0318061006a01940338239046a032401b8dab088605dc4374037806a00dc01c806500ce004c0e48e3f06d2103c72a80a50ad61ca20e4c3e7006600e436b843510f2103c494401382ee23746d8400f80ae00541a282170022003c3fa885d10b21dc43c4898508ca25ac4698443065e22644728f7d1045003e00889850d2217ac23286b900ae0d1400a8217045a181c007801312d625e446985e10a8e182c221832f11ca08ac9948af480af0054116902704fe0d1410b860700221acc01b888b00ae1a444c286b908ca17ac4b589790bc2118c0dd85470c16154c4728e0b1c1a0f9c18b85d880af005444580110fea21743b892f7130a11944b540158022005402b85eb088607241399355190e09f4111850c84e7005422188a9116a1a2c3fa885b10123b3440a88ac8393005422181c9115222d4146868b12b1072600a9355088609ec13e8347002a181c146902324a60bec4ac878d1fba1a2434986910ef2218449d897922b23d6c7d881dd204a3e4c31286271216110473f4057916e26149aa85ef04fa321c221822311ae2a7447540158022005445b89850bde004401980370d16015c4758223065a098c46b83450fea09f417d8ec680af1a2c3038011006a00cc01b8039068e08744ac86eb0f2a462431e828b051a20dc42c88d70f12438c139831312de227c17c83590d520a0c0ca8173244a254200ac06300ce015c00a833103921b5c27784ff00ca018c18380350072239445e86d911b1072619881c904fa13fc286c8e5117a1a2c17d83451d8e))) (q (q (ReplayFast.packedGroup 6 0x19642e947819ade1b5c3c0484387fe42fa178d31d05e1174e332884309f1172e2e984588b871af42e185cb07fe4cba56dc1f103f6388a4b5c00106da25aa2cfc66505ae0b4a2cec59f0b3a01d256cc3d9218d2b4698a82d4959b170c2e5862e959711bc307926f244d2b2612c92d0958f17142e6862e8acb159471b456b81d22f0c2b548cb8d7a1014465861085370a6c1674ac396ae2dd42938b62958312941e084e291fb23f458f4abf8d1e2e7255ec4d9099e2822547ca8f13f52ace26c8a8f89a627c2213c0e1084e4b82482ce15120a38ca213d0cd084d25c64b888e90a5d1cc63988e92925f17dc9f34901811245aa398c5331d191aa687f9220835b02e411581ad059919ae34289ea8caf1a2c26c8e70893b1364338849c89431a2c87886a887cf36e427d87310cd60f9c2f5809b053a1f4c49784179512222c52543e792da12841f491930446195c0a990d701360a743e9930d067e2d8c5ab8a8916da120c20b852705f620dc376908f10b22dbc7bf83e7080519ae48084a1232619ac14e87d3261a2d8c5628b571512120c54747318e6213ec6dc8ab3120325b4158809b053a02240488ac515122db44808a4a9567464c04d829d01221a2c562801180222a22556cfab235a2dda282c28d0a092aae26c8812953f2a7c29985351d412a8e9a3811088ef11dc23a80748e6305a43984aa1844200a254fcea50a6e3aaa54ec6bd1f6d07160e2822e89f73a042998e8687cf0f9c27d4a999d5a14cc7594a938192402c8a64a8f851a0d0c04b4a8b8136024414e8269158a0fdc5b94a7d81ba3f5a308c5ef1f3117067e9912a8167170c2e586308117113c05992e10116116221bc5c1086e4d92139d1bd025a1844139441b849235e420d85d894f70d5c6c2826d1c49175e3018bdc874f17b42eb8229074e10d423b875e8b5b14742d64a798d160d0c1468e2b1d9916b623f85ac94ef053c7e7445b8c1e116a526c5cf10863b5247aca4d1d7a16bc42c8fb08b373f7495b428788fe23d2142c33b050a0a1c03a42f18b360bc247bd2531fc24fb2363c6c911ee1b1a163c1890632060a01cc2c70686147445a844710b213cc38580388a5f17b42974a7586823ba2539c47f1fd64fb2538c3a9034529be38787fa94d3216445a45bd868a0d044e8423b847636da219c5cb0b7a14442194a678d42132c333824f03051dd6022812903021dd2180c3bf0601296e52d85168b8317042e9843094cb026c0488b0294c701fc1a84a6186b60ef41cd416b9b3a378c6f48ddd1bbe0f140b54a47948e36c252ec53503351f9e28d87e694b747c42884a559ace05dc6e64a5381d60482528c7a905e11436064819a86a3035428640a9819a02a204ac09506a1160e3078582811f023c7954613826246c204fc5eb013d0e161ec83848807151c30943fd83da4b6a1c0c3fd0701068e30781a28543100c15049d981922762155c0cd0555286692e8a1889cf04c427349f9a4ca3b8a031c06313f238e2521c8531bdd0c6e35c83310635283e2e785c708b10c6e521816e83231afc18d81910cd127a64f48a0f13de14744f34a0f8a36148c50b49e9944227a42948a0e943328643af41d584ae3c6c03581d49217294448589e70a562802528ca0d142e14944f7492996422c442938b08922f04e4084463b8c76288448b8a0c8c7724a448b863a93bb36fc0b88dfa819f033c0688e48903320644ee8da2802b005419c4a4983ee07c470442df88760b7a523c1771a95290e08680fc947f35a40bb8dd2943b37e42884a1b82e237f250cc5fb049217622b7c56f1ca927e61a98e2c82eb05d46ae49dd82ee35022b7ce230ade390a32ec65d01fd271e1b48e54933b37640b88e06864f0c9c19d499b9b6205c46fb498d8cce0bca4c4c9891b55262e1ab8e34931305dc6a240b1810e02c24c3cfa3067526166a481771b5d26062df85cf0859256e19188d912b5249614a82ce9197088436c46af85320b42356cd3f1b4205cc69b42679ab605dc6e142118422249212ac5bf0ba2099a121c24304aa17620b6c5c302d909662de88ca848b091412c416b855205aa34dc6ad0c6e1aba12dc25b254909ce1a7827282a304e40a843a78b8a0e9a139c69b04e5241e09c89808407011c10180748b2316444834925808624924c1c0cd01aa03246964981827e04cc6cd497f8086036403a497d8412083c168497b87b203844bd48eb846223aa4bdd26924c125e6181803492e7152c2df866521f60b42002c041000925c62f69104922f148428c8a16922b245c48a44e7807a00b4384873d1306139a4b7c4bb09db052427647ffa5421ffa399c4a30e6525ae2df85cf08611cce21e92590e6606d24b4c0d10e121c64395872524e6117c05249639c4e07bc716495d83fe4ec21cec4ab2316468c1ce495ba1da00a231ac47f0c69213e34e84c68f2334f43c8481982e605c469d4009888a0022358c3bf08760022343cd83087a390a323c1f703f6383a31dc51d140116b62d686868c73179410b86b107e6182431c88190fda213c808863b210518e6323863923f92556241908d21f119fe33f912692a302242a3869f22d5003e021800e85bf0efc16f4247848e25360d381d284a709041298450917701241eb88ba928b10a4771493f81c20f6493f493b8282401a15ac0dd0086053c15a492f81124382203c47f0ce2) (ReplayFast.packedGroup 6 0x4548a48025025110ce0c5934d062e14bc21985cb1e82130c93293eb105a05fc533443383160c5c2f6862f08662b4c36781590b8e172434a443384e61bf218bc5ed0c5e14bc0c591f1030635fc18b8ae508650c5e08a8317022d170e76a8a4d0b851b0e350815926c9172e2f68acd0861166e2cd86a506c50a962e5855a84bb092412e85d881ff123415280fe8cbb00a43df92d888a3130c02487ce87530ea4060845104421972327c64f0caa131234cc5d5031504a609493f489c7026c04889191236138a34bc4b920690c6e368831b0669193698e812d0d42193234ad3730d4203f233cc08724ca1d7a32ec7bf10161974014464d858a1902321c12d0315168e2d18e328c8345a43e7812902dd17f681893648bab056419c45cb8a6e2e4a2ddc12d216d168e6c4826d1c51156e2ad8dba886f012403286b9076601b40728087256a04343c740e580ca0ecc1e98f41086e03944b5459b9b7a05dc6aa459984421efa2adc1771aa514ae4a3809a89d31edc8a484c489c70f2c38d4495822e04548a48122874b0f2c2714273831618541a7812d105a0d3c34b8615025a1a64036806b28363d34139433781be0cdc215418b832a00420adc40523d6183c0c583a50cc6056c2ec445b8d2a1902216cf0b24a50c4e0b48312882f0d1c2cd8ee887eb1db441c43e99dea2a921f3c16910ad049e032849502de049c52843a58086012422d4367a14e10b4200836700da1d7a1c6cfa50c550d8e6d98d4c86b3253c9a1432d868a46247a290208117183c2278dcb01150ca634a868f17b90c5e00e931a855f49ac6fb429d8a5226c43f7885f0e0509a610e91c684b7183c2c0926d0b9508d644686d883c30d8c1c641d18b320e920dbc70302ab3d748994011a2220042050c5fb04b610c2008c1c3053a004405081b702aa0cbc3e98b5716c6181c7da8a8482ab06dc0aa80a1046a00440f081d104d20cb41578bb30906085c13f87f510ba21643b88f7f09e616a411c81730dd50abe2f286c90c9a211a0e8c235219e0d7c99d833f02a605fc3768dcb10b23dfc56f8b9b176607445a4426994d6297c3038fbc83c306dc0aa80a1046a004411b8dcb055e433c0bf933a836f05540508089002206dc1978834836f004405081692676055411a81e1036e1ba442c870b04d229ac8898a4a836f18140db42698d862baa0f0c1b70a560cb20dbc16907fe1424331818b067e1afc0db831710ae190c48441b79e3e4afc2fe8b4925562cb20aac0a1046a004414b81b703c20cbc1fa82691286055452b84e9161105564a18a9b02a605541944269923e24a42ad93c683c3004405081b709ca08d42898269055e250c0f0832d97361b0c52b42af9e7a1b0c48f4269a19e4cec196833f02a60f9c4998619129106de11a8169267606da11ac68b0135028600880a1046a13dc13485a307d20abc04d87d306b2222c544435994ae28dc34983450fea216c43088090e220bec90283590b0a09f429742af881a181c20b82af1522181c3498483213a193481c8a850b7216a43b5885b0fb209fc49387230471105e52b86f114890fa654b82af14bd09a60b4850b07d2026c3e98416846b004411a82690b46250c2dd8155842a181c1a28fb110ba21643b88f7f02aa209c241909d203a16a47dd8a408b77250c3ae8a5716122b8c10b85e707da181c1a287730b763b622d1c915123e0abe445809a84d3004427b80a0846b06bc00841b7855e21743b887d31239027e0d8809e835f0d240c5415595c6295a050c0a102aa004437f8269067a06bc5cd8f3d1f6a1baa0d7c2691022211c7d985d50c9a2a445c48679100205cc3a840a18022055437f826901422e6c79e8607046902860aa833d00221bfc2898cd904d21afc0d785c50b9a4f246ab81b7014224a42d146ff867a4782321c1690e2621220aac64302aa17bc00882230d7e1bfc5cd8bb30ebb181c9d48a848dff1bfc2d18b890fd23b0a2d1c6930c9a211c36490eb0b462b8237fc237122a3a7c33c8ae92135190e0aa8011044606bc5cd8bb30d26078630381e0835f1bfc4238ec51f6606bc3268b89161209e4321901c835f245449486792136190c3498f6b035e2e22157c607055e3d8a37fd12321d62a02375c64d108e204454d8bb28c9b1a4c76282788bab08dc288940284d329ac52f8a5704d228da11ac6930dd2078442c8bb30e1620420cfc19f0469156e58d87f487eb0cbc7bb43f1865e4782189c7351ed50c461988fa8855f0cfc0c542698cf20aba0c5c169031621ba0f0c5271f7a23f20aad3e500232bb414e80110fa62d5c5b18ac30ba9004614e8a8b03c2142c04d87d3157e2d5c48c891b04d20d0c008940314962cb410d86050a560c447b486eb15ea21643b583f507e21e24189830f02aa0a4437f875d04fe21143269177046900463e9919300210786577855b0fa6292c48e860703c1247658193c71495156e545810d0d26156c3e9891d04d22c0c10e918915ba21645968789153a45e4112815311952bbe3e98b5695db1f4c5624aeb8fa62dca20dc88d154d0e961d28a4e816716042f782511432106c059479186721e4255fc68b157d286e50d8dc495d31a4c3488b9695cb1ab436b879095c74f1c584494397121a4c4a14adf90b21fa43858ade95c33ef454b49439622297c4a1827895bf410c5d74187830e0b740c145d38cc6)) (q (ReplayFast.packedGroup 6 0x640ac804f00c220640bf864c80c3062c04a86a1025a131497a864f00320564032804f0166039400a850f0dba0cd424584c3030606240a980fb22d203d419f806103622cfc07e8591013614ac04885c1158903f621085770ac5013e0c5804f010e03ee09686a102b24bd407e404f81f6062c09686a10b7604ac0c184c3098a013c021844f24da19842fd83a881fb45a422840fb83161edc0328fc881cb24849a140b38672019a04ac18b02b21a8409681170d72006408a810f012a02cc0339409066a1b6c08680fd01ca12240b38683053e1972072c18b025a1a8408a810f0032045c04a80b32812056435c80670db60cd408680fd02de143c0468dca8167075c04381590d4204b48b4937308a203ec24690e7200204940f44095831604b43508115021e00640ac8117094602cc0339409066a1b6c08680950a024bd47a7830b24ca4a047eb8a3f04f620b452a822d0476019c483817f05ca03e4072824b06ae291a072ca490ffe05aa04ac18b025a1a8408a810f003202cca048159022e1ae403386db066a043407e80950dba05bc2878093011a039409384b5025210da093d0e7025a05648b48a67025207a2072c6a1098613140728f35131902ce08a8087031604b4350810f02b2045c00c81d7024e02cc13941d78a0227e497a40b3822e043408a8087031604b4350810f120e00640ac86b9094645a49b9845101f6123407e90e724ca4004265868103ae07a42be83d50166091c72d40b3a4ca043435c80b2821f019408784c4822b062c00c81590d4204b408b86b90306010c13b85bb022a49b408684950256267412784250442096a13bc0190316125440c4273822e00640c5817d04ce019c98386790c9e41b2133c3190669045619a81151435045e3218116848f3a240338a1b1bce371470b92cb128a00f441581f71cfe39e43a181f581aa4a8208bc247031607d42ea818b0032128c03380df00ce3a246e28a1b1bce20ac771894525961d0c2068e79022e39fc3d883c501aa11b2123c2470315093e0c180850cb9091e03291491f9107d600c869920b5079e9658066822f3a2c29a8e7e81e716440058a9880cb1954330865b0cc603ca02cc60704ed00660c5801900b204b453b86210c3a03d400c805900ca062a07ac6a10c9e4bd426286610cc61b0a032c20f025a18843128187030a454c7e78a8702961a848c18f4d0086130c262941b0cc2198c1d4405981ea0064310861d0316016409686a102b22384032835903ea0ce496286d10636122497f86830f1d019602c80f500324b3c1288e59032a0c5a02cc059003218a413986fd0dae01948a483630f02156c29a831680cb09cc37e86d700b20064312862900ca0a94133859b0135016607a80190c42187413992cf0dfa1ae4086805881eb079c0c586a10712062c35080f5022e12544ee41e78032188430e818b00ca0564219812d11c216ec02c8ed70d72144202cc0df00b101960c586a10929016619b932e8033062c02c86a10032122497a8f4f1dde3f5407a92ff0d060f541d9840b0a0607943d481e71e9a093a00cc18b02b204b41238019263a061416280650c9a0c1c0a7933c8033091c0c581590d4204b402c82f122d205fc00c835903ea0cd419c831b0bde1b440868017003a024c8ad8a870252226440d941a8033056403286a1025a4dcc0438019091a19042658f4d07aa456c0f283b31b963b8a178c18b0d4201641788389892a1ab2178c18b025a060c021824700b2045c2dd926d01b227740a58970848f062c0ac86a1025a091c0c2806505e1091e0c581590d42016412381f5066a0ce42f786d1022e1254356898522d205fc18d81290126098c5688a7a822f056419c8335021a07d43508249022e096c043831a84b704b42dd8183257e02fc12d43218af6240a123c0590641045e2f586b9048d045608b811500d24a32190c98b1cb1091e30d80e1119901b630d842680b3062c02c806d025a1a8428b86d70a1e122497a84e9014e4994771836306ae2622094c5470c161b0a036c18b00da1af42448ed50b9e102420586a114b61a0c367878e80db143c02cc1290c4601644b583890c2e17b4139818b0dfa1ae456986cf0d8501661c4812904e6062c30b85ed0d42056437e86b915a61b3c9b28059021a4ad202cc4290bda01b403580590aae10ac123869d06424d921c4c1290c460e244b5818b14b61ae4367896715c90e26094818b071210a420f86170bda296c35c86cf0d42011c47685d924ba03cc0d5812b12061efc014857b11450e260c5812d07121b3c35c841f0252185c2f6818b0d4211d42ec925d01e604ac0c185bb0086113c110865c848f091c3e385a088eb09ac57b438994b6062a18bc52b05f6026a094c18b04e604a418b84750bda1bf435c8ad30dae1b3c4a783890c361a840ac85fc86430c843cc438995a62b3456385cb1592100c9118f6102b201948b4939f071111d62f68425158e18bc30586fd08522b4c36b909505aa169c03581e902b245a218bc317031611d43db8ae514b511d618b81290316296c02386b90d9e2b948a48115004a007424692490f1d0c5e0c5812d084a0c5a094c18b025a04a2219cae50f2104a6219818b269a14bc09484750c3617b4139818b0dfa1ae456986cf0d420564a0d936521ce4fac6544129886611d4212818b269a14bc13986fd15ca) (ReplayFast.packedGroup 6 0x24404e8d2081230274000836d012226043118d228123024431180ac8123027491c8a65030e151c2a280010a92344c685804b0282104460180f101224a241eb88c709460f749318c91046e138a078c8e70249024604e809b0122344c0a0804b0cb2198c0788b57098e043c20740f18136024404e8b73000215145b6836f1a26050468082c90822300c337897701ee3dbc8148b62815b348c04ec09d014f03f402480450cb2198c2a285470d061e0c18f893d126624d449b85871889027607880a701f60b9405380fb021a0b5c078809d0cca08ec05380fb021a02740a580ad21d225ac28740fb81fe029c31480ff01e203ec08380a7013a343404d81270b1e3382093c00106da257c32c85c7041e1bf437c82dd024e4cfc8a980df04ed049e7a1827304a903fe67280f1814e027412580fb020e03c43149243049e026a078c0a7013a092c07d81070b8e343404d92430dae1bf44c380a7013a092c07d854b0a8e041c686809b24861b5c2b88247012222e42e786630a920944288850901e209bc47080291306051403b84a3024d03ee08380a70cb2171c2e786630ca6189431383dd0de60f5c26084550ba607a2053c0a702d61b5c0868135001603ec07f416b81f60b1209ac0fb11f5041e04e86590cc6139462883d512ae132a07dc09d03b2027405385bf0ca60bdc37086230cb2239c3318d0d01f605ac45d830681f709ac66240ad813a173c33182b8814f029c07d80ad01ff027412d85d10b7e099410f40fb813a02b416280a70a8a06f437e80fb058611a207dc5c7014e16fc2e88263130d02b605383e10c460902053c09d0cc614ec0c6409d83ae027409a80a7206202b408682d70b3e363c086859f0a8a151c1728a771a1a048c67040ad83ae02740538ce50c520902053c1d71172199405382d1015a027419e86d70b8e196437986630ca60cd407d8d290322196433185d10cca194c27c832b13d218ec6e7877501fe1b7a053c1d7041e02b404e81350b8e16fc0e186d701f618ac16680a7020e0c1423b41078ca6174c28740a78cb2198c332865f0a8e194c9e68a87014e041c832831f13e1070e09a86590cc6194c1428191067504d6000836d0cb2171c2e786630a8e1f5431383dd1a1a25ac1eb809b01222dbc53284c108aa23e45ab8395165902b60eb88b90cca04d4168810d013a00041b68545015a070c31480fb05de23c44d941c3821a19642e385cf0cc616fc4b5862b0a261bf4284868909b904d60eb81350c520b3407d81c3049f34a42998d1a826b043404e8252815b189c120409d83ae15142a59161026a244c33282d30a8e0274967800b089e288c056888f136626d44db858719c102b61078f4d015902760eb81351226171c2df810d013a0bc4315413583ae037c2a2854b22c2171c33285bf04a2002c2278a0f026a18ac36b833d267e0b4209ac6590cc61f5409a830a83af17442df824f05ee098413281d7043d098612785c70b7e0274317424f85ee0f84311826112d60a94127426187c2188c32c86630a8a151c130820d0b420f8c1eb830b9a1a0c1e260801084c30bdc47386590cc6174433285bf0ca609842d3808b09f2288c28891e313d2337217bc3e10dae0bc688886fc85cb16fc32986290dc10b3607183df10c90a16000836d0ba2199419e832712fa0a144b941d987c631420ebc6650a8a152c0eb81d8858b171c2df862c815b35f4056421f843e326a152c10d054a331215cd0ab0a110a9633285450a961064169826a850b083c32c86630cca197c32982dd22a61e520ebc1d7059d02b60008cd5185a31646098497015909ee1a189cc84ef00041b68cd117ee233c6098edb19b909ce06f854b0a8e18943318659098a00041b685d10cca15245bf83e507723ae450782f7074649b212dcf43198905162a3862504de283c0a2800106da196433185490ca60ee40c883e50509049e4ba818704b6049c00085450076306460786f71815049e0c3800100621c2438d872b024d096e00080311a2e307401d871a84a725ac127c6530ba61452125c20f22bd06f615c81bc848f091c0ff81f31905091e65f81f119250906000836d0b9e16fc324423b859a1edc470423783e207bc64b421f800215145fb8c7111d633820dec5d10b7e30a40de41e9846e34a20ebc00106da16fc2a5820b21f5061e00083c5078e34220b7cd1f0a6a342a0b5c6650a8a152c08686d711fd04a676386ec8217125c085409d813a043400541279a2a342492d8c18824b043405a4123813602444a541178bd6479a08ac2972691043e08780f712ae1e12087c9571b2903f602f805d0aad03ee61f817102ee319c89a8c0881eb134428740e581721abc11540b395b6258a04ac8071845005e00f8017003a089444c409387a6019e2128d7880cb1a8417940618ac22102027c21f12b5006634591d30d55005604a93eb00ce1ae4030806501b6062c04a812d09860124327804f00322a1c7e786a102b24bd45bf8123098a198c0728335002a0904129850f1ff2506c394840280cf018403280db0316025409684c30092013c00c8a8702b22dfc059406583160254030818700ca1ae409684c30092193c543915b1f9e1a840ac92f501f6048c262916901264cfc2f781290cc62264a0d4065812a061c790818b025a062402780190d12019a030c18b0d4204b4262806525ea)))) (q (q (q (ReplayFast.packedGroup 6 0x17b415f83b723e23de44f48e528083054c019806703d601ac0398cad00ba03e46c1813f019201bc23c80cf0872352c6e892731ca600ac549872f0e5a14cc38c8e511c9e3144020406f819204fc0a981eb00de01ac0398e49016203c405780b5003a10e48a6872f0e3200b40888db081e3352c6e8830a816b392409f807f016a02bc01083b1094603c46f084bb1ca6393c2c8925b201a04ea078c0c901d604843a191911c6e095c70740cf9af2112c12540b1878a0d6202ec033115a3924033806f00d601741c4926d02a6374409f88ad1a96033c0158e490e46066c44484110eae257471f8e550b3a0eb2020cf291b6238fc07491a8806701cc02e806b00de07ac0338e430162041c6fb80f11a9637441968d83019a00ac0208e5306b63954106859d1c1e00cc1e083bd1c9e4fcc71f4033819a00ac09f8b671f8a14cc39c8e4f00660e5a1adc06700820be40f5806f00e60f0c1d18e4f00c631440c083a6865b0334015813f06b60cb4724435b877e0c2a196c04108f210e48a6872f0e3219d41ad40f19ca20cb4083806b00ba01cc656800b0b863924008853701e10cb6058850e820f041c0588e4300d63b8c196435b877a393ca0e8e3e865b352c72980cd0056378403381eb095a0cf40bf8d83088a49cc39787410cea20ac1968e4e867b019c17c8062820f019c17c817d00c502c60588e5081e3467472740b18162352c2068e430082019c0f5806f00e604fc06680f11c92108471f83bd06f20aac6fb90ab09de44b2078c0cd0056390c02083bf01e20e2499340b1881a390c0338425085239240588e3e81e3390c21d8e52816304fc06a836900820f1401881eb0e121eac1bc806f00e649dc99380f10c01019e037806b00e638b4359820b0426388c72a83a9020e019c72480b11c860cf42068e51085238fc4e3835b06f61e843d5925506d310e46bf8686867b392410981070416383c035807300de1acc71181eb00d63b8c6fb833d026604e41c88de0867b0354017803f0e121cac92c833c816338b40338e4901aa084c1d481070416383c017806b00e601bc3598e23007e07ac058871500060da49408e551c1e38fc96e822d01690da6716820b04260ea47288e55077210a41b443b99c5a084c1d481070416383c017806b00e601bc3598e23007e019c72480d503d602c438a800322ee0a9c00a8b67071314d472940b1826605041dc4067875201cc05880671ca102c671683a9064e10e410582131c7e041c707802f00d601cc03786b31c4600fc72a81eb209a183c82580b1071244e46fb8d83229a1cbc3cd871924aa04cc0a08e43077337842498e4e864f24fc3078326820f39541e683c90786392471f8e43127e0d8408343a99c5a0ecc1d48e528767291c6e8925f1c6d0ea67168d4b019a082c707802f00d601cc03786b31c4600fc1098e5503d60e8c8738e4e874f37842738db0874705041e7853316cd0e7608f84a91ca50e5e6288db0821336c41dd83df07b20f4c7278e3f225a390c09e835b088a12941cb87ad0e6e042416b810a8723255c6d8400583fe00121c4c0cd0192352c89c8d8286eb04e40b88a6286df135c72143658d62499c6c1840d24d90d8e7218359a50238fa19ed26d1b050cde06a80c91c92003c6c1432da4d636c2195d09f004e475a193ccad01c2108c125400b831e002c033831f8bde005a18dcd730a6635b218cc19513bd0c5e1a19114861701e401d80cd005602b45b343078722162c7b842f784360d0c3458f6315ea21641f783eb0f12208c187829105264a5a178d0dd24090bbe3e9818785de061c56242efa2ba026c1778a890d160bc45b1824f00210bc610e86070dea27d2177c2a7002a27d2172c68f1f561ad4338847d1efe1f2c17284f305720a342d9882e85cb11f47bf87cb09ea13cc5e3808301d61d2c25f42d7854e0052168cb09032a2752166c68b224a455c7f142c98c164094240862c858b37b436b8de48573146455642a58d2640e4293848311b50a16339801985f60062141c12f141a1a3c5194277844a2a82048ca1713de28bc5068395012109ce1e7893a84df265c504826b911626b20f3c6810d3e132207ac1e71435000600080f4802f000400b426980021a5a12ec00104b901b6000806c8143000405042658002232a131c0010d51071600081c48487000412142618002184212dc001120109560008a1884a7000499742458002091211fc001047d09460008282849f0004268408180020202125c0010b01091e0008374848300043c7422f800208ba11dc001225d08de0008898843f00047c8420f80024b120f4c0011e3d076600092fc83af000495f41c3800211220dec0010979064600085d8831b0004334418782b200420b9c159121505be1b2884082d720dc460415b8f3e11aa0a2d1ad0965013e191804e826b19dc33689fa825f1a2c70c41278a424162092c60704d1048e3038416821f181c196410d82e215aa083cacb0c6503fe11183a681fb1afc0ad40fb82e62eea07bc50b125d03c601883d0815b00ec4b440a78cf6235a04ec3c1073902462928954809719ec4694001814e012c04884e524ca439c251800100ea0f7c2a38545013a439c4a08d2102de048a000c001013a250469083c9006204bc0a6814f029230dc65e8c4f01ce07fc4594091813a151c2a280910246344c2998d1e8123) (ReplayFast.packedGroup 6 0x9da027c033009d0506019829a823f00cc32e411980660f9a084c0330469041e019841a820300cc2ce40fb806623a207cc033069503d6019824081e300cc28140e980662232067c03310f1030e019886a817b00cc42a40b5806628f2059c0330f7d01d6019873480bf00cc394405b80663cda014c033005101260198074808b03d474440338066062c02d8049008a017c27784c2816329bc29c40678cee195a023cf090dd1010e2ef8066806744444538043008a060c98e815300660d2444a88750d2249ea019c049008e182c5d14025a33a3c44144401b803600840128027045600ca054c9230309024e1789252811b121c81e40878cee444c42687cd16ee1f647d5819523590216044886b031901ce2fd8191044a166200bc5ef0d7a005c132406f89fe0632033c47f07da428a031c78d10ba16c2020c015136d00ce35c85eb046d003e0ee810e801306f47cd4007800e360c0318e49006637dc0469187001e393c0048e530a66130c0084033800e360c0318e490066352c0209003001e393c0048de1026e10344568e43095602a42998e5280c7003c727800900e63782019c00f1c9e018c72485370065018e00380851b0500ce05880071b0649b401987470fca1d0c0078e4f00123784099803d1ca2394c037853300a604ea020c73f0067003c72780091bc204cc1ce400f80ce033c0038d830066003c0a6814f1c5a018c6d880091bc2001c6c1817f1bee266c7298e51008222b420684251a9604dc02e87248083001c6c180dd001237840198cad1c8612b441588530e8a1cfc15382a90ece400c71b8e0f0082488c0ed81d3129a388c56d801f033a078c2b785590386030a033c0091bc2001c6c1803300ce3924007814d029e36c425f8db11c5a001c6c1873d0ea6021c0668d4b010b02140c78e50810f00246f080071b060d4c46a8e3902fe37da033c0091bc204cc0038d83006603540338db11ca6021c0bf8e3906a638b40a780b110561d0c39e87b10ea6066c52380d906ca0dba043c0091bc2019c06a8df71336466a033ce53055e05340048de10266019c6a580a90e46128c20888af1c7d019e0048de1000e360c01980d912fe135c1ed8e431c7e12b495791a314a500261c88e530202002406a80cd1c92352c19380671c9e44b4299818680cf00cc0a48336801300240038d8302f637dc0b881391ca60604019819b00c614cc29a81471c9e003c7244009827204040038d831ca605ec6fb87550eae1cdc3f091a70012393c8968533102a39445608e432502103421487231a9500260038d8302f637dc39b91a71ca600cc0a4800f1c9214d43e9400780ce37dc00380091bc205f42b240099ca6001c0338df7010e49ac6d880c920b6053c27783bb07aa002472140078126128c0338df7010e39449358db10272001c06480b71ca602cc6f081891056214c39f873d054e400c3a9819b0a6a099c724822d259620ec6a540b3825a024e27280879ca6393c0a080070a6614343ab87e101260f2c0434093800e393c0a085330a1a1d5c3f0875520061d4c39580671bee39440648cab194e39249658d4b00f2029405192730bce085c3048825078e021e058813a800f019c6fb80071bc2394c7288957148e4b2c7248535007704b40084007802a022472880671bee032405b8cad0232001c71683b3010e4b2c724803b1c9e49ac6d88e370566394c16386b10a6a08ec72184b9002100ee0338df71ca2001c71683b3259601cc72440078266005472880671bee032401d800724d6393c0398e491c6e0b0c707864701261d0c08f81950163128c0084093a3223cbc1e08e3f1e52390a039c1330a6e0f2c00884a3023e405409d400780ce37dc17c8133002a0a9c7288db1148e00b425f8087259638dc39f87431c921cdc3098007016607fc3238e5520d206940ea80690abe4b9c89640078076001c037838b06c5019e05b815300ce060a035c05d0e99019e4ab81531b62266c09c80e900ce1104729406780ce37846d880e90272054c4cd80c900d6453439587531ca6066c1ba85331c92393c084920880d736c409c81531336019c6f080c900d6066c7298375088a14cc7248e431c9e0f4c4b7406b9b6204e40a9899b272602dc9be8153133601fc6d880e90ea61d240af83f302ba08743aa90030c1210e46558ca71ca60dd42228e491c8639440498d4b026e45c42f38f5725a9019e03387530e7a00da033cdb101d204e40a9899b00fe03240cd805d0e5e1d3405e815d02be00dc39f8737234e23dc9c9405d8e8200da020c22d04ae45c46a5403782664602019c33d008236c403390e71c9e050c0198df702fa05fc6f08e531ca2360c2548533019200dc4158e490e7a4b2c3a98a470335010601982db1bed00ce02e80410066109472840338066360c07c8067027e0174020815303d601ac72480cf002202d425180730ebe39444cd801d085201bc8cb80b0819f0e2472440b58066360c033813f0082054c00891f100e6394450e801481631f8c7278da7027501ce03f83511ca500ce033805d008200cc17c806b195a113c2fd80731afe114c12a905a80e7107c728406f884a10a472481f51c7d0176020840d02a6019c17c8d4b00f601746e8813f026e1c8c39287210e821d2403181811bc2394c07581210a32057a02ecd831a9601042068153006601cc6e880fb0872)) (q (ReplayFast.packedGroup 6 0x101c4f840998c0e04bc374885d0ef20d14362827f042e1dc429e85e1012628044548bbb0471024e4f28607025e2824374885d0ef20d14362827f042e1dc443e887f09e201cc4e18239031a2eea039c5eb01f9017e4cb805f10ba09fc29189970c0e1b9c3bc80730bce17841688a0504de0a9c4f883451d861b1442d885901761f347bf878927da280428588e314120a0c4e182cd14ea49ec2c2864b021a42541b6849c80e7265c3bc83450c0e40843b886e7050601cc50080918bb627c2039c6e70506282429181dd068a085c43f89f115560b340e982d10b0a07cc17f89610eee281c4e18239060e0aac93d406193e216d4504405f8fee2822009c0991452012c50b850b0026057c4e84013813228a40258a170a1628cc4dd82fb0d7217b4146805f1346029c009836d1085017e04c89bb1466017c3058a2f05461a34049405f81a226ec19982950d7201840de86a100e612340e2805e80c303444dd8333011220d450b89ff144228cc40a8185145219c450682830c7602440308a2f0e0e028641c820d106d018623786b90bda02844a8816f00c102465068a1713de02449f689650fd503461538099145228cc068804b05062b4c50b40a18d720a541999193084a107c21480a10d3e08ba068c2fb054e27fc02587b9142e20e40ec8789019d029e17d89a300da098c4018a2f0c1618bc2c291b50c8a157204cc6b9014e25b406880a712da26ec519867314421ae42f689ef013227fc40a80ff0206075450b93e707fe188c1228f6082071ae412b825d083a4fc207fc96d0c36185c8cc82571ec1026605389bb14660bec4d180ff0c16186c30b9199145e3d8404c868d04fe27fc0d8823307ea1ee207fc0a712da0cd407f89a30d0226ec51986730d7217b40f48191142e040c9f89095110a06c42c28623145e10bc3468099240a20fc3b88b788207288420e89ff102a075207fc0a712da26ec5198673144203fc18e807506da059450b881514e503462f6846f03ae4d3c124808a814f1a044dd8a3305f61ae451085ed0a161b5c50b89ff102a3fec3c587eb27da27bc30781d7014e033e92989d0814f087c11482270692424c46c8028814711bc30785ed071a4132025c015009627444dd816508fe15344888a33102a10b417d877b0f9220dc8ed84990aa21a6a03ec79d106e1ee2025c04b09e21afc00a807d0146088c0eb817280fb005403e8a350bba05942a689110096029c11180a2814f28d435f847f03ae47f44f740a380fa13c42888015009615342b389e9002a01f451a85dd02ca012c2a685670c1a27ba03ec015137605942a68a3305f601f440a84f7134606ec4018a2f03ca076c0ac84e51c3a1b5c70a407d802a28cc0b2881509ee26ec51982fb0a9a268c0dd8803145e07940ed8e111e9a387a030c061149d012e0b280438086012c00a89d08097045c1bb83ed027a0454111807d0fda1fac3f787cd10a2028c242804b146901f609e82232796045a025c3310bf24cca021c103022a012c2a880430f9201f458389e1014711fc33f407d80861f243da81030096154408a81b90a9e00bc146813d045a19f41f6816508fe44a433f80cf0932104c06883cf114a1c54801913b014601f418a404382ca0454146867d0a7a1ad423f879d0206012c0538fb326da3bfc1f6854f0b0a087440e856d145e0414506911b13de10fc51986a3008504162518282814f3c2c7d98b0713c216dc2dc93b68097012c2dc81051f66029c58393b713c1029e082804b0b7216ac08a828d027a08b4081867d02ca3ecc29e86b508fe0ddc0538573211615fc91b936d0f3a08dc40684a70d461eec3e88413019e03440d083a4820b0454402810521160592025c04b08fe0592025c115051a19f429e86b502b6012c3ce415b822a2014082908b13fe37ac7f085b6820b1dec1468b07020a2782025c1151e1616dc4f081151e1616dc081853d0d6a0fb42ef881d13fe0ddc053908b0afe48dc025880d079e129c3dd841301a210fc0ad413d822a00544ff89e113461334407877325ed040e0b28103022f00544f04103822a3e2440687d10bd2040c2c488051f664cd403d837708fe19fc78584430a5a0fb433e83870a620f2c2ef853d0d6a229408b874f24a6057208bc0d100561ec4393846b014610fc21d881d0e3a08643824115802a26ea067c47f06ee17a409e8498809f4d1c1014009822e0d1413b8089065e17ac37281150a1e045c0be8349030e022419788b510ba205c0a988bd08f618640b082970d72433c191804f0ad2033c1c085850b2e0e3c190882900122d6a08ac11504ed045e13b8089065e045c1b8427784ee00544d589fb09ee222c4ca427785da059208ac32f0229059600a89fe819f0594067856884cf25944e540878a421a3c04342658cde1a2c23f90890e1e05ac058425f849246aa12ac9af05f6284a125c011157a2a3a120c50f2326005211bc67b20ea12620d0c1a10fbd08d605981bc841b1f1417241cb8606072c45841f5902a1aec15d908883ab1f9c72f8a7283a71a2c89291570f7106f6350825a833b005431d418f8df643120c5c18b13a506362f382f6831706540c34189851a0d0c1b99032830b464c2fa8df90666143c312825e830318f431b91c482fb061c0ca89f2810b0a34091403380660212039c03300e5005e019801682bf00cc18941438066) (ReplayFast.packedGroup 6 0x32bc0818c6e803b007466783df006242446574031803a333c1ab8055193100762a0853d007e0f141bd841117ea00746158031081a00d462180e7007a01442a1854124da304493280af1dc601dc62b870102e21d5439689d8803b00fc5f185410a7a05340268cdf07920dec2068205199e10445fa81110102007405786a11e2101563148ce2809b05340268205199d013602a8ccb0a7a150401f804d06f610340a6841117ea42ac62b926d18221ccc9414055829a2f8c8aa8080809b0f141de8ccf1996053405e8c99009a304415a8357195d01360a680bd19320f8c026820700a90136026805584da3212026c47300d100fe3d387a10ece1cac01f83bb00a60f1c1e283c9077a334c6678cdf1996013464c806f1856015406e80e118222fd4939826d08723214034d2d7004e0c8202ac5430a7e053410380a6809b00fc1e48cdf078a189c667403f8f421cf43d38761006a310c01f80c5009a02d201fc0c9185600c43c9803f19a600d4621803d00a22f8c02a8069193207ec0f780d1195d01a601a8c43007a01443c9803100aa07ac01f8cd3019230ac0a687a10f5603e466780691822036c26b80ba816b00dc62b4069807e334c0648c2b029a1e9439287a10f5600c40348ccb016a037c5fa846524d6315a034c5410a7e01a2064c7a100df1cf401a84bf188501a621e8398807f1e4c39d80351886014401f8c2b01ce042c24b82d7122d00fe29f803518861e843d580c9199600c43c9803f18ae1e9c3f98761007a01440378069029632bc07f8cdf009a01540fb81f118de32140d28320819312ac530404d8a8614f402680d3019a32645fa92b5049a08b40df8c6e80df42ac0378c568177332c9578cda816b1e4c3d38035188600f4028853f07aa135c0f5805501ae32641018209190a07f4637406f8f4200fe39e8035188601448c0403581763214082814705ba330c0648cc7006a07ac0f981ef19be326405a80db04e2304201ac0ef185600b40648cc7020a02ec642803f00de334c02885430a7e078c3b380fb0416044c64c8035199e0f2c06a8716806b0f6407180348227041416e8355198503ee2a1853f017632140f18765000603246638105028e01bc669853d18de0ff411680fb07960f3c6678cdf017a084c64c897b04622fd207dc5430a7e02ec64281e30a7a041407787690ff21d9c615802d0192331c0a3803f00a21c5c06280fb0b26337a077c105017632142a1853f0a7a03bc3db8113054e31bc0f68da4819303244ab8c2a819301bc66983c7020a0b7466181470176321402885430a8214fc24b80c90f4e1e843c987670f561cec0f181f303de09c466f8c99182208441eb817b1996315c1cc8f01087235fc5fa4105817632140378cd30a8614fc65781f103c61d943d189571856041466383c70191041665780bb190a07c42a1853f03c61d940378cd30ed21fe407f8cdf12ae30ac492800302060cac63741038a8614f415481c081ff14fc29e86a503fe0f3c2ca40c98a8214f424b837c80df052406480ff190a0b84657806f03fe12dc9418cde81ff03245f181f103da07cc07f8caf18de337c35084b709760b641f1825081ff07c40f98caf250a337a064c957185600b40a480510a8614fc05d8c85007e078c3b1812d01fe30440648709077613aa07fc12d0a8614fc05d8c8503c61d8c3a9895718560524028817b18ae05c466d80ff25be333a07fc0d514b902ee1748cc305c20d4c657406f97c607c40ff81f7190a337c63782e705d601ba028c5430a7e014409c813f026630ac6578c4305c21edc6428bdb0a8614f415382bd0175034664282e3010102ee0e08c6e814f078c6424099862e0b2c49840938d1619cc17d828d0b6a23440a882ac8123026c29189ea810705644e640619452012c50b405f89a619b43479133109a1f343ec880902ae3b342c289bb00be0a8c34f92b3071e45bc50b86bd12a227fc23d81450935017e269868f0946017c899884d10123b344dd80890cda055c2c287cd0d8217d419d806113c217cc51d89fe80c3178c0d78a1680bf1b0437e84e51d09013e00c9111141900665048019132e01844e1804f0122020c36b805f080a04bc9b7927a8107282404884f110fa21fc4f885b5135a022441a82d10c0e0632027c01900c2270c0278a050106281c47985972342481c4b0408380be28140418997141204bc2ff924f030220dc3538439012614cc50140838c1e17ac2c28f610c5a18ac10491de809f17ac504899700be183c21c887d10fe003450381d101061614316862b12c2038c0274083868604bc8c7866f04961a9a006c5e10cde0d0c10d85ff0b0e3e542d2924f1ee221641ae88050f1242642aa8823061e06d40d980830526003200cc9c300c2017c21c801880c3270c505812f25c9017e4f28061141204bc1a186051ec6216c14a8a030122026402f406180c226b2048c0a70dce18ec0488093812600644cb40919402280c3458090814f1b9c31d868b1402282c86589f0803304bc3738a0910fa21fc00c89ad052a280c3fa885b0132280431d89f1049606141328a04813320248c983330a1627c416887b905f2071c8438a048033280c3398607068a2acc00c4093941209ac4f2812f0c0e0d143fa885d0ef21b1405b8a030132280404985e71b960b4204cca09025e1fd442d88090f9a02242f58099140a))) (q (q (ReplayFast.packedGroup 6 0x237204fc9e113de3f5c22f84db1cc501f6153801513fe20544e8828d0d6e0bec3398283009e3b3423e883900fa1df429e853f23b628a404f8a2e814f4d1c1448101243a073c4be40a582b2282204ec0f3103100c640a86710d161474018847f0c6a0a2c38782f9059e1f249c64099a4623e1c3f5404380862f5a040c957028101fe290823c80d71a2c28e847f0bb6205431a86710e1e02c41a9806a80930c0c182804880df0cec005406b916e05aa034c47d107a0e5426787bc80cb213442d90bc80b71f243e68ec5109a42f202bc0c10455014e00a8012803b1a2c45587db0a3a120c30c909d09a60fe402b84b08027014c4d78013135244444dd8041053a26aa009c053135e44444dd82ef0a3a004c4d68693003a26ac30383451536427445583f90fb63eac02bc0eb00d6057200ed1111376014c4d782ef0a3a004c4d684830d261c3c3fd843910d226ac267853901aa00e41df860701320d1c18b88ab10ba1f6c3bc8fab0266007431f80558502456201cc4cf0d26147478782a50fae16bc7cb4013825a0ebc4da801302b22692009d1111376014c4d782ef0a3a3f4442e87790bfe004c3508495068e02640a98183025602dc06080bf22b2047c13e827f004e00e44c789b90bde050c35c860f038618c40eb826104a61b5c0b6401380261ae402b89b88027183c02a80571372016c23781d707f64ffc10f825f0486004a02dc053135e269c17791111376015c4dc805500b622dc4d5405ba22226ec19f834725e6269202bc2ef222226ec02989af0a3a015c4d38f6520de09e202bc2ef00a626bc88889bb0a3a0154307821f134a181c1a391b91355015617791111376014c4d780550082181c464405590b23dfc88889bb00a626bc28e9403134e3bfc4d5405385de0104029866d222226ec3458051087221a44368055135a134c29087fd0a7209e4336885b10b220243858ed11181015688889bb00a223144da85ff00a6010434584051f3e227c4d240539372010402886bd05de014c28589ab134e01542448ed7118a26d435d89b30d02059c0b186a1053e04b408f4055808244444dd805313560bbc4d6852109ca1364900812680a7014488889bb05de3bbc4d685210082134c91640518082013602689a7135244444dd82ef155626aa026c2ef008244444dd8051135a134c4d487f710b6148c02689aa80a3014456989b880a326a41779111137601043fb8bd5135501363ec845b12ca26d2022c3390015004e2fd86e50dc6464c4d5804101da0d0437d801325a20bbc34591891d8a161441b8fe2807f02248ee403d84f628ca01dc48f06d500de3108262806b19bc3834033805602b2018c6b50b5900b6345834702aa4622010c0c300660714059400b80163a1417785331d15002e0058e7f05de14d4745400b87be00dc0108dfd005a379c6738e890016357401a84a309c900866fe80311b8a339c0108e88806f00c402284e5094600dc01e803b1ab900f6206802d1bce00c46e280e7026204743a187af0e7e400c06692a9014a362c03b8e89084239e49638439089a06d473d4037806e05e201dd2cb1d1100de27284a31e260f7c0188dc5005a379c27790e7029e214c82082a705aa06a4032403594a61cfc801813300f604dc3cb840d09e2143a018ce8b05de14d42998e7f03263a12016c12d1d1600ec29a85331cfe3a140a492de8043002c0ba401d81d600f406a91b2800700d462180311856039c0108cd3014e015c39f801d198e000c29f802d08720274665803725922fd2016c5410a8600d462180311856039c016803d0e020074663800307b224fc5fa807919ae304421092c08043000c01f8021182200746638a7d0842335a01fc03f199600d462180311856150429f843919b612b41cf87b30e8e20aa010c5410a8600d462180311856039c016803d00422fd403c87010e7e12fa01fc01d198e000c7948cd6806f00d462180311856039c0168003007a10e42268c11018e01e40344021803a331c00183850042000c00e9299198d00c6018814d040a000a018c003003a331c01a8c4300a2334c0538cd71e52332c1e080550f561f74026813a805b00746638003005a30ac0178c6f00562fd40188cd301c2108c29f889107b200d462192c9039a2b642bc8ccb00b6213c66f84ab195e1a9449c403181c20f640a681cd0091000e00e8cc717c614fc01f8cd307b6000c016889118560534040869d09d5000e66780d5007e334c00e8cc7006a310c028854100a62fd466d8535006e30ac073817703361d4c3aa87590f561cf400187b105be048466584a3006100de03f803680a700dc00e8cc700de03644a28cd680630d848539281087210343ad93ab00a6337c84f9285006101be01b8ccf006a310c608807f1856039c037807917ea335c667801d198e00d462184292502332c05784ad19b501fe01f926b19a500de66780351886315c0758037182201fc037403798ae00dc03b807b17ea036400e80b5198d00de01a8c4301d600f42a185410e021cfc01b40b5a50e335a057c5410a7e0c02053c035188612a466d406f819600746638035188600f402885430a821c04034873f087210f408e8ccb0946429a034c5430a82194201fc03f199d01562a0853f09560e6a01fc537030e205404d401d807e0074669853d0a820f1c1be8815013601362998cda8063) (ReplayFast.packedGroup 6 0x54c42d8003064a0a2c30f8008804317ac1778005052a2b5419783250df60c8c0a98a9b1466006e0a9832f0112000400b80a1013215a2002c00505de006c29088ab0fde120c87c86190d2641ec3ed80211f8602c425783bf05de0664233805d0f850086177801709a6133c0048952800b005c000801b05de148434986ed10ba284c269885b10121f643b88349138a00144ac401b802e006c1a78a1680370bbc2518519069e28cc26982ef0002268c13f88e500363a0c75786d70c522a7a00dc0250003444401080170052054c00d80270042000400b8a09142628cc30c833f06864bcc4e6402980420bbc00d8001002e0c4402780290666004c0308a1313be273483d87f11fba494a014c2ef0036000400b850f09ca13ea013c0610582004a010c01b002e090200dc03b0035007e28f851b171d006e000801b00c2004c6fc86fb002e18ec272824b06663a0a00dc0171426007c4f5801b1466000450482ef0a3227ec12593ed0fd61f6422d818f1455007e00d86151465006e0008a0905de005c50985191136225c206812f003627ac1fd8ec3068a181c42e8779003e2734237819713f6092c01c804703320e3c1df84571fee02dc02a401f8d72088c0eb401b8002005c5099203141100069058001002e00540298061142600040298061002a28cc000801500a6018404182ef0033147404240018bf21ae400d8001032208941108234800337e419991930d7200040de86a1003202cc055861d04b1006e3509193002e007c35c8333003602cc12d401f8802143a00dc027003e008200cc299038900160cb81990c9618f425884af0d5600141ab802f005608cc43140058c7a0a4c0ab86ab023600143a140178092006c1a182ef0612014402682a700ae005c345803b00321484892885b0f9a1f647d591ad178d005e02b801b009a014402482ef0612005c01491930a160c640ca866b003100a602b801b0dce0134028804906860bbc18480170d7200ec00c8283049627ac04888971136267c23e86051e2e060404b885b05260a443ec89271f563c3c22d811b071e0e4c515873f0c16254420a87010922123c03b802880af0bbc8b982ef00a2015c0ca824a80af006c026805100920c2401d80690032464c02b899480d301a4177801b0a16204c0c540578076012400d834305de01a42918f1710b21e2442d88090fb21814028930d002e086c4438181061e208c0c581570c96054c2858585095e3bdc1c7805709c101a61778017032a278a02bc65b25650146127804d8092006c00b801500a2018414680910245012601d804907e2004c030801b002e0244761885b0fb205641f8801300c227ec00b89eb003602440b482ef04962824342845b13be28ac28583ff00ea100a024c03b05de006c00b8049137e26f44e68aab13810126569803b05de006c00b89bf003227342918f6909a6270442d87d908b6099a01dc19505dd006e00d82ee806f29fc0308afa803706548f28017003627844ff89ef006e093c506807f214a28a40f38a2f065201a201bc19523ca005c0468050803706548f289ff15a62834267850b002e13945198061009a464c4d1827f0a1606548f28a3300c2005c026803f232600dc56985f713de1ae400d844f00da0d9c6c08e45087a390200dc50b032a47945198061002e013401f9193006e2b4c1ff85f7086a03dc85386231c82237c00d40378d7200dc31480f680472eac0308a94803727bc51783951419005e0398093013e014c00b83330036101436e86b90c1e064401186d70a160c342c182ef09e2093c272859108e2012401d865b09fa015c125831b1cce381403d810d06ae3754551800680af012412784e5052a0ccc36b82ef013a02b44ab808f05e500ee1278aa712a2041c0b381ab00e2039200bc2ef032a024c0298089207e024c04f8053080a1ae4369860f052a064400b80730126014c011803b003e069c0d691b705a500ee039801b080a160c307809300a6015c0748459030611c44bc8080802f101404f86d30d72185430781910126014c14a858300e602242858e2f063e005c1bf80e90476078401d82a107560e84272824b0092072c8dd8f310b4208fc89b91870b4501c64ab90ab03be0bd4038817f076a4b32056c4e505de060c4ab8ae50139027e7778093080a1ae4029876f272203c400892ff007e199c32d85eb0c1e064427281ab153e11c43119175259a05ec4864093854e005403085eb0c2a03f404689cd051a2564348812f118a28aa046c061146501f610093dc80c34794153801500c21a2c03e809f02b20bec50f885b101248143dc8585011a446c4f4808513810236153801505de0184345807d013e287c42d88091d9a137c90282fb0f721dfc42e881710b2056404685ff0aea16344e081990125023617d868b0ce6284444989cb125a0a340c48505055a06640fc808c813f0a9c03e801505de018417d809f0032280431a8008813f0bbc030868b0159018603e82a7002a0bbc50b82fb13fe018440a85f10d023fec3c580af0506283404f87b8815f0a9c00a8159019d02860048ace813f1464050407d835e0bbc153801500fa1a2c04f804f015b1c34767409f80fa1a2c17d82a7002a027c3e089c0813f4dec53c407d85de0bec153801513a227fc40a807d1e9e2b4c97a848918f6499404f83af154e28bc0a9868d0682)) (q (ReplayFast.packedGroup 6 0x3f8c012400b85de005c888866d0012002c01c800f054e009c00d801f005a44cc69284a3037a27fc426847b102a1f340968a430935009e005800f049e007e02780090016003c153866d003e00fc1fb8055010e177441b89f726ba055a00bc009222228cc02a8847002d007e01b91110015005e88989fa80130bbc004911113a1002601389c10cee00c457389c50012013c290847d099e1ff402d8efb00ca126422e87d906da3c3c1c78041002e17b41ff801f08622644227908308ae211c95889be80832704004804f0a4200c4013867700ca1f64787838f0ffa3bec22e8ae7138a47fc36589be8013273401389c10cee00244df881f0fee005c42c801f0e16420c4c840099382009c0188ae7138a122435e80ed0c1e3b5c77780090bda29c410780f480631a2c4e6401f939a1a2c01389c115ce27141ff86bd008226fc0eb831f0442007c5388108803f17b4027868b004e19b40768521003e177403289c91f0e270200fc04f09a61484206868b004e19b443988711382019c3668065108e202476287f711810046504809b0022007c5d5804d00a2147459c8b8f000347ac0b4811927ae000200fc0310022010c30a939714b22ce45c7801f0c71004656b804b108e01545d5861500222ce202ac21d068e3472008c011222201465d58523009b2eac0268ad70096211c7628316809b0054018804d10b21c2c8218811173e0d7c52c404d9d862eaa025c03122262d72022cf7f0e161b1a021c34d219e005200bc04d008a005c88880511575005e00b91111576010c3458ab6802f005c33b818a8087005c8888abb00961ba442c870b20862ad48418a39156e0134021824f0bea0b442c285971396444455d8fd110b6202478a818a80a30b442908010809b005c558818b22222aec02685290a4e2abc16883af1062272a026cab10316005c8888abb068a23d2025d1110c0e2aea024c68b109a216c85d9250808b093c021c0151379010629181b6801700e4005403f8032017c5194001800239da01ec001113900e600086fc806f000419d4033800228c2018c001175100be0008a14805700044d040298002282a013c001139d009600089fc804700045164021800227b200ec0011141006e00085108033000451a401780022ae2009c001144d003e0008338801b01e401940098002145a002c00100dd000e0228001807600249058005000600044cb400985de003400480050002219c431899f00d62652006c0050002005c4cc4009800a00044d14005800a00244ff8003241627c2004c2ef000a000c00b86b913e205f4004851d1382086c1a1844700c61de40068295037a11ec4fd868b09e616bc007400d800a005c00489c105de00344d5400f84fe09d442581dd05f24f72006c017003205f2002c00305de003c00d806100260074002804f13ca0cbc018861514190016010800500023de400683fb0b06028a010c6b90036018400981bd091a04b40ac80170152006c0308013052a05640448815000a17dc00086b9069e00341fd81d72806372c0d18a6d0116160c36b80c104d2029c05c8904801b006c0308013052a007400689ee803b006c0308671102a0bbc00780030a360fcc9f682870fde217c3fb9111141a214c09682c51be1006e00780031412006c90582ef27da1fbc42f8003141228cc30286ef0105006e0018a09001e001435c89eb03ae08549058a3304fe0bbc28e89eb1b9602dc1a28ec31e8a0162007d111002e284c50b806100260a540018a01001b1a2c50f885b10121ee417c800f27b9001600180170d720014500850f1426220c44089d700c219c42f380210026271401f81bd04361bec23d8a170686221c345809713ce0a4c50f83af10ba284413f8125021e1dc400683eb07de067a002c0050006008403080a4800b0074177802700520bbc012801d0bce0fb401b821b000a008c02180610035008e0018fe70045001623f86b500560104554853f0d1a0014301871e80571ad40308bdd0a7e175c7ab925280530bbc012801d0006009c506801d05de009c14a8089004a005c35c81bd0916143c01f82b114661b540fa8a291fce154c15b807c804f0d1445b40258006482c027401d803a000c168801714ca0094287887713be21ec01f86fb00d62782012ca65008222fc461806b24162a0a010c017051e004a00ec06113bd006e0258aa4800b012c1f48a8c80070014001801c800b3ee4001c6fb00360014001401b8bd61bec00185bd0006018400982ef067e005c184832f064643bc1a2801b142d007625180170c76000c177801d09ca3abc269803c803b000c19f8ad500260184002c3451465000e25184e5002e000c00e8a1305de134c251863b000a3a3a00ec00513b5000e17780050946000c2698e9100060bbc26980050946007436b84e51cd9007600182ef09a6001425193f68007000c1778519000a128c000899f0436276c1418a3311561bb43e887db10b21e24187849f0c7a0ae44fd400385de000c4e684d3000a128c00e89d10df63a4200ec8ab003a1fbc2d7882080070bbc28c8005094600840098061000602541418a3311561bb43f7885d20f61dc44ef8001002601844cf809514660a0c17792f7021e212c51281dd05f21a041c182f509da1cc2001c00305de14640028fac8007004c03082ef0a320014251801720e20a0c51986190dda) (q (ReplayFast.packedGroup 4 0x21743bc86c502b20d249d78fa9005204bc01980390b8a1734269884b000e091c023819705fa3584230800c801700140048019068a0bbc28e8349001500269088002800b000c00a82ef00120044290800f000a267c00081b71325003e2f2813505de00540088521001e04bc4874011802a003c0018009025e004400b8996800b003c00180150012001200bc50710650056001921100060564177803f1419004e0048002801f0564001400b80723a5a004d21104464f940ac8f6b02a64d1400a828300a6003c0058008801f4d140ce400b8026181c00585a9001e0724861400f8c0e1ba442d8809007a00cc00e83451d9e19cc17d88ef08c63b34007892a802728cc00c805f05dd002e30386e910b621644048f7f242600bc5098881110609541a2800b039223bc2318ecd0252003e26a93c0801300440148a0d14020d14004867305f6181c47a892b050a1284069827280173b3c29088090091002628e804514d100164cf89990f0e265a001d11105de002c01980190d1600241a18039000a000c3fa885d10b61de44048017001e1a8400c86070bea004c2f782c9004600d440a8024802f002c01980190d161fd442d880910ba1de43038039000600140048343009e17bc00b85850bea004c2c380230d3e0b2200bc68b02ae18f44ac400f8b0a) (ReplayFast.packedGroup 1 0x1d80030d7e00140048019002600ac177800b005e00040b480210c0e148c1a2827f1d86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31558 : (runProg 6 (evenMask 217) (s31558,get4 s31558 0) p31558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h111 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31558 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R Z4868 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z6010,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),(R Z7373 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4017 u78 78),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5356 u112 112),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R u57 Z2093 57),Z6402,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2977 121),(R (R Z7759 u30 30) u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z440,Z4511,Z440,Z440⟩,⟨(R Z1418 u27 27),Z5662,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2342 u111 111),(R Z6638 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3319⟩,⟨⟨(R u79 Z748 79),Z4706,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1744,(R Z5781 u106 106),Z1744,Z1744⟩,⟨Z2661,Z6977,Z2661,Z2661⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R (R Z4888 u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R Z6100 u64 64),Z1961,Z1961⟩,⟨(R u120 Z2900 120),(R (R Z7563 u46 46) u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z248,(R Z4043 u78 78),Z248,Z248⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5401 u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2162 u46 46),Z6470,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7833 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4568 u106 106),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1490,(R Z5692 u112 112),Z1490,Z1490⟩,⟨Z2407,(R Z6694 u46 46),Z2407,Z2407⟩,Z3372⟩,⟨⟨(R u1 Z817 1),(R Z4766 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,Z5806,Z1792,Z1792⟩,⟨(R Z2716 u124 124),(R Z7064 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3863,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,(R Z5131 u112 112),Z1104,Z1104⟩,⟨Z1986,Z6178,Z1986,Z1986⟩,⟨(R u57 Z2920 57),Z7668,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4266,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1330,(R Z5539 u124 124),Z1330,Z1330⟩,⟨(R Z2236 u111 111),(R Z6530 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3158⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4619,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5730,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6778 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3425⟩,⟨⟨Z888,(R (R Z4816 u78 78) u106 106),Z888,Z888⟩,⟨(R u4 Z1827 4),Z5837,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),(R (R Z7134 u30 30) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1124,(R Z5169 u124 124),Z1124,Z1124⟩,⟨Z2035,Z6274,Z2035,Z2035⟩,⟨(R u121 Z2940 121),(R Z7719 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4396 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1375 91),(R Z5563 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2264,(R Z6562 u30 30),Z2264,Z2264⟩,Z3206⟩,⟨⟨(R u79 Z637 79),(R Z4669 u112 112),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1689 65),(R Z5760 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2606,(R Z6855 u64 64),Z2606,Z2606⟩,Z3495⟩,⟨⟨(R u23 Z930 23),(R Z4848 u78 78),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u68 Z1863 68),(R Z5872 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R Z7237 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),(R Z6026 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z7500 u64 64),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4023 u78 78) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5375 u106 106) u112 112),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2121 121),Z6418,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2999,(R (R (R Z7765 u30 30) u46 46) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z462,(R Z4528 u112 112),Z462,Z462⟩,⟨Z1447,(R Z5673 u112 112),Z1447,Z1447⟩,⟨(R Z2347 u111 111),Z6654,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3327⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),(R Z4727 u124 124),(R (R (R u79 Z756 79) u80 80) u111 111),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨(R Z1762 u106 106),(R Z5789 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2670,(R Z6996 u30 30),Z2670,Z2670⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R Z4893 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z6126,Z1968,Z1968⟩,⟨(R u120 Z2905 120),(R Z7592 u30 30),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z254,Z4126,Z254,Z254⟩,⟨Z1302,Z5411,Z1302,Z1302⟩,⟨Z2196,(R Z6490 u64 64),Z2196,Z2196⟩,⟨(R Z3074 u64 64),(R (R Z7841 u64 64) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4585 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1498,Z5707,Z1498,Z1498⟩,⟨Z2415,(R (R Z6706 u64 64) u111 111),Z2415,Z2415⟩,Z3378⟩,⟨⟨(R u65 Z845 65),(R Z4788 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R Z5814 u124 124),Z1802,Z1802⟩,⟨(R u53 Z2724 53),(R Z7094 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,(R Z5149 u106 106),Z1110,Z1110⟩,⟨Z2007,Z6206,Z2007,Z2007⟩,⟨(R u57 Z2927 57),(R Z7677 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4282,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1334,(R Z5546 u106 106),Z1334,Z1334⟩,⟨(R Z2240 u111 111),(R Z6538 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u68 Z581 68),(R Z4624 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5736 u112 112),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6825 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3441⟩,⟨⟨Z899,(R Z4820 u78 78),Z899,Z899⟩,⟨(R u4 Z1834 4),(R (R Z5844 u112 112) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R Z7144 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3985 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,(R (R Z5175 u112 112) u124 124),Z1128,Z1128⟩,⟨(R Z2054 u56 56),Z6350,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2945 121),(R (R Z7729 u46 46) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4413,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1384 91),(R (R Z5569 u112 112) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6570,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z641 79),Z4674,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1700 65),(R Z5766 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6873 u64 64),Z2611,Z2611⟩,Z3506⟩,⟨⟨(R Z966 u87 87),(R (R Z4852 u78 78) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1874 53),Z5962,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7271 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R Z4878 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R Z6061 u30 30),Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R Z7521 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4029 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1253 57),(R Z5383 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),(R Z6434 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),(R Z7790 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4548,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1470 u30 30),(R Z5680 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6670 u64 64),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3339⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z4754 u78 78),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1771,Z5794,Z1771,Z1771⟩,⟨Z2681,(R Z7021 u64 64),Z2681,Z2681⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3837,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R Z4901 u78 78) u124 124),Z1088,Z1088⟩,⟨Z1973,Z6142,Z1973,Z1973⟩,⟨(R u120 Z2909 120),(R Z7644 u30 30),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z277,Z4166,Z277,Z277⟩,⟨(R Z1314 u30 30),Z5524,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2212,(R Z6494 u30 30),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7848 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4595 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1535,(R Z5715 u106 106),Z1535,Z1535⟩,⟨Z2459,Z6736,Z2459,Z2459⟩,Z3386⟩,⟨⟨Z864,(R (R Z4792 u78 78) u112 112),Z864,Z864⟩,⟨Z1813,(R (R Z5820 u112 112) u124 124),Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R Z7117 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3878,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1116,(R Z5155 u106 106),Z1116,Z1116⟩,⟨Z2016,(R Z6222 u111 111),Z2016,Z2016⟩,⟨(R u121 Z2931 121),(R (R Z7684 u46 46) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4290,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z5551,Z1338,Z1338⟩,⟨Z2245,(R Z6546 u30 30),Z2245,Z2245⟩,Z3197⟩,⟨⟨(R Z595 u80 80),(R Z4650 u112 112),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u32 Z1611 32),Z5746,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2576,(R Z6839 u30 30),Z2576,Z2576⟩,Z3451⟩,⟨⟨Z908,(R Z4825 u78 78),Z908,Z908⟩,⟨(R u68 Z1848 68),(R Z5852 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R Z7160 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3993 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u23 Z1146 23),Z5182,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u120 Z2062 120),(R Z6362 u30 30),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2949 57),(R Z7739 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4485 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1390 91),Z5575,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2295,Z6606,Z2295,Z2295⟩,Z3237⟩,⟨⟨(R u16 Z653 16),Z4689,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1720,(R (R (R Z5771 u106 106) u112 112) u124 124),Z1720,Z1720⟩,⟨Z2634,(R (R Z6880 u46 46) u64 64),Z2634,Z2634⟩,Z3531⟩,⟨⟨(R u4 Z978 4),(R (R Z4859 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1883 53),Z5982,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2784 117),(R (R Z7291 u64 64) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1030 53),(R (R Z4883 u78 78) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1952,Z6082,Z1952,Z1952⟩,⟨(R u120 Z2892 120),(R Z7538 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z228,(R (R Z4038 u78 78) u124 124),Z228,Z228⟩,⟨(R u121 Z1270 121),Z5396,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),(R Z6453 u30 30),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3037 121),(R Z7807 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z493,(R (R Z4561 u106 106) u112 112),Z493,Z493⟩,⟨Z1476,(R Z5687 u112 112),Z1476,Z1476⟩,⟨Z2402,(R Z6685 u64 64),Z2402,Z2402⟩,Z3353⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4760 u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1788,(R (R Z5799 u112 112) u124 124),Z1788,Z1788⟩,⟨(R u120 Z2698 120),(R Z7036 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1100 u30 30),Z5103,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,(R Z6158 u111 111),Z1977,Z1977⟩,⟨(R u57 Z2916 57),(R Z7659 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u23 Z291 23),Z4184,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨Z1326,Z5530,Z1326,Z1326⟩,⟨Z2223,Z6510,Z2223,Z2223⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4609 u124 124),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5722 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6746,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3417⟩,⟨⟨Z879,(R Z4797 u78 78),Z879,Z879⟩,⟨Z1817,Z5827,Z1817,Z1817⟩,⟨(R u53 Z2735 53),(R Z7128 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1120,(R Z5162 u124 124),Z1120,Z1120⟩,⟨(R Z2027 u111 111),(R Z6254 u30 30),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2936 121),(R (R Z7693 u30 30) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4382 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1370 91),Z5557,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2254,(R (R Z6554 u30 30) u46 46),Z2254,Z2254⟩,Z3201⟩,⟨⟨Z609,(R Z4656 u112 112),Z609,Z609⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5755 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2599,(R (R Z6845 u30 30) u111 111),Z2599,Z2599⟩,Z3472⟩,⟨⟨Z915,(R (R Z4842 u78 78) u112 112),Z915,Z915⟩,⟨(R u68 Z1857 68),Z5862,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4002 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u23 Z1154 23),(R Z5191 u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2078 u112 112),Z6382,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2953 57),(R (R Z7747 u30 30) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4506,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,Z5580,Z1394,Z1394⟩,⟨(R Z2320 u46 46),Z6622,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3263 u111 111)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4698 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1734,(R (R Z5776 u106 106) u124 124),Z1734,Z1734⟩,⟨Z2647,(R Z6900 u64 64),Z2647,Z2647⟩,Z3540⟩,⟨⟨(R u4 Z986 4),(R (R Z4863 u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z5994,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2788 117),(R Z7357 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R (R Z4869 u78 78) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),(R Z6014 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7388 u46 46),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4019 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5362,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R u57 Z2095 57),Z6406,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2979 121),(R (R Z7760 u30 30) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z450,Z4512,Z450,Z450⟩,⟨(R u91 Z1422 91),(R (R Z5665 u106 106) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2344 u111 111),(R Z6642 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3321⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),Z4707,(R (R (R u79 Z753 79) u80 80) u111 111),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨Z1750,(R Z5782 u106 106),Z1750,Z1750⟩,⟨Z2665,(R Z6981 u64 64),Z2665,Z2665⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R Z4889 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z6114,Z1963,Z1963⟩,⟨(R u120 Z2902 120),(R Z7577 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z249,(R Z4046 u78 78),Z249,Z249⟩,⟨(R u121 Z1279 121),(R Z5402 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z6478 u46 46),Z2189,Z2189⟩,⟨Z3060,(R Z7836 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z523,(R Z4570 u106 106),Z523,Z523⟩,⟨Z1495,Z5697,Z1495,Z1495⟩,⟨Z2409,(R (R Z6698 u46 46) u64 64),Z2409,Z2409⟩,Z3373⟩,⟨⟨(R u1 Z819 1),(R Z4767 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1796,(R Z5808 u124 124),Z1796,Z1796⟩,⟨(R u53 Z2721 53),(R Z7067 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,Z5137,Z1105,Z1105⟩,⟨Z1992,(R Z6193 u30 30),Z1992,Z1992⟩,⟨(R u57 Z2921 57),(R Z7672 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z330 u87 87),Z4267,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1331,Z5540,Z1331,Z1331⟩,⟨(R Z2237 u111 111),(R Z6533 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z566 4),(R Z4621 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1557 32),Z5731,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6805 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3427⟩,⟨⟨Z890,(R Z4817 u78 78),Z890,Z890⟩,⟨(R u4 Z1828 4),(R Z5838 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z7135 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3977 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,Z5171,Z1125,Z1125⟩,⟨(R Z2051 u56 56),(R Z6278 u46 46),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2942 121),(R Z7722 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4398,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1376 91),Z5564,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2267,(R (R Z6565 u30 30) u64 64),Z2267,Z2267⟩,Z3208⟩,⟨⟨(R u79 Z638 79),(R Z4670 u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1692 65),(R (R Z5761 u106 106) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6858,Z2607,Z2607⟩,Z3498⟩,⟨⟨(R Z941 u27 27),(R (R Z4849 u78 78) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1864 68),(R Z5914 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R Z7247 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z4874 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z6046,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7502 u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4024 u78 78) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R (R Z5379 u106 106) u124 124),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6422,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z464,(R Z4542 u124 124),Z464,Z464⟩,⟨Z1459,(R Z5677 u124 124),Z1459,Z1459⟩,⟨Z2382,(R Z6658 u46 46),Z2382,Z2382⟩,Z3331⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4730,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1763 u106 106),Z5790,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2674,(R (R Z7000 u30 30) u64 64),Z2674,Z2674⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1070 u87 87),(R (R Z4895 u78 78) u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1970,(R Z6129 u30 30),Z1970,Z1970⟩,⟨(R u120 Z2906 120),(R (R Z7629 u46 46) u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z264,Z4142,Z264,Z264⟩,⟨(R Z1310 u30 30),(R Z5416 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2198,(R Z6491 u64 64),Z2198,Z2198⟩,⟨(R Z3075 u64 64),(R (R Z7843 u46 46) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4586 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1499,(R Z5708 u106 106),Z1499,Z1499⟩,⟨Z2418,(R Z6710 u64 64),Z2418,Z2418⟩,Z3382⟩,⟨⟨(R u65 Z849 65),(R (R Z4789 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R Z5815 u124 124),Z1803,Z1803⟩,⟨(R u53 Z2725 53),(R Z7108 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3875,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R (R Z5150 u106 106) u112 112),Z1113,Z1113⟩,⟨Z2009,Z6210,Z2009,Z2009⟩,⟨(R u57 Z2928 57),(R Z7678 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4285 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,(R (R Z5548 u106 106) u124 124),Z1335,Z1335⟩,⟨(R Z2241 u111 111),(R Z6541 u30 30),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u68 Z586 68),Z4641,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1592 91),(R Z5737 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3443⟩,⟨⟨Z901,(R Z4821 u78 78),Z901,Z901⟩,⟨(R u4 Z1836 4),(R Z5846 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z7148 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3986 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u23 Z1134 23),(R Z5176 u112 112),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R Z2055 u56 56),Z6354,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2946,(R Z7733 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),Z4414,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1387 91),(R Z5570 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6586 u46 46),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3233 u64 64)⟩,⟨⟨Z644,(R Z4682 u124 124),Z644,Z644⟩,⟨Z1706,(R Z5767 u106 106),Z1706,Z1706⟩,⟨Z2613,(R Z6874 u46 46),Z2613,Z2613⟩,Z3527⟩,⟨⟨Z970,(R (R Z4856 u78 78) u124 124),Z970,Z970⟩,⟨(R u53 Z1877 53),Z5966,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7283 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R Z4880 u78 78) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),(R Z6062 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2844 117),(R Z7522 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4031 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1254 57),(R Z5387 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u106 106),Z6442,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3011 57),(R (R Z7791 u46 46) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4551,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1471 u30 30),(R Z5684 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6674 u46 46),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3341⟩,⟨⟨(R u16 Z773 16),(R Z4757 u78 78),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1776,Z5795,Z1776,Z1776⟩,⟨(R Z2689 u56 56),(R Z7027 u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3841,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1097 u30 30),(R (R Z4902 u78 78) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1974,Z6146,Z1974,Z1974⟩,⟨(R u120 Z2910 120),(R Z7647 u30 30),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4170,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1315,(R Z5525 u112 112),Z1315,Z1315⟩,⟨Z2213,Z6498,Z2213,Z2213⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4596 u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1544,(R Z5716 u106 106),Z1544,Z1544⟩,⟨(R u16 Z2461 16),(R Z6738 u30 30),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3390⟩,⟨⟨Z871,(R Z4793 u78 78),Z871,Z871⟩,⟨Z1814,(R Z5821 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2731 53),(R Z7118 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3879,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1117,(R Z5156 u106 106),Z1117,Z1117⟩,⟨Z2022,Z6226,Z2022,Z2022⟩,⟨(R u121 Z2932 121),(R (R Z7686 u64 64) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4302 u124 124),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1339,(R Z5552 u112 112),Z1339,Z1339⟩,⟨Z2248,(R Z6549 u30 30),Z2248,Z2248⟩,Z3198⟩,⟨⟨Z599,(R Z4651 u112 112),Z599,Z599⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5751 u124 124),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2581,(R Z6842 u30 30),Z2581,Z2581⟩,Z3469⟩,⟨⟨Z911,(R (R Z4839 u78 78) u106 106),Z911,Z911⟩,⟨(R u68 Z1851 68),Z5856,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R Z7162 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3995 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u23 Z1150 23),(R Z5184 u124 124),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u120 Z2066 120),Z6370,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2950 57),(R (R Z7740 u30 30) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4486 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),Z5576,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2316 u46 46),Z6610,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u16 Z654 16),Z4690,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1723,(R (R Z5772 u106 106) u112 112),Z1723,Z1723⟩,⟨Z2635,(R (R Z6882 u64 64) u111 111),Z2635,Z2635⟩,Z3534⟩,⟨⟨(R u4 Z980 4),(R (R Z4860 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z5986,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),Z7334,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R Z4884 u78 78) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R Z6086 u46 46),Z1954,Z1954⟩,⟨(R u120 Z2893 120),Z7541,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z237,(R (R Z4039 u78 78) u124 124),Z237,Z237⟩,⟨(R u121 Z1271 121),(R Z5397 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),(R Z6454 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7811 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4563 u106 106) u112 112),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1479,(R Z5688 u112 112),Z1479,Z1479⟩,⟨Z2403,(R Z6686 u64 64),Z2403,Z2403⟩,Z3355⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R (R Z4761 u78 78) u112 112),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨Z1789,(R Z5800 u112 112),Z1789,Z1789⟩,⟨(R u120 Z2699 120),Z7042,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1101 u30 30),(R Z5108 u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1982,Z6162,Z1982,Z1982⟩,⟨(R u57 Z2917 57),Z7662,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u23 Z297 23),Z4186,(R u23 Z297 23),(R u23 Z297 23)⟩,⟨Z1327,Z5531,Z1327,Z1327⟩,⟨Z2224,Z6514,Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z560 4),(R Z4610 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5723,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2507,(R Z6747 u64 64),Z2507,Z2507⟩,Z3420⟩,⟨⟨Z882,(R Z4798 u78 78),Z882,Z882⟩,⟨Z1818,(R Z5829 u124 124),Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z7131 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1121,Z5163,Z1121,Z1121⟩,⟨(R Z2029 u111 111),Z6262,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2937 121),(R (R Z7696 u30 30) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4393 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1372 91),Z5558,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2256,(R (R Z6557 u30 30) u111 111),Z2256,Z2256⟩,Z3203⟩,⟨⟨Z619,(R (R Z4662 u112 112) u124 124),Z619,Z619⟩,⟨(R u1 Z1663 1),(R Z5756 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2600,(R Z6846 u30 30),Z2600,Z2600⟩,Z3475⟩,⟨⟨Z916,(R Z4843 u78 78),Z916,Z916⟩,⟨(R u68 Z1859 68),(R Z5866 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R (R Z7171 u64 64) u111 111),Z2753,Z2753⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4003 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u23 Z1155 23),Z5192,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2083,(R Z6386 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2954 57),(R (R Z7753 u30 30) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4508,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1407 32),(R Z5585 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2321,(R Z6626 u64 64),Z2321,Z2321⟩,(R u120 Z3292 120)⟩,⟨⟨(R u79 Z742 79),Z4701,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1735,(R Z5777 u106 106),Z1735,Z1735⟩,⟨Z2649,(R Z6916 u64 64),Z2649,Z2649⟩,Z3563⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),Z5998,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2789 117),(R (R Z7358 u30 30) u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R Z4870 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1911 117),(R Z6018 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2820 53),(R Z7391 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4021 u78 78) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 Z1221 120),(R Z5366 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u57 Z2100 57),(R Z6409 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2981 121),(R (R Z7762 u30 30) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z459,(R Z4514 u106 106),Z459,Z459⟩,⟨(R u91 Z1423 91),(R Z5670 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2345 u111 111),Z6646,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3323⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),(R Z4722 u124 124),(R (R (R u79 Z754 79) u80 80) u111 111),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨(R Z1760 u106 106),(R (R Z5787 u106 106) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R Z6988 u46 46),Z2666,Z2666⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),(R (R Z4891 u78 78) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,Z6118,Z1965,Z1965⟩,⟨(R u120 Z2903 120),(R Z7584 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z250,(R Z4047 u78 78),Z250,Z250⟩,⟨(R u121 Z1280 121),Z5407,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6486,Z2194,Z2194⟩,⟨Z3072,(R (R Z7837 u46 46) u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4578 u106 106) u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1496,Z5700,Z1496,Z1496⟩,⟨Z2412,(R (R Z6700 u46 46) u64 64),Z2412,Z2412⟩,Z3375⟩,⟨⟨(R u65 Z840 65),(R Z4785 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z5809,Z1797,Z1797⟩,⟨(R u53 Z2722 53),(R Z7085 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R Z5141 u112 112),Z1107,Z1107⟩,⟨Z1995,(R Z6194 u30 30),Z1995,Z1995⟩,⟨(R u57 Z2922 57),Z7673,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,(R Z4274 u106 106),Z334,Z334⟩,⟨Z1332,(R (R Z5544 u106 106) u112 112),Z1332,Z1332⟩,⟨(R Z2238 u111 111),(R Z6534 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z4622 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5733 u112 112),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6819 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3428⟩,⟨⟨Z895,(R Z4818 u78 78),Z895,Z895⟩,⟨(R u4 Z1831 4),(R (R Z5840 u112 112) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3978 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1126,(R Z5172 u112 112),Z1126,Z1126⟩,⟨Z2052,Z6286,Z2052,Z2052⟩,⟨(R u121 Z2943 121),(R Z7723 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z387,(R Z4410 u124 124),Z387,Z387⟩,⟨(R u91 Z1378 91),(R Z5566 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z6566 u30 30) u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3209⟩,⟨⟨(R u79 Z639 79),(R Z4671 u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1694 65),(R Z5762 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R Z6859 u46 46),Z2608,Z2608⟩,Z3500⟩,⟨⟨(R u91 Z952 91),(R Z4850 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1865,Z5954,Z1865,Z1865⟩,⟨(R u53 Z2762 53),(R (R Z7254 u30 30) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z4875 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z6054,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7503,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4026 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5381 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6426,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),(R Z7787 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z466,Z4546,Z466,Z466⟩,⟨Z1464,Z5678,Z1464,Z1464⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6662 u111 111),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3333⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z4732,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R Z1764 u106 106),Z5791,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2675,(R Z7008 u64 64),Z2675,Z2675⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3833,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R Z4896 u78 78),Z1076,Z1076⟩,⟨Z1971,(R Z6130 u30 30),Z1971,Z1971⟩,⟨(R u120 Z2907 120),(R Z7642 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4150 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1311 u30 30),Z5417,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2207,(R Z6492 u64 64),Z2207,Z2207⟩,⟨(R Z3077 u64 64),(R (R Z7845 u46 46) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4587 u106 106),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1531,(R (R Z5710 u106 106) u112 112),Z1531,Z1531⟩,⟨(R Z2423 u15 15),Z6725,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3384⟩,⟨⟨(R u65 Z854 65),(R Z4790 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z5816,Z1805,Z1805⟩,⟨(R u53 Z2726 53),Z7109,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3876,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R Z5151 u106 106),Z1114,Z1114⟩,⟨Z2010,Z6214,Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R Z7679 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4286 u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1336,(R Z5549 u106 106),Z1336,Z1336⟩,⟨Z2242,(R Z6542 u30 30),Z2242,Z2242⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u68 Z587 68),Z4643,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u79 Z1595 79),Z5742,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2560,(R Z6829 u30 30),Z2560,Z2560⟩,Z3445⟩,⟨⟨Z903,(R (R Z4823 u78 78) u124 124),Z903,Z903⟩,⟨(R u4 Z1837 4),(R (R Z5850 u112 112) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z7151 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3987 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u23 Z1135 23),(R Z5177 u112 112),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R Z2056 u56 56),Z6358,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2947 57),(R Z7736 u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4415,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1388 91),(R Z5571 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6594,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R Z3234 u64 64)⟩,⟨⟨Z645,(R Z4683 u124 124),Z645,Z645⟩,⟨Z1712,(R (R Z5768 u106 106) u112 112),Z1712,Z1712⟩,⟨Z2618,(R Z6877 u64 64),Z2618,Z2618⟩,Z3528⟩,⟨⟨(R u4 Z973 4),(R Z4857 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z5974,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7287 u46 46) u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z4881 u78 78),Z1023,Z1023⟩,⟨(R Z1948 u46 46),Z6070,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2846 117),(R Z7526 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4032 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5389,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2140,(R Z6446 u64 64),Z2140,Z2140⟩,⟨(R u57 Z3013 57),(R (R Z7793 u46 46) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4554 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1472 u30 30),Z5685,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6678 u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3351⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R Z4758 u78 78) u106 106),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1782,(R Z5796 u112 112),Z1782,Z1782⟩,⟨Z2690,(R Z7030 u64 64),Z2690,Z2690⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4903 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,Z6150,Z1975,Z1975⟩,⟨(R u120 Z2911 120),(R (R Z7648 u30 30) u46 46),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4178 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1316,Z5526,Z1316,Z1316⟩,⟨Z2217,Z6502,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7851 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4600,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5717,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u16 Z2463 16),Z6740,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3412⟩,⟨⟨Z873,(R Z4794 u78 78),Z873,Z873⟩,⟨Z1815,(R Z5822 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z7124 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,Z5157,Z1118,Z1118⟩,⟨(R Z2024 u111 111),Z6238,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2933 121),(R Z7687 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4303 u124 124),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1340,Z5554,Z1340,Z1340⟩,⟨Z2250,(R Z6550 u30 30),Z2250,Z2250⟩,Z3199⟩,⟨⟨Z605,(R Z4653 u112 112),Z605,Z605⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5752,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2582,(R Z6843 u30 30),Z2582,Z2582⟩,Z3470⟩,⟨⟨Z913,(R Z4840 u78 78),Z913,Z913⟩,⟨(R u68 Z1853 68),(R Z5860 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z7166 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3996 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u23 Z1151 23),Z5185,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u120 Z2068 120),Z6374,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2951 57),(R Z7743 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4487 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1392 91),(R Z5578 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2318 u46 46),(R Z6614 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3259⟩,⟨⟨Z657,Z4691,Z657,Z657⟩,⟨Z1726,(R (R Z5773 u106 106) u112 112),Z1726,Z1726⟩,⟨Z2639,(R Z6883 u64 64),Z2639,Z2639⟩,Z3536⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1887 53),(R Z5989 u30 30),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2786 117),(R Z7339 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1957,Z6094,Z1957,Z1957⟩,⟨(R u120 Z2894 120),(R Z7557 u46 46),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z242,(R Z4041 u78 78),Z242,Z242⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5398 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2160,Z6458,Z2160,Z2160⟩,⟨(R u121 Z3039 121),(R (R Z7814 u46 46) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4564 u106 106) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1481,(R (R Z5690 u112 112) u124 124),Z1481,Z1481⟩,⟨Z2404,(R Z6688 u64 64),Z2404,Z2404⟩,Z3357⟩,⟨⟨Z811,(R Z4762 u78 78),Z811,Z811⟩,⟨Z1790,(R Z5801 u112 112),Z1790,Z1790⟩,⟨(R u120 Z2704 120),(R Z7052 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3627⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1102 u30 30),Z5110,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1984,(R Z6165 u64 64),Z1984,Z1984⟩,⟨(R u57 Z2918 57),(R Z7663 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4258,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1328,Z5534,Z1328,Z1328⟩,⟨Z2230,(R Z6518 u46 46),Z2230,Z2230⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z561 4),(R Z4612 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5724,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6769 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3422⟩,⟨⟨Z885,(R Z4814 u78 78),Z885,Z885⟩,⟨(R u4 Z1822 4),Z5830,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R Z7132 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1122,Z5164,Z1122,Z1122⟩,⟨Z2030,Z6266,Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R Z7704 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4394 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1373 91),(R Z5559 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2258,(R (R Z6558 u30 30) u111 111),Z2258,Z2258⟩,Z3204⟩,⟨⟨(R Z620 u15 15),(R (R Z4664 u112 112) u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1672 1),(R (R Z5758 u106 106) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2601,(R (R Z6847 u30 30) u64 64),Z2601,Z2601⟩,Z3488⟩,⟨⟨Z917,(R Z4844 u78 78),Z917,Z917⟩,⟨(R u68 Z1860 68),(R Z5867 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R Z7214 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4013 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1182,(R Z5333 u112 112),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6394,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),(R Z7754 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4509,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1412 32),(R Z5656 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2328,Z6630,Z2328,Z2328⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u79 Z743 79),Z4703,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1736,(R Z5778 u106 106),Z1736,Z1736⟩,⟨Z2658,(R Z6958 u64 64),Z2658,Z2658⟩,Z3564⟩,⟨⟨(R u4 Z989 4),(R (R Z4866 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z6002,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R (R Z7361 u30 30) u64 64),Z2806,Z2806⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z4871 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),Z6022,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R (R Z7394 u46 46) u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4022 u78 78) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 Z1224 120),(R Z5373 u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2102 57),(R Z6410 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R (R Z7763 u30 30) u46 46) u111 111),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z461,(R Z4526 u112 112),Z461,Z461⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5671 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2346,(R Z6650 u64 64),Z2346,Z2346⟩,Z3325⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),(R Z4726 u124 124),(R (R (R u79 Z755 79) u80 80) u111 111),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨Z1761,(R Z5788 u106 106),Z1761,Z1761⟩,⟨Z2668,(R Z6991 u64 64),Z2668,Z2668⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z4892 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z6122,Z1966,Z1966⟩,⟨(R u120 Z2904 120),(R Z7587 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z251,(R Z4048 u78 78),Z251,Z251⟩,⟨Z1288,(R Z5409 u124 124),Z1288,Z1288⟩,⟨Z2195,(R Z6489 u64 64),Z2195,Z2195⟩,⟨(R Z3073 u64 64),(R (R Z7839 u46 46) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4579 u106 106) u124 124),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1497,Z5701,Z1497,Z1497⟩,⟨Z2413,(R Z6702 u111 111),Z2413,Z2413⟩,Z3376⟩,⟨⟨(R u65 Z843 65),(R Z4787 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z5810,Z1799,Z1799⟩,⟨(R u53 Z2723 53),Z7087,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,Z5146,Z1108,Z1108⟩,⟨Z1998,Z6202,Z1998,Z1998⟩,⟨(R u57 Z2926 57),(R Z7674 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4275 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1333,(R Z5545 u106 106),Z1333,Z1333⟩,⟨Z2239,(R Z6537 u30 30),Z2239,Z2239⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z4623 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u23 Z1568 23),(R (R Z5735 u112 112) u124 124),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6820,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3430⟩,⟨⟨Z897,(R (R Z4819 u78 78) u112 112),Z897,Z897⟩,⟨(R u4 Z1833 4),(R Z5842 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z7141 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3979 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1127,(R Z5173 u112 112),Z1127,Z1127⟩,⟨(R Z2053 u56 56),(R Z6290 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2944 121),(R Z7726 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4412 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1381 91),(R Z5567 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z6568 u30 30) u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3211⟩,⟨⟨(R u79 Z640 79),(R Z4672 u112 112),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1698 65),(R (R Z5765 u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,(R Z6862 u64 64),Z2609,Z2609⟩,Z3505⟩,⟨⟨(R u91 Z958 91),(R Z4851 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R (R Z7256 u30 30) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R Z4876 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7511 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4027 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1244 57),Z5382,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z6430,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3002 57),(R Z7788 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4547,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1469 u30 30),Z5679,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6666,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3337⟩,⟨⟨(R u16 Z771 16),(R Z4752 u78 78),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1765,(R Z5793 u124 124),Z1765,Z1765⟩,⟨Z2680,(R Z7015 u64 64),Z2680,Z2680⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3835,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,(R Z4897 u78 78),Z1082,Z1082⟩,⟨Z1972,Z6138,Z1972,Z1972⟩,⟨(R u120 Z2908 120),(R Z7643 u30 30),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4162 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1313 u30 30),Z5521,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2210,(R Z6493 u30 30),Z2210,Z2210⟩,⟨(R Z3078 u64 64),(R (R Z7847 u64 64) u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z546,(R Z4593 u112 112),Z546,Z546⟩,⟨Z1533,(R Z5711 u106 106),Z1533,Z1533⟩,⟨(R Z2426 u15 15),Z6734,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3385⟩,⟨⟨Z859,(R Z4791 u78 78),Z859,Z859⟩,⟨Z1808,(R Z5817 u112 112),Z1808,Z1808⟩,⟨(R u53 Z2728 53),(R Z7114 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3877,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1115,(R Z5152 u106 106),Z1115,Z1115⟩,⟨Z2013,(R Z6218 u46 46),Z2013,Z2013⟩,⟨(R u121 Z2930 121),(R Z7681 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4287 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,(R Z5550 u106 106),Z1337,Z1337⟩,⟨Z2243,(R Z6545 u30 30),Z2243,Z2243⟩,Z3196⟩,⟨⟨(R u68 Z592 68),(R Z4649 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5745,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2573,(R Z6838 u64 64),Z2573,Z2573⟩,Z3446⟩,⟨⟨Z905,(R Z4824 u78 78),Z905,Z905⟩,⟨(R u4 Z1838 4),(R (R Z5851 u112 112) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z7155 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3988 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u23 Z1137 23),(R Z5180 u124 124),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u120 Z2059 120),(R Z6361 u30 30),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2948 57),(R (R Z7737 u30 30) u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4474 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1389 91),(R Z5574 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6602,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z650 u78 78),Z4686,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1718,(R (R Z5769 u106 106) u112 112),Z1718,Z1718⟩,⟨Z2623,(R (R Z6878 u46 46) u111 111),Z2623,Z2623⟩,Z3530⟩,⟨⟨(R u4 Z976 4),(R Z4858 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1881 53),Z5978,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7289 u46 46) u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z4882 u78 78),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R Z1949 u46 46),Z6078,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2890 120),(R (R Z7530 u30 30) u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z225,(R (R Z4037 u78 78) u124 124),Z225,Z225⟩,⟨(R u121 Z1268 121),(R Z5390 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z6450,Z2151,Z2151⟩,⟨(R u121 Z3036 121),(R (R Z7795 u64 64) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4558 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1475,Z5686,Z1475,Z1475⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6682,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3352⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4759 u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1787,(R Z5797 u112 112),Z1787,Z1787⟩,⟨(R u120 Z2693 120),(R (R Z7033 u46 46) u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,(R Z5081 u112 112),Z1099,Z1099⟩,⟨Z1976,(R Z6154 u46 46),Z1976,Z1976⟩,⟨(R u57 Z2914 57),(R (R Z7651 u30 30) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,Z4182,Z281,Z281⟩,⟨Z1325,(R Z5529 u124 124),Z1325,Z1325⟩,⟨Z2219,Z6506,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7852 u64 64) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4604,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1548 u96 96),(R Z5718 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u16 Z2472 16),(R Z6744 u46 46),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3413⟩,⟨⟨Z877,(R (R Z4796 u78 78) u124 124),Z877,Z877⟩,⟨Z1816,(R Z5825 u124 124),Z1816,Z1816⟩,⟨(R u53 Z2734 53),(R Z7127 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3881,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1119,(R Z5158 u112 112),Z1119,Z1119⟩,⟨Z2026,(R Z6253 u30 30),Z2026,Z2026⟩,⟨(R u121 Z2934 121),(R Z7691 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4306,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1368 91),(R Z5556 u124 124),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2252,(R (R Z6553 u30 30) u46 46),Z2252,Z2252⟩,Z3200⟩,⟨⟨Z607,(R Z4655 u112 112),Z607,Z607⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z5754 u106 106) u112 112),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2585,(R (R Z6844 u30 30) u46 46),Z2585,Z2585⟩,Z3471⟩,⟨⟨Z914,(R Z4841 u78 78),Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z5861 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R (R Z7167 u46 46) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3718⟩⟩,⟨⟨⟨Z175,(R Z4001 u78 78),Z175,Z175⟩,⟨(R u23 Z1153 23),Z5186,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u120 Z2072 120),Z6378,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2952 57),(R (R Z7744 u30 30) u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4502 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1393 91),Z5579,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2319 u46 46),(R Z6618 u111 111),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u16 Z663 16),Z4692,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1729,(R Z5774 u106 106),Z1729,Z1729⟩,⟨Z2645,(R Z6898 u111 111),Z2645,Z2645⟩,Z3538⟩,⟨⟨(R u4 Z984 4),(R (R Z4862 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),(R Z5990 u30 30),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2787 117),(R Z7342 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R (R Z4887 u78 78) u112 112),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1959,(R Z6098 u64 64),Z1959,Z1959⟩,⟨(R u120 Z2895 120),(R Z7560 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z243,(R Z4042 u78 78),Z243,Z243⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5400 u112 112) u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2161 u46 46),Z6462,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7816 u64 64) u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4566 u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1487,(R Z5691 u112 112),Z1487,Z1487⟩,⟨Z2406,(R (R Z6690 u46 46) u111 111),Z2406,Z2406⟩,Z3359⟩,⟨⟨(R u1 Z814 1),(R (R Z4765 u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5804 u124 124),Z1791,Z1791⟩,⟨(R u120 Z2705 120),(R Z7058 u30 30),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3629⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3862,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R Z5128 u106 106),Z1103,Z1103⟩,⟨Z1985,(R Z6166 u64 64),Z1985,Z1985⟩,⟨(R u57 Z2919 57),(R Z7666 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4265,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1329,(R Z5535 u112 112),Z1329,Z1329⟩,⟨Z2235,Z6526,Z2235,Z2235⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4615,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1553,(R Z5725 u112 112),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6775 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3424⟩,⟨⟨Z887,(R Z4815 u78 78),Z887,Z887⟩,⟨(R u4 Z1825 4),Z5831,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R (R Z7133 u30 30) u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1123,(R Z5165 u112 112),Z1123,Z1123⟩,⟨Z2032,Z6270,Z2032,Z2032⟩,⟨(R u121 Z2939 121),(R Z7708 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4395 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1374 91),Z5561,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2259,(R Z6561 u30 30),Z2259,Z2259⟩,Z3205⟩,⟨⟨(R Z621 u15 15),(R Z4666 u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1680,(R Z5759 u106 106),Z1680,Z1680⟩,⟨Z2602,(R Z6852 u46 46),Z2602,Z2602⟩,Z3489⟩,⟨⟨(R u23 Z924 23),(R (R Z4846 u78 78) u124 124),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u68 Z1862 68),Z5868,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R Z7226 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4015 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5339,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R u57 Z2089 57),(R Z6398 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2956 57),(R (R Z7758 u30 30) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z436,Z4510,Z436,Z436⟩,⟨(R u32 Z1413 32),Z5661,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2330,Z6634,Z2330,Z2330⟩,Z3317⟩,⟨⟨(R u79 Z745 79),Z4705,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1741,(R (R Z5780 u106 106) u124 124),Z1741,Z1741⟩,⟨Z2660,(R Z6970 u64 64),Z2660,Z2660⟩,Z3566⟩,⟨⟨(R u4 Z990 4),(R (R Z4867 u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1905 117),Z6006,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2817 53),(R Z7369 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31558 ok31558)
