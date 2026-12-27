import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35615 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3441021) (lf 6936804516513626652694) (lf 90119)) (node (lf 125906229502117) (lf 94564040146972) (lf 1153040265822011472) (lf 125906229502117)) (node (lf 175926021685296) (lf 810743598894448686) (lf 175926021685296) (lf 175926021685296)) (node (lf 1663147) (lf 113258154295374) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 86870479208478) (lf 828753601639153702) (lf 11476770955)) (node (lf 33538124849165) (lf 1135019264605519900) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521091) (lf 7822257255745224917044) (lf 6107521091) (lf 6107521091)) (node (lf 1040507) (lf 140750105632828) (lf 1040507) (lf 1040507))) (node (node (lf 46732801155093) (lf 112159112134710) (lf 990895283120865316) (lf 46732801155093)) (node (lf 3288703017) (lf 954849988058726430) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 112155958018102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3277083) (lf 999913475881435148) (lf 3277083) (lf 3277083))) (node (node (lf 33537051025429) (lf 8926511190) (lf 7674701319752812838968) (lf 33537051025429)) (node (lf 103916399583387) (lf 94566456148012) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053717709) (lf 102263037804602) (lf 139103053717709) (lf 139103053717709)) (node (lf 3359055) (lf 6789095454835348815892) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 95666437472284) (lf 122060555862038) (lf 1597579)) (node (lf 95668787273862) (lf 1026916379263352860) (lf 95668787273862) (lf 95668787273862)) (node (lf 125907840311491) (lf 837765194242801710) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980484301) (lf 116556689047636) (lf 16980484301) (lf 16980484301))) (node (node (lf 774698310208405636) (lf 94564040146949) (lf 855785095008075832) (lf 774698310208405636)) (node (lf 130304812916909) (lf 116555749425180) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531337228) (lf 927840485056823348) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 139104060407996) (lf 999881590043754508) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 84022336846697872777953286) (lf 954865384644313146) (lf 7010609516003201613862) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 954849988864278558) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199888) (lf 116555749425206) (lf 114912791199888) (lf 114912791199888)) (node (lf 3375405) (lf 720660612304289806) (lf 3375405) (lf 3375405))) (node (node (lf 88521357615247) (lf 9060728922) (lf 1153049060304551992) (lf 88521357615247)) (node (lf 68723570860077) (lf 918828888426643500) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 102263037935674) (lf 1876069) (lf 1876069)) (node (lf 3211609) (lf 990882087907393556) (lf 3211609) (lf 3211609)))) (node (node (node (lf 319495) (lf 116553869918213) (lf 7010510430214329516058) (lf 319495)) (node (lf 15637749927) (lf 98964502642716) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768226848774) (lf 954858786970566702) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856913489) (lf 8456634454) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113811198828687) (lf 837765197128482862) (lf 122058542678078) (lf 113811198828687)) (node (lf 34637770711055) (lf 6845890588) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 98963563397172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3547567) (lf 1044923083876270092) (lf 3547567) (lf 3547567))) (node (node (lf 10268893333) (lf 927853682484691020) (lf 7231970450385677025328) (lf 10268893333)) (node (lf 101716973625493) (lf 86869875228702) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 1135032458745249846) (lf 121510599237781) (lf 121510599237781)) (node (lf 3473719) (lf 999889286759481358) (lf 3473719) (lf 3473719))) (node (node (lf 122606218043535) (lf 7517028359) (lf 999917877149237308) (lf 122606218043535)) (node (lf 103916332548268) (lf 954857687458938924) (lf 103916332548268) (lf 103916332548268)) (node (lf 13208364209916567371846) (lf 1026932871938097228) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3375461) (lf 990896381558767636) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384581) (lf 8926396444) (lf 999903581216161818) (lf 1384581)) (node (lf 11611234467) (lf 102260353220636) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 95665968119854) (lf 7047159881) (lf 7047159881)) (node (lf 8389566517) (lf 7517028448) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715085) (lf 98961818288133) (lf 140751985180760) (lf 10805715085)) (node (lf 105015105872015) (lf 774706003769131038) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 98964503052340) (lf 114912858267791) (lf 114912858267791)) (node (lf 3260687) (lf 999900281741705228) (lf 3260687) (lf 3260687))) (node (node (lf 50029725442059) (lf 1135020364855738446) (lf 990899681972748336) (lf 50029725442059)) (node (lf 31339772813353) (lf 7822230229749414133804) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 7822347331036307374138) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522881) (lf 990895281644470286) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 954849988058529820) (lf 8560181070686570725444) (lf 2617548835)) (node (lf 69823216705591) (lf 1026915280557473836) (lf 69823216705591) (lf 69823216705591)) (node (lf 893027) (lf 112158642667596) (lf 893027) (lf 893027)) (node (lf 3441009) (lf 855771900197453846) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 990895282181341206) (lf 548875)) (node (lf 8412526040113757855876) (lf 94565516541980) (lf 122060556402776) (lf 8412526040113757855876)) (node (lf 4765294659) (lf 954858784151748654) (lf 4765294659) (lf 4765294659)) (node (lf 8389533805) (lf 1026937269984608340) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 783720902088310828) (lf 120957420437542) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 113255738097692) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 837768493582991412) (lf 13758980235) (lf 13758980235)) (node (lf 1711436586065756268) (lf 720654015100207116) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83418980840614172431630340) (lf 8926216246) (lf 140752253648932) (lf 83418980840614172431630340)) (node (lf 7583703081) (lf 1026907583170396190) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 112157702848566) (lf 62128917192783) (lf 62128917192783)) (node (lf 3522845) (lf 140752387670028) (lf 3522845) (lf 3522845))) (node (node (lf 1279055281468424212) (lf 125353251864666) (lf 8560145035292481929272) (lf 1279055281468424212)) (node (lf 855787295844155546) (lf 837764094462738476) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 138553297895628) (lf 102262098313274) (lf 138553297895628) (lf 138553297895628)) (node (lf 3490127) (lf 738678309751390228) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7158066364012550996100) (lf 98964972404764) (lf 738678310154043418) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 98959670804508) (lf 3288670247) (lf 3288670247)) (node (lf 125908377247941) (lf 837765196658720814) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 116556689178708) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 1026915281966759980) (lf 122058140024888) (lf 918828891648401540)) (node (lf 130304812884109) (lf 6443155484) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 9298086853637220974644) (lf 112713566560397) (lf 112713566560397)) (node (lf 1720444884832075838) (lf 8559982881516640485388) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 84023517546408279781031942) (lf 102261024309255) (lf 999903582021468198) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 86867861749790) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 7516897334) (lf 6107603027) (lf 6107603027)) (node (lf 3522861) (lf 999883789201260558) (lf 3522861) (lf 3522861))) (node (node (lf 105014166282391) (lf 138547525812320) (lf 7969849227131725791292) (lf 105014166282391)) (node (lf 8389107765) (lf 9298077842039919706156) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076773038304280612) (lf 927853679196356684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391835) (lf 7674638249566820237332) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 9060401180) (lf 999895884634652698) (lf 1368199)) (node (lf 12416589993) (lf 116553870131228) (lf 12416589993) (lf 12416589993)) (node (lf 113263121064070) (lf 95665028513838) (lf 113263121064070) (lf 113263121064070)) (node (lf 13577312605488510992432) (lf 7516979290) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842271574581174406) (lf 95664357097477) (lf 122058945331268) (lf 7600842271574581174406)) (node (lf 91277957943850287122137102) (lf 1135032458745249820) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 1026919677798596660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3227913) (lf 7231862344203410636812) (lf 3227913) (lf 3227913))) (node (node (lf 10805780629) (lf 1026932874152804428) (lf 990895283926171696) (lf 10805780629)) (node (lf 103366442524820) (lf 7527055302971760164908) (lf 103366442524820) (lf 103366442524820)) (node (lf 990910679573102740) (lf 8456634422) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3359035) (lf 999890386271125518) (lf 3359035) (lf 3359035))) (node (node (lf 8191075032088930599054) (lf 138547391594608) (lf 1044957171957956668) (lf 8191075032088930599054)) (node (lf 1564735) (lf 94565516886060) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 112156629221452) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408231) (lf 999913476418306068) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646737) (lf 138547525812252) (lf 999917874867535898) (lf 1646737)) (node (lf 12550791339) (lf 102261426962460) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 1135002772065714222) (lf 15638012103) (lf 15638012103)) (node (lf 2105577) (lf 138546921832544) (lf 2105577) (lf 2105577))) (node (node (lf 14027071633) (lf 98962086723591) (lf 127558248300648) (lf 14027071633)) (node (lf 7010555477762724118670) (lf 783713204097630238) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439695047) (lf 918836583665713206) (lf 122609439695047) (lf 122609439695047)) (node (lf 3227925) (lf 999902480764993548) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 116555078336517) (lf 990906279042613296) (lf 50031738740763)) (node (lf 3825639449) (lf 9297969755648862617644) (lf 3825639449) (lf 3825639449)) (node (lf 103971162662587912732344344) (lf 927843786276061242) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227973) (lf 990896381156114446) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 86868263944220) (lf 8560262135479863541828) (lf 11476983971)) (node (lf 69823216672799) (lf 1135001672419770412) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007727) (lf 954876378217087054) (lf 1007727) (lf 1007727)) (node (lf 3539313) (lf 122056529330198) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 999903580947726358) (lf 1204357)) (node (lf 56628003266595) (lf 95661135872028) (lf 140753059414120) (lf 56628003266595)) (node (lf 111063963566275) (lf 1026916379263418414) (lf 111063963566275) (lf 111063963566275)) (node (lf 7315693645) (lf 116554675732564) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 837764097616855084) (lf 828759099197292592) (lf 1155085)) (node (lf 103915728511147) (lf 113257214492700) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 7822338320538517733428) (lf 44535388921869) (lf 44535388921869)) (node (lf 14020088513050675347516) (lf 720657313635139596) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 810731505810817156) (lf 6845546501) (lf 7010555472807673069606) (lf 810731505810817156)) (node (lf 97318524526737) (lf 837756399626174494) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192721) (lf 113255738097718) (lf 62128917192721) (lf 62128917192721)) (node (lf 3195173) (lf 999880490666328078) (lf 3195173) (lf 3195173))) (node (node (lf 17044242358287) (lf 8926396506) (lf 1153035866164822072) (lf 17044242358287)) (node (lf 4094124085) (lf 837764095536480300) (lf 4094124085) (lf 4094124085)) (node (lf 14966964382) (lf 102262098362426) (lf 14966964382) (lf 14966964382)) (node (lf 3375445) (lf 855771900063236116) (lf 3375445) (lf 3375445)))) (node (node (node (lf 565253) (lf 102258473926661) (lf 855771900465889306) (lf 565253)) (node (lf 3825541157) (lf 954862082686615580) (lf 3825541157) (lf 3825541157)) (node (lf 8412670172895966150788) (lf 918829989012013102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584210991) (lf 125351037239382) (lf 7584210991) (lf 7584210991))) (node (node (lf 81605370651179753903570950) (lf 94566926385196) (lf 936852087324147772) (lf 81605370651179753903570950)) (node (lf 8707709976289488486540) (lf 138546787303452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 954862083492184116) (lf 114912724033677) (lf 114912724033677)) (node (lf 3195139) (lf 828750301762093068) (lf 3195139) (lf 3195139))) (node (node (lf 86871553228934) (lf 102262098051077) (lf 999917875672842278) (lf 86871553228934)) (node (lf 31339638464533) (lf 86869875048478) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 125351037190198) (lf 6107586579) (lf 6107586579)) (node (lf 3244337) (lf 846764700405825550) (lf 3244337) (lf 3244337))) (node (node (lf 122608365609119) (lf 125353251881060) (lf 7969876248729490063420) (lf 122608365609119)) (node (lf 33538661785629) (lf 8412643133699505373228) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108474179749) (lf 954875277229064268) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539291) (lf 7231952420594004721684) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598057) (lf 6442680327) (lf 7010609509406131847194) (lf 598057)) (node (lf 3154485291) (lf 125351036895260) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 1026916379263713326) (lf 5436416071) (lf 5436416071)) (node (lf 958547) (lf 125352782102618) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 95666438127662) (lf 122059079548998) (lf 5435957263)) (node (lf 105015240155303) (lf 8456552476) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758551622) (lf 98964502954036) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 3178765) (lf 6936768482219049484300) (lf 3178765) (lf 3178765))) (node (node (lf 14563942553) (lf 1135019265209892940) (lf 7231979457584931782704) (lf 14563942553)) (node (lf 34638441930791) (lf 783720899605282860) (lf 34638441930791) (lf 34638441930791)) (node (lf 990910679573102740) (lf 918836584336949306) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3506491) (lf 7674638246268285353998) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140077751713934) (lf 138547391611004) (lf 999913479236878398) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 94564845830188) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227529) (lf 1026932871938179148) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309929) (lf 140752253517844) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7379454317793767374980) (lf 9060728860) (lf 1153049058291286042) (lf 7379454317793767374980)) (node (lf 6862972516324592599178) (lf 927853678659469340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564335817) (lf 98962086740020) (lf 14564335817) (lf 14564335817)) (node (lf 1908921) (lf 8456634470) (lf 1908921) (lf 1908921))) (node (node (lf 1812111379) (lf 98964972814388) (lf 6936768495413189017636) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 7600869293167915466782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439662223) (lf 102260621656118) (lf 122609439662223) (lf 122609439662223)) (node (lf 3211543) (lf 7969849200743446724620) (lf 3211543) (lf 3211543))) (node (node (lf 102815008776339) (lf 6040502277) (lf 999917876343930928) (lf 102815008776339)) (node (lf 101716906541208) (lf 927836086473244716) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368585) (lf 954865382429720634) (lf 14564368585) (lf 14564368585)) (node (lf 3162439) (lf 999913476015652878) (lf 3162439) (lf 3162439))) (node (node (lf 88255274378863047984037892) (lf 783720896249823260) (lf 990906280519008326) (lf 88255274378863047984037892)) (node (lf 12819316894) (lf 6862999539014284247086) (lf 12819316894) (lf 12819316894)) (node (lf 811051) (lf 113258154082382) (lf 811051) (lf 811051)) (node (lf 3539315) (lf 999890386807996438) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335431) (lf 94560953008133) (lf 990906277297782806) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 954858784151683100) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 7527109347266800336942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315497005) (lf 1135023662652145748) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000833945388945089052676) (lf 918828887084204039) (lf 120958091526192) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 116554273030172) (lf 103915728511141) (lf 103915728511141)) (node (lf 12248998395249496195084) (lf 8412634130898297126964) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127525053) (lf 8559955859918876213260) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237015) (lf 9060728886) (lf 1153018272770555942) (lf 1237015)) (node (lf 97318457409680) (lf 918821191174160414) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858316945) (lf 1135020364117164086) (lf 114912858316945) (lf 114912858316945)) (node (lf 3227943) (lf 7305586271203111387150) (lf 3227943) (lf 3227943))) (node (node (lf 1288063580369010710) (lf 138547525812314) (lf 1044956072177893432) (lf 1288063580369010710)) (node (lf 33539064504365) (lf 7600977387255553949740) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556769360) (lf 9298185936127558189114) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408215) (lf 1044923084413141012) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1613957) (lf 112159246352412) (lf 122056529362970) (lf 1613957)) (node (lf 7046897705) (lf 1026919677798285340) (lf 7046897705) (lf 7046897705)) (node (lf 56630687948871) (lf 927837189206294574) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735119) (lf 8456503382) (lf 8523735119) (lf 8523735119))) (node (node (lf 113810124972175) (lf 94566926499884) (lf 1044938478381236284) (lf 113810124972175)) (node (lf 26941189349391) (lf 7516930076) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629957) (lf 954862085505450036) (lf 130306960629957) (lf 130306960629957)) (node (lf 3293443) (lf 936836692819181580) (lf 3293443) (lf 3293443))) (node (node (lf 5972893719) (lf 1135009369605242938) (lf 999900284157624368) (lf 5972893719)) (node (lf 93091568025198314593337364) (lf 86869875097630) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623812) (lf 125351037239350) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3522869) (lf 972865489972428814) (lf 3522869) (lf 3522869))) (node (node (lf 105014032031887) (lf 125353252077668) (lf 7969930291925018607676) (lf 105014032031887)) (node (lf 103916399665325) (lf 954857685445673004) (lf 103916399665325) (lf 103916399665325)) (node (lf 1062977070777794724) (lf 9298113888429124780108) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3440993) (lf 7674692292762348781588) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384583) (lf 6845333509) (lf 1153024869035114522) (lf 1384583)) (node (lf 3154468875) (lf 8456159260) (lf 3154468875) (lf 3154468875)) (node (lf 5973286981) (lf 95665968070702) (lf 5973286981) (lf 5973286981)) (node (lf 679987) (lf 8456634458) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 918833288956182580) (lf 122059750637648) (lf 9731956877)) (node (lf 131404458762415) (lf 6862963501421172195358) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609573945547) (lf 1135006070466150452) (lf 122609573945547) (lf 122609573945547)) (node (lf 3326221) (lf 1153018271025725452) (lf 3326221) (lf 3326221))) (node (node (lf 32437673631771) (lf 1026933973798649934) (lf 990896383437815856) (lf 32437673631771)) (node (lf 11437260579666835947558) (lf 9297942734051098345516) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1540279456911474710) (lf 918836585410691130) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 3408193) (lf 1153018271159943182) (lf 3408193) (lf 3408193))) (node (node (lf 10805821584) (lf 86865042718748) (lf 1153040264614051902) (lf 10805821584)) (node (lf 4228243487) (lf 94565516967980) (lf 4228243487) (lf 4228243487)) (node (lf 15638241481) (lf 112158642536524) (lf 15638241481) (lf 15638241481)) (node (lf 3457387) (lf 747685509140365334) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1812062219) (lf 86865042718725) (lf 936838893184614436) (lf 1812062219)) (node (lf 24741897609229) (lf 112156629106716) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 1135006070465806388) (lf 5302231115) (lf 5302231115)) (node (lf 17248755897) (lf 846773493613166640) (lf 17248755897) (lf 17248755897))) (node (node (lf 10403111059) (lf 1135006070465789959) (lf 8560081973902582349860) (lf 10403111059)) (node (lf 3288719405) (lf 810734800788160542) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 102262098051126) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 3326231) (lf 1153025967607234572) (lf 3326231) (lf 3326231))) (node (node (lf 102265185853586) (lf 125353251864662) (lf 140752387964976) (lf 102265185853586)) (node (lf 94905178124558541550600218) (lf 94564442882092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547387064346) (lf 102261024538682) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3391821) (lf 140752253468686) (lf 3391821) (lf 3391821))) (node (node (lf 125905692565667) (lf 918828887084204060) (lf 140752388145222) (lf 125905692565667)) (node (lf 4228325425) (lf 810743596478529582) (lf 4228325425) (lf 4228325425)) (node (lf 1941707) (lf 113257214640206) (lf 1941707) (lf 1941707)) (node (lf 3219847) (lf 7969786155846221561878) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548871) (lf 3473789) (lf 999900282412793878) (lf 548871)) (node (lf 6641602578041397330052) (lf 94564442800156) (lf 122060556337232) (lf 6641602578041397330052)) (node (lf 175926021652528) (lf 837765192095285294) (lf 175926021652528) (lf 175926021652528)) (node (lf 130857723052202) (lf 1135020364251758670) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 13624254603) (lf 1134993976576671774) (lf 855775199403425830) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 112158642372636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107521035) (lf 837768492509249588) (lf 6107521035) (lf 6107521035)) (node (lf 1007707) (lf 120960238510160) (lf 1007707) (lf 1007707))) (node (node (lf 46732801187861) (lf 116557158711350) (lf 1153024869706203172) (lf 46732801187861)) (node (lf 3288702993) (lf 86867190399006) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 112156226453558) (lf 1712209) (lf 1712209)) (node (lf 3375389) (lf 1153035863212032012) (lf 3375389) (lf 3375389))) (node (node (lf 33537051025421) (lf 9060728918) (lf 7969849224932702535736) (lf 33537051025421)) (node (lf 105015911211163) (lf 7527109346167288709164) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832795852) (lf 102261024571450) (lf 14832795852) (lf 14832795852)) (node (lf 3408207) (lf 990876590349172756) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335443) (lf 95660598853639) (lf 140752253534230) (lf 1335443)) (node (lf 95668720124038) (lf 95665028186140) (lf 95668720124038) (lf 95668720124038)) (node (lf 125908377182403) (lf 837765194645454894) (lf 125908377182403) (lf 125908377182403)) (node (lf 16980484269) (lf 1026937271729553492) (lf 16980484269) (lf 16980484269))) (node (node (lf 918813498284261508) (lf 94566926204972) (lf 936849888300892216) (lf 918813498284261508)) (node (lf 130304007577741) (lf 1135023662652096540) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 927840485325258804) (lf 121510062301387) (lf 121510062301387)) (node (lf 210015244730478) (lf 720660612170072076) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 84023517438318590189256710) (lf 102263641784378) (lf 1153024869840420902) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 954849989266931742) (lf 3557187619) (lf 3557187619)) (node (lf 114912791167120) (lf 116556688949302) (lf 114912791167120) (lf 114912791167120)) (node (lf 3391789) (lf 6125012664882062114830) (lf 3391789) (lf 3391789))) (node (node (lf 105014166282395) (lf 125353251864672) (lf 7231979464182001549372) (lf 105014166282395)) (node (lf 68723570860061) (lf 8412634126500250615852) (lf 68723570860061) (lf 68723570860061)) (node (lf 64328477483045) (lf 1135009369001164858) (lf 64328477483045) (lf 64328477483045)) (node (lf 3277145) (lf 7010510426915794632724) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 116557158711324) (lf 6936768489915630878746) (lf 581639)) (node (lf 11879653541) (lf 102258474139676) (lf 11879653541) (lf 11879653541)) (node (lf 927851487757353094) (lf 95663552118830) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856716849) (lf 138546921832534) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6420178585566483398790) (lf 918829990421299246) (lf 140750240350270) (lf 6420178585566483398790)) (node (lf 91276186993368266130636814) (lf 7516979228) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 1135006070466068532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3383707) (lf 140748226920460) (lf 3383707) (lf 3383707))) (node (node (lf 10805780631) (lf 112155958018053) (lf 7305757426680649449520) (lf 10805780631)) (node (lf 103915996881045) (lf 6641611587432091074604) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 125352782102582) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178809) (lf 6936723447322287325198) (lf 3178809) (lf 3178809))) (node (node (lf 122608365592727) (lf 138546787434501) (lf 1153040264479834172) (lf 122608365592727)) (node (lf 138551150198964) (lf 94564040491052) (lf 138551150198964) (lf 138551150198964)) (node (lf 13208364209916567371814) (lf 112157702930508) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3391845) (lf 999903580813508628) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646725) (lf 7516422151) (lf 1153025968546758682) (lf 1646725)) (node (lf 12550774955) (lf 102260621656092) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 95665028644910) (lf 13490512069) (lf 13490512069)) (node (lf 7852564565) (lf 8456552544) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879456909) (lf 98961818288135) (lf 14899970208) (lf 11879456909)) (node (lf 131404458746023) (lf 8412490003615593103390) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606508239) (lf 1135006070466281524) (lf 131406606508239) (lf 131406606508239)) (node (lf 3326223) (lf 7010609501709550452748) (lf 3326223) (lf 3326223))) (node (node (lf 50031738724379) (lf 113258624172110) (lf 8560172052492199690288) (lf 50031738724379)) (node (lf 3825655849) (lf 810742497369554988) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348761) (lf 927843783860142138) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 999902480899211278) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 86867458637852) (lf 7969930296323065118788) (lf 2885984291)) (node (lf 69823216705583) (lf 9298185928430976794668) (lf 69823216705583) (lf 69823216705583)) (node (lf 893003) (lf 1135019264740130892) (lf 893003) (lf 893003)) (node (lf 3457393) (lf 936836693490270230) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 1153024868766679062) (lf 286739)) (node (lf 1368103) (lf 1135001672419213340) (lf 140752388292696) (lf 1368103)) (node (lf 13356277955) (lf 95663283421230) (lf 13356277955) (lf 13356277955)) (node (lf 7584194637) (lf 116555078352980) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 783720902222528556) (lf 122056932065318) (lf 11476885643)) (node (lf 90673421238057828838834188) (lf 113256140750876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 837768494254080052) (lf 13893198019) (lf 13893198019)) (node (lf 14020088513050675347516) (lf 6124958620587021942796) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 117108257235091) (lf 6040240135) (lf 140752387866660) (lf 117108257235091)) (node (lf 7583703057) (lf 86868935229470) (lf 7583703057) (lf 7583703057)) (node (lf 53331750412305) (lf 112158642372662) (lf 53331750412305) (lf 53331750412305)) (node (lf 3490079) (lf 1153049057351761932) (lf 3490079) (lf 3490079))) (node (node (lf 1279055281468424204) (lf 125353386082394) (lf 1153025970560024632) (lf 1279055281468424204)) (node (lf 103366643761306) (lf 837764094731173932) (lf 103366643761306) (lf 103366643761306)) (node (lf 1827022) (lf 102263037837370) (lf 1827022) (lf 1827022)) (node (lf 3178833) (lf 792721505279934484) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106501) (lf 98965106622492) (lf 792721505682587674) (lf 106501)) (node (lf 3825541159) (lf 837768490630152220) (lf 3825541159) (lf 3825541159)) (node (lf 7822338331541218279556) (lf 7822338317239982850094) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584211047) (lf 6443188310) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 1026915279751708679) (lf 1044936279357980728) (lf 1171471)) (node (lf 6936768500368374268044) (lf 125351037157404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 927840487741177908) (lf 121509793849485) (lf 121509793849485)) (node (lf 1720444884832075838) (lf 738678309214519308) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 711652314142883974) (lf 102263641866298) (lf 1153025969352065062) (lf 711652314142883974)) (node (lf 1482805) (lf 86868935491614) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 138546787303478) (lf 6107619411) (lf 6107619411)) (node (lf 3408175) (lf 747685508603494414) (lf 3408175) (lf 3408175))) (node (node (lf 122606352326807) (lf 8926511200) (lf 990896384243122236) (lf 122606352326807)) (node (lf 4094009373) (lf 918828890439909420) (lf 4094009373) (lf 4094009373)) (node (lf 107598678076771388835266596) (lf 927853679464792140) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440987) (lf 990888684977258516) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 8926216220) (lf 1153018271965249562) (lf 1630343)) (node (lf 15637815465) (lf 5771804700) (lf 15637815465) (lf 15637815465)) (node (lf 113263053914246) (lf 1135002771931185198) (lf 113263053914246) (lf 113263053914246)) (node (lf 13577312605488510795824) (lf 138546787385434) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 95666438012974) (lf 936857584882286662) (lf 1187857)) (node (lf 97318524510375) (lf 125352782102556) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 98962892341300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3260681) (lf 999889286625263628) (lf 3260681) (lf 3260681))) (node (node (lf 12416393365) (lf 112157031759877) (lf 999902483180912688) (lf 12416393365)) (node (lf 101167217803412) (lf 7822203208151649861676) (lf 101167217803412) (lf 101167217803412)) (node (lf 120960776315028) (lf 138546921832502) (lf 120960776315028) (lf 120960776315028)) (node (lf 3391803) (lf 1153012773601722382) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627843104918) (lf 138547525812336) (lf 140752388063292) (lf 8191210140627843104918)) (node (lf 4228341815) (lf 94566456410156) (lf 4228341815) (lf 4228341815)) (node (lf 57731273498665) (lf 1026932871938129996) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424615) (lf 1153035863748902932) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1384601) (lf 8455946245) (lf 122060555894810) (lf 1384601)) (node (lf 11745452171) (lf 102262098051100) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 918833285130797108) (lf 14027399365) (lf 14027399365)) (node (lf 2105561) (lf 125351842594916) (lf 2105561) (lf 2105561))) (node (node (lf 14027202705) (lf 98964972765236) (lf 17181687968) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 810734797969588254) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 927843783054671926) (lf 113813078204559) (lf 113813078204559)) (node (lf 3277077) (lf 1153024868095590412) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 116557158940756) (lf 999913478297354288) (lf 50031738707987)) (node (lf 11511025036863824265240) (lf 810742499382820908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691760790363645214744) (lf 954865381355978810) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260741) (lf 999903580410855438) (lf 3260741) (lf 3260741))) (node (node (lf 1351717) (lf 86868935032860) (lf 140752253911108) (lf 1351717)) (node (lf 69823216607263) (lf 94566456623148) (lf 69823216607263) (lf 69823216607263)) (node (lf 909387) (lf 954876379156611150) (lf 909387) (lf 909387)) (node (lf 3359091) (lf 140748227002390) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1153025968278323222) (lf 1335429)) (node (lf 56628540203047) (lf 837765192095219740) (lf 140753059430504) (lf 56628540203047)) (node (lf 1613893) (lf 95665028251694) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 1026937269984641108) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740957921293) (lf 837764097751072812) (lf 846773497706807344) (lf 24740957921293)) (node (lf 97318390292621) (lf 1135020364117164060) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 918833285802065972) (lf 42336231399437) (lf 42336231399437)) (node (lf 141304224653533) (lf 6051198665889813790732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 954846693886673028) (lf 8926396470) (lf 990888686185218086) (lf 954846693886673028)) (node (lf 797232803100295312) (lf 9297996769550045495326) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553310987325458780586000) (lf 113256140750902) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260709) (lf 720658413281001486) (lf 3260709) (lf 3260709))) (node (node (lf 34636696870935) (lf 7516930055) (lf 999917876880801848) (lf 34636696870935)) (node (lf 4094124077) (lf 837764096207568940) (lf 4094124077) (lf 4094124077)) (node (lf 193520556769360) (lf 1135009369001033786) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424597) (lf 936836693356052500) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155205) (lf 102263507337244) (lf 936836693758705690) (lf 1155205)) (node (lf 7046766629) (lf 98961818288156) (lf 7046766629) (lf 7046766629)) (node (lf 8412670172896167501956) (lf 918829989951537198) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8523735143) (lf 6845890646) (lf 8523735143) (lf 8523735143))) (node (node (lf 81605370723237347941498886) (lf 94565516541959) (lf 972880884343177276) (lf 81605370723237347941498886)) (node (lf 8707709974640019669132) (lf 8456421404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 8412670159695316156468) (lf 130306960662733) (lf 130306960662733)) (node (lf 3227907) (lf 846764700271607820) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 102263507779642) (lf 122060555993126) (lf 1253401)) (node (lf 33538661720085) (lf 86868264484894) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 7516930102) (lf 1744981) (lf 1744981)) (node (lf 3309873) (lf 855771899660582926) (lf 3309873) (lf 3309873))) (node (node (lf 87421577519247) (lf 125353251962980) (lf 1153029269363392572) (lf 87421577519247)) (node (lf 68723570810925) (lf 927836089694666796) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497435301) (lf 8412670172889455689804) (lf 130307497435301) (lf 130307497435301)) (node (lf 3318163) (lf 7674674278363839266836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014184452) (lf 9060483100) (lf 7674692296060883664922) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 6845546524) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 95664357457966) (lf 5973286983) (lf 5973286983)) (node (lf 958515) (lf 7517028442) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 98964972421172) (lf 140750777221190) (lf 3288473613)) (node (lf 97318524477583) (lf 138546787516444) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758551566) (lf 1026919677798645812) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 3195149) (lf 7010555458514021908492) (lf 3195149) (lf 3195149))) (node (node (lf 14564139161) (lf 112159112544332) (lf 7305766433879904206896) (lf 14564139161)) (node (lf 34638441930775) (lf 8412499018511429255212) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587159) (lf 918836584605384762) (lf 48934106587159) (lf 48934106587159)) (node (lf 3522875) (lf 7969786151448175050766) (lf 3522875) (lf 3522875))) (node (node (lf 88521290481808) (lf 138547525828732) (lf 8560226103384309628990) (lf 88521290481808)) (node (lf 4228309039) (lf 94565516918828) (lf 4228309039) (lf 4228309039)) (node (lf 13282128667113555558440) (lf 112157031923788) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342697) (lf 140752387735572) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1138699) (lf 774706006386376734) (lf 792723705108496420) (lf 1138699)) (node (lf 1417261) (lf 954875276826345500) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 98962489393204) (lf 15638077641) (lf 15638077641)) (node (lf 1777849) (lf 138546921832550) (lf 1777849) (lf 1777849))) (node (node (lf 1812127763) (lf 98964972896308) (lf 7010555471708161441828) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 7822230222052832739358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 102261024309302) (lf 131405532684431) (lf 131405532684431)) (node (lf 3227927) (lf 990896381021896716) (lf 3227927) (lf 3227927))) (node (node (lf 102815008776331) (lf 6040502279) (lf 1153040263674527792) (lf 102815008776331)) (node (lf 1531963) (lf 954857684640120876) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 954865383100809274) (lf 14564368537) (lf 14564368537)) (node (lf 3260743) (lf 1153035863346249742) (lf 3260743) (lf 3260743))) (node (node (lf 88255274414891845003001860) (lf 810742494416699420) (lf 999913479773749318) (lf 88255274414891845003001860)) (node (lf 12819218590) (lf 7527082325669036064814) (lf 12819218590) (lf 12819218590)) (node (lf 614443) (lf 113256140849230) (lf 614443) (lf 614443)) (node (lf 3252619) (lf 1153012774138593302) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 94566925828124) (lf 999913476552523798) (lf 1597575)) (node (lf 96218610196643) (lf 95663283355676) (lf 96218610196643) (lf 96218610196643)) (node (lf 97926681115941660810297348) (lf 7600896323561772761134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980484325) (lf 116556688998484) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017446539126980612) (lf 927836090298646572) (lf 122057603153968) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 116554675683356) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 918833287546896436) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140754468831452) (lf 720658413146783756) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 47832447000599) (lf 918836587491065914) (lf 6936804525309719674918) (lf 47832447000599)) (node (lf 97318457376912) (lf 918821191845249054) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912791199944) (lf 116554273030198) (lf 114912791199944) (lf 114912791199944)) (node (lf 3260711) (lf 7674521152677973508110) (lf 3260711) (lf 3260711))) (node (node (lf 1288063580369010702) (lf 8456454149) (lf 140752253812792) (lf 1288063580369010702)) (node (lf 33539064504349) (lf 7822338316140471222316) (lf 33539064504349) (lf 33539064504349)) (node (lf 827491) (lf 1026922978078392378) (lf 827491) (lf 827491)) (node (lf 3424599) (lf 140748226986004) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 113254932381701) (lf 1044923084815794202) (lf 1105927)) (node (lf 11342766245) (lf 98962892029980) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 954858784554647598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735087) (lf 7517028438) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198713999) (lf 810743599364210734) (lf 140750106132540) (lf 113811198713999)) (node (lf 34637904994343) (lf 138546787336220) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793800333) (lf 98962087002164) (lf 121509793800333) (lf 121509793800333)) (node (lf 3318163) (lf 972865489838211084) (lf 3318163) (lf 3318163))) (node (node (lf 3825410069) (lf 1135009369739460666) (lf 8560118009296671146032) (lf 3825410069)) (node (lf 93091568025196665124454420) (lf 1026907583976079390) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623764) (lf 7516979254) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3359031) (lf 120957017636878) (lf 3359031) (lf 3359031))) (node (node (lf 122606218076303) (lf 125353386295396) (lf 999913479102660668) (lf 122606218076303)) (node (lf 139100906021045) (lf 8412670155297269645356) (lf 139100906021045) (lf 139100906021045)) (node (lf 127558718357668) (lf 954875279644983372) (lf 127558718357668) (lf 127558718357668)) (node (lf 3473761) (lf 999902481301864468) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646727) (lf 8926314524) (lf 7674701303260138422298) (lf 1646727)) (node (lf 3959775267) (lf 918836583665713180) (lf 3959775267) (lf 3959775267)) (node (lf 7047028805) (lf 95664357507118) (lf 7047028805) (lf 7047028805)) (node (lf 13651140117477859147826) (lf 138546921832538) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 10805715087) (lf 918833285130780679) (lf 140751448309840) (lf 10805715087)) (node (lf 131403519221903) (lf 7527046288075924013086) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 98964503003188) (lf 114912858300559) (lf 114912858300559)) (node (lf 3162383) (lf 7010591487311040937996) (lf 3162383) (lf 3162383))) (node (node (lf 50029859676187) (lf 113256543404037) (lf 999903582692556848) (lf 50029859676187)) (node (lf 11437260579666835947542) (lf 783720901618548780) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1540278906820018198) (lf 918836586081779770) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3440961) (lf 7674674275065304383502) (lf 3440961) (lf 3440961))) (node (node (lf 88521290481808) (lf 837756396002066460) (lf 122060556189758) (lf 88521290481808)) (node (lf 8523341871) (lf 1135001672419639340) (lf 8523341871) (lf 8523341871)) (node (lf 15638241449) (lf 112157703061580) (lf 15638241449) (lf 15638241449)) (node (lf 3285391) (lf 792721505414152214) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885902347) (lf 837756401169678366) (lf 120957286219812) (lf 2885902347)) (node (lf 33538393350181) (lf 1026932871938015260) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 98964502659124) (lf 6107537483) (lf 6107537483)) (node (lf 15638143161) (lf 855780692867924016) (lf 15638143161) (lf 15638143161))) (node (node (lf 84672462880915) (lf 98964973010996) (lf 1153018272636338212) (lf 84672462880915)) (node (lf 62125695688749) (lf 810734801861902366) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781587041621250719886) (lf 1135009369000722486) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 3162395) (lf 7674737324360576057356) (lf 3162395) (lf 3162395))) (node (node (lf 102265185853578) (lf 6845808645) (lf 7010609525898806263864) (lf 102265185853578)) (node (lf 94905178115550791936065562) (lf 1026915279751790636) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547386998810) (lf 1026922976333447226) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3457357) (lf 140752387686414) (lf 3457357) (lf 3457357))) (node (node (lf 125906229436579) (lf 927836086473162780) (lf 990910679236673616) (lf 125906229436579)) (node (lf 4094107697) (lf 810743596881182766) (lf 4094107697) (lf 4094107697)) (node (lf 1941675) (lf 113258154164302) (lf 1941675) (lf 1941675)) (node (lf 3375485) (lf 990888685111476246) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155659) (lf 3506557) (lf 1153022669743390742) (lf 155659)) (node (lf 8412490009117514285188) (lf 1026915279751708700) (lf 140752254009424) (lf 8412490009117514285188)) (node (lf 175925887434800) (lf 918829986595913774) (lf 175925887434800) (lf 175925887434800)) (node (lf 1941613) (lf 116554273046612) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 86870345105438) (lf 891803996422455334) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 954876376337989660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 837768492777685044) (lf 13893214411) (lf 13893214411)) (node (lf 1007675) (lf 17181671523) (lf 1007675) (lf 1007675))) (node (node (lf 83417800140907063963435012) (lf 8926183478) (lf 999903581887250468) (lf 83417800140907063963435012)) (node (lf 7583703085) (lf 86867458834462) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412365) (lf 112156629106742) (lf 53331750412365) (lf 53331750412365)) (node (lf 3391773) (lf 122060555780108) (lf 3391773) (lf 3391773))) (node (node (lf 33537050976269) (lf 8926265434) (lf 990896383974686776) (lf 33537050976269)) (node (lf 104466222637226) (lf 7600896322462261133356) (lf 104466222637226) (lf 104466222637226)) (node (lf 16913244372) (lf 1026922976333479994) (lf 16913244372) (lf 16913244372)) (node (lf 3440975) (lf 8559982885914686996500) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597587) (lf 95666571690012) (lf 1044957169407819798) (lf 1597587)) (node (lf 1384489) (lf 1135002771930857500) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 837765195719196718) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906480301) (lf 116555749572692) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 94564040146951) (lf 972878685319921720) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 116556688949276) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 927840485727911988) (lf 114912724082829) (lf 114912724082829)) (node (lf 1720444884832075838) (lf 6789095450437302304780) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 84023517546404981246148614) (lf 102263507599418) (lf 7969849215037097885734) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 954849989938020382) (lf 3959873587) (lf 3959873587)) (node (lf 114912656949392) (lf 6040502326) (lf 114912656949392) (lf 114912656949392)) (node (lf 3440941) (lf 6493947546356924235790) (lf 3440941) (lf 3440941))) (node (node (lf 122606352326811) (lf 9060614240) (lf 7305766440476973973564) (lf 122606352326811)) (node (lf 4094074925) (lf 918828888829296684) (lf 4094074925) (lf 4094074925)) (node (lf 57731139018789) (lf 102263038017594) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342681) (lf 6936768486617095995412) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1171591) (lf 116553869918215) (lf 7010555466210603302938) (lf 1171591)) (node (lf 12416524453) (lf 112155286749212) (lf 12416524453) (lf 12416524453)) (node (lf 927851487757353094) (lf 95663954772014) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129454063665) (lf 125351037239386) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600770206283894702214) (lf 954858787440328750) (lf 936856485370658884) (lf 7600770206283894702214)) (node (lf 91277957943850287122169894) (lf 138546787385372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 98964502921268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3178761) (lf 6493992581253686394892) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 112155958018055) (lf 7674692308155511570480) (lf 12416393367)) (node (lf 846777897163456660) (lf 783720896786710572) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510330671253) (lf 7517028406) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277113) (lf 7674593210272011567118) (lf 3277113) (lf 3277113))) (node (node (lf 122608365592719) (lf 8456552453) (lf 122060556173372) (lf 122608365592719)) (node (lf 138551150198956) (lf 94564443144236) (lf 138551150198956) (lf 138551150198956)) (node (lf 13208364209366475784230) (lf 1135019264605601868) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3424613) (lf 1153025968144105492) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253521) (lf 9060614172) (lf 999913476820959258) (lf 1253521)) (node (lf 11611234443) (lf 102261024309276) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1135002771931398190) (lf 14027399367) (lf 14027399367)) (node (lf 7852564533) (lf 138546787516512) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940557) (lf 98962086723589) (lf 127558114082920) (lf 14026940557)) (node (lf 131403384938639) (lf 774706004842872862) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609573945487) (lf 98964503134260) (lf 122609573945487) (lf 122609573945487)) (node (lf 3178773) (lf 7674692288364302270476) (lf 3178773) (lf 3178773))) (node (node (lf 50029859659795) (lf 113258758389838) (lf 1153029268558086192) (lf 50029859659795)) (node (lf 3825655833) (lf 8412526040109193527340) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332425) (lf 927843784262795322) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178821) (lf 1153024868229808142) (lf 3178821) (lf 3178821))) (node (node (lf 11208532131) (lf 86867861291036) (lf 999913479639531588) (lf 11208532131)) (node (lf 69823216705567) (lf 1026915281496997932) (lf 69823216705567) (lf 69823216705567)) (node (lf 892971) (lf 954876376472256590) (lf 892971) (lf 892971)) (node (lf 3482023) (lf 972865490509299734) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 7969849206241004863510) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 94566456066076) (lf 127558248792168) (lf 30239724216359)) (node (lf 13624713411) (lf 95663551856686) (lf 13624713411) (lf 13624713411)) (node (lf 7584194605) (lf 116555749441620) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 810742499852582956) (lf 1044926383753330726) (lf 13624369291)) (node (lf 90673421238059478307602444) (lf 1026933971449659420) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893197963) (lf 9297996781644673400884) (lf 13893197963) (lf 13893197963)) (node (lf 1711436586065756220) (lf 7010402336126691033100) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 117110136283283) (lf 9060433974) (lf 6789194543922755797030) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 86869874753566) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 954876376337989686) (lf 62128917192781) (lf 62128917192781)) (node (lf 3522847) (lf 6124985643284297842702) (lf 3522847) (lf 3522847))) (node (node (lf 1279055281468375052) (lf 6845841413) (lf 990899682509619256) (lf 1279055281468375052)) (node (lf 104466155389082) (lf 837764095133827116) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826974) (lf 1026922976333529146) (lf 1826974) (lf 1826974)) (node (lf 3244369) (lf 828750302298963988) (lf 3244369) (lf 3244369)))) (node (node (node (lf 172037) (lf 8925921308) (lf 828750302701617178) (lf 172037)) (node (lf 7046766631) (lf 918833285130780700) (lf 7046766631) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 918829987267182638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523751535) (lf 7516930134) (lf 8523751535) (lf 8523751535))) (node (node (lf 43432789811215) (lf 94564845453317) (lf 140749837697080) (lf 43432789811215)) (node (lf 8707709976289488486564) (lf 6845808668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 954862082821095476) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105596) (lf 747685508469276684) (lf 2105596) (lf 2105596))) (node (node (lf 83573018345606) (lf 1026922978548154426) (lf 999913477626265638) (lf 83573018345606)) (node (lf 33538930286629) (lf 86867861782558) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839151171) (lf 8456421430) (lf 5839151171) (lf 5839151171)) (node (lf 3440943) (lf 792721504877281294) (lf 3440943) (lf 3440943))) (node (node (lf 105014166282383) (lf 9060728928) (lf 999903583497863228) (lf 105014166282383)) (node (lf 8389107757) (lf 7822347323339725979692) (lf 8389107757) (lf 8389107757)) (node (lf 130307766132933) (lf 927853681880711244) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473755) (lf 1153018271562596372) (lf 3473755) (lf 3473755)))) (node (node (node (lf 335889) (lf 9060433948) (lf 7010591495007622332442) (lf 335889)) (node (lf 15637881001) (lf 6040240156) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 95665968037934) (lf 1646665) (lf 1646665)) (node (lf 13577312605488242360368) (lf 8456503386) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1140973581) (lf 95666572230702) (lf 972886381901316166) (lf 1140973581)) (node (lf 105015240155307) (lf 7517028380) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695823) (lf 98963563429940) (lf 1695823) (lf 1695823)) (node (lf 3293449) (lf 1153011673955860492) (lf 3293449) (lf 3293449))) (node (node (lf 14563877013) (lf 112159112429644) (lf 8560136023695180660784) (lf 14563877013)) (node (lf 103366241058964) (lf 783720898934194220) (lf 103366241058964) (lf 103366241058964)) (node (lf 118761551593620) (lf 7600977394952135344186) (lf 118761551593620) (lf 118761551593620)) (node (lf 3440955) (lf 6936768483318561112078) (lf 3440955) (lf 3440955))) (node (node (lf 8191210140627843104910) (lf 8926511216) (lf 1153049060572987452) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 94564443177004) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243913) (lf 112157702963276) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457383) (lf 122060555845652) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646745) (lf 8926511132) (lf 140752253567002) (lf 1646745)) (node (lf 12550758563) (lf 1135009369000722460) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 954862082686631988) (lf 14564270277) (lf 14564270277)) (node (lf 2105529) (lf 125352782200932) (lf 2105529) (lf 2105529))) (node (node (lf 1204243) (lf 1026919680013271092) (lf 140753058922600) (lf 1204243)) (node (lf 8781442908838841073806) (lf 6862999530218191224862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439694991) (lf 954865381221548086) (lf 122609439694991) (lf 122609439694991)) (node (lf 3326229) (lf 7231979437793722482700) (lf 3326229) (lf 3326229))) (node (node (lf 50031738707979) (lf 1135023663256404052) (lf 8560226095687728234544) (lf 50031738707979)) (node (lf 12416622761) (lf 837764092583657516) (lf 12416622761) (lf 12416622761)) (node (lf 12691792317210438467608) (lf 954865381624414266) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293509) (lf 1153025967741452302) (lf 3293509) (lf 3293509))) (node (node (lf 55528894341157) (lf 1134993975837704220) (lf 140752388128836) (lf 55528894341157)) (node (lf 105015911243935) (lf 1135001672554086444) (lf 105015911243935) (lf 105015911243935)) (node (lf 909355) (lf 113255738163278) (lf 909355) (lf 909355)) (node (lf 3391859) (lf 999889287296352278) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 999906879482658838) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 918829986595848220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 1135002771930923054) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389501005) (lf 116555078385748) (lf 8389501005) (lf 8389501005))) (node (node (lf 42334217805837) (lf 918828887084204037) (lf 855780696961564720) (lf 42334217805837)) (node (lf 95119232770189) (lf 113258154016796) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 918833286070501428) (lf 44535388872717) (lf 44535388872717)) (node (lf 141304224653501) (lf 6789068428839538032652) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 954862087049461892) (lf 138547391594550) (lf 999895885439959078) (lf 954862087049461892)) (node (lf 97318457409704) (lf 837756400565698590) (lf 97318457409704) (lf 97318457409704)) (node (lf 101553901283135817486237712) (lf 1026933971449659446) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3309861) (lf 6124994650483552600078) (lf 3309861) (lf 3309861))) (node (node (lf 34636696870927) (lf 9060614234) (lf 1153040264211398712) (lf 34636696870927)) (node (lf 4094124061) (lf 9297996777246626889772) (lf 4094124061) (lf 4094124061)) (node (lf 23623114840) (lf 102263037886522) (lf 23623114840) (lf 23623114840)) (node (lf 3490133) (lf 120957017686036) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1220741) (lf 102258473926663) (lf 972865490777735194) (lf 1220741)) (node (lf 3825606697) (lf 98962086723612) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 927837186790375470) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 7516979286) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590043142) (lf 94567060602924) (lf 120958896832572) (lf 81605370723245044590043142)) (node (lf 8707709976289488437388) (lf 6443188252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 954862083894837300) (lf 121510062301325) (lf 121510062301325)) (node (lf 3252619) (lf 855771899526365196) (lf 3252619) (lf 3252619))) (node (node (lf 1677910037) (lf 102262098051079) (lf 6936804530807277813808) (lf 1677910037)) (node (lf 93089501971846011145191444) (lf 86868935573534) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 46734814781461) (lf 138546787336246) (lf 46734814781461) (lf 46734814781461)) (node (lf 3375413) (lf 891800696679612430) (lf 3375413) (lf 3375413))) (node (node (lf 105014032031895) (lf 125351842578439) (lf 999907981544439868) (lf 105014032031895)) (node (lf 68723570810909) (lf 954857684774584364) (lf 68723570810909) (lf 68723570810909)) (node (lf 129757943210180) (lf 954875278034370636) (lf 129757943210180) (lf 129757943210180)) (node (lf 3375457) (lf 1153022669609173012) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187975) (lf 125353251864604) (lf 990895282449776666) (lf 1187975)) (node (lf 3154468899) (lf 7516635164) (lf 3154468899) (lf 3154468899)) (node (lf 7047028807) (lf 95665028546606) (lf 7047028807) (lf 7047028807)) (node (lf 811091) (lf 8456552538) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 837768495663366196) (lf 972891879459455056) (lf 5435957261)) (node (lf 131403519221927) (lf 8456634396) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920481182758518798) (lf 98962892390452) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 3244301) (lf 990888684440387596) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 113258758062158) (lf 7674701315354766327856) (lf 1269787)) (node (lf 31339772698647) (lf 783720900007936044) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 918836585008037946) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 990888684574605326) (lf 3350935) (lf 3350935))) (node (node (lf 88521290481808) (lf 774706000279355420) (lf 1153035866567475262) (lf 88521290481808)) (node (lf 4228309023) (lf 94566456442924) (lf 4228309023) (lf 4228309023)) (node (lf 13282160193960348811304) (lf 112157703012428) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359083) (lf 1153049057888632852) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1006739467) (lf 783713205641134110) (lf 828752502127525924) (lf 1006739467)) (node (lf 26941055131685) (lf 112155958018076) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638143177) (lf 1026919677798301748) (lf 15638143177) (lf 15638143177)) (node (lf 17248887001) (lf 138546921832560) (lf 17248887001) (lf 17248887001))) (node (node (lf 10134659219) (lf 1135006070465789957) (lf 7231916400593078714404) (lf 10134659219)) (node (lf 1450033) (lf 810734800117071902) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 1026922976333217846) (lf 131406606491791) (lf 131406606491791)) (node (lf 3277079) (lf 999903580276637708) (lf 3277079) (lf 3277079))) (node (node (lf 837756402512576650) (lf 8926265430) (lf 122060556075056) (lf 837756402512576650)) (node (lf 94905178124558541550665770) (lf 94563771793452) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311240331416) (lf 954865384040333370) (lf 119311240331416) (lf 119311240331416)) (node (lf 3342663) (lf 999917874062229518) (lf 3342663) (lf 3342663))) (node (node (lf 88255274414894044227608580) (lf 94561624227868) (lf 999917877820325958) (lf 88255274414894044227608580)) (node (lf 4228358201) (lf 7822230230848925761582) (lf 4228358201) (lf 4228358201)) (node (lf 109412288176133264657432618) (lf 113257214591054) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3449251) (lf 6936768487716607623190) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 94567060045852) (lf 1153035863883120662) (lf 1204363)) (node (lf 783718705347707014) (lf 95663551791132) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926681115943860034904068) (lf 7822257252446690033710) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906676941) (lf 116555749523540) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835723) (lf 954857687928700972) (lf 140749300826160) (lf 112711552835723)) (node (lf 130304007577765) (lf 1026937269984591900) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386380) (lf 9298077846437966217268) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140754468831420) (lf 7010438364923710062604) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 47832446984211) (lf 927843786880041018) (lf 8560118003799113007142) (lf 47832446984211)) (node (lf 97318323159184) (lf 927828391100006430) (lf 97318323159184) (lf 97318323159184)) (node (lf 941365585509941392) (lf 116554675683382) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3309863) (lf 999881590177972238) (lf 3309863) (lf 3309863))) (node (node (lf 1288063580368977934) (lf 8926511194) (lf 1044957171689521208) (lf 1288063580368977934)) (node (lf 68723570860085) (lf 918828887755554860) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 102262098411578) (lf 843875) (lf 843875)) (node (lf 3490135) (lf 6789140490831622602772) (lf 3490135) (lf 3490135)))) (node (node (node (lf 122887) (lf 113254932381703) (lf 140748227035162) (lf 122887)) (node (lf 11879653543) (lf 98963563118620) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 954858784957300782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 8456552534) (lf 7449731119) (lf 7449731119))) (node (node (lf 113810124955787) (lf 95666437537838) (lf 972881983854805054) (lf 113810124955787)) (node (lf 26941189316623) (lf 8456454172) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 98962489655348) (lf 130305886822541) (lf 130305886822541)) (node (lf 3416479) (lf 120957017620492) (lf 3416479) (lf 3416479))) (node (node (lf 5972893717) (lf 102263507894330) (lf 1153022671488221232) (lf 5972893717)) (node (lf 103916265447589) (lf 86868935622686) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 138546787385398) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3408183) (lf 122056529264654) (lf 3408183) (lf 3408183))) (node (node (lf 122608365592731) (lf 7517028357) (lf 1153035866433257532) (lf 122608365592731)) (node (lf 139100906021037) (lf 954857685848326188) (lf 139100906021037) (lf 139100906021037)) (node (lf 129757741613220) (lf 112156226535500) (lf 129757741613220) (lf 129757741613220)) (node (lf 3490145) (lf 1153024868632461332) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187973) (lf 9060532252) (lf 7969849208440028119066) (lf 1187973)) (node (lf 3959775243) (lf 927843783054671900) (lf 3959775243) (lf 3959775243)) (node (lf 5973352521) (lf 95665028595758) (lf 5973352521) (lf 5973352521)) (node (lf 8389566565) (lf 125351842578528) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456911) (lf 927840488210939956) (lf 120960775880792) (lf 11879456911)) (node (lf 96218744414351) (lf 7822194193255813709854) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609573945543) (lf 98963563528244) (lf 122609573945543) (lf 122609573945543)) (node (lf 3211535) (lf 7231952416195958210572) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 113258624057422) (lf 1153025970023153712) (lf 32437539397651)) (node (lf 1515577) (lf 6862999537914772619308) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9298077849736501100602) (lf 1777753) (lf 1777753)) (node (lf 3473729) (lf 999900281875922958) (lf 3473729) (lf 3473729))) (node (node (lf 10805772432) (lf 918821190502694940) (lf 140752253861950) (lf 10805772432)) (node (lf 8523341855) (lf 94566456492076) (lf 8523341855) (lf 8523341855)) (node (lf 128108407095464) (lf 112158642585676) (lf 128108407095464) (lf 128108407095464)) (node (lf 3375473) (lf 828750302433181718) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597722763) (lf 86870478995486) (lf 122056797847588) (lf 9597722763)) (node (lf 26941055082509) (lf 112157031759900) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 7527109350565335220276) (lf 6107553867) (lf 6107553867)) (node (lf 140753059381432) (lf 140749300326448) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1220629) (lf 102263507337270) (lf 7231952429390097743908) (lf 1220629)) (node (lf 7583703087) (lf 810734802801426462) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 102263037575222) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 3195163) (lf 999907978323214348) (lf 3195163) (lf 3195163))) (node (node (lf 102264984453258) (lf 8926396502) (lf 990895284463042616) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 94565516623916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 102261427191866) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490125) (lf 720658413683654676) (lf 3490125) (lf 3490125))) (node (node (lf 99517413531813) (lf 954857684640038940) (lf 999917878491414608) (lf 99517413531813)) (node (lf 1441185969646010416) (lf 810743597954924590) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1958091) (lf 113258154213454) (lf 1958091) (lf 1958091)) (node (lf 3391869) (lf 999895884366217238) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286731) (lf 3539325) (lf 7010609507207108591638) (lf 286731)) (node (lf 8412526037914533249156) (lf 94564845453340) (lf 140752388227152) (lf 8412526037914533249156)) (node (lf 1597507) (lf 927837185984872494) (lf 1597507) (lf 1597507)) (node (lf 7584194661) (lf 116554675699796) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 86870479323166) (lf 936839992696242214) (lf 11476787339)) (node (lf 90673421184014633310388236) (lf 113255469662236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980291) (lf 837768493180338228) (lf 13758980291) (lf 13758980291)) (node (lf 2072701) (lf 17181687907) (lf 2072701) (lf 2072701))) (node (node (lf 83418980732527781374738436) (lf 6040240133) (lf 1153025969217847332) (lf 83418980732527781374738436)) (node (lf 62125695672337) (lf 86867861487646) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 1026932871938015286) (lf 62127843434573) (lf 62127843434573)) (node (lf 3490077) (lf 140752253452300) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 9060483162) (lf 999903583229427768) (lf 1279038238836817932)) (node (lf 104466222637210) (lf 7822257251347178405932) (lf 104466222637210) (lf 104466222637210)) (node (lf 16913244364) (lf 102261427224634) (lf 16913244364) (lf 16913244364)) (node (lf 3457359) (lf 1153006176934510612) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597603) (lf 98959536390149) (lf 140752387751958) (lf 1597603)) (node (lf 2751782949) (lf 95665967710236) (lf 2751782949) (lf 2751782949)) (node (lf 125907840344261) (lf 9297996778346138517550) (lf 125907840344261) (lf 125907840344261)) (node (lf 1135037413527748780) (lf 116556689096788) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828891447050372) (lf 1026915279751708677) (lf 120958628397112) (lf 918828891447050372)) (node (lf 130303739076749) (lf 6040502300) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 927840486801653812) (lf 121509793849541) (lf 121509793849541)) (node (lf 210015244730430) (lf 7674539165976971395084) (lf 210015244730430) (lf 210015244730430))) (node (node (lf 84023517546408279848181766) (lf 102261024309253) (lf 990896382766727206) (lf 84023517546408279848181766)) (node (lf 3691405347) (lf 954849990877544478) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 6443155510) (lf 5839167571) (lf 5839167571)) (node (lf 3457325) (lf 7010456380421731205134) (lf 3457325) (lf 3457325))) (node (node (lf 88521357582479) (lf 138547391594592) (lf 7674701321951836094524) (lf 88521357582479)) (node (lf 4094074909) (lf 918828889500385324) (lf 4094074909) (lf 4094074909)) (node (lf 107598678076773038304280644) (lf 1135009369135480890) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359067) (lf 7010555462912068419604) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 116557292929052) (lf 7674638252865355120666) (lf 1237127)) (node (lf 15637749925) (lf 113254932594716) (lf 15637749925) (lf 15637749925)) (node (lf 109964519030918) (lf 95664357425198) (lf 109964519030918) (lf 109964519030918)) (node (lf 13577312605488510992464) (lf 6845890650) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842263877932630150) (lf 1026916381478387758) (lf 120959433703492) (lf 7600842263877932630150)) (node (lf 91277957943850287122169870) (lf 8456503324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 98962489688116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3211529) (lf 6936714439023520940044) (lf 3211529) (lf 3211529))) (node (node (lf 14563877015) (lf 112159112298572) (lf 7969840213335401267248) (lf 14563877015)) (node (lf 103366442524836) (lf 6862972516317008347180) (lf 103366442524836) (lf 103366442524836)) (node (lf 120960776315076) (lf 138546787516470) (lf 120960776315076) (lf 120960776315076)) (node (lf 3309881) (lf 990883187016384526) (lf 3309881) (lf 3309881))) (node (node (lf 7010483411371519295630) (lf 8926511206) (lf 140752253845564) (lf 7010483411371519295630)) (node (lf 138551150149804) (lf 1026915279752052780) (lf 138551150149804) (lf 138551150149804)) (node (lf 1908841) (lf 112158642454604) (lf 1908841) (lf 1908841)) (node (lf 3457381) (lf 990899680093700116) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384593) (lf 138547391594524) (lf 1153035864151556122) (lf 1384593)) (node (lf 11745452195) (lf 1026922976333217820) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 95665968250926) (lf 14564270279) (lf 14564270279)) (node (lf 7852433461) (lf 8456634464) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879587985) (lf 98964972716084) (lf 17181671584) (lf 11879587985)) (node (lf 131404458745999) (lf 6862972508620426952734) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 1135006070600597556) (lf 131405666967695) (lf 131405666967695)) (node (lf 3195157) (lf 990895281510252556) (lf 3195157) (lf 3195157))) (node (node (lf 50029859659787) (lf 1026937272199315540) (lf 1153030368069730352) (lf 50029859659787)) (node (lf 3825639465) (lf 810742498443296812) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332377) (lf 927843785336537146) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195205) (lf 7969849201842958352398) (lf 3195205) (lf 3195205))) (node (node (lf 11476967587) (lf 1026907583170199580) (lf 8560226106682844512324) (lf 11476967587)) (node (lf 69823216672815) (lf 94565517017132) (lf 69823216672815) (lf 69823216672815)) (node (lf 909411) (lf 954876376740692046) (lf 909411) (lf 909411)) (node (lf 3506545) (lf 120957017702422) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 990896381692985366) (lf 1138821)) (node (lf 30239724199971) (lf 810743593928343580) (lf 17181688028) (lf 30239724199971)) (node (lf 13624729795) (lf 95663954509870) (lf 13624729795) (lf 13624729795)) (node (lf 8389501029) (lf 116556688965716) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 94566925910060) (lf 140748629737510) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 113256543404060) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 837768495193604148) (lf 1679437) (lf 1679437)) (node (lf 1711436586065690684) (lf 999877191997177868) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 117110136316053) (lf 125353251864630) (lf 6936768496512700645414) (lf 117110136316053)) (node (lf 97318524526761) (lf 837756398552432670) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192777) (lf 113255469662262) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178789) (lf 7010429358823966933006) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 7516930053) (lf 999913478834225208) (lf 1302559)) (node (lf 1548349) (lf 8412553061706957799468) (lf 1548349) (lf 1548349)) (node (lf 14966964382) (lf 102261427273786) (lf 14966964382) (lf 14966964382)) (node (lf 3342673) (lf 846764700808478740) (lf 3342673) (lf 3342673)))) (node (node (node (lf 303109) (lf 9060139036) (lf 846764701211131930) (lf 303109)) (node (lf 3288670245) (lf 927840484519739420) (lf 3288670245) (lf 3288670245)) (node (lf 8412670170696942895236) (lf 918829987938271278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584211023) (lf 8456454230) (lf 7584211023) (lf 7584211023))) (node (node (lf 81604190059559036492267526) (lf 94566926303276) (lf 855787294031331388) (lf 81604190059559036492267526)) (node (lf 8707655931444491223180) (lf 7516897308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 954862083089530932) (lf 130306155323589) (lf 130306155323589)) (node (lf 3162371) (lf 792721504743063564) (lf 3162371) (lf 3162371))) (node (node (lf 86871620378758) (lf 1026922978682372154) (lf 1153035864956862502) (lf 86871620378758)) (node (lf 33538930286613) (lf 86868935524382) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586627) (lf 6443188278) (lf 6107586627) (lf 6107586627)) (node (lf 3457327) (lf 828750301896310798) (lf 3457327) (lf 3457327))) (node (node (lf 122606352326799) (lf 125351171489797) (lf 1153025970828460092) (lf 122606352326799)) (node (lf 8389107741) (lf 927836087681400876) (lf 8389107741) (lf 8389107741)) (node (lf 130307766132901) (lf 954875276960628812) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490139) (lf 7010591491709087449108) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598033) (lf 6442680325) (lf 990893083426488346) (lf 598033)) (node (lf 1400875) (lf 6442893340) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 95663954804782) (lf 4899528773) (lf 4899528773)) (node (lf 13577312604388730732592) (lf 125351842578522) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288473615) (lf 1135002772535476270) (lf 120959567921222) (lf 3288473615)) (node (lf 97318524510351) (lf 138546787434524) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 1135006070466101300) (lf 44535523106831) (lf 44535523106831)) (node (lf 3326217) (lf 7010510422517748121612) (lf 3326217) (lf 3326217))) (node (node (lf 12416458905) (lf 112157702848519) (lf 1153024870511509552) (lf 12416458905)) (node (lf 31339772796951) (lf 783720899202629676) (lf 31339772796951) (lf 31339772796951)) (node (lf 120960574849172) (lf 7822338323837052616762) (lf 120960574849172) (lf 120960574849172)) (node (lf 3473723) (lf 7010555459613533536270) (lf 3473723) (lf 3473723))) (node (node (lf 8191210140627843072142) (lf 9060728944) (lf 999907981678657598) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 1026915279752085548) (lf 4228341791) (lf 4228341791)) (node (lf 62129454243881) (lf 112158642487372) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211625) (lf 1044956069761974292) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1646761) (lf 8455946247) (lf 140752387784730) (lf 1646761)) (node (lf 12550758539) (lf 102263037575196) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 98961818304564) (lf 15638012101) (lf 15638012101)) (node (lf 1908953) (lf 138546787516518) (lf 1908953) (lf 1908953))) (node (node (lf 1543675923) (lf 98962892029957) (lf 6789194542823244169252) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 7527082316872943042590) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491847) (lf 102260353220662) (lf 131406606491847) (lf 131406606491847)) (node (lf 3162391) (lf 7674701295563557027852) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 116557159055444) (lf 1153035865627951152) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 918828887084285996) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210304249880) (lf 954865382027067450) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3342661) (lf 1153030365788028942) (lf 3342661) (lf 3342661))) (node (node (lf 88253503491431971867082756) (lf 86869874556956) (lf 1153049061109858372) (lf 88253503491431971867082756)) (node (lf 12819316910) (lf 810743594062610478) (lf 12819316910) (lf 12819316910)) (node (lf 811083) (lf 113257214558286) (lf 811083) (lf 811083)) (node (lf 3424627) (lf 6936723451720333836310) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204359) (lf 86870478536732) (lf 999907978994302998) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 927837185984806940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 95665967775790) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389500973) (lf 116555749474388) (lf 8389500973) (lf 8389500973))) (node (node (lf 80999653353768227677749252) (lf 918828890909671468) (lf 936845490254381104) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 116554004594716) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386436) (lf 918833286473154612) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141304224522429) (lf 999880490532110348) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 954862087250813060) (lf 8926511158) (lf 8560081975002093977638) (lf 954862087250813060)) (node (lf 797232803100295312) (lf 7822338308443889827870) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858317001) (lf 113257214492726) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162407) (lf 6936651389728249266190) (lf 3162407) (lf 3162407))) (node (node (lf 34636696838159) (lf 138547391594586) (lf 122060556140600) (lf 34636696838159)) (node (lf 8389107771) (lf 837764097147093036) (lf 8389107771) (lf 8389107771)) (node (lf 23623114832) (lf 1026922977138868282) (lf 23623114832) (lf 23623114832)) (node (lf 3539285) (lf 122056529313812) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1351813) (lf 102263641554972) (lf 120957017735194) (lf 1351813)) (node (lf 7046832169) (lf 98962489376796) (lf 7046832169) (lf 7046832169)) (node (lf 47834058006599) (lf 9298086850338686091310) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927727) (lf 138546787385430) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723245044522893318) (lf 1135001673023848492) (lf 122058408460348) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 125351037190172) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 954862084565925940) (lf 130306155323533) (lf 130306155323533)) (node (lf 3260675) (lf 891800696545394700) (lf 3260675) (lf 3260675))) (node (node (lf 3825410071) (lf 102263641997370) (lf 7010591507102250238000) (lf 3825410071)) (node (lf 93091568025198314593337380) (lf 1134993975838244894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 8456454198) (lf 48933972254741) (lf 48933972254741)) (node (lf 3424565) (lf 936836692953399310) (lf 3424565) (lf 3424565))) (node (node (lf 122606218076311) (lf 1135032459349426276) (lf 1153030368875036732) (lf 122606218076311)) (node (lf 68723570745373) (lf 954857685043019820) (lf 68723570745373) (lf 68723570745373)) (node (lf 129757943210148) (lf 954875278705459276) (lf 129757943210148) (lf 129757943210148)) (node (lf 3408225) (lf 7010609506107596963860) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253511) (lf 125353386082332) (lf 999902481704517658) (lf 1253511)) (node (lf 3959808043) (lf 138546787041308) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 1135002771931217966) (lf 5436416069) (lf 5436416069)) (node (lf 811059) (lf 138546787516506) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 918833285130780677) (lf 120960239009872) (lf 5436219409)) (node (lf 105015240155279) (lf 138546921832476) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300615) (lf 98963563479092) (lf 114912858300615) (lf 114912858300615)) (node (lf 3260685) (lf 999895883695128588) (lf 3260685) (lf 3260685))) (node (node (lf 17044376608779) (lf 1026933973664432206) (lf 7969849220534656024624) (lf 17044376608779)) (node (lf 34638307581975) (lf 783720900679024684) (lf 34638307581975) (lf 34638307581975)) (node (lf 1540279456911474758) (lf 8412634134196832010298) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 3375425) (lf 999895883829346318) (lf 3375425) (lf 3375425))) (node (node (lf 10805821592) (lf 810734797835190300) (lf 990910678028714046) (lf 10805821592)) (node (lf 8523341879) (lf 1026915279752134700) (lf 8523341879) (lf 8523341879)) (node (lf 13282160193960214593576) (lf 1135019264605683788) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3391851) (lf 720660612841160726) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1812045835) (lf 810734803405406238) (lf 846766900637040676) (lf 1812045835)) (node (lf 26941055131661) (lf 112156226453532) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 98963563135028) (lf 1663051) (lf 1663051)) (node (lf 17248886969) (lf 846758100450377748) (lf 17248886969) (lf 17248886969))) (node (node (lf 10403094675) (lf 1135006071070359604) (lf 990888686051000356) (lf 10403094675)) (node (lf 26941189365801) (lf 810734800385507358) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125297862) (lf 102261426962486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3293463) (lf 8560145011103226118156) (lf 3293463) (lf 3293463))) (node (node (lf 86871821664394) (lf 9060483158) (lf 140752253747248) (lf 86871821664394)) (node (lf 94905178124558541550665754) (lf 94564040228908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547387064394) (lf 102260621885498) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3375437) (lf 122060555796494) (lf 3375437) (lf 3375437))) (node (node (lf 99517413499043) (lf 837764092583575580) (lf 122060556255302) (lf 99517413499043)) (node (lf 4228358193) (lf 810743596210094126) (lf 4228358193) (lf 4228358193)) (node (lf 1958125) (lf 113258154115150) (lf 1958125) (lf 1958125)) (node (lf 3187075) (lf 7010555464011580047382) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 95660598853637) (lf 999917874599100438) (lf 1335435)) (node (lf 92370185240710) (lf 95663954444316) (lf 92370185240710) (lf 92370185240710)) (node (lf 117111747289283) (lf 837765193974366254) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676909) (lf 1135023662652194900) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 94566926172204) (lf 846777895753318456) (lf 112711552868493)) (node (lf 103915728511117) (lf 116555078336540) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124496039062568972) (lf 918833288486420532) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140754468700348) (lf 7674521151578461880332) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 47832447049751) (lf 954865384510095418) (lf 1153022670817132582) (lf 47832447049751)) (node (lf 3691421747) (lf 954849988461625374) (lf 3691421747) (lf 3691421747)) (node (lf 941365585509941392) (lf 1026937269984591926) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326247) (lf 1153003977508569102) (lf 3326247) (lf 3326247))) (node (node (lf 88521357615255) (lf 8456454151) (lf 140752388030520) (lf 88521357615255)) (node (lf 33539064438813) (lf 918828888023990316) (lf 33539064438813) (lf 33539064438813)) (node (lf 811043) (lf 1135009369001082938) (lf 811043) (lf 811043)) (node (lf 3178841) (lf 7231862348601457147924) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 113258757996572) (lf 6494001596149522546714) (lf 188423)) (node (lf 12416524455) (lf 1135006070465789980) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 954858786031042606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040714415) (lf 138546787516502) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198697611) (lf 95666571755566) (lf 120959031050302) (lf 113811198697611)) (node (lf 34637904994319) (lf 125351037239324) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629901) (lf 98962892308532) (lf 130306960629901) (lf 130306960629901)) (node (lf 3514795) (lf 122056529248268) (lf 3514795) (lf 3514795))) (node (node (lf 5973155865) (lf 102263642112058) (lf 7010609521500759752752) (lf 5973155865)) (node (lf 103916265447573) (lf 1134993975838375966) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237829) (lf 8456503350) (lf 121510599237829) (lf 121510599237829)) (node (lf 3424567) (lf 140748226936846) (lf 3424567) (lf 3424567))) (node (node (lf 105014031999119) (lf 8926396518) (lf 990910677894496316) (lf 105014031999119)) (node (lf 139100905971885) (lf 954857686519414828) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273252903) (lf 112156629188684) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 7674701299961603538964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 7516422149) (lf 990896381961420826) (lf 1253509)) (node (lf 11745468587) (lf 954865381221548060) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 1135002771931267118) (lf 7047094345) (lf 7047094345)) (node (lf 8389566549) (lf 125352782102624) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026940559) (lf 954862085975212084) (lf 122060287508568) (lf 14026940559)) (node (lf 105015105904783) (lf 774706003366477854) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967751) (lf 1135006070466199604) (lf 131405666967751) (lf 131405666967751)) (node (lf 3244303) (lf 990893082486964236) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 113258758275150) (lf 7674728336952530599984) (lf 50029725442067)) (node (lf 3825655861) (lf 7527082324569524437036) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 918836587021303866) (lf 53332287348821) (lf 53332287348821)) (node (lf 3506497) (lf 7010609502809062080526) (lf 3506497) (lf 3506497))) (node (node (lf 1335331) (lf 927828389891653660) (lf 140752388079678) (lf 1335331)) (node (lf 34638576148527) (lf 1026915279886385196) (lf 34638576148527) (lf 34638576148527)) (node (lf 909421) (lf 1135019264605814860) (lf 909421) (lf 909421)) (node (lf 3408241) (lf 846764700942696470) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10403029131) (lf 86870479028254) (lf 140748495519780) (lf 10403029131)) (node (lf 33538393350157) (lf 112157702848540) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214667) (lf 7600896326860307644468) (lf 5302214667) (lf 5302214667)) (node (lf 1024123) (lf 120958896332860) (lf 1024123) (lf 1024123))) (node (node (lf 46731190542357) (lf 102263641554998) (lf 8560118002699601379364) (lf 46731190542357)) (node (lf 62125695688721) (lf 837756396002263070) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781650092566125265038) (lf 954875276826345526) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 3244315) (lf 7969930265536739541004) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 138547525812310) (lf 1153024871048380472) (lf 15944730714125)) (node (lf 105016045559963) (lf 1135001672419295276) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 102262098280506) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3539277) (lf 720660612706942996) (lf 3539277) (lf 3539277))) (node (node (lf 125905692598437) (lf 94563771711516) (lf 8560262142076933308496) (lf 125905692598437)) (node (lf 175926021685304) (lf 9297969756748374245422) (lf 175926021685304) (lf 175926021685304)) (node (lf 1958059) (lf 1135020364117442638) (lf 1958059) (lf 1958059)) (node (lf 3416479) (lf 1153018271696814102) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p35615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14843d452dd804a05da96dc3bd0c460ab296cc3050c914b5e2e485c2a5ab4ae440752d38a124752968c8030ef71f943bd52cf8ffa1ffc3ef52cda43a1f72965c62525194b2623d8681101a1af43d488090d861fec34486510aed4b1e31692c58d021a92961c3050c954b0630d85b6a57f030413483ed05dd4af613482eea5774a84404529f8d02094494f472d8e5a4ae63fa87caa56f094417d82c4a45748ac2fa52b588721712959c0e306354a7e1ed82f90d564a7c16252b182c61cc2957c6830aee194434652ad864a0dd2955c257064a0df2351c6810d454aa62bb849d254f1e9c4058776a54b095c17e82c4a5471e9c950c80b0ff51cbe3f2872ea53f1cbc3f288108d971f6c36544458816111294ec04905aa087286ac0370476079410350cd81ce0772050c033053e0282865d0cb219a114486a50cb88a61174865529b806a052c038529988d24a1294bc1e50692080a94ac1e504094a4e11e823b05594a46274840f881e110a947c4e9242d4a361318602a50b0124942528b81ee0442944c0f702960442943c06900ce0154942c21f004e111a941c46509ba148a940c04b08d201c2876d0ed0c8a436a93fc29f063949f61529274a4f749d405192798c4a0ab293bc37f02e949d601980a08e231fe4388526f809249ba938c23b24e149ce0a781daa4e301240f2821ea4df087c00980708ee31fdc3b846918d861fec348526d8cfe1d243a886c30d7e1fec3d785790af619442f18690a4d7098c15982ad071601fc07180a2a4d3186c34e52538d020fa4355524388e601c2918d2310d221fec36187490fd60dd42f8865aa46317842f2865b06ea488e3f787f50e99487e07a81149ce301942ba4e6f886a394e293855f0aad15462a88e529cd718fc2804e3b90161d226edd25b0b252f9e40587b48a431af4406451b8a3601a42904b3da3463b8c24a91a6959b42bc0d291ac8bab14142cb4551959a175459e8e7124621b0c3ab87fb0aa205540b18d9d1bb60e341348c6307b61ad45f38e2584c60e326edc68107920fb463186b517ce098c1c583bd24a51ad617c921e8aa339c456692310d861ed43ab87030aa21ad46ce474b8d021d2c3a886bd0d7e20343d789c18d4617ac2bd47318d020f8c71246b58d0226f44e0839507a2165c2ca8189031610041ff845d027a035411a80530d921ad4398878d1bb60c34712c63b04ae1aa492783789bb703543409241012a15ec23e85148aa339c456692310d861fec2a892231cdd15467388acd24621b0c3e087b50e06490c2ca855d1c760e3c1de83bb0d2e06240c58be719ba03f408180951c4a376c2a88413085239ac91dc59b0cca184c91d4e3b8d0238ec1e4923f101a1af43d485790af614a423d8e251bb6499e2c092658c421a82931c35f07fd4986081853aa4872b3491886c30e0649841c783bd0776062c5f38cdd012a490c92e8ddaa4c32b3434e869f0c464984933525d8c421a6a918c8090f4e1a0435386a3079217ac918857b02c6367292cc1cb05ae0722920c7a90d7a48e6406923787a248fa91ac6f30fe61b7a3b0c6810c721a8a360c81508021aee36087608bab39c491c92351cde063c56685d50d42498c93245d59ce217543d486bd101a48dc91f45d5959a39c491c92351cde063c34089bd1382496492092670d3a075c1ee86a710121b0c3ab87b507fe10042cb8595027e08d406b845d00a61b3435d87d10baa19a485c5241a46a39bc34083951b3a0eac5f3826307160554729857b0a5211ec9205259959a39c491c868124b20e546ce83ab24ba2f9a92dd21d0f6949665668e71031e1a040eb925b1b3a056492c525ba47239c41ee818f215e39c434083f304d2496a933cacd137e188431186931bb62f9c85d80951dd60384054526583ae42d2931c62324c30eac5f3525f823e066292ec26324b70e2c0aa92598af2394a92bc68f0bca0dd2924c421005148d6340923724461fec3619248a4471a049118be7246a1a3434786610cba197c302861519ba39ac7128ddb24ab0804928c4290b79492e330861707661a2a91cce71246e39c434092391b3a492c36187570ff64944929ce6f071e1a3434786610c2e33741dc8be6a4a30e3c1dd8cdd07fe0d7c6a2524b901248fc7385239871e48e47378acd0d02056492586c30ff61a3432986a706ee493e406924d8ffe1d2a925c6812493202435352398d0248e4923c74b0d7a4916406923ea48706240c58103012a490671285811bb548fe34086a6a47b0c841ba523b83da16aa91cd239071e0de41bb825306422f9c1df8cdca4730564566523787d2351291ac3af159948ce34087a70f521b0c35e87fb101a1a242ef86a2a4631a0435185eb0c7615ec631815504d20e323c5c6db0fee1e2a917c6810d4e203435e87a908f6186491786550aed38ee71d8384a45f1a0431d8251245b1a942fa880d24571ffc3eb52298d0614a42bb522785f218ec1ed83fd0d4a48963ab921d9016202271dc38702aa098c5f38683243a39bc91187fb0d861e9c71d8578a447185c34783b7159938ee2958e3aa43b0e1c0aa85fb0d0648742bd857908f614a46ed8e2524431604350521d84c62f9c1348c630f4e1b0c3ab82f9243a2b3490fc3ab0801487663183d31a89486e1d580951d6548661d581d9812a062a0ebc1d700ca076290bc40f08954856032806b0639) (ReplayFast.packedGroup 6 0x1f6c006476b8fb61daa38dc7db0e351c4e3ed87128daf1f6c36b46e18fb61b823b4c7db0ee51ace3f986b28ec71fcc3b447198fe61c62379c7f30de51ba63f986e88e731d8c39c47298ec61ca2386c7630e191c263b187088f3b1efc3ce47958f7e1e523bec7bf0ef91c2e3df870a8e0f1efc38345f58fca17d23e2c7e50fc51cde3fa87368f271fd43c9476f8fea1f123aac7550edd1ece3aa87d28f4b1d543d2478f8eaa1e3a3bac7550ee91d9e3d987d08e671ecc399471d8f661c7238ac7b30e291ac63fc86b08e2f1fe43b346fd8ff21bf2357c7f70d5d1b3e3fb87168cb71fc432d46cd8fd6196a029c6cf00a51b1e36680528d8b1b1c02946b78d8a014a006c6b700191ae635c800c8d671acc00646b18d6200323a9c7530ec6205496252d78c56167496b539d87ca05a41bb86590d020de42f985ed258a1ea640687ff0f5215f2985c68126150dd6342837486fb1a141be43778d0a0dda1bdc68506f51a2633f86888d1f19fc347457b8d0615ea2bbc6830aed15e634185788afb1a0c2be45a98b3616a22d5c59b0b55103e025840e89af012c26b4089808a022294ec23d2539028607180a0888b012c22252db84c64b6a95fc63f257d04c60238130a51f012c947529180964a4294ac23b25294a2601a9288a533090494c528b806a4a2a10ec0490439087e024821e8447012411144478096111a225c04b0895110e02584428893012c22452178096485a110c0490441081601b8204814f00cc05340a38066028a08ac0350229044e01a8112822300d408840c7808a031a90fc035243d04b6023812c825f011c09740c9808a0322061c0450185031602280c4814b00cc05240a9806602a2095c0470255045e01a8116840700dc1014209806e0822103c037040d10b601c842c885700e42154431807210c2217c039085d10ce01c8432a49719fc9254ecd8cfe4e7213dc27f04f63b32357c6af0019319602981050dce1b1a5f4cbe905fa0c145ac4be998ca0be45f453a5a21e44d41aa8ff4a747136428e53a18c66170a26bc4d7081d022604480c4a73f184c0f68284a73b1a0c3408e5aa73711e428284d2a7333db415e912aa72f05440ee53959ed6474426791cea72740dc7f381911e754e4600a801702ed1a4633f8690a663167431b9390a5430f8c95047fda6621ff29c8c2130b854a8631d87498cfe4a82361c6c30e914e3e32e860f0d1719fc345538d87ae0f4447e47278fca1c9a9c5c3d7111d4e268818fbd066245fa9c3c47d24514e1601a803706994e0e8158f8b02fe3aba9c0d22507fd4dfe12b933a8d1b19fc346523d84ae48f29bec2910c054dee7cd8ec302fe40f29bcc52b0af14a863458809a54220223c3c7e50f0d4dde759817f205d1a463488748a6eb201c35d83fca5e719fc979868aa6e7082c175472583da1c929b8c25307264cea392c6650b36184c17c8251074a16a414287c50fea1c929b7c31f06be0d62911d2230cb54d969b28052a6db38ec3ab52a7a54e125a3e5c7cb0fea1e123e3c7e50f8d1b263f986c900a54d469a88052a6b3014c9ac81eea6d71f143fa88008ddf1fdc37753698f9a1eb23f6c7ff0fda196a9b3c55512a91b9e3fc86e6a6cb1b4c363536381de048a9b0c35b101e1cfe3fa873ea6bf19943f7c7f50fde196a36dc7f70db54d761e883d719f51b4e3fc86d2931703a4038498993162624038535b80a607c49acc7110d8d1b2e07481dc8adf15bc02986cb0f454d5e19f83c2a6a34d44364535581ce4d4e0a781dca6a31fcc3c649bb937226ec038534f81be01c23d7d22507f91aae0a9807082f714ac2bc87af0f7e1d4440983790bda1aaa0bcc17b003a05e29a6c137027e15629a5d2290cbe178c344457f86f22f9c2bf53498816151a9a3c3af21694d1630b83ad0d1d2f9e3a987630f611a9e34283e10d4d1e9e5f387a68d531a0c1e886a8a687039c0ed479b8fea1e6a3c4c7bf0f114d063b187528f9b1f943e652ad8d0a0f84956533f85f20b1a404c80925894cf671d87faa6771a141e592aca67314ac2bb533781d61494037831ca66b06940eb53338c1a4b0a998c7ff0f6d1e064058780a56b167495a532f8c661a8a996c4390b8127063de89c0a6571724324532985f21002993c48509814c9623780708df71fdc37d53238d96014a3a3c7b30e8d4c8629585588d871b0c39047d9a55e1a8a2fac7d90be94c7e33f86a68d7b1af43fe52af8d06202440686c30d7a1fec3d492af0bc61a3a98ec0c109f94c6e21484c0a6331ef435152f9a5f21e6a98bc80b0f4d270634189c0a62b17ac35153138d2e43aa988c069261f01b40ea530d8f6e165a985c6390d514c2620093078ffa1ffc3ac47bd8cfe202440686c30d7a1fec3d493068d7f1afc3de53078af615e42f186510d1104c607c8130a60b18b435153038f4e1b0c980c7b50b2d4bfe2c3920ea5fb157c2ac52ed87b648ba18cc61725da1a8a18ac31900ce0c5297dc61525e9086e10d82f28d4b18ec34083e70d494be63fa880ea5ef12342458028a5eb1a0434492f3a5764bc634086330d4917162ce85c4a5df121496552eda5761a3a3eac6c30faa17d23ebc5f5058a1f5c3ff872aa5d71afc3d752e98c2a4b9e34092e10d124b963fd92e38d8620243b052e188fa18e434086510d4614842bb44898ffe1ea2243c489090e00a296fc6a30a43)) (q (ReplayFast.packedGroup 6 0xc6c03581dcaa3b03849cb551b88aa1b22a8cc0eb0a464a5e037831a84b3182433083a90d15095622f8645058a0b2412a825901a24a5aa8bc7c50eb9545631186a0aa27129425b8602aa2308c4017803f026e4c8aa87c13d01de1554092550d89c2031aa85c5b1085d54260778106aa0f08ec10e550581ee044aa81c4e10885540627080df0a3d53fe078817f020d53f626e8442a9f701fc05154f9811605daa7bc07501620264a7ac6d30db953ce3698098a9e301d405954ef8a82044aa76c07d01b20312a75d21d258948b6342922d29d3195ca73d2c529cb493c1ba54e3848a0812a70c31f29bf0d7c19b532580724c92a6ec5b10865536e1f780c107e153661ca8a40a9af177c96254d5819e425aa69c079016153460688f2ca99f1164230845d23cd533636387670bad532e29585271c354fc633093f0a53f118c94f54c983c207baa63c391074a0e9c4fb54c581ba0c4a8cad1d9232a0fe48b954c3a75e4b12a60c2690715502e1c5940b070d52fe30b868ea97b083c94b47978e121e5aa5dc14d022d52e61318388a96f4aec34754b587aa047c0ce84cf0ab552ce04a818ca9630bd417654afa5761a32a56c55f020652ae293853aa953038405440c981b60322a53c105294b1b9c37854a380fe05da799c1911e6552861dd869d0bf60e2aa4fc667293b0d7c18f949b82060ce2a4cc3d52901525e2828dc2a92b0cc47585493876e4f2632f93c8a8b71844a2d549186420e441bb548f872a0eac5c9548d80ca0c6aa45c47b093d5226081853ca90f063c2c6547fa64651faa42c63b18b91c0e98b8702a907335c72e81ed17b1520608f835aa8ff1e8c2b547b98f721652a3ec623077a1a72a3dc6150d1d0d6e1af831f06b551e60bc9030a8ef359c2828d5aa8eb188c34e547383da19942d4547187d248faa37c31f0fdd51b62f9837ca8d70faca335469873a1fc2a33c63b2589519632f868ca8c7097c158546184be0bbaa2fc25f0c0551762948578a8b710542d5545984020d32a2bc3a924c55156861837f2079514e1d790baa8a31a2495d923ea85f0e8c0b1942ea89f17bc2bb544d8c76318a0bdc16302f54f9e33093e6a897185c1db8284a89305040955447840216daa22c2130589510e96a9330a557117c9a847bd8f7a48fa31ec63d255551061378388a87f08042de543d876a50ee330868ca8731b343fd54378d921b7a97ec52725f950d630082b0a86714ac2948e0ca8630c941bb542fa4da0ddaa16c147025d50ae07084c4a85350a4671839b1b4550a61da83a31915509e39c865aa84b08fc11054238b8e16daa10c06903b5507e1d7868ea83b0194292541ba16e4304a069038a8331b9c36254178402505630f85bca8270eec35054118726094c1bc540f8c7e180a92dc55f247e496c2ca540d86fe0fc2a05c26907e54d469a88514a8134baca03c813247d501640686bd0d11500e307865d0d1150061318384a7ff020493a53fd83ee0ab291ec52924794fee30b83ad0d1548ce91985770bc617ac34492bb0d454c5633387eea47b197c91e92330aee203498a52f9a5f215629fcd21d262a15da9fbc1d721854fd69758578a7e74aec34553f182060ed429e868b0f2a20129f7d0db21a6133c79f53ed82960dc29f5c5371fa54fa62448576a7cf0ed434553e58cbe4ee29f1c4170eaa014a9f0c61b0d354f7e87090d30aaa3faa213c61d084e16d29eec7ed10194f6e13482f2a6c7186c2da52a9882a4d8a6a2c08501852c2e5858d451a5235249978d33101a122495453d9a42a4f5e1248370a7ab0bbc1788267043d4f4e11686c8a7a3052c08853cf84d20e1299cc61126714d8e9b1927ea79b08041a353cb901a122493f53c98c2e1a2a9dec15b277948f624486bd24794f1e20a855f0a4e198c29c53c58d621b729e1c12527831bbc35b531b8c3a4c6a954d2a90fc94efe04280c4a77b4e9c2bc53bb8abe16529dcc6150d114ede30e84290b694ed69518688a767188434e53b18c42160434d53af90261afc2cb53ad8a564eae23d8576a753160421753a7a62e4e8e3da85948413090c10453a1849617729bcc47d0aed4d8e29c87930f554d2e07c812aa68b11ec2bd5339882a169a964c25706f91e163c292b78f36155a955c2510be94aa60ad8a5489f317f427c529f8816111a94bc6af0d6d49fe23d92288aff1a142bf527b8d064aa218cc67f0631495e33f925682f71a140bd523d8cfe4d2a913c037252d202e019927a8fff1a0491347f98c764a7a3fbc60925911fd625193a28fe716749d047f18d0a48f23f5c03f26c51f9634093788fc71a0c99c47db8cfe4d123e9c14506e11f4631892b68437099c10d47c387be4aaa3dfc0e324fd0de634283788b4f166c2d34105805a04122e0c59d0b8107c601781f083e700bc0f941ef805e07ba20cc0310831105e0188416883700c420d409b8056026a04bc02b012d02660158098824b00fc0924123807e048a094c03f0251049e01f8126824300fc0904109805a0422057c03d015d02ce01e80b2816300f405840b7807a02da05ac03d0169085e0208216842b010410a441d806210720fac02f03e908660208218820f00b4083443d808610f221fc043087d10ee021843a8883010c22045c38b3a170a391c7ff0e451c163ff87048ef31ffc3bc47738ffe1f0a366c80b0d991cee405873a801b) (q (ReplayFast.packedGroup 6 0x49d2b1ac03301c201c2b19c4db09ce180ab18c391079a1fc2a75c3d129d558be1eb835f2c5b1ebc96244f3877e5452275c4eb09e6180ab15c2cf05b6180ab14c44d00d21d9427f848f0145589e2aa8122851b03c4198810485070a0c2f2828cac4b009c103408989da0222a77c14d29dd588e27884429ce301a473841f3844e07840f9562189e24efaa52d4a5020d587e23184f10889490e0759242ac3b0b4c10e801f018d586e01884592645586603c80ae8f930ab415980e301451dce2d487730f91585e1c88a5aac2b011402a82f30635584e09a961181de0482b07d3230dd6041ab06c0d900fa030ab05c03700660acab04c077012d54be036952ea7534ea42165607828203d4089560582920772b01c14901c20772b00c4b501454d660f09358abff037416b831aabfb01f406355fb81ee0452afcc0cd2645571e0a095c6abef0fbc0e355f58ed61bd2af9c0a3003a0442af8c0b909f957be0b195ed8a5615e2af5c829105601c2af4ca690b92299aaf3c46b01ca12c429255e5901a49341bb4cf387a233caaf1c3bd07e1578625a80e50a4933ce1eb8cf2abbf056c6c155dd80da01ac2ee55db80ce0772aecc5412975575e3d8934106ed575623e857aaba711ccae8c0eb0a453dbe1e5937126da100278fc03f1ede3c7aae7c5f70bf60bbaae6c56b0ed21e8aae5d0d52b76570630f85b49edf01047a580431ede572c10f80232b8204b2ae5c0431ede01bc03595c9888e009409655c781ea0442ae2c40b085d570e3b587a2ab8301b40359284ab7f08fc10f55bd81ea050409655bb83ca080aadcc0e324e956de160910eab6b09b41c255b382920442ad8c5bd048e16d2ad7c625056556b60a6928aab57038c07584c4a85703a4a1555a9808e01140e855a781ce4e5aad2c52b0af9568e1d4938eab43153425d854aab3f0eec34e52338a5648ca9f9d3f30d4528865108a22a65b1674996559d86be42b2acdc68925464de2accc7c525b1565e35e8258ab234fec96792d89443288451345d184661742abac11f1fd105160a2812eaaa3075c86c4a219442287a910c5030b8e191a510c62d0d46203435e9551144a122440887c50e4e1dec5109221142a1434305864b05ea0c144f8862304c60ac404895750939488631686a310221c9c3e2880d09121af4aa88a25144218849108a192b22157c50d4a21871e0ef41dd89f1141e0c1430692d90c96171c28185090a1a285c50a8621090a2884142828d0be602442638581143a48a450c53eb80fe0e228f6d1ed27d6482aacac3d72589564e2e4862b25b1564640986bf0b2a287aac7d2c50bda0dd2ac6c30505094b6630692d8944307ac0f685b7144153863ea8720a84f538418f9426ab171f1c3d646d18da2287aac4c62d07a248b2ac3c3d104a6539aac2c4390ec220443c384d08da31b445135583a6f2560697588050d1d55f62c390e6aaf74db41fe4723860a0ff2368c6d10ca228749d592eb10261c8aabac47b14395566316860b0a1a191aa1fc3d11043094c1ba46d18da22034391d30514451b4650a84890da22864aba8a1c8da3122450a86510cbe198c3338a251442283c3108a1d0da215dca1f85b50bc617ac4f88a230b8e556435146d1942a198c51084210cbe28943108667141e1c8c92684890ca619442bb85790be6178c2f5848302aa55f425d86d124d252841c7957a8da3055450a865f144a18843338a0f0cc6288441088250d2e1a8c51188110f8a56044f883050c96192428885c70b6e07ac0fd8285050e0e4c04c8a130da20e2c37d826f005203b40b7818f2815560610085b7056a55fe2e382f50c9155f632986a1071e0eecabdca1307a20dd2abac6bd249a1944abe8a252aea1884350838f2762194cabd8a1307a20dd412989f1077e283c3328a210cd24edaabed551144555ee3288a230c5a1a8c408880d0f8a1224aba93ab142a188435083bd077627c4507860d060a19943248a212af3171c9db557787ae2842abac5770b0211ec50a52558c4a4952ab9c3e924bd55c62e392c52ab30c14aac8810aadf0d0c2a4556d87ba55ae36092c4aad30d341a3814b0225559e304941eaacb080430f82acaac71dcc3ef555788e6148aaa8c6090d1e0ebcaab95508fef18b43fb86a2aac31ca43f444c18c3a130426485b501ca176c2ec8070aabf0e8c347555d84c60e2aaadc5c90b4d55663e28648aaaf0e3c1d68a1113e20f5c131838b02aa1ef450e55558cc20e743455553a59a1a8aaa8c3971425553e214854eaa9b0e5c34754478c3e511a730c5511cc1552e03e80d924ea028ca7680c32a93121431f952a8dc71dd437144cb8a6e03bc08444c38bee17f426244bf899617e426144ab897e12ac301554784da0e2aaa2c44f0812041ca948416aa87052408955418056035435b553f8b5a12bc216553d8046007c0be5325829e036c992553b88e6149237cc7750df113fe29b8409082d13e627c84feaa73010c01f9016aa6f1b1c399830ca6b70f6c1e683d319f91746020802f03c24d6c10b86cf0e1e1adc2e881f08db3105c3aa86d8aa6b03ac292553381ca148aa46c06b2919002e090800b042954c62348448aa5f01a40ee552d8bee17f4263552b8c4a517aa94c7550dd9549e074852300da0772a92ce3b2a471d5c1ff52138c8a484a9adc02f0b9a17249ad552180de019c291551f81ce) (ReplayFast.packedGroup 6 0x1bb601286ed22864c9623384468ddb03e48218093229a1d548a2845f02a21d947d2802d2cfe03b400b8011004a010c376914108da4a04b1a80711da2032c03b951b0f4b583c36a85330132123c21546ed808603e4821845f005a59fc3768ed102fe01dc06a93652cd51bb607c904302a200b4b3f801d01c21bb40ea963f031e3d34068951b0dbe534a3b2cfa5027a04ec8a3867322691d5623896828ddb1334267914b1e9a070406240939f4a005c3768093027a1d5233dc143029e4e92049c6ed1f4a009404985330cf6451c29b9141229211bc25d842a8cf7005c33d40938dda005c0498755a28e19ee3b296a281271e948a086ed2d56024c7d2967f01da19ecb2095e7228919ee33d80930aba1d5437647a59f4a19ec04980ed020e157437586ed2d5659fcb0d8755ad2e032c7d290f1003a44d41a283311462568405146ed9f4a5ab4768875501263e9407680170022009408395030196013c06a80cd212645147a684732d0601c48a38143264a3fd437687a52d35540e7688755012603b47d296ab2cfe0094b07844d2a06114cb5255039f4a024c76887552a06123cb5580ed2cfe583c2268025228e543c8a0842b0a7e4522a87c44d08ae5a82a81d6ab01da041c37586d70132002403b807520863d3407c8ff52d4e03b4b3f960f089a041c01680252c8255148a29325aa06450a3aad6ab012619ec8788fa5005a59fc0768017004a14cc3379147027a14dc8a0914908de10ac24784ad228a035422e93230d8a1bac369810501320cc403a91351e9a4c9484940ff895a10aa049c67b21e23e9404980ff0206424ca878ed102fe410c8a480f91fea5a9c3aa803f0a6600b4b3f8023004a14dcb399141095a10bc8a285a101aa1174362871103e659d2a87c01d002e03840518765228e14dc8a084bb22911d9623a969c8127424c7d2876525023fd433d90f101265954b5380e9228a032c09a803f005a59fc076845d26461bac08483312d2e44d2049cfa50cf61d949408ff52a1e3b448a48135007e43c4016967f01da008c0328151029e451c89a833102121bac3898093299259d2aa2c4532be9024eb3f80932646586c22e9141228a0ad6256852485570aac2fd82b4aa1f04d4878967f01da007400b80232c6a038493a814f101609cc89a825f06620424375871329925a52940c01701f2410c0bf90931da2050cb1a476580d21134234847308ea11bc8a19145228e450409e87551fea1d94849475588ea451c09e846f228211a48a1840908e64514226806901da00742aa96290ee21bbcb339627099a133c3aa4765805a59fc00e80f9208605fc768963f01463d3424795448cf73e94016967f003a005c33d8ff501f2410ca87909302865ab4940876502fe3b448a4963501c258fc05184b52d1a11a47a6848f228a45048a1954581a25942940c0250a66542cb5491408ecb3e9433d8ff52d5a5aac84981432a1e59fc076801d002e00443b2960f2282032c038928108e6450c8a2954501aa123cb3b56ad827a5a9ab55c023008259d2b54c5372d4f19bc8a3550f804a1134a8796a5888e450ab50d14521265a0e0a880e92ca959f627085228cf719ec8a184692cf700942234765804616c4b3d82068cf73e9409a803f005a59fc0768023004a543c33d9147015a4504237950b0b6259342998207065604242a595a10dd612b4768932301aa4512056c555026a00fc016967f01da007401184090a6e57d4265832b040e168420d87650e2e1dc437780ad0d8957d62aa803f2cfe03b400e86e50dd61dc43779323015b10ecb1380cb099a02b43aac18f2cf919eea8787550232008c10f867b2749543e229844f228e5a0c8a047559f4a04d401f802d2cfe543c8a384752d06450420496a100a61d54afa85a1083614cc2ba81512d4719d485d55f5804657d410356a1802e0044065807102a2424aafacfa52a1e57d48a35683804616c410395f58cf60d22a87c13501da008c012950f0de21b9cafa91412a1616c4299820706560422afad50f0de21b9c09a95f5099616841958206ac5304d401f967f003a11cc237914522825504b148ed0acff59fcb419134ad3f48d409055f58a6e1024a8795f508355a760a89634ad3715542b55699803a49d2b3fc225004619c4b3f56978cee453ab4ac21d221d5a4e0bf9668ad2311a4223568f84065704103568d82fe3b44070968b8976028ab43d6871da15a2600b801108d6262ab43c48f2d0b03840515683844a008c1159674ad03038493a567fa29a08b4b3a567d818a3d32b3dc671069159e624784952cef028c7685675843e443ab39c5330a6e10ac8a056718816118c215566f89621472b36c46d0ae959ae06a8495013159a603b8098accf114421d5665849a01c2b31c1512cc3036c0ed56118e8e1bdaa52c135294a58429a5c19f2695597e03a80cd0161597622d86c4acb703e4096565980fa03640514887910e2214038565781ee53baa8dc0432a355956008801700e1594e007801500e158e60db9638881b10342165651808610249f1564f867e4a22041c0810106180ab26c5b10859542e237950aac970b0405755bb847656eab24c4cf0161591e0c89645857a02bab21c19129a5583e016960eac8300b409e845d2c1d58fe0d3954aac7b299c51c839d159135160dc8d44ac7701d424a809aac73051c9a5563781b2)))) (q (q (ReplayFast.packedGroup 6 0x1dce30385c90ee65b22b65c3b304a20bec9259555a73e1ca44035469aaaa4cf4a3456c98b924cc2410c32107322082b63c60928095a7e3048748aca3113cb285043826e410ab0ac0592c2949ee23d927aaaf70e44abd568388a65a7ab23c4612d0558463049610abeb1824afa42f183220bc2ac2c0792c8d51260d881d681eb03d4a2454e98c725612954c5e729d1489e33192a8847708ec91356b9864a5ae2b46c1392d19262e023898a851b04ec146400381a2000ab13c1392c4d58ee068963aac3b0374b0e54f7819a53da27fc45309fd132e09c84caad47038cb5156c588d2110a103c247040d54fe239953eac7f11a4b1f554587765512b61c10d0a995936237964cad83090410f54c9844e5322b10c1bb2c414cb631a932ca9fb1194a7e54f1819a53c2a6ac0d129a9534606b94d08fd704d43f547c38d0a1f0a3dfc2490f7d284e5108a12ac6f01f4b1b56bf8292541278fc03d1e3d571623195c4abfb0364afe44d788ca135a222c46308894a5601b9294ad7b18fc06082f2ad770f843a992acad73094c1f08374ad6f0e4417e957aad6b0ea417e937504b15016a0292c4ad670804a0b84bb2b5d5ac60aa838aaaf70f34abd9630ad5f38ec1ba56ad82c615eab55c3bf0d395aa65f3837aad4f148496256a58bbe1794a7346ab84921aaab51c24305360c72b50c24304055a7e09c84090aaa106cae1d5c30ad55a6e22e80d70d6d5a5e07280a8ad2b119426e8448ad1b15540798124ad1700fc09c86c8ad1316d4102568780de01a418e41f1845a16940f081f0ad0b18fc27d54dd88de5372103c5b1040d5a0e11c967f827e1b22b3dc0e323e91e2e3c58512acf30194291476b8da61daab3bc0e5096a53eab3ac07f29f649d4965817c856b053415a8112ace717dc2ff82acacd303a49cb40a581ca0292921c24b24855926046808b0c0559060748524ac7f137c221550381ca540ab14c0270409541e0f295069317050c4c5561b88f2125ab08c30527f65806967864aabeb0bf432455e7a7ce0c7ca1c42f1ac8603ccb4f42e985e217fc17455db8c620b1aaadc61b0d4155161c2951b8bf61a82a84c80d249a50c2a52c6072ab54efe6ed9304a74b036c9df5281a8e255cc3858812a4a303848fac07f24e945363049554a28f099404751459eea47f426791f4a28703bca525135826a5422052c4b10149410e1b5961102411dae03a876a800300048494ff58c3a4942000c0010fa701acaed476b819a02623b2c2950c051d560f082148ddb544c051441d8062115c99140018002424a15ac0170022053423880708127119c038400380f25922000c001002e00940a48003228a024cb2a96351da20ad422896a4856b03dc82180f51fea036c7a6819100ee00ac065803f2cfe59ec8a196490dbe45243648139228e150473840ad899a110a049c0692c0a0002001c001029203d47fa80ed002e0044011875501d25a248a38071228204e4226847308ca45348a18555081207540c796270dea1da415a4001acfe03b400e801700223e940168093229a1d94376914708c202b407c9043274a424c0a18001228a03a4b4480712282119429b914300865944b07848f02fe59da000c0ad2126050c37691471f4a000429b91410006010c01e91431e9a118c06d9654800700747d280ad01f2410c84986ed228e000429b914122925a349d28093229a11843b2802d2cfe009436286d3000601a407096731da2123cb3440039f4a03b400e80ad01f2410c84986ed228e000429b914122925a343b28093229a1184b3f93a5005a4c8c375810506561b1436980232d163b4403b809704e6080c87883310fa644d2000d093274a02b407c904301264534376914708c21d947d2802d2cfe03b400e802300024a040bf80691da24524b42963f2d16123c7a69141007a4c8c36286eb0e2e10740844001815a424c0a193a501264534376914708c21d947d2967f01da007400b80112c1e041c021803d0002000c37591431e9a1b5c3b580db00e2118c8a0966b2d0e105a9d2c0cb015a005c00893a500da546a15ac2b5087d546e05680cb2296424ca87c1ab03a94e96038814321251e8e27881af29d915b699187a30ad91dc63ba8052856b16fcb3a40ad9fea00fc049914d0dda451c23087651f4a00b4b3f8023274a450c2aa9093015a450415a80cb01c2036c074951b0d6e3b447a691450dbe1dc426794f108820adc2df9694815b1bb48a38093229a11843b28fa5005a102405695f521e2132c1958331226a19ee0a78370856b19ec8a2846b056a4522a81c4b1014519ee049914d0dda451c3b28fa5003a540c33d8ed12d16452233dc093229a1bb48a3803f08c21d94b3f80ed004655043778125043e19eaa81c03f08c259fc00e91492d163b44a819540a74b3fd400e967b00d211942319145228259e48a5950f274a424aa87c6ed228e3e9429b803f012645342308765005a59fc01193230d8a1bac38b84cb083b107419585a10b4a081c87855038dde1faca10c18f03a94e9606a80d11da23d340d7954a8ddb1bb4849536581ca5802376c765012645347d2802d2cfe005c00881510eaa451422f86ed1fea00fc9b2914322964e94a10963500e23b4406580db2a823d3436d84cf2c864cd4821542182a250829d2c18f034a06bc8218f4d01a201e4267951b0dbe02c29b2c0252649) (ReplayFast.packedGroup 6 0x16762ce8e628bc3535c2f085e728095a7e316969eb04f524c0ad97fa8d1318243445825869a03dcab454398b3650e4a01582382063f32b33c047008a071a3b8c7712ccd608612996bab03f14a42938e2a8e6b040c3668734a89f20043fd87ef262e513a3a9c75306f96076357969ab0370ba412093d48a3b11cc28e56c78c5a5b1ac0cc25f2ac9605e1928d2eb02b1a9cbef880f0bce1fbac09c3bb070a17ecacf47358e6a0ce2c08c2410441535e33f87ed0fde203440094d6b01f18ecc06d2df0fc9602eb24817cafbf1a0c351880f2fbe2032ba5c39f04a61834ba554e787c618ec12b94e6b01305641f295e5abca4b12c03c2fb0c9160163f787ab0aed600e060863f263a600630082eea56f4adc40757ff8bfe0ac2a6bd4d70d115ff63fd958fa43a38ecac753b5a76a4e1abfdd2a328b9587611e961c818b036c06257f982b25da2bfbd4eb0e41511612882f928895fae18297eaafeb487439057f38dc202babf8c3db28cd4f2e9e5923eafc75f8cbf847d78b3a18dc10987d6afe32f6c1d78a02afdf4b7c93f57edaf6a2f64bf5c2f918b95fa61d783951b255f9e0709352990f5f0464357e5a3161a5c8c257bfaf7e33641d38ac4afc70eb41d58ac48b8b084c2e257e1a49e5d92befc7ef2fbb1224a27465b8d02196abedd6a52da5195e342924d0cad5f66a0487e4afaf0ebc3464faba8062afa3ffc3a50ffd3e967d68fa50d2e3eaabeac52126f15f4e3a697d28cb74aa432d87ef26825f4e407958ea55317c495457d18d2e40babe7c3db184552be31d83db075e52bc96257cda38646cc29b8fbcaf97185c1d68748af9301d4066809aaf8f0f44be2c3cd18c15f0e11e8312a52f01a494b57c187220e5451b57bf875e0ea451b578daf1a0e3232bc6570fd95ef62939230af77121426257b988d610cabdbc1632f555ed618282fd16a1529e0778135294d5ece9e08122af63485486657af830a3a8a39dc73b0ead5eb61de9400af574e9ca2e57a9ae921ca43d857a7872a0e4c50157a582a2076abd1c2f52f2d517e311945ea3f70bf4b9251b9a3721a5c8fd57a18d2e44fabcfc7c50f755e7630d85bcaf370bf4318864aaf3300e401b85bcaf2f0f54201579587aa0ffa913c529244d1ce639c8806af27094417c9748af23020c053578f82b2062a918c3970cfe0f2c1929230af1b098c1e3574bae960deabc5d33b1a6d195e2f8865706e95e260b4815915795e1e17a82aeaf0b187426244198b4a1062bc1cd3707a63162bc0c45f0d915dfe0bf8ebcaefb040c47d549da93a245abbdc5c7082616d2289c45f0a255de613483ed07115dde020803d05911c6e0f58284842b085438d86f4aeeb0bf4200577380de087237ec6fd02dd5dc65e982f918a94c1e1e987d184261f42391d3fb260e1c8abb7c3f9217d5db630e85b4820b03c408254a7a94e048229ec02d006214f22dcc61d0b711c8e1d68722a673141cb0d4641882a198c2cd847b0c161f1c3bd85f52672190424b576b82c65da61e6825706f15d9e30987c70e4e5d9c1448413012212fabb3c6130b4d07661ca81d8aecb0f2ca185763804e1084b7e57618be60de2b6bc62f2dad5d7e0b19732aebb0074089575b8346074abacd1492e4e3b9ab6bc5070c8d53661c894d89663058c598472d87225b5a2e1c2c50e5a170ababc7150d7110ae236842aaeab17e430082b29edf0c147b75753860a1002a92d52528615d4601b803305551246248864aae9f0e541c98a0aae9b121426354f3a9e61b12ba5c6570be95d2604a861905115d1e1e98400ae8b01ac0328312ae8711e424f57419f4e41140bf8ed2ae7f07dc159573d830a42d2b9dc14b2a095ce613183b907155cde1dc9400897b09a41c444a9895212f4301573581225c12b94c663082a5ca4b99c5292e6311ec2be572fa9ea53c2b96c08301455cae3e4807f05655ca6ac585aaae4f038c054551baa360e2ab92c6310c915c1eb7e970708554b7601092dc8eb312243ac572387da4f3ab90d02b03063abab89c15b206d1e3e029878f0a252d6eb898b5b17d55c7e63483d31a955c7611f821cae3703948fa5719a52a0bac179971784865bfaab1c6070b92564cab19472ae2b092c18e5713860a0be4633571185625964174570f85625964a30570d808e01140e7570b81d60c72b84c3d31a592d6e17e8b5aae0f5bf4037846f040616dab82c60d05115c0e34185290fd95c0617996ff81ba0c72924c61d0b6a16dc0fd9248adfb16f4ad88202a63b18fc98e56fb87ae4b1ab7cc26907da0e32b7bc3dd247d5bd61ee92c4a7d31a8c29593e910195bce03f80a6ade34b643ea87dca9c75bc407b834d29c60d22b78d569040a01ac122811306911d061ac82c50e5e1d029fec26127f95bbe2e38648addb02e427c4141828a04bc0a08348add7487471d96e9a58a17b499d56e78c1e19742d455f58c6257d2b72c62509915b8eb679546adc335cc55081631c2d5b561c886072daa1b0c41056df8c5a0e94182962eadbb0e9417c96db84a24e7ab6cc3a7074a27f2b6bc35f079645ea99ec39704ae4e3c99e933aadab07b4129958cada70e5c34587fb1c760f4499d85ed0e915abe3fd85ed2d5d4cae17e932aada318dc2e495f4ad9f007c0118176ad9b18ec17e956aa9c30bec12894e105114fae00f82610f913b1e04a83b11d8d0206053808127d5)) (q (ReplayFast.packedGroup 6 0xfcac8ace5f0b92399ac77c14f06e2019c9a947cf829663ba2ebc7cf0bad644e124970ab2231a5c356590f837a0e2a939c1ad24e56436b299274b217090410e590988a2583a189c06100ba0c4ac83c14303a54dd69ba938e9bfb18ac3178dfc866f0c841ce8336b20701a4c815905847a0c7223ac4750bb9640e03385dcb20311c4291577daefa21b29a7c471269d63fe30492e6b1fb41ec84c827d1d7963ee83f8ec304fa4272c7cc3db05fa4572ab1ccb91c4e2f0471495631c455e36bc68386b1ef573c15758f5860a4262c79c2f9060a232ac78d0bf0d2e42bac77c33f06e163b69018f77099e47dac75d20723f2133c7bd58e980aa016c29258e7a65e29a2c72c4890d7a4eac32893b8b1c719ac9d858e180ae016c2ba58df8cd61a6ac6ec47929d1636e40686bd280563662e48a68b1af43a42df90d0aa2f0bf4a8b979aad9b0e9cb6658d5876a62d2c69d3ad1b124c146c5533f84a24cfac68c3d726dd633e1d6861707b652dca3353eb8c3e07e49f552fb92d6197c97d58cd92be257401452fb929a4bec4df57d787ae4bc239cc66129361ce4beb58cb8aaa409a049c04b01256326406843da49a0b261e8882080a710f402942c3859217b416154e58c76539239ac6830a52199c39a546d874e3e3a1bec52b308651b41be880d0bda4b12c63d2f125aa1fcac62c2f505d1630e329868ab183149c32d53158a524c52bb0c3d10a560e540b1857d30865d82c5fc7fb0d1d1a46348837a89434d04403868e893312842f18498b17b197cbeb545ba7ca4daca2d54738f8e51cac5dc65d2da562e61e894e58e924b1432994e4b16f0f8496358b58c121a2ab74c8130ea25ba2c59d507043a08fc1a358b1848e0812c20c26d071960beadc8ef88e0711ec38157e586be5f923ebc25105f21f5a90cd317243a15ec2f592c48e0715ec3819218ae77487498b852b30821a8a95ac6352569508e34a94230c915ad6afd838aa8b30f4cb5a53cd87725ce4a2c93cd24aa5ceab57c6590ca20e5c1e896a5305e5abc34558af839602140e75857b0ae29bc1d78da6b15b00dc01a834aabe31464af858aba1321a5c84958a98a1a182cbcd5517aa2e100293cc263077249e29acc04126b11b362a986cc8c7b19642be42758b3618f20f1c22f04ea078c0f753b58c1e4ed2c53d1650b4a43ea9d2c1a12749629635d9794b1470f9cb6358a187ae0f6c604589f8516034c142589d8b2e035c06a8288a7f34c5c9fc589ba70e14843b0463d8c2618f2c4cc3dd07ae2762582c3dd07ae2c12c4bc3eb07ce2762accd599102152f6316863b187d083610694bcb12b0f5c91f54ab82aa5172956c55f295509e62f982788a73149c2af85388e271c4c3a252238d020c9491192acad4f181c20a96a727c94a9e303841508f649fc28692a6b11b172499656a7a5a24ce2b32c5c930b9562e95197d6aadb5a9c3f24d5988fa356293dc8030f8a57d2930c06d00d6177433e427984f2127a6d0d27f2b16516a6cec0e70639363e3168305075655b26c3c15b207135f632e93fa9ae311ccb324a6994d2363a6acc63927d133de31693e89723186404a927a94d336746c38a691afa4eb49758813172129a65348d9d243a2e469828da094d329a46ac8d710eae2e42644c3db2d992e462c09267071e36846ce8b91191233dc6d09267071e62341ff4cf786be33da5c8c4f317220c14c4684009b3f199c9304d719afa35c42af93a294d3367c6d08a69075e361c3ec862d1b39624e2848596b1230c7c33387ecb11f0bf41289704b11b0f5c67b588b871e499aa04d4090af513de27b84fb018216329acc22726b1002e37987190015622603a80aeb10f0a7cb3d5885853256eac41c0dd063562068b98fad0a6e4592c3fc3bd2a2950660a4928a827b04f40789418b0fb1bac084587bae4e52a484c587981c60c72c3bc2692e460e2cc3ad64902ed61ce05396f304de0e2ac38c01d0e030194088400d801a1c040b7586f84d2503ac36c52b26f15b9eb73936b280555be7fa84292add4e761ca8393141948c6295923087cb0f949ce586b87565e4a20cc45b08315d8e30e9762ae9f0e5cba75585819e5612a2dc66328b551ce309947284ab18c412a55e78cc2579ac34c39b073e2daac33c503098d61960f48222b0c712243f158618c365e62735c0c11cd5617e31785090c8d61763158646b0b7104c2e39362b0b3493412b8374b0af0e541cb8ad6b0ab0e541c88a30b0a70e541c88a34b07b0e54c1e5851872a0e4451f584f881610b2a36d24d091251b232ac65527555dee284864aaeaf1434305864a8eeb18b432341f3805e5d5c0f9443d8eea10f2abfc6472ef6126aab2d4472afe5592a36d46d0af9081e0f282068f9f1c443e7584d84160ba2c25c1f727d5605619286850a526052c24c159165d611e2868596afab5f54985570f84be5c3ab55c6232d5560ee31f983aa96318fc060820b2961611631f9460a73b491c9ce5843a68220543a892eb0a564b14c20c5eb0af960fe30082eca8335064084583d82c650c2c1dc0c105d960e65e98163141160de0b19730b067094cc1957db864a0f84bed583584be0bb2c19c62d2d7560c6147829d0c05167e0c18ec2864f167c19386ccb05f5a943a445e18a521782c16c63f28bd60ae12882fb050d586e209961ab053058c62754d782c62cb2a02c69106e9) (q (ReplayFast.packedGroup 6 0x26ccb6f890e8c4f17ec2fb868704e61384299801100ba00dc01c8061063a189c2dd85c7128e4bec4df83c926e61fca4a3c62d25b1241626c8522913f00dc01c941489c3017c02e806100c6251c4b68905113e61844bc898909c225242958011134f537c9d54905802200dc48789051fea269a44fc96d128e227cab889b2acfb0bd495f5571802200dc7fa897d129a26fc319892d9ede264244fc037007255c444f89b7282a22da44fc0110c12227c45496fb101a1af412c88ed10c655344965571802255c4b7d95a3901a566e35e87daaae318343168037007226dc2dd83d72ae1227e008862d007200dc7fa85bd0c3e227c44b8f6f1145560e01b8039136616f430f88b08027004c01c85fb04d25bf4496496d928e004401b80391206259c4b585bb0b7a171c30f889d0c5a4b6496696fa928f560c4a3896ca78712249d54947928e00444829403122a13844d3c901121211ec9f4862d1225251e00893c312ea500c4d384e1128e261423d852b0aee537e975881331294f0eacd88130d7e00e401a854d0aba16526bec65d277125b6481959b1206560c407880d0e6e49344b6889d2b4659f448f496da78635f44b653c3a6e24f0c0f6831f0cca0e94a6f55a39166218c4b695a311bd59f60088033006e4dc444e825f12d618b430398bb12da118c31183bf071e0abc46f95d785ea58baacdd8950021560eac180110ff64874c4a55838ff648740089539a60a244a9e1c8df27864e12a80c7fb243a5bec48753c391be0eec48f535f926622cc4585231843e0ba27b7c47b27d13bde01f93c29ddb3bb42d28ef689c30174019803900c63dba008c4e1133a0174019803900c6245c9af8953002227447b7c5810c423dba008c4e1006e3fd44dc89810a561a0c008805d00c2197430794392b3648c418f8963127a23ec431831d257d4d7e270899d007200d44c089ab275a15342ae93a6a4bf166c9af488587aa497a008c58d00be01740ea8981110a004402f812b2aea245a981d30327595316284949da60661b297ac6050c1e1824bcc89b2a45314acac150c58c121a3a812c1911fd1405683a8333213d400e1cb98509e6740c47998fe09ffb197cbde4ff1abae15e2391cf952efe40da270c96f09c21c8cbbe8fed1172118c1de800f13393e1e0ee8f94801f24f443680350022003c0b1817d1f061a5c7c34fed92de5df4c3089b911f6017c02e8035006e07b40ee8f888e4721b4270896f13a223ec1da946510021cdc333949c89c325bc27086ad00be0174019803900c661844dc81dd0e4618849c286971edf132425f84850a453a861c98f6e8e4727344d5805d0072018c4a98525082a143486244e1922e25bc27089d12d5622e44ce8723127a271e1dd93848e4714a49b8875125d615e40b1886c89c325bc32f84e11372500c3fd93171c76245c1959789270a0d741c7899d0cbe4e1ca2e922924fe258c0aa85f312a618fc99d893d139a09a4977838d11720f2439149b5925a618449c494f921e618448a48b3877a118a431c3b927091f5623b982c8a3f01d406694f53111138601b803930c227444e689c72f3216ec315861f0b8e564445c44af8b361f54390939e88d3182497a446384be188cb0540bb808200f4a9c8ff11e3a02ec80184e11d425404231861d252a11a47f690250a3e3ff413e88b3115661942d2901b095e405228fc0dd2f85118e01e8f1d2a72118c80d80df0a3d118e231902530ca218a231c4632a0213847509003017600f478e80411fe209042d685af202a3fb424a889904fa53147fe4863aa02138475088b3129e02544314463aa02138475080411fe254e494a84691fda4094c3289b5129e1694231984f202954062708ea1017601047f895390c4a187c23490252a021194231901b30ca253aa80c0bb0c3e189401e8f1d2a72613c80a967d2a02406ab3ed53900823fc405d861f08d2409431284e11d42619424a894e89c3400c05d803d1e3a01047f895392bfa138480d97730c4a0a9c30f8fed08d24094c32967d136911a612084690bb95dce01e96371e39118e23284632036125480a50039fd200f478e80db00823fc4170901105a63ff41fc9353200559f62d29015081f118cc2742dd81be59f205dc03d1e3a01047f895392ee601a4c4182dd05ca02ec2078602b1075dcc033804104423fc2c32d8830c8a3ff2bb9d53900823fc4ca5803d1e3a5dccc3284eaaee7031c010801f2ee6110aca5c03d1e3a01047f8953905ba0b942758603242e54e2ca4c1712df159f6232967cb10701047f8803d1e3a0b4c11e98828a3f1194270851eabf300ac01e95f8b28f0f741e78c28b28b48f4531594385264ffaca0c32506f964fe204843a842b0854090592781ba649ac9ec0f12c1d64ee1829704b2730d4c8a1529b849a4a6ac9bc4532cfd4bce307865d25e564d602b81dca697050c9a559338d2e161aa7ad4f5012d22fe1ab88beaebb5d7493a5931896a5a5ac97c1490d9564b65e280951b7d59860d39660b2571b4cb0459298346075ac83c0e9320d649e16b8d448e275a2c36f41ef86d61c4c0f74c6581de3192c92c29f0629648e1529636b2430f5c60146c18d824bc2c8fc3d507962c52a1bd4372c315e26c5688fa96635e2459889eeb23b06b40ed591bb2360ed41cd8da6b2372b5c1ce8a6eae8b5d14866591980da01bc1b8591782e6) (ReplayFast.packedGroup 6 0x500c3478661071e1d2440887c50ede3fd49c288ec8edf004401b80391186252446c85bb282e171cc0388968e934c1423445e18bc211a431693050a1a182400880370072204440687c50d7a191c3258d7d0d1e171c17a838f0b765d4446382fb11511786234862d12ea3dbc4c245a78a1a4812234c011119618ec234892d12f911a62f085a708d200dc4b5894d11e622c47fa86251366183c3a4801111960f9c48947498cc20044465863b28d21d24499838f04c6582a39cc25729c917862d3801100ba01844a688b1063611a44b580371fea26cc32e92f50022232c01982ab24f20e3c95089328b4f11a40088035006e17844b588cb129a3fd44d9834d071e62b417c83db0b4d17862348011006e25ac465894d11e609447fa83a924960be4aaa89b288d311a448944e184266342234c46909c2239c1d4835f063e1ce442544e187ae197c008805f00ba018403185e1063e22eca5795ea88d3004432f8035006e0d341c7868d0ff64874bf888ca88c70c7c92f4101a60a4aec344401390221f143ba401189c2004401c80130202505c431846308d224544e489b712725bec2cd8663064a1dba234c0130202218c27080110cbe4bd423489332da6244a234c10100260044431938d04be1384234882d8ff61ebe90e92c68b4f0d749ba44698cbe00cc01b98b527ca0e3c1cb95af1235118e0808013077e118a080c1010026138400884690cc6197c4a785350b4e26d44e389c9315a0d7431345a7802614d4008894f07ae6084b75862d0fba25b44d94535871e4e12234c0110202004cc56835d270a0e3c23485350c4e169c4e4462787ae0c143d796fa8ba300dc01c861d0b79169e00998ad06ba4e141c784690a6a271c00883d70ba24aa42d345d189c20044492852907fe4fe43ab45a7802213841299821244618b429489908a6b004c2708011122a271c47e882d121214a40b192410af111a623483ad002224241eb969f132111a6270923d00210ce601f856c8203004c2708011111e0f5c08088b70cbe4e141c7969f1161040600989c71122223c451832509c26184454866300220f5c294865b072a206a009c4e10022004c2cd866308d20404446888f063e228cb81880d2df622c2080c25f1066189c23480130022017c019803700c20dc443088d31022203c40688150f8e1f1439b873f0d76040448a86231166118c15788fd071e0bd41e8840082034934008805f00ba018403183d7020223dc45995eb11aa60f447341018022181c31684e10cc6166c34082b7006600dc01c831f06be6344c4883390a6a040487e85a71dba174419980d32c5d0ce63038035006e00e47ce8fb1067216941c7885b05ea5d42430c4e1006a23cc4e4891306be118c430869702063ed2469c0110c5a5bec48a88b311fa0f44962483389c2004c331801128061fec90e88332df654e2419c4e1002223cc48983d7063e17844c8462788d2189c0088833111a22c412c87fb243a5bec44748338026189c307846909c2198c0088033006e00e412f88d3106623741d48625097e1a2c15784c90a06200c17a84850f8a23ac316864a91d713843318991276a2572469c01309c200d401c84151f8e234c479810310c1234e270862727ca1fec90e80350072004c20a8fc728b6004402f80612df60dc44698331231923760088833129a09643fd921d2df6240242dc62d0c9120ce2708663006600e444688d90c4a132424288e7276a23723b7c80d2e06265a313c0130b42138402f805d006a018403185dd0c4e23c442d81031f0d189e2348011006600dc313888d11ee097c31188b308c60abc46a838f05ea0f4436046278c4e1dbc1c883a710651dbe313801109c2004c331803511d6272449c86070b920f44190865b2fa61dbc2d385351f9d23ae008863308d2004c02f8033006e01841b888eb0b9222c4489825f0c46575c15748eb806a3f3c270810323320d7c416462788d2004c02f806106e60dc447588b326be189c44748eb93922454313c5c906be4662234c469074a004c0f6862709c2198c2cd80110d02017c01a8037007201841b8891306be509c7ce853521f9189e139805d006e0184182831d21f643c4c8890f688d309cc009805f00ba00cc01b806108d223dc18e88f3060a189c46c862111d622bc0ee98fa91d70174019803900c612fc264890522e922be02f805d00c2018c34b95eb03ba0eac849462791e6138402e803900c6123c20a88eb0a4a14348af4469802623cc270866327f61fec90e80112df6234a009c4e1002200dc01c801311da61842dd889f11ee23cc2e3888d0cbe18b4ac84013802200cc01b801308d222a44d9825f0c5a189c4db84630c460e3c15782f52c5e243a313c0112a020962234c4e10cce0044c30889f2b0622bc45b938b08d1004e0088627002661844e496df1229004e31389b7002225e43ef924d05921224139801312ae2524270805f00ba00d401981dd10aa040c04a8e9092af18844ab49798c4e09cc008805f00ba0184031896d136e25e44c489bf0026255c9758813265e26c24abc05f00c6018402e898909c214a49c3857712ae11dca0749bf802213843339815121d268e92093aa92f318143108949002226cc31683050c9614344d1496d802200dc01c98610b7627242e389468c4f00dc01c924b10061f343e2896d0b7a1874313496d8022))))) (q (q (q (ReplayFast.packedGroup 6 0x184c40188010ff61f1c39387371c7648ec142989f05160cdc19d837b08b608d40bf813b32790d36010802502f90c4e86183f921590a3606f950c84d7116420b412396722c1c1f08b0e817f04e4091408f84d602fc04740638a1a141c6b2406187760d3202fd1772e4e3c1a02ec75126824bac403857d0073178c3474037b07a2f9cb98403582fe0a32008c031092a115c9f1400f806a003c2348011006e00e4468893d072e0f3402e88b905f216e44dc85bb139a171c31888432b221f7c329985880bb11a4189805f00ba00e40308063282e26ec2dcc00f006a11a449e801111a24cf448b4035801e0c4c234801100be017401a803700c2018c1a698ad071e0ee41ae88d11172185c17c868912a617444dd865d0b721a2a344c313006a00dc1a6846910da003c1dc88b9002223441c7986b0e4e200ca3d45e190061a3a2dcc8070d761012007c00f08d2274229cd27b04b114d630084c4895f0becb6d431388d2273400789d100222344189825910061f14afa86092f3626ac2e38469139a003c00888d105fa0174030831b006e00e428686ad12a6629c2dc89b88927065c7ed431388d223ea140d14f1db20a0487d40338d36188c1e0400f88d2003c02f805d006a00cc01b886d03ba0c4c2498f891d5606143a49076862711a4436805f00ba0774007801111a222e418982f9075662aa249c46909261dbc47d449388d2017c02e81dd0022234401a803700c2273418d82fd25b63e2c49e83312d6d09d634b90a6801f11a400888d1001e25bc9d8899d12a626049d687ad0e4e09d447d96ab138e22e449e886d273a5e4a13ac469001e25bc4ce93b112a626049d687b126821eb439398611372004446896312dba24f4a3e88b8801f11a44ce846930c226e400888d1006600e424989530c421a741c7827512c612144e684c50c0e140c00789c726b6545a007c4690926254c310869d0a665df47f688b928fa003a13ac68308d261844dc801111a24e1c23e87ad0f6209d49a088b92d5651f447d96311279124e23489ab08f661844dc84930fc62602249c4150cc611a43d587930a722602234c01100ba018418d85350c760f6c25782fd08d25d441c7956a88d3124c1b98535095e0bf41ed801100ba018418d884b30c218ec234803700720fbc87991510bc21f7434488a910ce253a344c6070b4a47ea2f0c4930a6a18eca7544938a6a12bc17e83db00220174030831b109618ec23480370072124c4e3876f136a22441f788fd21e6454435285a52b31124e29a84af05fa004402e80610636212c31d803709265d4496d838f0bc220a2249c4930a6a12bc17e863b111a1a24b17888e8d130e9c40d449380ba018402f806309260eac1d295ea892712bc306853504a20bf4008805d00c20c6c425863b0d0200cc01b80390d1243c48a78ed1228239e439281ed0b4a5bc423b849311b2188445784c88e4b212c257986108d223b4b6f894e8d1314d425782fd00220174030831b109661842348035006620a434489b50e4a2152414c535095e0bf4008805d00c20c6c42580350066235441487258e4a3eb476c98f902fe0dfc825472580be017434b81dd21311a26257853505fa004402e80610636212c01b80390e4a07b434498a6895f004402e80610636212cc3085350c761a040198037007226cc4448933138e4b6c47988b1074a0944309872503da63ccc538ec521ea43c425786970d2a124c23b84c91299222629a863b111223ccb189341102a1aa44c84889909614d431d876f1162244c433c3933041218e30383db0c764cac96692f09097212c008805d006e0184431831b0d5a43ea431c46913920bf429a484b88d2272429a82fd0d5a11a44e485350022017401a80370072018418d83db1f5a218c47b884b06660cc445b83fd113e1d744db87c50c0e629c42d48638066004402e806106363b6401a8fad0a6a11a44e498f9006e0fbc1a6837f10ce21860bf904a90971ab423489c90a6a18ec340801100ba00cc01c806104e6094430681ed062e26dc8b28ed91cfa210c2e887df12a2124c9154843806e00e4bcc85bb0c0a5bba419c32129cd1786b1788fc8a6b178429a801108d2233c465862d0ede222442183bb1065210e9c285e0906722f4c1088c08edf004402e8061077e0c6cba845e18022178446547498d2e41ea2f0c011117611a44679861118e017401b80610636178444481ed074a0c1487d90f10d131a5c87b45e180220174030831b08d2233c3168033006e188c96d9751055e23041c7824f2d7622f22dcc037007216e2234c76f0bc21a24430846900221d2446088bd07c25b1a3a4c7490edf178434488610ede20cc4258843111d218632f865d0ba2259a425c469106618b41ed97ca9087628c234483388d21a243b785e10c5a004446288bd1112197c1eb97ca8edf004402e8033006e0184312826306360aba344c83307b61a242f084690ede218c9c298ad071e0d74421865f1206189c44e4843ad3e11a23b7c76f0cc25b1c234483388d2004446185e1118a4f943fd921d2df622f2344c5e108d200443a488c3118a23049f287fb243a1a223a4c5e108d21d2448f88fd0cbe628a3a4c4690c120f8c39c83a30bc2210c3a484688edf178423488df0e93197cb63473987c61ce2344d8b7117917862f087fb243a1d222f0c5e108d2182431680370d12) (ReplayFast.packedGroup 6 0xdd2749d3f90f2139eebb08a049ae30ebc50247fd8b2e1ff43474b57aa1262da404c80931792676c8c95210a4601941b84081870e05541c2824f279e39ecb9b926701023b4c4ce8b571792245c5e9499d8d0218b49828811133a2e7cc068b9c93a305c41c345c58c6e17124e6c0f702ed27266a48d0b0a1a34fa3dcc7930f7112463168253060a0f441c994eb12f248b43ee8490938f0f5c1cb832511725a943fd954c920711ec48149c58cce0c84c6049c3875a094cc5c49bf87563b9a4dec06d28390936123824d069526ee305850d30b9186630c92c293731854ac093ac936f0c8492f49b587a24b149279490936718cc316944c867b0cf410149b181ca0a5404186ec935f00fcb468453278126ae06d9620933b182c3e284910be9265e1eb93813129179e2f585e730091b66b3584950db1264618282f9186126369fa940693171a3c10ac5df0fb1002e91286b4800f187c2db40058452002c36f80af000a001c10a4989835603d24c2c1b1268526061ca937e92fb0f8ca33497b84860d1a2f7d40725d61a0429485770bd617bc962989110191e9e3d3857692f3094c31683052fee5c1237ec6fd0db925d60b1839512df5f4481b496d879a0e5c4b1496ba46a597a4b4c40126da1fc24b3d3ad02c65aa24b1c60905fa4c24347495d890a56ac06e929f09f5256e1ea840092af0becb92495381d6574c213852292a3044401182029297187430192cb04de5d8c014491b805600bc018802d1f423a4c25d8f9e92231824a5b930491df178c2bb47298c1a1ca2464c24506e122b61cb83d1258a203492686bd0d1a194c92b485987ae5f5224dc02b006211e4305850709351e5e99692d50ec11dfe08f92f924a5184607183168a7b60fcb4244a186ba19f2145c98d10b212841ca8a69071e0a2c4e1802b005a0eac1d388ad11de188cb9c81550efe26bc308926712d2198c29e8797030d1846250838f072a29a41d588ad074e23bc14589c30c461dfc4d7973707925ce40aa80310056252c308948b0eee48644e2477f84024f3448d45e18cb20dea29ec5290a7912864e2802b005a2444c4a880d0e0a0632145c4a1115a21641db86170516256c4bd92291319128642c85e1129600ac01683af094206344d78709100e5194a1e88c912d11786145895b0c2a1dfc3bd88030bc1253e30f826307725ce410093cd2e551286307938f26d61282464d25511dd1dfe01580312e8517864a7868e85170a2c4de44a1805e00c432e85aa85170a2c4a584a113190a2e2f08a69051626322f0c77f100617844a888c92a924fec45649518efe20444e286a51221253e1d788588bc31214304865d0cc226bc477861d279a61bc45688c90bc25584394477f890a1f143bf865d135e18742f0986f11911dfe39387c7090a1824018802f0b5626bc30e986f11921ca445693cd11de271442c83b512220f9cb4f4729805600bcc1545e18c62182432f866112d223bc9db93cd0b8e601c45644a1851629a4304802b005e00c423d849f0eee1dfc3bd93170e52200c34793b9071e1944330857d11de0554b9c838b115a093c134828705f62322145c9bd0c121784250828a8bc30e8c42c428b937a1824015802f129e23244a888ad04a60a2c39385e092a326f4304802b006255244a5847b0d1e4b4424f494fa6fe24424a6c3a9072e31f24a4c0f3032605ba49ec0f7037605d249cc221044601bc01384428f0b10e431a847d0a561e14268400f801e4d3a049c00f012524ce0079248925b003c4c546ab801e1aaa492c00f2485130600784c0923f003c97b4487801e121a48dc00f24d500a6007802880e3003c03849178c7655b248aced522d212548b04913b16219f2487ceeb04fa440a120c221284a090433e47ed8b36199418f87ec921304dc090451580ea033436a86df0f1a026c05982fb0a2924161ed96cc92070f5ca0448cf8c62233a480c683262923f6021993691f700bc9ac42798bca09e20f9c04103e5232e32e88ca8c57181c31545b98a0e16e247bc60f317523ce1eb991e91e3036c93948ed8286543a475c3e12dd1239e33098d491bf1214af848dd872a5fe23aac6112e511236227993e811f12340474227844e1d5246cc0cd311102ee01f80ba91ab0e7cba948d38d0a5d2a468c25f2e21233e30694e08cff19fcaf341f383c207ca465c67f2871231e341944e8c5718ac99548c581c259d2461c667293523061ca978e917b1834ac646418d06190245dd76f213122e61eb96ea916f00c4b2848b380925852458c3cb307922be305933891530d0cc4243b3876e0ecc520443b875e10ea451c3bd2ab5227e33394ac913b1ab48754897871e3222448c5f70bf213ea447c0951d7122369f0867526c522262aa914490db405c267901a83b7015c02a81da90cf012c02290d91e7a133c8684855829a15042ba484b89ea13b430147e786960f1a3c4c7890fcd210e06f8522905314acbea4769801e35c221dc3a9075a27ca004c6e10ed202c4004843a88371024227841a903700ac06686b68f97150c0a6966c8ee305442ba476fad2e028c15180828acf010c2b3855f0ee11d262e087cb09a11c96007921524851a26060863f07da4f6a309d3af258d174622b845f23c116e623c862f09a111a615f82bd224d105e7aa8f4705763da21ccc60d04a20bec14243378732094c19081ed0cca)) (q (ReplayFast.packedGroup 6 0x5c2a87cd0ff21f1174622885d09e2b00fc78a5097a12e428c1fd90b0a4f313f4799c4f90916111a790cf3324f23c840cb8fd69f333e647c94fd986a23f6297dd163265541d6117823520e9458e06b92faa1ff08dc117823526ea43fa8afd16322bd43e687c9375844a572c855516388ae117c8b150f9846208e487c4f999f1619147cc481b90361b6ca784f15808200f478a4dd39ba637429acc03f26b14dae024823d00e13aaea4a8eaaa02b4054197833120ed2506286850912814d7e2fd826704be5a229acc03d1e25423609d81351fb94206840908ca69f1bac36b9692a2db032c744804500e1457e8b6845b22bd4d0e1aa836a9ea3033406a8f50a67b090c12483449d134cf406a80d11d114cf675c80cd1e6d4b0e96186dea673011406c8070a6575354a688f508c9f090c124834a8c9b193c2ef864c969f0c1417e8b4ea62b0bf45a452d5a1760fec8564fb3a5aa3eca97dc0cf1e6d4be6258964c9e3300f478c52f7a9ea597a97ac0ef0249222e18282fd11154b561fc8fbe9e1b0aec15f8f0c826306d409852d385a20fba018c03127c54b4606d81dca23b362c1e58d368db3115c20486d88dc7133c00186e30919445e06a86b70d921b6c36a965f0a0a026281ac1b501e93aee75d81832069443675f9039030642da795c041007a3caa855d0ab221a08dc114911ca21b42ac886822d227542ae1158239046a445a840c22d04724202846d08d045642aa965d0a90456422a961c2392f011be625989bc88831554b1386f908814676a208028a27344e48c7864523394aa6294898ca543024424c43e79a760f9c62e529d901a056c2448578a52b531c515839313e53a460c081831d2149ee9bb8f8ea4f33ccc0ca81931e25001615e8004a04b40e48128f3ca4e704d47c5526b9ce24e5a92bc1ad019147ae9028f07092a47aa487cf59099e459a140c231046a43ea13dc28104f6243a430c8611db11b0e129839326e21b0c45e524987e2430a20fc41f0051490e3f0985ea47711ac2925235825a071a916c52b118d48ae1d082530c2e630c1ba4edd86163b72911c30516954786c4a87ed1019474e5cd855f1739466630587c50ef6125cc2d8646a31b199ca444769829e03a43b451898c3e180a8c0d45d25464f228b4c69720794586a2186a48fbf03dca5146558d06143423d864b0fbe122432a922a801f0114007515184860a6418e41e783ce080a8a2c46b2cdd1476075851c88df079494e804908de16c494a9831090e10324c5c3af27f21fec4c5514187a2496a87ed2412ec143debcf859692d30f341c88968a1eb53a43228796a1e74d341ff42718046007413850f18abe4efa27bc63f09ed0df60b1837c9f3b18fc7ce507182c60dec5f387e4a0cf058c7f8501782c62c427f6c58b23a13f3e5378b918a1a2e424b3cad51cb2259c7204fcd838e072c7e3c0c10b153b2e0bf8f9082d305a44f294d7161d05a60b495df14c905a60ac816915693a5e74b8ee106623b2a7dacf0520d605fc7e64fb1ab5207440e580db00e13e8670b8bb73066346a469c0950c1a094c23d975f02c6190e3d687b10ef61c9c9a0849d2e92190c4694dd38b92374a7cfc31f2fbd3e7606093d49eab46ccbdc91bc9d8f08247634b918a562e427a3d3b30b053b260c28f969cf717e42fb8045009614026b8ceb5215e06147c84be58a1a14145484be3958629e42838a8a97c30f9c509406380c651dc6c8406380c635542848d4c95b32b645c5815b13ed2f7e82590670c8a41c25ebc0c12b9d2f3e3168f6e978f00c4017802b1d912eee5dd97c51b292eeebe783e307c2303a5d8c16330192e8e0b1898c971f594cb2a817c96a701bc03585748bc3493424481632d5a15e42f985e095c70eeca8d4a05874e58ba4cec5e30ca215da040cbd701022f3a453c50d275d0206502899d171e02041e48be5247e203435e940725d62ec45dd8bc7114e4eb43f18ae31746178c1f6941f16a62f8c933838f19122f825d8c08107922f9492d8bc696f719841ce97da96cb0e6c419408197c202045c7899d9cf62f92040cbe516f60f5c963880d0d7a26740408be30c1235c4347408197ca0eec1c393cf2b6a2d4c18a82fd0102538a4cecbe516f60f5c963880f0e7e2d94c68835f133a2ec45a9831505fa44da5d8c20b17ae2f941eb92c7102a1aec40887870c5a3d545d8850923025484b8582e917be037caab9188933b2dec5f283d7258e203c39f8b6531a2082c1af8bd7102a1aec40887870c5a3d1c33b8f9d1eaa2ec44ce850923a64f645efc20b05d202ac26a85bf17bd3e765f283d7258e0d7c40a86bb16a63e1e17e84029e8f2dec5f283d7258e203c39f8b6531a2082c1af88150d763d1c7aa8b53062a63e27aac2692d7a18fc57197a305d53d1e5eb8be516f60f5c5d8899d25a539ee5e38e7b179d22aebf096fa914f229c45583dd247e203c4068813102a1e6c35e86bf0e161aec7a38be30b2a165c2b085631eaa0e3c20083ff0d1e1a3406b82350c121854328866126464d443a294b506d53d567a38be316f6063c94089c702aa502c5c74f4787ba3d1c7aa8be09e8f0f7491f880f0e7e2dec1ee928129022d941dd8f47171d3d5691f88130d7e496c2cb8bbb0a1a499c5d14f4782b2281276ec7c50f0e1424c2f830909a6134422a94369cf70f4491f880d091239ea762c3210722) (q (ReplayFast.packedGroup 6 0x594455c8491140159461ca90b4ac4337345cf88d514ed372e7278dcb092202024dbc685136d3266b108c9899933324b10c2c9010158562af91beac1718b4c064b6196ce2d845af850d21e158062c690e2934714ac4d155f18b1a0fc4ad555e7b20654eaac1c65f3169270e304862d138554062838e66a917185c4e1522b87a24c7c406924d0d7a48aa9c0c36f2b052e565ca948aa143540484d424384865a22848d0a107ee0fd484850a1a1420fec84a46fd80f2534c07986fca5c34b84919534fae7206f4b9b51878d5a471a89dc8b11a7d44161cb8395158941be7e1918706624412830d0611f8605fc77a50419ee245ac8c7912d2276406a20fd06f1e1205fc7e9409d813a107a7e0cfc120be05fc7794be597ca29fa7e4c3db27025fc27d1cdd9012a2f72793cf971d7e05fc81c4f239bc214147004f0d9e023f240bf90649d173c3479182bb057e3a2a791d34f1d193c36786817f1e1f3c3c15d82bf1e453c3e79382bd20813c367868fa3057a3c3aaefc8bb214d575e30e96fcab9736441e88e66ab5f42640698ebcab570f74860499d89121af44ce55a98c2a14143fe5599a8e2346a4cec68f133a1a3201cd6af07a248fc920880d0aee1af401c558d87ae33c2ac1c36d00e14b9697092e50d1956061af8996a473178491c557fa55e6252abdd8951a6551ce1e883db18490cde401833728e555c61ed8fc5879a29ba6d6c4852001141e7e285070a1236b2ab0c5852aab1ab487344c78bfa17dc26384c30a7e1612166c2cd05b2180aaa9c2d306354e66304960121893f1628685069e974e6415d82bf1e951fae37987ea9f7f3f1477c817f20c521864308fac889f416c777817f1f7d10fe204844f087d2f7e0bf8bde80131fac00486f4a94703e4a51461387ba184aa9cc08d02f9255e30689568923182c248493d810a24f2a4fc60930bd4bd61d3949e8bb704d497a433d848a0cf2003c5db000d1d26305957e827b00b409e46358c6a1d22008c0d5002107be11881ee8faf0f4c3eb45079bf6141c6ec4f2d8dbe02d2249d09509263cb2260c4c100325bf21ecc3d9328d46460419190aa37073cb8680f9005152061bf83eea1ab0abc86a983aa33f03a4291510b9fa6442c8cf496b9e763e547f38ebd12d61faa9bad15d1ffe0d4c89e50efa6ea43ba002d09d1e7e033c002534f857a3b3a508ca19302a2842885c3312215484e06a934ea323520493a501da40e484c8bc42fb97ba0bec6304fcb9f9647548c899392039543e31f98012d0954368ef919f07f245e2a84d1dd23360fe48bb50759e8a237a839d07520e608c4848527d854a49f40338204aa0342a41fd90b69f1f3e3c85454f5a9da5834b2c9637090a60b2254c2e705be12a2a78d2c7259a216aa72c5f70bf60baa81dd0e92136191486c5033a05640ec3229032a9c3426c06b90d8969b0bf41828b4ca6fb0c441878070a3933e549be90b49d4f452c8e48645237507feb0c88d91d4d001e0ff8006a9bf554c32554d78c0e18340405443a8860202405c01f03d2202aa6ac3431e1553460749900a98f4054c7554b5896a146aa57c3c507860a941a5512f81a2035c7ac4f73a25e3dca7a8c0d31ea100ce01983c2a95b18243058a80a25f407489783552321526e207840d09f5014e284850f00a5001684e8f3f292a3fac002908ea92b42b47f58355211d522eba789f7075a29b2a44c1e90439520631282970c0551de2429684a8d30c4c84e50018c4a400429f84c49f0b05fc0c08eea9d533e140c28ea8a00b18941584b5da98e0eac5ae4f458bfa17dc07480e11e893dce8b7912f232240748028f72a7170d541ab9136a00b033c09b80049fe70d5c1aa918a9eb7404c7f9835120093d169c5942a9e373c6c7ad83551e894b561af957a9e174b5484e4f039db23c2c3228f029fab3eb47ea86451f95505690291770c8a48427edc29f2e4d11a68158f2d03223f6a20bc469082e50548ac545b871a0f12876d0ed2139513e242931a9d5f424c75781851f1551362388574a88717245035441890a18842635439826e44ea29ac5fb0a6950de17795cf0a6950d6938834a972b0e541d783ab1729509ec57817d039550961fc9092887710ec50583a5147d4e2e29f952ca1734e2c85c441f890e107c208519dab6a27448ce541d87f24522a0ac2c122254df60c09036a4f73acc75783fb1d6144ee1aa8004a1ff426485a83fb214d43e60a695049e3300fc78c42a185424df2877d0f921fe43bc119913a9eff18249144e91a4f63a44bd78f7e96270e541d78b12a7f742d475e8183206d4f8e7f390bf032640da234c469082d4f8624296e4a08f277428689e49f533ea40c09046a7b70bf41e68395227d4f3684c90e50c8a435a9e4c509107d4ee675c818320654ed614982a30c054e3603f80f702f94e2e8498645216117e62fc9434a70b17dcbff511b9f2a5cf475e4a7197c62f942848a70a02b119c22450018c4a131a7c7d09b07f2430257fc8f315fe0f445864dfd8c5a37f2602cc050a1a303a5a1c30505fa2d0a68ccd3d0a1234623b2d00122f60d5c88d42a7854e1d924b4c2fd12d11046208802885735e7c325427784ee0ae428f4f8da02a3e247c6832d1f1d428e0a3965aa0f30f6484a4f939f26428c1989078a6ef1984c5a508d84865c0418a4f1980863c627bed08d1efa04dc7c6532baa42) (ReplayFast.packedGroup 6 0x364469d8e49064a50ba9cec0cf2871445615f82c122294dd69ba915d07b634fa381cac31c9237543818bd89d1719ac74595a72a194bde6c88e4925623172964cd931b2a1f646c152ad812a3a5a828d0511f6e05fc7714e8b835606bc0d28e8b2b4e4e5c03380cb0b1619ac0c783871f3a08845dd92a7a2ba404c7b6918b287244aa93fc91f0821489ec8a8e62a3a7133c6fc505f9de6060c82f4e8bacd23a2a4d4c65d1c8926964c389a9134a26b495793049d17569c745939700ce3e742c54e8ba3a6644491395a7071e06940d793972a3a019c8df866f17be399c62e82211d160f6cba044339d9a10cc563526b8c1252da932ce4d02c636525efcfd517be3c0a913d1d30a8249aa8e9c66b2b4e54228dfcac71586322450f4d7b9af64302880d0a71f2a0cc483d509180da59e2770cee11dd20fec76b43d987b22bfa7e7c6a10d591816075953a851700ac302828a9d8f42448579425213d3b061a989089d6f01d497b44c1885218742604ead958a2b1c55a923d1535375e7b78dd69ba7392c71b8d931a7a058cca04433958a2aa45328a4f15862ad455f852b064a4c142cd865d27b910c6219843100de58926e8c1391ba136860728da12d2d374609f8fdc9b434ffca894d7ba072064c7f44c99ac8e1b7a5f2d5bb03ce5af2302cead0c0a3b021f1c3e325912f3e5388be4937f18243068a0a92a7254c28d48d3b236323c1d18ce6873b50a451e8ad3073a29aa009c013258d1ea62838f228eab32e4320c55f198918162df8eb6892f04dc7f2441593664b1213cc23f291108262fd82ec83db555424b88d30c0a5454350862103da556c7268e671c42397c6ec8bdd060a10541048ae302aa5ccc3aa87ad0ef609e4320420997ba397c66d83a5041107b646986a10c4217eca8a955b237e07b457194e32d9e5c8c18a97eb213107b63d496b50c5a0c140f691c91b9507b60aa96f303d91ea67248dd51cba3874a418da08c0b555424b92672a2a18147338bdd060a2b1c7d183ab2eb11816aaa849711a61a842fd838b092e555493395150d42234caad860517420554b7987a90c5a0c140f69545179e26fc1e4862d0a561a8ca78880d091215f423d8dd2979f0c1455a90991b1e0c541f68b2c83db07b464c89bf955264b44df41ed9c8a331c6e48ab503da3b1c84c47a9a4ce5454b7981551742375456187a9012a35ec7824ba197b22f345e28bcf17413266295973b0d461c8440684890afa17cc23d8dd1192e0e949cf47a99c6a39246ea8b350a5611ec3d496f691a73264a8a86a10c423f3c6ca8e4d1cce38846ec8bdd0726234c5634fcfa37e3b9c88081551f9d3b9e6c18d551b223b9c6b751bf97b22f345dc8ba11dcf18b4bf74c99a4ce54547738c991f9e36547338bdd1f464e749324fcf99323f3c8df83ab23a6489c6c89265860a5d62913c3ab02c625e472451d381224fea773c15519325bcc8df8d951f464e7477351bf99323f3c8808d831af235545e78d90a2030f44a089341102a4b1c71a98431c913f3e5c68bcd178a0f44bd3817a922b0c1448a4dcb958628dc6d7d6df149d32665328ac7158629e42488a02892f555424b8daf1932438a6e0c66d0691326635086210c4617ec2c6877d2d6a437464c911b2de6472264ccc9916c22a926d7d60121c635ee35085fb071605cc0b886a124ce162c0de81bb2a8a56d401493490a9622444de928a99934a045b74c998abe28cc4ff83a521692d864fe8a4914625b7c5504795adb228c23becae3037a551224bd5552ab6580424b877d0f2a362c6c08d9b1aea157c91392651abd1e563be955b0f2a1a843108b611af635ac6bf92a71aa12d865b0855f21b92d866b98bcf1a9d1e566bb8d6d0abe1e5427986a10c4259b23cacc852a2a2e2c1d291be8efb556c3ca8b610efa13cc3508621193258845e54c999932157cb0a83930102489c5d54c99ac422f023bec79519321df46624c998f2a3264a6c961499331df465c4b619c362d841c8839319a213cc5ea4b61ac2a38ba3cad26507a2063caad951516c23264a0392eb0f2a332493f8bb509223832664cdaf1b82198cc0a8d008f2b0f44a03879d0f2a4bac1959761275a48fc406924d19920e4c9b8961519fd332604091d317364c843319815294e4ab264cc3d11b96595491f880f0f2632649e38bb70922385a64ccb9f1b9a0e4cc198d0296c30f44aad8b61280e4bac64c8cc924fe48fc5da98c9195933261e8965e99330f44a0392eb0a564eb491f880f101a493464c89b719222d7c2af8393237d2d867e7965507a248fc406924d19924404b3a8b6109223332b3ac3d106420b2433298c1176d44061c8839316c13f3e6d88c951b7a157c1c890b28caf0c841c88656892f55549339515092e44046c58d811abe2e5c7e78da4a20359b4b3a847b2d0a18b49f48b8922022982b42cb93220229aab3acb8314b644061d590b4841307b48a48209220159be9f492eb0c5a204cc4a8cf8acdb36246a98b8b259b18b4982850d259a186224bd5550d421814a8a9267092e4e7485a5621872642d23bec3912169125e1e896212caa501c3be8497173a370c1c9966b8c5a5946182956a892f11ecb2885470826125c2868aaeacbf2e746e18dc12daa324ab2ace2d2ca736f42488bc2ac430f4491f880d102a122492686bb2c424eb4bb089f926e22912b10c3d12c42)))) (q (q (ReplayFast.packedGroup 6 0x4641bc87851f9a0de43c2883317422f6c2ae83152f6a26a408c81c72cb24e0c2a0909890672f6c05c91d30b1615c42b9883307920714963880f101a205439f84890d76355433596ab07de18fcc16825f08ee5ab466394831a5e0bb410598d09aab35e46aa93ad1b0520ce05c862317b618b48e9858b0ae215cc1bc87850aba599c3358d9f0d365aac2a08df9038e04644198e2b1af24ac46224df9acce367cb2c8bbb1d952f6e9e38e34935318b44d48dbf092235e24d4c6a3101e20343cd924d264215646c18659287d2696bda909890671a8c407879b2642360c6278833198d02e68e994c70d5a474c2b883790f0a15744d290bb13523abc71b8e651c9618b4351880f0f364c8408c80b907920fb462f8d3d05fa2814b168cd906aa4d3c3fc8bda81731ab42c58df9038e3f341e38be9062a02e462f938126e93abe75783c907da15fc962880d255e1af48628e489d5f37e4a2d82690afe16ee3ec85ba9bf34d3cbc649a98f0a1ab485d91d3134a162c2b88573078a0f0cabe9255135238dc72590fd1b2526a64d48d9f079248fc40692af0d7a52da6cfc0c127b526a66fc857f0c121f644d493f28e631984b4f457f8c5a5212290d3770fb2331a1bcc3791e650f9e0aa980c86f30de487c8b531ce2474c0aa87850aba0f9c71c8e671c423934a65945d0f561ec497587930e6e4d04402913b1b2a1484734857f17ba47d418e83051d5e0eec6cf8cda8aff4d3c66d92f51a7d1486a49860927ce14821f3d1d30b160de45a98e71037a1e142bf873128520c7485f92bf07ce4262a14d87f2aa91cc62bf91d3037a1e1467990be8aff474c2c5837921f22d4c73881bd0f0a16142c18621090a15fcc37831b285247d4a1794d9071e1cc2a17d42f29b11cc63988e34a9b33abc6b883e7af6a0f9aa17c4850c42055434b83810cde180c4d984e321da39241f3956c8aff05542bf942f28730e541d58b8ca85f4f74316942f1b0660346bc542fa5ee490432c83250af234ba2bfc58b0b0612142c28b531ce260b418d857ea5ef0f44af247039b922f3462797f12fea61aa2ddcc4f319e2f321bcd43906f238d47338155093e3644a1498e30e05127e87e8e4886f350e48e9858b06f238e4726852b093e0e541d383ab1b2a148666d934f17b9127e72681bb037a05542908d9528522f743068305285e17b42f982510afa31843d692bf0d121dec39387c525ee08f4b85896b0c920a0e2e38bdd1bb23e8c141849f03d6169420985bb1cbd50be0aa8eeca85319aca3e53db8c7e4df4a3045219c9a05542908bdd04a60c14776d8e31c9a15e4bd48dd88aff19ac33994688a4326b42b8857302aa148417a92f726fa3184be3863104ae5da42bf874f0bc611ec3e2864b1bb2261e281896b8b025102290d84518c25f1ca1493db05fa1a5c8ae4379a87205548e98379072a25ac6bc8e2b074e32f4290877c92d70554316839512d60e3c93383a707562e849a78977b01a331a4b5c62d301a360a1bcd43923a6162c2b885732c7206ec0de8785031e261c71583791af21cc497b84cd02aa1484aa295ad12d514862c08dbf08f6349c2bd85212df51cc695f8c4505fa0f6ca1797a122b90de64bb862d02aa0f4439892c5188a203440a863f249a1aec1bc88d526fa2f124c3d1d3037a06ec2b985710b1650e4a6c862d02aa1e1435188110e4e1f14a7d980d25ee0bd42b88573037a261c6c1952326fa2f344a385c71dda5514663953badbe34ba776c5810a7e37249b180951a5e391414183d71dd9548e0de8315189e4d3c1de83db2b5a35c2a7dc62d02aa60340de8d83257e313c17e83db285e457489f85813265536631681550d461cc440688150912493435d94250c7e0de4bb09483930e4df41e888d517990de60aa82ef049e0f441bc5439a3a60554a1c8e351cce399472487e525d6520c1d183b5076e364466b934f17b1520e40988051cca399c35185df0d1d50e68e981552872520c71c8d951cd23934304852b0af24bac40293e719b64d3c5ee83b72189520e8e99483298f5efcbf1934f2fd1520e0aa926b290552de9c78e44a87350e471c8e691c9a0e8c295857929134bac40290c4a90718b4a4154398c5a50e4a41ce2b263238daa1cc62d301a49ac1d18e4aa4d718b4c0686a324d6392aa17c2fd07b64562a14cc612f8e0bf48ac5425aeca303a1f1c97d249e0f8a9eece351cce4f1e7248d912b9605ea97bd88701c6499ca7d4ecba0623b2c75a52ad86fe3e3a8e9c7850cd643aa8dad0e30d2e3b8677090b6a0eb4e3c55f4f33958e2aa40aa8ac30c5a603455a4ee19d923afa745c541238d37e656192f71ccd1e163398e8b0f0a4e5c738966907da068c0d881ad1bf25bb483a866f2cd24e5c03380692a3a569c0a8866b088e3ccc94f8025004e13f42ff838b071e4bfc80e91bf294251f46ea8cd717b25a3c08892ac9bf33a2c0d681b12b4e59a4335866f203a531c6fc4785ab4e1e12753c58722ed1e163378e8b07de4e5c034951d2cd2068c0d881ad07924f1c33587851e664c723c2c55d0f0a40747538e351cce3644724838f02f52f8e45c835f2a45206e01e881a8f0b2ad45548a8b17c61e145604ea7a02a3a9c7708ac322730e546c84ee1a2720fec770916b2092060c5f14ea7a3763a9c8da91d31ec54f1e9cb8e712cd206c41e4866b27624edc80e84331cca) (q (ReplayFast.packedGroup 6 0x391c6438ec5140a634412f85f305ea082c87a983b1be53ab671a8cbd1c5618b40b189b498e733cc2bf92c5101a49346398c0f064a0dda72eccbd1ba743f46634377a9ce60a41bb4c73a6fe1fc46394dad8a0619326cfcd9f1b2a39a41d18d3f24ca393493688b09b3f367c6c8862d2fd24b226cfcd9f1cca39841d186330fb239226cfcd9f0c5a1a8c40686bd074643126cfcd3d07c2374a643cd2f30422f323c2c80d0d7a559a3bece691efe37ea381d579157d15660e384e5039510ceca4811086f3162c77040b9aed25092003c007155210cc54d852716a639c405c8ac706f2474c3c2855d158618b4351880f0f3615643be8a03063a11d4532870315860c145328ac70c5a2aa435188110f8a1834325850325b2171c406848910a2213c0c7858b156a4afca2e93e9143e03cc2408483237e3e643fc800d074a083ca534475860a18b435188150d7611d23bed1d30aba001c55484331536149c5638ac30c5a02e4351880f0f3615645a98e710f0a42e43be8a65269e28dc52786671f3e2ad23becac715522b0c31686a3101a2a6c29383d10efa13cc51b89a98cce195a3becac707a22aa4561862d0d4620443e2872f15362144427858b156a160c26695492fde4fa450f831b0be6178c17e91fb254a5e6caed927308be08b4068878e8867001c05c8aa9158e474c561862d071210cc50188330efa372a419cac3158e18b43518a03060a205435d8a6508eb0f44bd384008867001c5638aa901722b0c316838923a61a8c406924d101e1cfc2b8857310a661fca8a84f314ca0e3c51b83d10fe23b1450f824f26fa162cc1d820b31a2293a1c4c581156a3dbc53c40b9800e3ab400380b907122b0a215d23315690e265018ac5158e0766ad193048173001c8e98ac5158e2b0c982880d0d7a02e49a78259146d02e65638aa9158a2b0c982880d0d7a18b4532914d146e2ad47b78a7924aa10ca003c785017207647388b5307122f740038e67063a63d2003c379000e0764215870301720e245ee83ab16a639c43c28e67063a0c149c180a924ea12ec25a8e5d003e43b4a5095d708e910ae05c838903b20de45ee8b531ce21e14733831d060a4994815438981720764710800706f2474c3c290b908560e242798cdb020649947c1442b96a639c4215858a8713076405c91d31b2a0e54710858b0b063934932954928ba31843d893412ed1076605c800706f2474c3c2857307122f740ec8e67060a162c419877d13521884242986f062a42624d4cbdd1cce0c147d1987b0e463b540889949062920ce71c8e4d0a562f7473383050756365412992651dd9076671c85811c9a376429593ab0f5a1ec4393870930d63184b7c8d9524ca07621c4c0b9000e38e41bc91d3106661fc72692650712269629593f50ea120ce71c85811c9a376429593ab0f624d0435d8389269e3abc66d8d3f07920e9c93143899c9a44ec6ca40078f0a001cab0434f864a1fba15ac2f5257e0bea003c0070f0a5552003c0b9000e39a42c38e4d056a19bc9db42b59c7234fc2958bdd076e157472f865d271e2004463879b264219bc3358673069e489c8d04007817239a48e98007269e336c3308d3f063e38e47338259245a3932003c0b91cd2474c15a85871b2a0e8c2b885731c7226b42c592651c9a36b429585190af201c49758007100a4e3c72f42b5817239a42b885731c72161c6ca83a3135a027c9328e4d00e214ac00385791cbe4bac402938e817302e415a83790f0a474cab08b531ce2162c215831d257e5fb484c909d0f0a474c1bc95611ce22d4c2c5842b190e1884247831d257e1c0c26686790cea1a5c2609547069212d425d963727fe080c97d90ef1b3e0e2448d84ef03863c647be97ed212e457c3c7442b8e064d3ca3e83bd30fe10ac33a84c12a8e5de497784bb2d1e0c6cb3942b59066474c2c580b916a639c41bc8785134a0c7464384850c420ad44d486a10e4642641c793dd2f6a18fc8c842b596a639c43e5814d056a5d74bdd49a990661e141bc80b923a6269464386211ce2162c4d4863f1b3e3cce260937a9b3f020c93a49a9a87226a2643c5830cd6439a4d2c58b16a639c44d29549063642e464391c921320e3c6cf93dc990f42e42c589a52a9226a41c793b30cf20e9c1a48c8693532d4c738831b27ba26a417e8f32a17352ec33596aa9e67427472ec6750d2e130425a90b8934b188c2c198de906702e43c295608e0752ec33594a088574d3ca5d947d077a19d426095472ef2028c959802125b610acb4744c18e461a5c74840b986f202e4260838f24ce1c0c1d592ed17411c0e89c862d072a4b7c6aa44c18172474c2c585730f0a20cc3818581090a1884c3f877d098261bc18a857f134a204435149a58e4e269462e8cd717b25b7472e4703906602e41bc8f3307920fb42bf855d258a2044407880d0e4e1e6c24492ed17421c0cbf5962d26ea4c8429593ab185e34141aa87f8a6eb36fcc358c44a5db0ef4aae52b1989e331c69790f985fa2812799ceaf2df21e142ae8ba10afe1c0c7998dbf25da3112799c52b0d462044407880d0e5e1e6c24493212756046461781c707b602ac99f4eaf877a52e2419c0b931c620ca6fcc8d5178a5d845e64d9f85fa26a66118c4f21fa3112419cbdb10662e844d483c9258e203440a84890d7623546aa49a98aba2f6c4198ba11352) (ReplayFast.packedGroup 6 0xa0e7338155050516ee02f803703e6399c0038e39066a2f7418283ab1f463764726847b0a561a0c14181550b761a5cc3d8ed52df20c522ddce6717ba0c14bbc8c61062a39e4467428397ba0c141d58dd91c9a11ec30597310f5a1dec39387c52e9217b414192d8866b39342958e671bb20ef431186a11a7e160c19a8cdb2e72253cb9181551cbe3184b9887ad0f9a5b24731433584c634fc72683a706be0e2c1318d3f063e1a0c6ec89ad02aa05c40b9972b2e6207ac3d5873724be0cd472f80fd27d600a4211854c80bf07cc01b8e4d1cce376471c85870b762f747d186ad060a017a2ddce690a56399c30586ad1d0a0ebc8e383b919b6168e33f8d3e8aff3c2478286971dd1148631d8f6e898b0d7c3ff437788525bf20f9c03706ee13140f98e3507765c8c62e857f0d46203440a84890d760f6c724852b275637549338e1d28ba0554b9c86b517b107ce01b8377098a0eecb91857f0b460c54bf685bb091e499c0f98c45178a0eac000956903d6196a0f9d7230656063c290838b070e551c12798b307924b1c408880d0e4e1cbc3e284890e6260349f4986d02c2057c2f1848129e2192c22f87352bb62d4462d83ab0b92443c0f988bc8e6b03443c594d28e63313c5e68d2f260e391a290c155304a603429081eb189e0eac32dc3992fea5fc22ddc5a3006e13141bb83bb2e465fb418a987317420eac7688095191230ba2d1c03706ee13141dd97230afe5ce40aa894f0b4660346228e3110c638ca2d1cc4f1c8a218c723457d901e2034bee8900898b15f465e803706ee38d42628cbd0d020ef41318d27063e16ec70396b5303e0e9c2d196fa8b770ef41318d27063e188c31692672df60f5c1af8a05101e0bd417e873f056231141ac965907da61322bec0370afa0ddc66b8e490a5616ec32d46c3890a61ba32dcbd90762560469d45bb8d0234ec18f85bb1c3a199c2f38f9e8b770ef469d9267134e37522bec377006e18b42dd857d0cb632c45b18cc72fde0eac9f48c9708ee11f43108ca530de32245fd465b8c5a196c398852b0d46204440787270f8a1e4c39b86c307625b7c18292d91a3a171c8c693e9082617ccbb6939f1a711b0e5dc92f516f115f62dd862d0afa2d8c66386a30a56204440687c50912251c9d585c7192e4edc669959319a915f62be803706ee16ec32d9267071e5be431697ed140a2de460786a30c1a09441ed881129e21c9c2e3939f276e34e232dc62d17425b7c6828f6f0e6115f6316815512ee055401b83770b7618b432d86c30c421a8c40684890e6214ac2be847708fa61bc5d796df1a251cc6a9d8bcc8d8705542dd862d17425b7cc068d2e8cb70554316980d256116ee3168377006e0ef413185bb2d6a196cb58980c8cb718b47088cc71a5e4ac408183a707ae0fb47db45bb806e0ddc1de862d24ce16ecbbc92b127d211ec6828c9721f230ba2ddc62d02aa6034b9192b08b47203c33381031cee1fba1bbc3770b4638d471b8bc5076e43143fd921d2df6349a2d1c3770b4639945ec8617076e392429593f9317d168e01b83772fc6168cb7c815524d5168e1bb862d2fc616ec6448c5e8a4360345e644c5978a5b7c6934377806e0ddcb9b934f2e720ee41e483ed02aa1ab42bf92c5101a1af42628e352ace38da262d1cb075e317c48b8e4a86ef5efc29083771c6e349c65e83d70e610ddebdf85210d5a00dc26283ed06ed14867328e492afe34ea1bbd7bf0c5a0ddcaa4858b0d46477c40683d70d7a148469e43778b0e0ddc8ee83d71a5d13162bf84c50fb2399469e8cd921f2317a262c57f256239221bbc7d91bad02e61af8734806f02e46cf8d95006e35bc6bc8527124e24a46c8862d1b063b9c35197ef1022203c40a93e90e5e1f143cd86bb0be6178c23b847d1aca0ddc1d58b8d305a308c5dd82fd2f3647ec16295db0806117c11680d1269a1e3a1bbcd831b2a35e431693e908fa359423b85e30be61a8c40887c50e4e1884361982d171a0c144a388bd2e0a192c2e381eb0122140c96084c52b8a13da05cc037017239341ca92651c72532c69f832507963fc205cc0b9072a0f449ee92c707a2203440a84890d7637e205cc0b907a20dda05ccd9f0b4600dc3a684f3077e0e541e8817b1c22607c05c825f2d66391433198170cb502e61e8839501711d361ca93dd0e9a39722d1cd9f006e160c1ca8bdb0e9e2e841e885a312f11d3e27983d11cba0ddc3a6c3d10c5a4b1c4da880d02c6384429389a8806f00dc0038d9f1b2a364431686a3102220343e687c5091235549338581071e1b0c3a68b8d0782251cab798d91b191d366ca8d792a923594534988d0f2e55e46c646c39b2a322461145a3b25a02540bd8dc8893f058c83885ed30190df62959836806f0e5401b403380661a7a01bcd9f0d0a001c1be8e391cce34fc19283cb093e499472697650a561d3c3a68751006e1f149758dd924ce1604ab783bf1cbe2f742cd86c30fde56942d185eb25b1127e1be8d3f0796336c1af92652a490df66cf8cf306fa02e41bb849f0c5a4b1c408880d102a1f343e284890d765d846fc8d2f1c8e097c1df83252d4a559472285c9311a4b5ca7894b11be50dde71a8d271c564b1c92788b0817315fc962880d249a02e41bb8163302d0df66798c731d5a374c1908c8706fa3922643c3212fa61cfc31692c7136a20340b1924d1a5e))) (q (ReplayFast.packedGroup 6 0x10f41be9267140a2d466478cd119721d54bdb4a05940a3214640852b0abe2afe9fc93a2940b43f41e88967a4b632ba1bec61919ca323c6688b6b193e61a41be46198c3243f4645879118f918666668791192910f61e0861924ce10f410d87b98c7a35d210dc3a7064218f470d821b178118f644f855f0f7110f621e863d1ae6362444f85271d2518f61d39581260a203c3c9889f19d910f61d390fd07a2281496389c5101a10f45db4619874e18f419b86191b4a2e5c5c88d8a8c330e9c190861917d6094c4b34619874e0ed6286860b0b2e1eec3db877b0f8a17841da8bd5093a17ac30c43379abe2eac19b8dce8c7b0e9cac0863d0f2233e4502d0fd07a22f4cc64923e8f23229c982463d874e560431e8ba71ab61e446e6463da60a205435d8ce921fa0f4431e49b5a37248024d6c9ad1b5214346f749ad8a12525a4d4d2030d2e46ea4d3c50921e11dce3b991f6934b1f343c38439256a134426a847f2c89262e9db85c91ca125de2d285d28ee740543b947918762094c19081630e960dea24fc9770a564fe424f8791113e35ca4bbcd8916ca315224fc39b06422d9424f8c5492af487498b98d31abd1d3635683c7229d190e9db9221289d0ece2148ff5054a4f821bbd6f32952190a19bc3210437094c0b189a506f507ce1d98d8b1cb62f54668899f1cb20c8412986610c12492ca02880310020f243e28793113e386c1bb8c59018218fc19b8e5103e63fd410d8be48e77396c5ea8cd11cb2492c40188010f8a1e4c44f8e1b06ee4f3c62c4377ad960ddc4ab43b58e762f521d9c74d07660ed45b54963878e1ab48e549298bb2109a469c8d3185231a462c8c0118ce431429583210cc2231a493c62509560ac2480cc6918b226e4619478b8f1638b246ac0a730e202a2467c01f003a07cc08a4433862a485421947ed85fa0be43f68bd28fff26445d347edb01e1f9617c8bc88fc330cc6ee8de11a160ff464f47d9b05a56d448f473b812a373a1fec35f074e0bf41e9821307fa1cec9b7477d8efa31623c7c3c7062a2d6c8a7474184260f4c18f835f0e810b0ea6982c28f172f0c65d96df1a491df6bf88d37017233423b9d34908951d3e1ed932886ef171c1bb474d99ce0ec45f64643814e02a4b1b801d00ca48d21bec60d04a6058c1be847b012a190a39ad6531c5d1cc61af8d368e070f444e24691ab12192c048847730cd196e65796ab176d18f646a8b9e8be33c1c8e381851fa116eea4689248b470f6cc90459d8a56262a23ad2410c7a4bda215c3952ed50f9e5f387c2871349344584377a76e394215ac2b526590cd63f091fa85f715548104283ab160a0a15ad36930d90a0e0b1805f0bc615ea0f9c61d06ed02e61af945880bf1a2c3fd931702c615ec2bc85f30cb21a4201bc3cd12c5001e02f8037000e2b1c5548ac30c5a07cc1dd9723143e2ad435180b91022280c3978a4f260e2b020f9c007006e2b0c563862d00be2aa451b8ab503e61a8c406852b0d02293c18f87ed157e228c1c4857d153507ce6e58a0280bf001c532803715522b1c0c78ac300be0f440f98475140507ce55a852b258e203424488110f8a1cbc31684f307121f94c3685770b062a2c2f985e308f6552450f82fd2f3647ecaed845f0e69017e0038ac7158618b43518a3714ca0f4440a86bb2f82498c527403780be00dc0038ac5158e2aa4561862d156a4c1491e8f6f1022203454d8a790f8a1af405c8a032fc64b649c7870281730f9cb9c405f800e2b145638a6500be48ac501405f800e299401b8ac515522b1c55a910507a2490498f923d275a203454d8a790d7a495483a4037800e2b1451b8661000e2b1c2158aa8800f00dc0f9800701720eecb918c611cce0bf402f97392a8e2f7418a98b31a7e0eac141910e80bf07cc01b80b9000e0eecb918c6100be499c7338e39299638847268155304a07ac15a8bdd07560e6439093170af10ad60f5972318c2253c72f8d3f0cc61dcc73140b983e600dc00380b925da2f74733830519b634fc18f835f2df2318412883d30c621d04141c2131cc502e60f9803700be001c05c8bdd1cce0c1466d83a70c420a0c71095fb02060ad4242986f062a3e9215ac103074e162cc118fbb0d2e3f4a141c1f3006e017c00380b917ba399c18286212762499c2c0837f04f61214c378c61062a45641e98d3e84f7162c8ba92152cf64a2c86691b48173393466d83a7077a499c71095fb1a7e040c73b831f0171001e0f98037000e0a0c19a82b517ba5be463082511cd20edc30b8e6705f6431440187270f8a0a24a25809103d609ea15ac1f31c7200dc02f8283066a05cc0b881551c9a39a45ee83b70c2e26b473390c50efa200c3fd82b50f8a4c5cad285eb0c92171c499922684f72f7463082f91cd2399c35683152bea09ec43085c7067e19f219ac1f31cd20a0c5ee861700be38e401b8cdb1c9a14ac9f387fb262e61b46fd859d066a399a2cec5f10b450cd62428e6917ba185c9f388030e4e0edc15a9705273e512c0488e5f03d618747fa85851c42132420993f0850707cc73480370506336c4a783b92e46397c630860f0cba0ebc34588030f8a399cb688e62850707cc71c8e4d1a7e14ac7348e670c12167433f405f83e638e401b80071c9a14ac02f83350b760a0c72686831bb211ec7d18bdd07565be47338bdd060a318418a8e7d119d) (q (ReplayFast.packedGroup 6 0x143c28885950e5e1aec649840324ce31bc1b1813f197e32b435b821325521b6c161420da57e0bd42908c930c1615420b0c2fb04360584666852b27f21d5c3da85950abe32dc1068bfd0c760f6c35a8f6f16ce1ee464d420d85f60584666820d19364eb49758813312a31da106c16105f6333429593f90f6a16542af8cb70436188493386c3071e329c42c837c82c30bec10d862d260a2044409872f0d7e0c8c3b9960b27d23dbc2ca859702c2057c2f984810ac2158c288878b11b6235c5f983db05fa0b141068c6a8f174c1440986bf0ee616542af862d27d217cc40a86bb10221cbc3c583d70fda0e3c9338bf505fa0b141098cb48fdb32242008bf516861ee61de92668f1731b45f7889724cd1dce98288110f8a18b45fc83db19120bf41c79757192a499c4b34323a60a20443e282fb04360c8c39ad60b0d530554b7c432387da18b463883d706464afc17a9757192a148631086c28647162c65190c10a12549c8e842fb874e0c8c17d821b06460e9cac089050a42302c3168d010d96182c2868d0f257e0bd415c46358d96343a30cc3050c1a0ae22a8c50d057114863108323074e086cac089050d96302c3618d0e86470e9c10d863d2b020c8c1be852102aa34ccc0686330aa1178699785508a430e9cac096f91a6634242908c1286fb086c310837d02aa1784933858130fe0dfc30c83150c6a0f6c3f691588c6b31544d9980c8c33055431086c31a2e34cc31c980c8bc3385cc068639297a1b0c6f443b587b61d3c912946686fb086c699852b27f21d5c69092672df20ef45be874f18250c8e1d39581120a0df41da81552c160c8a1dad30510261afc10d85972df230121bed30510261afc406870510221f14482862d074e560431e821b0c420df40aa960b0b2e062c2818509012217842c0987f12d60ed461a45e198761b0c6f343b58c422ddc182860d0d86192c2848d1086fb188498288130d7e204439389050c5a0e9cac0863d0436165c281850906fa1604c3f96f9181a2d1460393e9060a25ac2f9973486fb18b468d93e908ee3024c378d0c85f75604694421b84360bec6628d811c5e0e9c0b183b485f7086c31a862d0bc20bec6418c931976229c35442fb874e0df41d3862d031e0c844b482fb0c3236f439a8c43120e2044c5b8d248c6b33046bf8e2d074e48e22f0c21b0c5a18d46418cbb072a178440686a88c6b086c1d3863506f91b2e284859725c61ed231ac3a70c5a086c0c7832112d20bec2428619188660b43c5461982c64bda17dc96907a20c841d3862d25ee4b140b18811101a20544b989711bda493435d8ec507fe0bec200449f937a1b2a1dac43d1a590df6ac08cee85f717942f983691db9086e1be821b05f633946478c9f19a20e5428683378bc24c3217dc37d0436255c1be83a70c6a0bec1be821b074e127c1da8336893f25a41d383b3093e14342cb87bb0f6e49342f0890b18b1127e1d38dcf02c610f468543b38a36162c283920684370df417d93b116a21ee444f821a86fb0bec1be83b30c310df631093b1140a127c1e0869c85f7063c1be82fb0ee633946478cd1298a0e540b185e1195657b43db87b10b2e4d04286976b193e552460047738c322814933838f0ee643f46458c89298a2fc4aa48c7e8ee718645029267071e23a466688e5190a18b4644930507a22fe440888152a921aec651840107fe14241858ccb277e1e5c64c89a485f70df417d87731316255e6d28d5f12ae1434980498b874e262c0b185e1087a1edc4e4859693170e9c72c896918b2373c72c850d0b2e1eec3db924d0faa242e48385ed2f15241e3bd860b0a1a60b423b849d01221f1412f86232eae466417a90d48fab146c2c589a88ee70bec1d9c3a706fa56041d987730a564fe43da859700c633e43168c890f224fa43ea8c188ee736243c88d5287670e9cac08273064243f41e88b652b1e1d5c3da840107fe0da41b385970b2a0c8c06b8561131e264ca9b43238f22340a17dc37d0c460c8c17d8da51b16531431e8d691aea55242c0926718520ecc31882fd1b36181c15c85032e9a0a7c8ba909903624d6c8ac42b98572165a17dc3a70c46227c2c082fb2a921dcc72c896918b11dce0b185e12bda1edc3d885970e12140c0c580912e990bee44f83a705f618d672c8163087a352217dc58b0b020e9c31a81630bc2438c83587b72696165417d87728c6b37dc2848e550872241c99686352572178c92149078b8e262a44fc5c12a921fbc4b4863d1c511fbe31e8c408b8318f470d8e29298a37aa191c3a706fa1a04ac0849f0b02499c2e0889f2a920ecc4838d89126224d4a398c251b2e14aca03923f0c76603c7e4859b0cca4fe4a6186bf101e4fa40af816106d20d9c3f787570b2a1204191981d0801241e1d395811912300a44fc89f1ace35646c4489fa60a204440687cd0912227cc368cea913f358c5348797311a171c9db8d848b8314cc1d39581091e0c8487e83d116ca48fcb52958f2fa620343e087572572493420083ff29220dd41b483670bda17cc44f9549076631546288c5306161994a5285c9116e170244fc3d1247e204487e8d33031e3444483890b1db9127e1d389c5113e552424f8c890c7a307244fc89f0ec24c146b3489f901e20343c98489113e35b4c368d60938b0e9cac090fd07a2271468d443d87960d7ca92437d8782) (ReplayFast.packedGroup 6 0x42ec0d2977884ab5524626853905fa171c2508404841b390cad48df11a5a0d7c10684052cfa31320f9c09502520e9c12a81f31202161c35692ff21ce06bc0d8951f1ef2477415f8ea683e7025412a81f30b0e1ab497f90e7266a5be212ac09502520954a1e88070d761fec98b81f3074e0ff417d84152bda055435682c30f1d0bee0f98095000e04a41d383ed2ef2055435695ed05f6552439d4415af06515c69b43fd87fa02541e381f304c604a412a943d0ff6487498b83a7082e0554af68414882f201c35d87fb243a198420a852b118e0c7c1c68c171a920f24bba44158efa39621fec095000e07cc1e395490b160fb4131848f04aa50f440286bf0b2a1fec3308ecd0d5a22741c68e87082e4d2c18f86cd204d09560f98095025209541d386ad2176472c0d89335235e12f4b8f4255825202541e3825518d239d473983fd1a95095609480951cb6001c12a8de3064639d212ac129012a396c00395491c0652742848e7483e702541e1800702523b341d38255287a198440088050d7e16542cb8563082a13340f98587238a39fc85a81af034a06ac7b0905520120344178855328dd07ce04a812907860e9c12a943d0ff638ec0f983c3074e1ab446990bb2c62547c6d282fd229d07ce04a800702520f0c1d38255287a201435f84150b2e16542428503263a03042668563287a1fec98b83c30d5a42ec7408f652a9206940d580d103e64164805852b0fc60bc42f1867e882b0e9c1bec6ad05f5095672d8da702c61ab485d91cb034a4162106c3d328ad04a604a812904aa08341be83af0b3a3254a3d87fb243a6254638437d993a333c9d692eb1026625463c4255825202546618cbb075e4abc20a420d825208341d7859d12223332106c095000e04a41be88f911ea333c29593f90f6a16542cb845d0ac63564654843307562da431286c319c62ffc10689b30d46337cb058c7927d220448b082130b9e057c240872f04a910ce6678d590a564fe43ab848f18f232a447a88f907ae265c1b1840105ea035c95f935119122ffa1bec37d086632ec91c8c828867141c2ce84331909141e64690fd199d10ce1e888ad263e177c40686bd2abd1056c4a8c6e86fb0e541d78c8c8253025409483c7074e56041be8415287a19843fd9317086634945ba89c1319e0554bbc8c0a886748cc2194415812a0e9cac08d2b012a04a41e3837d074e560469a8b7f0a564fe43ab874f2e4630521bec3a72b020df4a1e87fb243a48dc678859d19dd0df669a8d2b21fa33ea1bbd0e7093e169a094c095000e0ddc1d395810b0e063c35692ff21ce162c0d881af03564cd426691dd1ef2408c83683db00f203cc05b86df0de604a4090837d0767158c2ca4377812a001c1d395810c4a0ddc1d985070d861704a1e87fb243a105499783db188d17066258c891c7d141e31a8d28876702541d395810c4a0ddc1d986c313661a8c40686bd287a351c6448c148767025400383a72b020df42cb83b30b3a10ce4888d32882f09cc0c7817103424d2cad98f7b204e3f4cb0986f10da65f2478482a52fce442a1d9cd191a8d0df63db87b50d7a4874a1e93051a8d0b0ea5c82c321750dde04a83c3074e0ddc2c3918686ef0e9c04a83c30d5a0becaa490bb239606c48d783db07a251cc4888c2685f7162c8e542c38362472a04ac095000d09ee02a9934844718dc3a0421b8a56419a106c3db07ae2fba0b0c3952471025610d8161012a33146728cd1298a0c8c6558c9f0a42300431882fd041a2dac1d5860d0572140c63d83d30d6a1d743af87270d7e623c2ca809112d61d52106c161012a339410d8cd1198a0c8c64f94c51956148460082fd0c620ef49338c7b0eaa0f4c670859504261eec3db872f09120b142f987e2812b058410d820d1c8239641118de1275a1ec498b87090d761ed41d385971e4602546338d4906be0f4c1ff40959bc2273c1d3994907da4afc34482fb05ea5c9c11e95bb17d610146ce809529660d74755422382c20834720821b0c7a38a49338581077a088c6338b5b062a45d484c8d4903620f4c8ac42238436499c1de93b10b02058472c8e4107da14842c58e0121c6527428196f904f649449d282f52a5a4af2106c3a702c2086c1068223189a0b0c6e3860b0a1a5c24a8b42c382c2083410d8223189a0bf41d38d2d063e0d7c1e984050eba1d6c39787371186383c93383bd17961f4471e4223930665241f68223257e1a2429082fb047a371c5e58377266e3674286888e84470fb4ca48e2f0b1637c4284862f08fa165c3dd87b70f0e122426995d5015605540e681d1028604b2106c3a702c2083411182c30fc20c8e2869302858731646e7860b0a1a0b0a111c20d02c2086c31e837d16b60c541918581213245d499a81ab035e06c4c208ffb22b2088c889841706ae305a1bec3bd24ce0c8e3f78d2307fa389a161d7832a2d08361d38161043665241f68269041a0b0c31f92bf0d1222cc11e82fb266e485421995bb1b3a4f5c7c68f932202272434b959c8587141c16142fb877a1f62161c7d5076508361d38161043614842e093b124ce16041de820d298a2ecc182827b2df1083693383bd0a4237dc5ea85090c5e0c14306864b0fd21aec398840482c3086c0c782fb02c2238c4708cc1197618b43658ca1041a2fdc1ed8c8905fa501c91f94c3071e1afc4088815114e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6114056814f2c6a0aac1a08c46815b2d3c17d40318b1600dc0d881af034a0e1c3e98d9d0062301411d849f015908ee1748c128063313c6028037036206941c387d31b3a52a424f952f035606bc0c780310e7630dc62280ad815a145401b823b068914560a4928703b902b6a878c34806314cc33f8ee3200e3d7c828913f234e46ac8bd802b1ea204dc2a08545046a18d459e91a30d9222dc0188515234a101c0564c4fa95206c40d28c4f18a2160c8d54c518b06417a627c1b1034a0e1c3e98d9d035e313c5ca85830d42573c6094c4f980a06943e98d9d2952160c8a483f90fc130162c581b1034a1f4c6ce94a9035e19b41c38c05235e31367ce8c12980b2e5460295cf18263be40c19062988b0e5403148f5988a0fec47a4c479826414217dc21d05f531167d381812089310e6098c37986e310c7698e9d1d1a4e747674c4383060fec8224c379db6060c8264c13a6b6304a61ad507068d30ce351852b256d30be45e81eb2845304e25e8c12982f2fbc7e28a26879729bc1e58a58982b08cc8814c13982e0f2c6144c0f87a25632606d8951a352d3e0fb834693232d3cbb847ff93224c543ff4c0bacb257fc1584c0985fa488a603cb892d56320a602c38f0d39300e96e96cf2e0d30060aa940a97ff040ca364bfd95e62b74b6f8b0091b7056c80b480b9016236a5fdcdff05fa30da5fcc3ed0d124afcb9b990497ef18243ba4bf582b615e25f9d40b2dc6538a02fc3a300bd2fc6b9b954907e52cfea438b3e8afb15f49294bef87b655da5f0c3e117c11c4e23087128857305c2158cfc8b8356d42e04beb82b6506a5f3c2290d912eeec4a8a54815302a4b93806717752f961e88a4297b7275c1d489ec979718ac7134bc5a59e5b5a5ddd659014e0ba400f821e832b430481c81951e792eceb9c98728e635c9c1518730975f0f444ed4ba185465c9a5c8d85514bd10f61c8843c92ef08cc4bb4b6b87a65112483c09f120d2da60668eb680730e5c01c4b67882a4a52355c1370d550f3631883cc92f30e4c4bc403d807a445a029c51100a5159e228856696cb1a0c8f046558c1619524aed51b039917a628c895c8bcf17a42f349af827226ba468d4e511a1110622984408d5708ac9a143cd879a4a92075c0eb08e21aaa0d3c1a701e92c4e58989ed072e276a5b1d52f0bb92d765a9831c96a30f5c5244717806e075a20dc6c50e2e106a46ac2a506791d9601b81d28a7b18fc29e45cf802e015c08940bd89da02f446a42fb8b9e1d9417d84bd182d2d160bc94f907092d0ea83834a940b3be4883827d22b92726265952909fd27160de940c91cb3d6c1a988e4938351dc2c543d987b2430a46ac4f108211fa646a92670fd125ce4b983531fb125ce4b98fe0937b5c8484947d58faa427a4d4c137027e3f924d2d02d1e5e06447ee498b81d24a0a4b9c355210525c68958ff3202524069ef890092d300dc0bc48dba176236c7cd496789c6467a2a9c5532125258e1aa9084892f374424b90a48e03007c01187010145255e033806b2be5242e75d90b28b3f167c85d49078c4a1464ba685452f751416282821e8b8346740b9802885f7170417d4901a1963e6c79f8feb27de002486948f99a460f4c62048f5a09a3ebc0c0917a91d3117c22b91ee91cb0d5c88f459f8b3e40f2471c1c328d12386c878384901759dc46b476590161d9480383552241236e0c0903c91af42ec76181851f35234e214854c918f3f448368181238d1d7e09b875e8dc71b8c8b7474dab9e1d32163c63b058d230e8068f67230644949ce915691673d2c8ae911905823d62371d1671eb24594371904a913f3a347678e9d273a3b6a3f6c0e30fd9225e44b8183030a3e0244bce9503023a92447cea90302060c74c480b8eca0d4c1a88fee8fdf3a6c0c18fd68fdb09d4b9647e9822e045403296988fc345f482781831dbd1f563ea8eb08fb3517c94683ee8fab060c81645c1857617022e7d17b0b9e44fa154c2970552180a3dcc35f1a351d3612f874d055d1ea68ac8f69230a403c9ce91268f1f22e43ee478b80c60f44250477d8a12379a3b9c40b2d891d7e1a98ef68eb73cec8448fe7214e4e7484c4755805a00bc7c447099fd2426c854908b273a3cf2366c7090d9a47fc22d91e28aa7154c815470988ba1c223a6d27105d11d0626194368e77416c0c18eee8e63038c16c972c8e13115c22f91e88d9b116423091e68cff00fc01e8f168c7b0f5c9b095948c6b117422b91b08b9f3d7c803939d2241170615f8f428b47414c7dc817f1dc9154e0c08f8a8a0f4ee4094450583ca202a25ec3d10b4512863d49500886756d4a9e441788ca148a20ac39516b9086e192839504350ff6192821a86fb098c31193850bf2180a17dd5b71e990b0e82b8fbb02fe3ba213ac0e3328612aa106cdcd0a0a37d20f9d0e30d2e42da094d0d70d2e42c204ac275213d00de04a812903e6339c1d782c307860df410681f302520b0c64780950786339c1d786ad19ca42ec01b8c012a922dac18297b10e99083604a812903e6339c1d78c9f041a3312161c095025207cc6628ce7075e334467290c50ff6201c98b86bb2bda055463d82552df2300212ac2fd2e8d08364dc8cd083e704a404a8007074e07cc7178e43287a198440288070d7e1aec14185950b2e36042ae820d1b8e1ab472085091be209541e3878f12c6) (ReplayFast.packedGroup 6 0xd04049c03702d900be0c788091ffe45e40d781a5209606c48ae80930006446401791731eb20b0403c9619016e032c89784cd320245ba017cf59058204e42aa85e722ce1bd43709619225e5a548b74003812620247ff9179034a412c07981b122ba06bc7ac803f1046063c02480b10442009c0ef984103d207941778f9d21f6112c01791670aaa45cc0a894d1000601c48b787711e8a1e2a110c823043d000e03c847108da45bc8b2800308124f12058c8230441024e8bc81a5209606bc7ac807910123ffc07981b122ba063c0499173017e1bd4370846722de44bc001964b2c3202c48b39119056e133449c46e3806e2b52233d179031e069482580930e7645ca049c8091ffe45e40d281b122ba06bc7ac8823031e0544233809301d221b2049c18f22f206940d7846702a2412c0d888091ffe208c8b786e30096024cb4e8e7125223b643bf9165092a07cc800853527620e34a2d8b95229d1dfe3bf87cb0dbe1fac7d646e3a2f206bc8b7912f10123ffc0d28f59031e459c371886108a200243e58fac88cf11c423684670dc521b6937807122320ba416088be8e7720247ff80f3017e1bc437380e902aa1574a97992f0e763eb489a9177310212b491d4861921e06bc8bc48238fa6427240fc4e510851cee39d886090370cac01b480983ae06ac8bc47ed828659823bfd61f088a3d6489784cd2c851d4eb2c952b2c6d1d2e0e581c92bfa0b7c17395128e7757848bb473381de5444198987c80ff03dc03f92512e6e05f2368c86d1e391ade0668f3c8cb3058c5d194070cb24bacb5685f30bd61d4a282cb1f195e141468d46379e4e503477045e781e60d5c09045c38c7e11122c8c6370426170a13ac7ed04ea2e822bec1d720f115be71083eb87d6001c59043eb953615bc61e83eb1c22056c48b8e068adf15bc54d8037164238846588d1d06be0e9c70e96fb314a20522b7c56f1ade15f45dc859107763884b918e1d1642363c54d4591953638447108e1f0b3a381a2bec56f1ade34741dc8e212e462c84b9c81552502381a2b7ce211a3a3874b7d880d249a2a6c4588e1089ab179c2be447f872e560a0cec60d060a1c9c3e28c2e82af0c145d580af83e60c144fc8157015e001c0ce4157860a02bc5c18157000e2b6a0abc30502ae2e643b0880d13f20e541e8924d02b250c45b7419d860a2b6c1ee815717321d8440a86bb10261c2c40686bd101e1e6c39f80af0c5a225444c830b06122dbc08f94992ae62d7c0aa940b071e0eec1ff8ba906ca2024c5a86510efe156c21b856e82af0c145cf830513f20bf45a482f521fa2e0c95f8adb02b63322057d30510261afc2ca80af060a0bf45a482f513f2055c56d92bf170643f45cf4157860a225423f88990612158cb4d86db260a27e417e80af099a204c385830b07ba2dbc08f9573033a055c059447fa75e4c12057d30510261afc1828b990a1216641828b990a12146c185830905fa02bc0c785912aa102be316889511324c142b1856110221adc3c386db015e135421c8ba4815f02bc23f90f517491ae62c987bb0f6e1f1424488ef2f35195e0aa92a88bab5c8c5f945058cc20ea434683e9100e1aeca2b447587265d4a0f9cdc71b7e29d44a2894303e6063c01b85d5173a141423a8d51269e5cdcb9c83ed02aa068c0dc81b5185a36f431d9407281243aca618f3d0d7e120c23e80d10b2a19a433680b11ba243a496190a88a0b0f241e885048bab195c2ea8a748caf0f5c68041f394ea2c641ee81f3173a17561d5966b1b85002e1ee800b28d507ce0eb8b1907ba36fc53a8dc3258e184c40689ad0d7a559c6e286230a9e3544a3e83bd03e60e9c64997372e720fcc2d1c63f30ee03dc6e041f38b1a07ca2a7c3dd258e205435d88130e162034382924d0c261424287839502b2237446080ad07fe066c0c483090276206a29dc3ab2ea514bec7890c28a17068cb9c4505ae6e354223acd0114ea36f40b1874b11610c369978e6082db28740b5ca13144e1b44508816b142e288c50d8a2714260f4496388110f8a2034316940725d600e451286d10a564eb432b8a15141e160427989f10c1a0c144bc864b0122261a0b5ca27142600e451283d1280e4bac9c38a190a0a499c5098a27143e11f431c838f08ea05b40b583d12616205435d880d249a501c9758823103e15dc32c852f06ea094c12d86b90e661b2ca61840107fe142c11a830c8a0b289c50f8a1307a2501c35f85d514290bee29592fd0abe529c29d420d841a14342848daa815b10043ab921d247d00c601b81b1034a0e1c24f827b0fa654bc0d581af031e00c405682fb188a1414c2285a3029e58d4155938504020d04a4d854f182631422a7c54d0a9e19e433fd6ab0b0d168ec2283870b4658d415595071885168ec2283870292304c47a45058cfe00da17dc49f05f64d548668149068a5a8c39d83f5112d0bee13d87d32a5e0e1c17d85a301c258d40a48fa90a0a3ecc11d818120b5168e1c382ab0e7607dc10f823a85f709ec3e9952f070e053cb1a93850e76518460940ad806e06c40d28387093e09ec3e9952f035606bc0c782fb116e02b40a7963505560d042d140ad815a2344ae793fd043d22de24f838726aa43340a483452d46168e828878b0b450bee01b81b1034a06ac0d7818f05f619fe9aa8635a19a14560a4834885f709ec3e9952f070e)) (q (ReplayFast.packedGroup 6 0x1a8493a831d09820cfc0238045105e01243ad481d814600549b28581103920de41980a3006e0fc2419c3c9106e011402381c9105e028c02b8055002e016402d8839022221dc423883f10660c7241fc05b107e0ef4c3f95e106f9211e41780a3074e220402b805500b2016c44186612d3e221a41fc82f1102028c02a801524ea21cc18293829073011402381c9105e22040518055002a0164b9c927510e60c7418289bd0776164444148378146015400a8059106e00dc1f6934f063649d412c89bd0776213a41bc3c9105e015c02a805900b6221c41788810c5a140c0518057002e016c9638811101a1f1435e933310e65ce4088887711ce220c419d47d30fe5784260435786ae21d2417d487105e015c02a9420905f063c0228047106520ae025804721a23fa486f886726cd20960038122904745a4817481d8b9e3cca1fec0a3127e26841fe89828cb3028c47f89190cb2243240bc62d29bd0c36982830c8ccf012c0238639a416632c8fc447f8c4208421b8cddb0d45096644588b505f223320edc6792141074ea7587dd128d05d644491f28147015c02a81dd10ca20bc0e9817500ae015402c805b03b621c4b7d862d101e205439f86bb08fe57ac1af885d09c2209405182f52c5e5e5c1c8881707da20da051c85306e2028c43482590c46074c024804500b6518cc1a95e10c7e4f2484b461f8c46015402c849307de0c6c96d449384be0ab415982d904e911fe0e98371014621a402b80170692044c9338839109a3dbc424437184b2028c434805700b20dc4234c66d2d5509664178871103a074c0ba83c910ca5bec182860d2dbe2054a78882b0d76171c33380a310d2015c00b801900b20d241a38113040a556c30d85450b69076e051886910ca015400a801b00b2016c350955b2a2a188440e9275063a20e421685251229074e0e981db106e0e3c0ba83c9014621a402b80550092016402d882f064a11a440e83bf2bd60d7c43883ef04b2097c406924d06ea17b42f988652c5a0bd4c1d883f109243d442e4469905e076c41b93712682205412cc82f10e25bec43241db814621a402b805500b2016c1de83bb10e220bc40e95eb2dbe21920e9c175002e005493b881703a6015402d805700b257ac0228047105e0dc41af89a483a705d4051886907760fc20bac175002e005413d817d008a011c7909667102d05d602b805503ba05d440b966702aa213443881d3107e18e496f95d483a70124344816d301e21220bac045008e063c0ed88231e41028e02b8055002e0054022804700b221c443280a3102e074c1ee92c7101a1af412c882b08d23c840ba9737103a0c74182849288d3028c1f880a32722219443880a3102e0f74963880d0d7a0964415805500ae074c022804700b25ce440e831d060a11a2051c8650d0e028c0b686ad06ad028e0518837109a2194304887100921a24973883e814720bc43288712df6203435e82591056493440887c50c5a182402a801529160e5c47b847f103a4cec42b8847049e187ca23820124aa171c051978710b5213e35680b690674e448124823831e4e421abc05500b20adc17e835690132e3cb3345b9a93e1e242dc47f58aaa47c23f5c62f2ef51f9618a8b5b016d1f2e17c8a088f1b1f94624475985fa05b2360c3950d811cf6762933b06d51b064c0936d04a91a4631282610c0516461d793092acd0cd617e93310b224ae42f283348ccf0d74201461981ee602a2a8c5090c5e1862289c75907fd135630584d487c70c941f144d58c620bf42a843e5902248fa163c81126090846316860d060a094ca75839312f21f74348416787ba33f20b2cc132185023e28686128107020c047411f8e322aa4003811f14ca0f3c0b28a37149e526439e924d02d252420b2c11f02ca5aac4194141862a02da08fcac7156a1c640b2811f14f218849d8959f02ce15ba08fcab5000e16340b2800715521c64527811f042228dc1dd8141204d0846554852b0e3252649e1873c82cf28dc52786670a520c7c26a4165800e1fac55a812315862b1c0b2838f0d2e0f945328ae30f9505960918ac707ba4b1c406848910221f14397862d156a214442787f5091e499c360856f02d2059c0b293870a5215dc2f985e30902530450f82fd23f60b1cbcd82c501a2144c3c68ac104221aca3facac7156a1fd4a0581688feb048c1ee8a7908f64b1c40684890af51fae55a812302aa2b0c56383dd258e203424487eb0d824d1453c46c1a4ce1b023f5c17907761f2e1de8a371b5e280a097d215025d1dfe1dd940a8e8b409407a8f968d8351742b741238d822b840918745077a188c5968b07166a2794a3e8b390c5a5bec407880d0e6e12243bf8af925ea15bc9338b1b1ede2ca23bfd7392e6e05541f995d50b462c723a2cb07166a279459b8609283e1fec90e874482472cd44f28b0f072a2ce4091816916ae2c1a3a2d6fb16711b065998b39166a27941d58305160e0f5c360473b87a211d238cc00713c91be623980650fea424437c84e30c05179e9e8824500465a3a236cbe9016d119e22e954088971d143554357863602da110c45d027e1b1a0efc04127a502de84e800303ad02c627795308007000c84e402f82962322001c18f10123ffc8bc81a5035e06c48258f5922ba03cc001911905d20b041ab802f0dbe1bcc38c8ec12c26089c89e8fad21f6) (q (ReplayFast.packedGroup 6 0x75cc4c8357114649a44f596fb10221dec1ac85fd0c7e277c284841128c652d484b86772b82104c25d88af13b9104631182cd12a6163c8e8435984ae27541de89d90422275c18f835f13de62641ab89eb2df6203c39f8359041620443e2862d24d2228c091826923120ff417a975713ba129c334936287fb188ca3194f505d90d5e4f389eb0422275c332825713aa0ef44ec89ef0c46181cb7d88110f8e1a841ab849303d616a42e489e886af095cbd689d484af27bc10889d713b25b7c4f5421193de27ac316835713b62ebc108816d04ae0bf44ec96fb10221cbc162821313d108464f78357042227544f58123077e188c4ec83f12df620443e283fd0d96277a1fec9ef0c5a18fcaa4970f13ba0bd4bab435784222754b5589eb077e188c4f797372e7205544ec83f32df6168c40689df091257544f14211824609cc4f7821113ba27ac31683052eae1f7490e96fb13b108464ea862106ae160410889ea86af27541ab83fd13c2276c4f789e3302a27621fec9ef0776499c4f089e307fa0f24c4b93cf02d90ff64f78c0125510d5e4f7841106ae0e3c1c989db07fa499c4f089e33132121e32b877e87fb10441fe89ea882318344f5435793d619444f7862d060a0d5c10883fd0b0227844f1866327f24c144f387210fba203496c84890b8e15dc2db85f30e350ff618289ef208e205a1abc30513de18b42fd862113ba12444ed83bb070a0f24ab5421193de504c4ed82110922277213dc35704f61f6c4ea427b87fa277430a827b2a9a276a1fec6870fb6500c4ea89e706ae49544a789e1162651921abc68713ae2f6ca1d4317aa9205b213dc94f2806279a12cc2fd016d000e00185c081d7000c07540bd800602f210ac0030ed107b600185ba82ef000c93f409d800602720bac0032701028e00181ec80e3000c9be405b8006104202cc0031295015e001872480ab000c94d404b800624ca024c0032c69011e0018924808b000c48f40298006121a00dc003005100660018070802f12ac8714015abda15ec23d81f2800b0e541d58b8480070054022804b0006001427c895504f6219a00ac047008a012c001800509f2006c00c8015002e6334024866b00a9012602480450096000c00284f9105e2094333920731c24ec44a04047800a000c025804531d6015c02389ce80af1d844068489008e61b44ca4047905e2094335804680ab01140258003000a13e413d882a808f0014001804b008a011c28481750da101260bb882f0146015c02a805900b6012401b88771106221c0eac661020101260bb80450096000c00284f9014601244b289610202244432e83b70746256444d894f123901260028003009601140244177808a012c001800509f2257c024c6ad31d5001613d800503aa05dc1f740058b1a00140518037000601540258049008a016410a858b0a7a51dc33f831c842b001487341d582ee0d5c2c641778b1a028c01b934f00b201540bb8317000a096405b41778b1a0124344858a800b028c2c68037000a000c02580450b161ab41dd88e10bfe00ee30084fa800b015402c80050d5a0c7401d869702ee09641f78c1322b105de002805500b20c7410a403b80aa016418e827b002a49d4001804b0092011401d81d504b100ee051805700aa016402d8b8f137900160bb80a30b1a00dc001805700aa012c024803b002e006c022804700b2016c13d86ad09e60efc5c781c70792187c10093a90bba085417a96a3000a45b432c850707fa1fbc08994ef068217442998ebb21021f541458dd128fe15544b143fd815a0ff210ac0030096012402281d58a7a162a0bbc58d00ae015402c805b04f60fbc404400581463a44391991126f5000e02b8055042a001400b801531d2075400181771039000e417821531d2015402d8523090a0014310850130de21d4440805700b2221c05180032a8a241443b4501905e085443e888100ae016402a805b110e028c982880d091221ecaf7887e842b000c02b8055042a07741abc05700aa0114023805900b62e3c0e342158146000c00298e9006e604caa283bb0b02173c6e04005814600141ab89cf126e272c1d18995042a14021abc00506ae274c316893b014625fc5d8899886af028c1ab8037000a63a4281875b127e24ac491873921e204041db89210cba224c92a892e8eb7028c1d187398c121406281882f0ffa20921abc05500b600140018503105e028c02b8049008a0164441888710f6182431683a30e724e64c628874800b01540018049008a016435683572e6e0c74174800486af015402d85230a021ab405198e9105e00dc1e388812a920d5a280c0030146015c02a8049002e011402c827b0d5a202c0889737279e0c5c002c0b71e96222c466400380ae0154025804500b2016c1e4800502aa1d6c29198e9090a20cc0de8e6b0a022e3c1bf831b106e1ab400190e72cee4e143f28be90f7a2642405c80b21cd20de02a805931d2016c29184850096001441981bd1cd6015c0518b8f06360dfc02285011cf600dc00b80192b3e504c93395e1095a173cab49385069219dcb444833a72200123adc00500ae0154bad400584f60054051883726ca1d6c419882f00aa012400b8045008e016402d852331d21ab49bd859f29de0f149ab90e12a92374418d8004906f55543adc0a300aa005402c883731d2188440e84f324ba) (ReplayFast.packedGroup 6 0x2dac2df852b07660bc42ad45d58822074c1dd80811c460fac0aa838707924b1c40a86bb0a762a721f5d60b1c11074e0e985a117820c141f583150baa0eec5528bf311f20eac000913f212655a43e981a32a8e08122eac5a12ac50fae0e985a12ac616841dd85d483a710441f581d30b924c1440888150f8a1aec31986410cae2c8c1ee853b153d195e56e80b313f91906316850d011e4ccc56e463383a6172498288150d762a7c01b83bb2e46628429d8bbc83a7181c0e9856b8fba14c690e930483a718b4aac864930be074c3108c09060a1b0c5d6443d82e6012ca71435997922f4c7b78ba680c35e742a28060850b165cc7287b6830f307c6148c23184a4c1440986bf10221c9c316816d050a309c0c380370f22165c2ca8c190a0614242af8c1b183a25ac9338c2101220e3c1df93e9168e17ccc9d428582da30a4612819b8f0a4c120ccc3050281061e2c68c2115ce05e40b681d71b0d002e01b81d700160fc40c38199033633f40ac83cf28f1066e0c3800b03360e9c1ca8c8e833700dc00588f307e2075c2974199806e2c3457e8b15166210f20c3c03700160fc40eb81870b1a56aa0c3c00b006e0fc40eb8aff0a5e00dc1d3839515d9002e01b81d7091e09cc1de826330fe499cb5a800b0c5a061c0cc8b0517fe331c92d8cba83330ef493382632d6a00dc0eb852903362ffc0cc419ba53a5bd20ccc52915d60f5c42c92a915e20554aa48358830f00dc2b7828501662c0457983a72b0102ce365862d07ba056c30994072ada2634288850f25d61afc383870b0a6215ec2ca81990336120c09c856b0f3e1e8436d86d30dce02ccbe489050212061a005c3bd006e499c13196b503ae002c319852917fe2bf466d8641277918ce01b8cb91a462c9c1d383d5215e42dc1f995490b1d187e14b95128017002c5ff8cd08b9f050c02445bba06206047c845b7946a298cc2987f08a470e9cb0b426184c25cfa282c0453059129e316850d298512463e2877b0c161274325809105ea518a23ac51f27350e6e4fe873b14bd074e6db8523185636ec0e98b9b0c5a1244408872f094e36d20e9c1d30b6e353a0e9cdbb1b6e14146dc839b03a611d45cd45238a0a36e46db8dbb19fe148c2db8b9b2dbe32441dd9723162e363c53945b78a0a36e41de86230b061a82291ccff092220349268d4f04f622c453944919b6e12446dd450599fe36dc6dd96fb101a1af4304941f14e5129e5b58cfe89235bec67f41d38c5a074a23ac56f1b6e29cc2a78b17092200da1cdc3d10b8e36d43198db70b924b1c6d988150d7611d45cd9447073629ca248c58309e50e6e6488321073600dcc048b1688ff11ec286919884f7002c6b6827b071e104470c8e1b08fe32bc2538bb71386385a23fc4111c3638640058d6d16f6346a208ca9908222c7c01b827b077e2edc70b85051c35104654c800b1ada09ec0c7815903ae05e4164d03d0d2e40da13dc28504f638641649515176d0f962f68ec48593386c13d8e19050a002c6b68e17092211fc6d8427b801635b41cb86871c361ab413d4285801635b414282c907220e4c1cb865b1c310b2670d828504f7002c6b684110ff63e84a3a827a850b002c6b686ad0d260a1470d856f1c2e14145db862d001635b41e882c905ea0bf461d94630b76024420887771a365aec2f285f3093a36c4aa483e51bcd104600584108593002c6b683d108020b243ab45058c5a002c6b683d107265942280c3cf08e90a161ca8a9880172a64280800b30fe148c2c1400b8b6e30ec0058e1705fa14145db831504a20eac30680012ad207ac14287270eba0eac3a78e1a8a0316dc61d8e190a022edcc678e1a8a03386c282894f1c2638641d7938f0ff648742db85008a0b386c2db8c3b195e0e9c3dc8fc880172a6400585cf1c35002e70d85b7187600dc58f85051c320ef40058bb68ba326440a045b79c362a642db8b1f006e5c8c2e7c3b907762edc70c87db257630322dbcd1b1532385c6c796fb176e205435d85b72e7205549408e048b83194c1c995868b7714342848db12a92379a291ce171c36346cb7d88150d7618b42b783d7153216dcb9b852317e21df4a6145b7995e00dc1af83a72f2a2c7a291ce1b07da30ec4a78e131c2e218c70a45019a361a9461d44a79c3209ec3fd921d094e161454c85011ada5ce41dc973703464d1a280c27b05921fea253d599163d10466b682c99172346a13dce19218a385a12bd09b01a63afa108c21113da27bc13d87fb243a62544ec421184ae05b410889d713de0b244ed835786420e44a7342c993de095c0b6863b0422275c164815506ae0d661f98eae859327bc12b816d312e0b244f092a913c50b264f7825702da18ecc4b92c510221f1410889d705920d5e4ea83a505f258bc4ec42c9824627bc12b816d0c760ef493389eb13ba0bf4bab425786ae275412b89db0422275c4f783d105924d0440a92c713d50d5e4f589ef0c5a0d5c12f82570422275c1ac8baf258a203c39f89d907e24dccc6843e58c5a1424a614359824627bc316825713b608444eb82f5175e0f9496287c5101a5d5c92689dd1d8a55242f287eb13bd0d5e12b862913d218fc4ef89eb13de048c351880d249a203c39f88110f8a1e1c284821113ae276c19089d907c20e4476298d12d4a17ccc2f85bf09a1095e09189ef04ae275431183bd13b2)))) (q (q (ReplayFast.packedGroup 6 0x1c6498288110e5e1c9c3068305102e143428482c50afa05b42ea8abb14ee148454445d58e76298a2e2c73b14b915f60ec87190a1a1424306830504e618b415b83db04a24cfc0cc94f705120a1c1c783a503d628d419ec66d068d0b16298875683b30f740ec87af0ead0766162833d03b22ac219ec33d07ba18b4962880d249a15f49b888130e160b140c78a6d0b520e3ca058155110915f6162833d14ad140630e86c2867b0f7418283ad08010b162be856b0b8e0b149b1868707ba063c1828273023e0cf4280975308060e3c1ae955b0692151492d800114bd15f634383dd060a09cc316811f258e121cba98811071e0e943e29757145a496c9338794858b16a40c7830504e60b140b6831507e615f2162c393074a171434383dd031e15ac31695e90efe4b140aa88130e16047c162888514a6172452845c58ad628e42e48a3a8b530f74b35456b8c1a0c142b5885a823f047c562455195661544557447f88fe12ba2d1c9d1000515f62be82108adf1544b9b856f07da0cf4554456f8aa2253c555816d10c62ab22a8ca61098a2ac44e38a4a898b298455484af14961cbc23f816d079a084c55644879466292c2438811098a2ac423f8be102da1f1431682fd2c5e5d5c1c781f324ce2a5c2f78aa6898b121cacb880c895f2044243d6fb149511fe525847f090e1f3455687f304161f14aac81f30f0e0cf43169549150e1424c2f864d0d4617942f1860705ea20342698aab249a02ac17483c907da298499d8ec5071e6064519447f94962ab419e85c70b922aac20896fb03e620549db86bb152e11fc4ff9549150e626c553448793fe0cf45259305102a1aec23fc73b2dbe298451983bb2e45104652583d7094d0cf610881d72be20844982841113fe075c40986bf0b1a0cf41f995aa8823104496681f3260a205435d821114960fa423f9267152e5b7c5198487154d11fe1c7975288231ab41f5c1d706b3163487542c5956618b410886a3102a1aec40986bf10221f1455682c513fe0cf6047859703e61424aa48a86858b4ccc28095930a1a14245308aab03e62a1c30d86c2844708dca3f420f817229620cec5c915a105ae35687e4818f120424186ae815f64ac36240a983a2072c06d80c680b7047401e805b2ef2551c93380a9006e5ce4a508ae317660c54349866d0cd20d1c5ad8dc1137a15143e996888153016cbbc926715aa2af454186830c1611ecaae8a2114b228343eb8ad080b70eec01b8ad52df2016c1dd803714421d641288a4114b2088c568405b877600dc1de8a0c807b047405796f901520ef402d8037031e28841c7875902d6183431683db033206744138a292df6189ca78881106c60d94393872f0f8a623c99f979b023e01d422f803c833b0944316838f2dbe5fc44088727033a12bc528416b8c5a27ccb1789f48153016c1de8037141228f452a83d706be131451183ed329261040548697230a19e49e8854a81534ec48c580a9067a4f6450240af823a016c01b9779015e288c51e8a550d4a203c39f84e11cc102bebbc811d00b600dc0b683db023a016c01b811d24ce047c057923f102a1aec40887c5315228b41af8f86815f1354522405b87765ce41c394a115c65c8c933954707160c541e4869330e63704334866d0c0209bc2a2810d068e001c02d96890b6a26cc962843500de019c3e988110a4a1f140b580af041e1434bab85070eb1083e1078a7b0c5629f2107c2fd137902be0b689bd0a0e1434057416b93664b1440887cd06b239840b58a23243630c20b5c5c51a6648bc684411d823a05ac1dd820f2e460b1461f83db07d65ce45df923f102a1aec35a8aa087d70474162816b0776083cb918c3f07b610440aa89171c190b1608e8e28841f04742088b251c520f74a0392eb28662fd4550416b823a38a40b58cb708222c941ee8aa103ae0e9ca438bea82d700dc550411d858a000431183bd08220dcc350858300162a945188845108229243168b512b2a0d7c18f880f0c7a1cfcc688a971ab25f64a4c93e9023a2a142408483001a5524107816a858b00041de84112e6e5ce4279894f0ade0f240aa98250b0607ac16283eb1c1e5314af68deb0f5a55243e28bcb18810fae303898d2fb2486432887c10b52172470542c587d6388a0e9d0e301674c4c85b40018002074c05980811c4632ccb6f8d1e81670b14000847f058a00040598b6087331a5c05b40b388220b14000856f07322ff46c780b288ff00dc5b043998c5a11fc16342c5858a15bc5e0800119720e94182861b154a00dc0eb8c030aa237ac242986f062a62ac3f242c59782000465c83a508222a9401b8b2703ae056c4b7903c800310441dd85d5058a2f041828001070e0e2c1348315154a0eac8499449229500061628bc10ade0eec934861b02aa00041e4860d060a2a94c1283ab0a7607ac3ae87270f8a0e643f58c410b4637aa000c2c51782183418283bb0ade4f3c1c283151882093c13786311c1e57b432a87ad1b761f143248aa50b8e0eac000804a858b0eec2b782c502aa582c31983c9279e6282319d2190eae18ca162c3bb070e0e2c1e4824f04d24b1c60488150d760b14b058633976a14ec54b42c587924b1c408872f0c5a18cc5a582c516e6084c5de4633a58e205435d88110f8a1cbca03879d0d7e18b430692d9266614ec3f5851114322a7c54b95db058a) (q (ReplayFast.packedGroup 6 0x41641cd80cb2176039c05b80db1eca0384775802b0822470c22e841b099a01a426791b70886009c01a900b0322019c07980bf04d65864ac282b7043a448a135d0bb07360384775814520b2032c07380b701b63d9401584112386117420d84cd099e46dc22291b3092a01a42218407006a402c0c886df0ec609ac2af8824883700d4805819101e6590c36f86f32d16589c11b8229236e104e8e69299224504162a08104882342ec1cd80691d161dc21f4cc1523990e6eb0290ba828b42ec0a281a52395051685d80f7239651245a2412bb25e46f2082c1490ae903fe7a3858481333e1482c404788d603fa01ad1cb217606aca1690bb035600d40238eeb01aa641c8de4035806a3bac023c411217500d60a2917f238604fc20d841320b242ec0a181ab006a46dc1f4812b131200940768fbd29fa46f40238171092a46cc1cd82072c1d011e015917f238604fc29997cd0736587c10396711eca1b14247876a806b106c82c8077005605148bf91c3027e104c85d81ab0086114c02388fd26461b1c36a86eb0ece582404c8273091e10dc29980f51f7a5f3401a810522060caca6e84312b7647342d091230b7e174a21bc14522fe470c09f84530056010c02393230dd6106c82c90bb035653fc07a8fbc808f106c82c8077082605148bf90bb028606ac11a823901ea081c8a791cd0816011c8de441ba69642ea0a2d0bb03560512209d0bb035603d47de90591f0a104607088ec881746ccbe686d8840f45fc118820722050fa622e839329fa46f21edd2690b11088e8d99683007e47348d9855502721154ae68223229e1154015843f091a16fc2e584cd224651fcb0e80cd1ec9088e22a802b01a6088a1ead6592c6e189425282932c6658acafe43a580525e12103d17f045608d411c9123229e47342378025040d0e6e0218f1f2c3e46da0f6c34127d9015e0f680570c0a5524ae94207840e542c237810d06910a7614e85af31610e4e2298459236e102c8d94171a42653fa001c171037a000a1b4c4730a3200620f3c1e705f74edc33788d283cf0b1417d8ff5276e11cc30e84292b62146400c810f03ce052433486f921d50c768988f75203e45c49ce919285f710a41628ff50c3a56c4bdd82fb12a24edc2c0831d01c60384356834129a90c762ec990c85f7019408788cf24e90b1630e84292b624edc24284c9264e039493a8473321a007c2b996fd021e1522144c2470b6258a4a8541e9881658fca9f96c103d2135c30142858c9e0c7213fc1831d6905be1ea8d3e823f2b0c563862d02de2994456811e82df2b1c0b78a0300022b0a0b7cac3023e2b1c13f973702dd09fe5638ac3023e05bc5638ac30c5a0f24962880d0d7a047c4a78faa84ef5cbcbe4425da17e08b60de90e2813f01c412f8625200a0ab404f81fd003107662c08429111905be0ea8a36812f08b40b7930504ba076404b880d09121af49f293871575097611681d9012e2a8c9748a9882df07640b780970c5e182c56b8aa50cbe5a9c9f2825d2c222b2c40185c7141a1dec13b422d845a025c0b78285158e09fc143c287156509fe23c862f0c1613442dc87830f02171c3bc86bd0fba22bc24e8d7d0d1e192c2098acb04fe5704506428788722b42142c22d0a66025c0b7828531ba2b0430588170ec220443e28bf7046e11e4317878709a6033c268843700861dec24d880d0d7a0dc46be88af0ac6106a142c411155108b60ec848f0a36025c0b78ad7023e1a041428e83050e08b416342878c5e295c1f494c2850b123c2c34277ac36570212ec60b178a4f92128c00113f908b623c862f0c161dec3c387c50bea12749cd82770fd50766343811f012e11e4317816f0c1607641168001260a023c408877b0f0e11d424e422d8d0e047c1168acb033a182c87b985e845b11e4343811f0c5e46643dd859683b31a1c26a811e833328040008abc812f2a54547816f0c1618b40cc8a93260a20443e286470b8e192c17a979b02da1dec00089fb0c46599454685b5082607641de8a5d07a20664549800113f605bc98288110ef6182c3e2979b02da18b432582f50c8e171c3119665151a16d420981d9077a29741c79447145e17341858309102a1aec406924d107a20ec76285f304ba1d2404b86d50d920da41ff41d98c464a84a31419982de2a241428a8a82df123c53840018002014e40693048003566c0ec8211000e0004558847f095e05b4525872f07b61f445564001858a148400080530e7629b2029c1d90e32183418288170a1a4c14408872700a614242e2880f0f36140c108827302de077c0cc93b1018251dc737839a82df076438c860d060a205c2869305101a4934029880f0f361e4c139862d24ce05bc1cd83d10726094c2e096bb10420bea0efc621090a18341c7869728820244144988f049e503c0b6416f9062076438c860d060a205c2869305101a014c28485c5090a14ac40986bf0912203c3cd85110ad6117c281827324ce0e6c72992fd0fc615e41d9843501e6120c27b816f02da1bfc0ef87f880a71cec52d40018a42076438c930510261afc4068489101e1e6c408872f0e4e183418288170a1a14242b582730c5a15f40b6819907b609443fc8729267e5ddc35694f705120a1c1c783a503d6000419e8a2c800308b493380011ca61f8c1d985bf0902014a2bec52103b21cd4108452183b2) (ReplayFast.packedGroup 6 0x1b601396372a9600dcb9c83ef004e5964aa581ad2c6e00dc31282d705be01b415691c9068243fa036c0272a9606b4b2c81c5037e03043a584a905ae0b84b1b8273324642247f380370656426486390d720f6115c06b88fb026e04d4853833f1f29009e013806d206d014633690e6804f014401390e3038a1632028c02700f2036c0a4991c8083236cc248d88804f01e4ade8051008201e4036802721ba02640438ebc813308fc3e740278cd6009a043c0790082014403690a7010e3f9c07993e3217e3b043778137007e119c86b80df013202c611e9552813301b4aef4087846208d483d88a9213101b6036807880a301e49fd80db02921d94043804100a20b4c61a4087a7f6036c9a940518fc201440c1941d2355010603c804100db05249684041808201e49fd9089067e429c0368351217d01b6043807900824fec1a1907b067e429c118806d2b7a3f9a036c18f065601b2043c07900824fec19f90a7068641ec118832b01ea4f8c7f3897300db03cc821404180f200dcae3808727c63f9c020806d00ca05340a5809921ba429c08a89731606155487190cf2692588a020c0792b8e021c7f380f3211201049f18037004e045c08880990196037c06e90d7213208a433690a7026e25cc09088790dea1bbc20e969b21ba150c863409980f2007404395c7006e009c06182b70cda3f9c07993e321124fec853897312121bdc38e822720f6454445d4087810e01e2013c02723b9022656c816302b22b7a013c07921ce3c1c0c18027010e0cac1a1833f2212466c0d3902306a6466c11880f30326410a043c14901b61d9203cc72300f206bc7da407983ae1c8a03bd6332bf9014676a8ef307f23b7a01ad0bb006a032c0288f6501a2033406791bd1dd6453c8e580732a5e259a039cda10ede0a4ca89405180a2552c0d791ca80a300d477580d5237a472c0d784e52622210a01ac07722fe014409591c3010e157c8e590bb00e63d9401a900b004e3ef40779355016e02240c781a5036202fc82c91af0dea01e415f97f28113075c85d4077804e04ac04397cd00a2470c2af8077237a472c22e90bb006a402c7de80ef005a0d74103875f0249021e85d80352016009c7de80ef026a021c09591c3006a402c0448555236e01dc8de91cb08ba009c7de8135005a00fc3759323013245fc399822b046a08e48819123229e47340f2990b01620a7494782cb0c05026601a900b007e009c7de802d026a04ac8e18077237a11743759323011215548db90bb26aa02dc11b82290825022609591c3239642ec0398f65006a402c0138fbd01de022437286ef028a02fa044c0352016009c7de813501de42ec043c10702120cac38b4077a39642ec03b898b236d01de043812b238600d480580271f7a04d401f84530aaa022404c90bb01d201dc8d9851b091e570c27f40898a0604ac8e180271f7a14ccbe68537238e12b41ed8f54810f03fc01a812b2386402c04391b70aaa13340138fbd011242ec0748135007e026403b91b32b9a123204cc02d28fd022609591c308a646dc043c4dd239501ce03991ca80ef11ac0c840738256470c039844d08ba207c8de4073810e46dc04491bd217606bc99a80db20b201cc266954b1dd602640b880510256470c0138fbd006a402c0c880ef026a00b401f817f00ee583c06484070acd01ce06d812b238600d480580271f7a0314a76802100e63bac7c2840b013203240c8c225040e053c00c40c981de04d4016803f2d161e9204cc0db261d022609591c3006a402c01384e5217606bca76881f1dd611ac23997cd0445021e85d809909e2036c3d181af135603140448eeb01924164043819108ca207a0c8c0352016009c7de80ef026a00fc8de91c702e2170c30184b92ce2103c29985ad0b660fa4b074171825600d480580271f7a04d48d997cd092a05c2028c12b238600d4805811f00a2472c2aa91b70322026685d80271f7a1e8c4d58098832300d48e590bb1eca402c4128145832e0496a2491ae80a3047c09591c3006a402c0138fbd01de04d40288125028a089407f85690f421b9c084832b0cf642ea0a2c11f00a204ac8e180352016009c7de8135005a0ce2092c11f00a204ac8e180352016009c7de8135005a00fc2b6917f0256470c01a900b004e3ef409a820723665f342b4879f0f421bbc37385db06c2132a028c12b238600d480580271f7a03bc09a805108ba11642308453072646f48d991cd236e202c10a917f028a049437b874703224e241b54191ac9a4be425685f0828b00d4805835503d2448a095d1cb02564cd485d412ba17641640a280ff025646f40138fbd02a2064417b951d1f090bde82c80352016009c7de80ef026a041c8a186e50db61bec10881af03623d948d7807904d60f7c4a44191806a402c0138fbd01de04d401f818f0322064c7b291af2c1a495c4c288f11dd63e1427880b722fe03548db8235321109ae0689618828b0adc85d814501fe00d480580271f7a03bc09a826b1eca075c0c781a520b2586436f86e9020e206c084426b835e598a0a2d0bb025646f406580d12f4a06bc7b240ff8a6603fc8e3412bacd242ea013d0bb025642ec01a900b028a41641cd80cb01ce036c07080b71eca3bac0c8802b0822470c09c845d0836133426791b7088a46cc01386f10dea1b4c37095f92c760bdcb0c4027828a))) (q (ReplayFast.packedGroup 6 0x57e422540119d7e0044864432982aa0f24b9182052e460c54030909a840b26445ad97d901b901860eb8037040a0184a5081a330250816aa281a315c5018603081d7006e068cb9c838b04de5a0402d83c92e460c54003808701ba496c5ad4087a092452c0c18ed680c3075c01b87d32b6a5cdc0308205067901860eb8037070a021cb9b83870c0217fc4e888c52b6a168c19487d30d26018421186692d110ca6a71858308420e920d3c1a713f909fe818827f0a5d0c9e5e7811e863308dc01580d30e262362160cf0f207e0b0479242f79eba3c441988f4085c344fc82281831da507960f283692635023e31f808280a7350c5288d390a621fec3ab95671a82014c58483dd011e153c309853b1a0e33d428480811a2a2fc4005405380a6122401b87fb2ace35043da8d3102c2611c67a8d0705c20eec04092672e7252ac68f42e185c231d41d880370b522c22170c2730c42504c1dd858117e60eacb918c8918210b5e470858c859714cc02d408781d264bc04342c7a22a3d2415d8f56858b17ec350826d04c6160421e42bf849225ea15ec3d714a90a761e2803482a30f0c0a8429787960f5c5f2428382da2fbc1e98a58847f00fc0168c64847303dcc3a4233806e0562118c089060a0102117c42f24ce10b2104c5f7041108a67ea8f03030a00d2113cf0f2089088eaae992928010856c758214842740848998355232d081e1318385040e084a10ad1ed0c723792109c37d1139081ec94838a83d35c8ca83407f80fe50620d3c1a7141907969db84290c3a4c6c26484732a65069e5048191034e282c4df81e503ce4b9c4fd41e58102069c505865d020228220d3ca090c5a00343109267071e069c04081e50ca61994351815910222034a0987c5249a27dc08f83d129ce0dd40b6824f03d227ec242940e83d3535ca21985e83cb069c040859b141218840c8800d260a203c0f4941313ee131429581e483d305644ff8081032214ac5b289f483cb037c4fa41a7940e4edc2e3800d058a27ec3cb89fe8323066455c40c795720004500400d801a064455e400d832229640c881a706e607945068ab30a56185c435886f0d06047c3ed83ad0ff620144039229262e1afc35d8a952bda1f8c1d981e709061204565865d11960c9c19480c7001a1654bca895b0b2e0d8cb4d41e58b02064456b41a78322160456b81e5034e047c2c0848f0aa214ac0f488030ff6201439387c5262e1afc9bc87e313f617cc2f185eb09060e8441d883d13f60eccc4e8a91060a22f496c93332e0a08cc28794f283d32e54a5f90c5141107960c88a6e834f0644506819114b2079c0c88acb032216045ca938f0ff638ec9b88a6e8323069c08f819103d2081c4fd81e703ca0202103d8ff141107a60d381910c2e4b9c0f481e700022a420f4c11f0322069c0f28aab075a05fa0f2c65d280604043fd921d0bc1069e0c88a01034e0eb418c41a78c5a2ae20c8c58114160004569417f8a564fe43fd868f0bbe178c9f4415982b228bc0b88a2b148228d41e88829146505c60d3817f147e05c42c0819082e305645178a35148228c40b8938682ff290451a815902fe28ba0d3c159145a025c51e417fb1fe28f20acca351482047c519852b27f21ed40ac93bb1461056651a8a330a5629040ac81a702da05fc51f8581145a4eac0b8c489101a05c20bfc17f1456290451a8a330a5605649fc87fb0d0e500c2c385011471069e5208a35146614ac0ac93f90ff618ec9f486a308f6204451687cd0b0228fca018a39276e28ec2e39331145105fe5208a3502fe00e451f417f823e290451a817f145a1214519852b02b24fe43da85811462157c2c98503032610d427b816d12fa20443978a29147628f410983cc8327157c7298c330f3217acc31417f946a2904519852b27564bac40986a71451056651e8a4102b228ac0c88a3f02fe28d20c8ca3d14820004c3f89f282b328f4520811f032228fc982800107a220344f9924d0c461a841c784a7145a55240ac4191948228d451e817f8c5a18243fb8a2d058e1f140bf865f0cba28c43218a3882ff04045204175a60a4aecaa64171b12a28a20acc16d26fe28a20a8d003006905362c68d7a828b0c542364135859a0c52095ce9f1dfe155477d4115822a439ca24920e824b0c5405b812182da1d643e54115a1ce075c279869b24ba1a7c1dd87d31b3a127c8ee920518262f5c3c540ff8342075a077d12922b60af47b54079829e01e206fc685069d03765a6878c81b30f4c19a40cd8682179a064c5bb215d01ce07180728107592404140c588b625da061c3af050501660148058817f26c46d040998ae215cc00c407982a24982036ccfd073e2e02028c8e512e1009e013954b004e0264b1b8079006e01b4b9b95bd00a258dc27994ae80a31fb40284099813206bc7f380272c6e01e414b96590c4a212cafe82b7006e03640d7832b053e648c05f833f02ea426448d80c3045e41ea061d6372cb2113401f82731f2a04d406190d701ae54dc9e6867721cd030e24784b105ba11c486390cf1392437205fc1af004e58dc03c829f00da577a04cc06d0396009cb1b8079006e5cdc27980d903ba4d4c0a494ae80f3009c03c954a810f4d4c1a44079804e58dcb2c862501b201e40ee81491f9e231a03cc07900da4724ade81ca80f3009c03681af217e58dca5c8fc71825) (q (ReplayFast.packedGroup 6 0x5aac0ac947d043251d404a8f9b06be0cc48a1907f1fd60a6447142cf8cd65aaca3e9475006600dcaec82ce85ff61fc165858285cb1cc41f742df83ae00dc9a7806085bb3af428f8f3a859f0ef40eb82dd053e0b3c16e94f503ae0fc4c2283d885bb075c1f881671d950b4e29494070bde48fc975880d0aee49342f98ec514850b3e2c790ea841b2ae44c68ad480c7083403142cd9c02359c0b08df4841b08342508161064d0b1e7388b5c85830524b0396bf1f6101c61df952f2a3e01c49aa8514802717240094287850e2a5215dd26912250aa6339834885472abc0cbc1971565059e4798aff079e059a14ec115077619ac051429386563b1cb508f8c85232b54535870315410a3653792d514b103be0778afd079e323a133c6a10c42146a12bcc0f2239089e160822684a34cdc05b424b87c2491cb5c4219871e51d45b3421787ae291a0facb83170a18849934095812a42b20f8c6930d2e592485b89cd065e3e5a0dfc3211fe1065e00089fe812f025c07a415384a22a820a5c31504b103d6541800113f103be1e883dd15d903ae0c780f503ae40e4b6792dd01ee006c04680851e7a3fa40cb90c1281a19ac33690a107e6028c34982cc81ab0efc1a440c587de304c6b840bf972a0a72058c05116150176346868f0ca2194c2f2805d06f502963f6892d035613e40a195c880fb227c7694077a35a068c85b4073858e03ba027c0271e7501368128360802f1174b45400f801e0b4c05894e1002e0a6cb1b40178162003c169807d29c241f4050954b216e005c854832d068e08ca00bc0b1001e0b4c03e94e1014242dcb1b82932a96596483e801721d2085c1248233006e052c19993391f2e4a2408b9267276e1094864838b0b4a58f2007c0b1009a17dc05285ff00ee3cf4067909b001e422c11e8362809b02940278273001e422c058801721d20134039909b019e3cf403e9659051a540c24784b7094a1a4430f90d1219202fc85b840920fa10642d2876d0e2a07d4196971d21510296027800f211602c412f80a51e7a033c167909a814b0b94a899658809f003c84580b1009e3cf4067909b047a0b3c308404fac6e02c2007c0b1001e3cf4067909b009e649405282a3252e43acaf08fce814b003c79e80cf21360c54027c0d52152029415b800f1e7a033c84d80b1009a032c027863f05b2451486090c906a2086438f87b30162005c87480c52d4641f206ac00f1e7a033c84d80b100e6003c79e80cf213602c431f87bf296a03ac05140a5802e032cc6b804f09be105a027c00f1e7a033c84d80730161003e007801705ba635a007c0b101aa003c05295fd09b6013c84d82a91cc20c1c17f8b54814b0354058807d01961bb406a80b10c021d4a007c00f009f0f54058400f816201f410580170196426c02790c1014a57f4b06828d1a8a13340c781bf21a240e47f480f30882437c0a9800f048a41f418581f0814b0354058807d01960b7c376404fa1360aec06a80b100fa013c1858c62809f426c1e4820b0162005c175825f04ce0294864830306160fdc02790b711aa41f206ac0b10bee17fc03b82db21360c2c73040b1802e3afc35b80d521b2092c16e80b12116635c12b8e61113a188c14886a106d2136cc1684e7251a304c3ec90c086d3146ca8c84a32c550a463118291077e0ef4b19851b2a42002caff82d5852e4302058cebf0d6e095c06580b084973afc35b824b01aa436426d932b04ad092e12b83151d7e035486c86b704ae58ac99b8ebf01aa436425990e2802f092c00b909b04ae033cb1b8f3c8497092c79e80cf2136005e02b8016859f0b54039424b802e092c12b807d26ca438a154c2a92141092e00b824b0c4a0b3cb1995d28497005c12582cf84be0da2125c51d09b6139c12584732312177200bd0d901aa3afc1b5837529c20b4c16d829f05460a6c167807d002e1f221bac2d321b20354b1b8ebe86d7436406a8ebf29c2092c959436984960d8e065831a82970ccc1968f97029642a20f8c0cf1e7a0bd412b807d29c207c4a8190c883e3422c0678f3d05ea095c02782732c6d013e87485a5009e01342eb81f0842f085c86c80d51d7d085e10b94e104924aca169d0d901a23cf210bd0d929c2034479e82d32116035475f82cf05b60adc124804d065643acb7f96a304e64ed4151907d2992078438786cf042e19dcc6b84eb242d0d860e4821086ab114c22c91f30ee6479219cc3f5216d0cd62c3800d0b0906ce0ca85ff21c643ac34b833503660e140dc838a866b56f48758195006e438c34b90b7039e072407b866d21520ce4b91832902e60d1c0f481f703fa006c203801125660cd219cd0e321d606540e785fd0d260ce416683ee867306540e7833905c60fba19cd0eb032a19b40c7870883670ce407b8195037206cca134339832a438c8758697221a0d3c19c965924ce581c0e582e707dd0ce68758195039a07241f782d90cda0ce21a7d0b71f2e060481c4339a1c643ac34b90b7215256f41fd8552832b0ce40ca83f12181065687190eb0d2e0ce40bc910d2a960f240ca8afe867317fc87190eb0d2e0e1487190eb0d2e43ac85b83f305b219b4854833587f6426a11cc3f10472502a008c061039e07241c1972321d6438c349832906fa0acca46803706563b84a828545068214cc33486cd2152125c78a908100223cdc8438fe31d72) (ReplayFast.packedGroup 6 0x188cb01992f05620aac100807d0b0214d4aa18025045d01f6005814903ba036c31181d700e200dc1df951f2c060ac413285f9270a64bc976803109fa0fbcade80a880e34bb400581d7000e063c3e9862304e61544059823309e60efcb55807127fa027c2c1849f017a518c0b695710cd619a46e0866d07de08740a485452b7a42ac0ee86cd0196036c461807d044e3c542b1802b015d02f63e9952f019a012204fc00b03ae02cc1198071077e54bc31180bd28c6027c066d60306de035205ed2ed0016075c059823309e616041df80712d560fbc05e866d01a902f63e9952f03ae580c160992f2a864e142fc81af0b16009422384fa81674bb4005802f0165014e1de8222805f0cac0eb80072a5e02f4aa4858b233e00bc54a8ad531de2964284835f231d00be2a88297247e203c017852b019a0b4c5218a55149226dc029858103b203ae2148546817b05b4ab8804d017a0d5c52180cd865617bcac0988b172102f60b6957114de0e44b188e3b0eae498c52c40b38016075c17f8032809b2af41ab8a62806700cc55e8a6307a200ba019c04d0aa20cac14b98ef006629bc52c97e50e5901362a883c9005e00cc5418a6f14b24eb41c8835f0a2500cea0392eb275a296c2918be3148900be55e8a63149a0e445f1400b801602cc01983c9005e16342c5804d017a0bfc2a8923f101e203439f8489249a03340b6825f305a11dc0758a63157229341c8862d31a252c4b1740eb8fc61542066c32b060e4eb42db40bd805e162c05e8032809b00bc2c58033017a02cc017858d04b2002c01980cd15aa188c55e8ab30792047c17f8a8314de01349d6847b0a1a05b43d687b109224d041f240cd8b1a162c55981c3023e0e3c1de80cd0d2e2b54026816d2a9260b454184d909d2143480c87f5136903361de8a6f071e162c55980cd15064ec4aa48291009a05b2066cab3157a14ac34183c9023e4eb423d87ad0f561ec49a08ec50bda296456a84630a1a4664565402fa5da00ba055c551023e298c5378a6b0a56129c52d831b05a6299c52f84290b021522017c0b30aa200cc1e4802f023e002c12c8273001e40e486f8f9701e2157c2b18561020e1bac36b96091d7e02ac3ab921d019a48fc53740cd8722074a055c00f01560e4485b83ff054a0cc483e40ab906a29acb07830906ce100a019c0b31d5e0b5475780b3001616340198119038202ac14b90c2815716340c7858b0c4609cc055816d04be60b4aa4863f308a5af4188972d05ba1a5c9389754815755c4167804d247e0d5c407873f06b6290a026c2fd051900ce2c5858d1d5e02cc0058623038e3f34026402f8166002c19586232b8e00cc01794b9029a072c0e38fcd0b160136055884b02da093cab882cf05fa576c395872f249a2044b1897f114dd00be31180330d3a1a84005832b2b8e02cc12c8273005e013407d92670a8a596408b821101d6003c86f8fe91d7e4324b04802b08b21b54b45822506ce57fc85482ab0cee033208bc0b300160cacae3802f009a00cc07d92672cb2188c16583ef24b2518a07dc6230d3a19b408b90a100d657fa017c58b005e02f6aa492ed07dd00be2c6858b099a063c0e2862300661a84005832b2b8e02cc08f825904e60bfc2a883ef092660b431f802f08ee1364274812324e20bd417280bd15aa2ae453589a314fd02f605e8a8319ee29da05ec50d0c1604ac40b8b691e362962019c00b0656571c31180bd0b1a162c01984e309b21f642ac4033817a16340c7858b077a002c19595c70166096431180fb006640f47f5803f01e60a5c86181c507de552431f85830a8a048c7ed830f05323a245e393ed0b7a125c33e90ad27420d7c1b38909089a4f02091c25f05da49c415789570e02087a07dc0bd0b1a0ef4005832b2b8e02cc34b80fb1f9a305c85f40fb8b1a063c2c5832b04e607141f782b7305a552416e84e90e62255c380821f0a7902f61c781d28167002c19583a7006e01162c681d2801702f402280370b1a002c1de80fb01de4302005c0bd016603f402280370b1a40e485b81831d7e552c3a2812315ee2bd457d832300162bba07dc0372bc502ce02280370b1a40e48718f97030202ca022c62309e60efcb9c827f008a0fbc1f8849303ee0d3c2c581c301f61412022c27f2e720efc2798623008a0fbc1f895bd04be124c92c81c9056207f417384ab1815011613f97390b160fbc1df84f30c46124caa4982d03ee160c086804484ff5ce4147858d0b160c840e38fcd09ea13b4609827f2d560efc153833c86430a3c2c5858d2e725aac1df84f32b7a070426080c9182618fc13a9844851f5ce41df828f2b7a0d3a147c1cb02ce430205ec159017a11a406a96070642053414781ca86435ce405e846901aa581c2798583077e188c1f784932a9207f42c58320851f02f42c5858d08d20354b0383bf0c46071c4258327051e0d1a193c3bf1d8d0c86026832103960532190c3ef05ce57fc12f8926817b5aac33683bf0c4613cc2c0984b2e72047c06a8545021a56f405e858b0a36018c86c40bd8a0a0fbc0a681cb017a071a0a6c14d04210c6e5318a6f16ca290a183c307150509663358258860f0d5c52d42cf95aa0d5c5354259859e5aaca3e8219006605642a890eb0b160c1c2c18e7116a6552418d829104b205b2183d0eb059e0d64b55947d006657642998673031e))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec29594070f3a00fc35f848f0006155c00881a702a600049338043071e43cc056830306021664228882926a1004692d811e801f003c005800315aa2834182802f002200f490a90cd217a016e00182c6807b45648ab86970cf239c49cb8ec68023004433591568023000c0068010805f000c5068ad5060a047c005855f154a00348ac8011a42a433485f400f823e000c007855f00224ec40a98aa48023000c026800b023e000c9d692eb280e2b54506850d060a09448ea400f8016000c092811f23be162c2c680c11eda063c008800f141a0c1405b802f01ea4cdc28691d4805f18fc2668003091e1884a7b8083305d003e008800b000604948ef858b0b1a03047b6818f0c7e1334a03862d00024bac6198b69275a10d477c800f01e900460058003024a477c2c5858d01823db40c7863f099a14ac56a940725d61e749d6855729ee29fc21a8ef9001f3684a3b400b823e003c005940725d64eb4001801124b601c2008c00b023e496c017800b001e501c97593ad000229fc31086a1071e48fc008880d249a016c03e837f007901f62f9800100fa29aa02dc00b001e501c97593ad000229fc01786210d420e3c008923f101a4934ad2815500b629ac129807da6762952038c1a713f1010e00188190002217a01fc043007e156a017c00f023e002ca0392eb0a564eb455f811f0abe014a008c00b023e003ca0392eb275a1afc008855f005e014e0018153001a013607a8a7e805f075cb0040118b2a047a007c00b0006031a005cabd0016003c1f7811f000628340b682f902aa004418a801b031e2b54295837300b614cc2af86b90a22142401781c3038a19ac7a986fd1ff100be8b891750cf239c434b93972141006e0eb858d2135004600187e4801f000c5068ad5002216341f6800e8023000c5068ad5060a00441f681d70422296484d812f2ae900460018a0d001f29bc7508a58801714ac00185790f624d040058a0d282229ba005c52b0af21ec4386800f02da002c106400f87da08444428a58801714ac08f85790f5a1f143938003056e18c40908315001604740078a0d09aa049499980f50a06077c933400f8006162c8ba800d012d002e08f855f2f56047a001c00b02aa000c01783bd001e047c0b6801b009a0044933811d0abe149c106805307e606f40dc807d157a57b435c87ab0a0614243cd8071152901f648b930521e2269c407850315121e6c038ce6f09f1014ebd6802e809b003c001828280372acc557856f090d0046001800f02da047c0088abd157229dc17e850d0c16205a008c003001e05b408f800b02aa14acbec820d09aa2a0a007c02f077a0b7c0078011006e163400d80370b1a00bc1de82df30fe003c001800b291a4a2c8da819504e9004601783bd05be000c0269297291a0afc00880192a6a1464ae8404d805e0ef4007826305ae006e33690a08023002c01783bd001e19ac13182d72e6e0b7c0018623324e0afc959826105663b8481a80f703665924c3a801b03d2101c008402f80060fbc609802f077e002c0bc8155009a014c0388d8119de35dc48192a903e6499c6b54053809a000c1f78c13005e0efc005817900a601c61ca8acc80a700bc1df805300e209ec933800b02f2001c00181871b1213546a9407180a601340018c13001605e4003807100fa496c6c5407d8006450472c86c118b101c667891411a6d014e00581552bda1ec49a0852b009a000c609898d0856002c0aa852b131a57b4026800300a6086c0c34053a62e1ed43d893410f5a1f1401783bf001605e400381550f86369417e86312eae4eec6af92671ae90136005800302aa15440b69571009a014c295898d2bda0f9c52c4053957a0f8c526404d94de245c531402f801605e40018155046600dc2a8816d009a55c4295980f14de0e440df400f8006002c0aa96ab28fa08640bc8233006e15440b6804d301e55c429581bf14dd000e001800f00a60efc1de802f0cda43aa029c00f0c4600ce336869c8007097c00586230b1a162c42581bd305a5af4c22848b047a01f41de8002801f097c005862300e2003c2c6858b037a60b4b5e848b2526168c03e400f801e01c401990a906724302007c62300e21a74350803304be002c24980530262027c11c8f7d0cd219ac938800f21524b2c7f490df21d23e5c85b83fd03e2118411f8ec905363afa04fc07100660b6485040538066002c0c781b9036a027c16c8052813f002c1f6862300e20f2434e8033301619ac07b8dc1046600dc0558391216d01c615b800b0c4609cc1df83bd02f2063c119803700e20c3c14f829900fa027c0dc82d9301603dc054409f877a01c4187807d05320a7c1df800b02f200dc119818f00660adc139809f05b6073cae380a99d2e147c17b409f8016188cc0580f7052e41ba03ec00b2a7a05e412f858b037a087cb5e407180160ef40bc825f0c4601c42c5884b037a6112038c3bd001605e40198f8f21d60f2434b825c80a70b8c384403380660efc1de802e806701c4029802f83ae00dc119802f006501c600581d7034610cc07f87d30c6a48c2005c6230016075ca9787d300e200dc1df807d013e18d4311800b2a5e1f4c0eb8071006e0efc03e809f28c6580c1a4409f86de4d54024946280fb002c0eb8071006e5aac336800b03ae01c401b83bf0692002c0eb8071006e547c1df84f32a5e) (ReplayFast.packedGroup 6 0x4394b238f2c8027004c05b801700264264009909b016e16342c5866d002602dc349800b0aa626f4022800300a6029c93a85810976019c0328113068e19a4011968880a7004c05b86930016000c4de96370aa6023cade95f6809f002c001948e802f1a5c84c40138026002c0278003291e005c4118163011260e2027c0131b4a014c00980031726002c6c883011b1224d44989637002e64c48b1948f01220114195804f280e4bac35f870719f216542cb818d132e117409d8083027a062a041d3cb270e4d42027c0130129005e00580030026523c022811501062e4c4988d891b220c0c18082f912de013c118815b2c321b7c6d28017012b0f5c67c4017a1c642fca0381c30d7e3f9c2ca80170b2d020e02281150016000c009948f0106000c5e980898152396203ec3d11cb1004e0298003002640f44b7903707f664c481686772065004e17e830500a6000c03e80891b42004c0c3863f170a1b2c5cb40138006002c07296971b42140c1828163132218fca99955717aa2f4421383d129ae004c0404089860a002c001808900fa063c0298097013e0c14001800b02c62294450839506160bf41848045022a002c02793cd21ae09ac33a86770a1e025436f967f21b9027e17e8305000658dc0c390d70a1214345c28b8303ea4a7ca3b4097860a000c03e82fd2c6e025c34b8693013e02b40c38b97000658dc3658b850c7e5e449339477170e10d40c98b88813f002c1828003072a058c094850d173e499c04f407d80062f3403e8b8c812f436c182800305fa01141958097015a061c5c685090a1a2e145c1947727622e5c21a8b870326301a04bc3050016000c0b180970a1a2e7c9d8809f97aa09ec8a08bc280a7014c0058395008a027c195800326f6167c1a1833f215a0a040578ec320fe40f401580d302c660e404b88a517aa2ddc31688eb2d761afc059859480a7027c029800b0156167c057c04500164dec1a198fa81570114005800317262e3417e937b0b3e3b0c19f831316da2e5cb7d86cb114e43ac13b81c51e7d027e3368053013e02ac0018b9305fa02bc0058b8d0faa49ec76383fb16da2e5cb7d86cb114e074c13b81c51e6102be0058003171a2e4c0c786971d7a013c46c86dd16da2e5c36996fb114e5f22055c00b098201140558053013e0c146c880ad00160eac4b7815f126a24c418083030982063c0228eb3243609f46ad907724ce0d04b7096070cd61f547ef89a92166157c05740ad80062e2c1828d88813f002c1ca84c100a601140018083013e2f4c5ea830b061202b434b8343067e19ac83d90a700062f4c31688a51142011419590dd01665aec5bb40b3827e179412d81e303de1e3c09f87110e2a1b1411084610ee902b61e8800300160e54260818f27f640bc0ae8b7711721d5c1ff836500062f4c184830b114a22840058097072a19ac85980ad0b021e440ab40ad80160e5413d960722821594bd98fde813f002c04b83950982063c0228303060a0c044c9898f1cb2027c0ae80ad1d66486c13e8dcd20ee499c1a0827b2c0e19ac3ea91411fbe26a485980af8aca5eca056c04501571a5c1a198fc8153092c699409f9d4640bc13e83432051025e0018bcd060a3922041c975001501f60058163072a000c5ec8bdd11562de2029c0530006002c11882c880a7000c0058231205e014c005866d07f61f52029c59f00150116029807d001600dc0eb80450b1a4432022c00b071e00dc0eb804480a7002c01b858d001600dc0bc81d70006014c9459289242a426c85483fb255a42da029c053001600dc03e81d7236901f6005803703ae000cb1b807d01065b3c96e96f32e3659ec8fa87df2946123c97d806900ce4d6410187550cda19a47be90730b1a111c79e90d921d240ec86884cf2555020e00580370b1a01f400580370106025c34b940a812f002c01b81d721c5020e005803703ae000c20a83c102f21fa481791c90462154c18a95b930f209d400f824905b20a4c07780c880fb002c01b858d00a50186001972701c65c549d893b30f7e016c33e4053801600dc0eb90ea809b018499a81b1070d010ea4390ea8017002c00182a2807b0f5c694402f8f8a36b4bb3401b8a5611ecb3793aa801f3ce42aa8f348017003c00583c9000600bc0eb858d0422006cad58a0d060a2b52017c00b052e002c141800f257e002c08f8003009a06646fe803d08fa14240178a0d050e4ccc3c484d0805f53a4017403d842e2a52017c0031cc20004503400f801e002c1e4811f00060c5490a8297009a09a40cc866b279e0e3434b83bb02aa4a2c2a5811d0abe5eaa007c003062a002c017800f266e18843618296801f000c18a802f001600f42c680c1031e48541e4811f00862244a3b800f052e604cca4869b27ae04b42c18533009a04442868fca809b0af456a4043805e00f42c6803f0006485418a82970d124a1c9b5403f80065a1a01ec003242a4334875402f8006485486680118b1643aa005c0030322047c005800f275a4baca03832315a9003e001804c8017047c001800f247e205435d80110abe054c933838f0802000c007811f0022157c0a99267071e14aca03848f247e014c02181a7000215842b188150d762034926879d007e002c090830306021b1c3a3862107fe00bc2c591da805f121431f86c30c0629ac127873c8023003c08f923f102a)) (q (ReplayFast.packedGroup 6 0x46a434b833f2329005e005800f0fa654bc0a4804903ae06c42c593350006367400b803b1f3a00cc01682e08077005c005800f0fa654bc0a4804903ae06c42c58013000636744b58031071e00b47ce801a805b003c3e980031b3a0e648ac401b8016000c3ff8b5b01ba26440bd801a804b003c0eb81ab0362162c0d793350026063c3e980031b3a54bc01294a92d0203843108021003e023c9a98447043e304c461802d006616043d440338016003c0eb8007000603742af899116b600cc0b08d72805b41147fb8fa722223d3c8a99155226e00b4115938b01a226ba019c0031812157c06e4025801e162c00581d703624cd400987d3000636740228017089e3f04ba08fbf0d261a5c018926720a25eec0278645111e19dc1448344802f003c0eb81b10b161f4c0018d9d1899005628480048027003c0eb80032a5e467c28187d31b3a001c00985970d7e501c1e48c4c8027003c0eb8003000e140c00980151b4a2e5c6c08d8b060a183429582b90b2e17ac3d340158006005472c8ea117a90056005859707121eda009c00b001e075c00180070a0601b467e83371a6d003e007953d02f2000c00b80132c6e59ec8fa8067043e438c02b81bd05d1004e0098045002e045400591b50b16002c00b800f02f2011408a80132a7a0d34012911b002a1a548da81b7037a42fc7f381bb1d123cec15b818f099a18fc05a980b007e1b7c07690a70de63b02012c00f00065c6c01280158026011400b81150016003c0bc91b5037a0052012c045002e004c001800f02f200cc01290990c9e5c2a019c1bb21c5009617a8045002e045400580130006003cb8d911b0d2a0d34a9e8179004a06dc0da895d011e548491840258006003cb8d80171e760bd4ad7953d02f23f9c0129521043e0bd411682e8804b009415b8045002e045400580130006003cb8d911b0d2a05e40c7834d099a18fc28b80b53016111c36f80ed0cd6433c379962721b900960228017022a002c0098003001e5c6c88d869502f2063c28d9337018218fc84c8f3b301603e43368fe7214e0d2c9ce92712111004e0228017022a003c0bc8155000603dc0be808b010a009430c86210d2a004c99b909900660bbc0de81db014500ce00187ff16b6264423d857b25d612f4a034015982642fa009c00f01ee05f40bc8033010a009404684fd037a005c02281150c321a5405186210aba004c0aa90bf04ae4e9c00a4033808a005c08a800f004a186434a86210026099c03190d6804b005c012858b21c5009600b8629001e0554001863f062a42645ad8991301a037200bc017001e00cc349861900160114336802501ee05f404294ef02f254f40aa80030cd20d1c93880470b06541403592152d1212b401d40478016005c022800f006619b4012834724e219a4349861901ee05f404294ef02f254f40aa800324ce1514121968900de019c292803b836606f411d82e9007500ce012800f002e03dca77953d008a000c01982bb068d00ce00b800f01ee009434e85f702fa0214045953d02f256fc87581bd21860bcc6094025801e002c00b80f702fa0214a77953d008a000c34c86972c9e0d0c30c867d2d8200cc2c185450b7a640caf39715004900ce005800f002e03dca7786972c9e19f4022953d2d821a6430c834302fa021400185812a0a4854aee979d095a009601981b2802f003ca9e8003002e58dcb79967b23ea019c10f80250d2e43ac019c9c505d20592012c0451b824eca00bc00f02f2009400b804700ca06f40198061001e05e40608045069a54f401f83488067003c0bc804517ae00cc1a44061808a000c03040659dc2002a030d33d2e15011e1bc800a804b003c1a6953d02f2011400186990d2e009402b806108e219cc337834b24e2011c9d8853f0a4a016e0339688808f019402d804716a64d7cc1d40658a3642442c0944c80c30094007834d00ae4c940bc86730d2e01141a592710022030427c84f7138a1804b5e4057801e0554001831518260fbc01dc2052129009634b800f069a54f40bc80450006009487581bb138a162c8618c130c7e00fc33e834b286a606cb48803b211900fe31f804506da56fc7ce82f3007e180422384f6804b1a5c007802502f2014e0de90ea804b1a5c34c800f02f2000c012980b262606ec2c584d90c0609c4029867d00ae606a029c04500060db4c8993d4804b4c4c271858a802f03140054013801e001c0bc400f8026005c03080250cd6003a012c00b00064fec35086212e4d003e009801700a6018401f8003242a0c54022800b001e160c3368113068e009415f97172d46111cb8589c12219003e009801700a60194030869300060c5415b803f001614cc933866d2e4e54d43ea85071216443409f845d00c61634266818f018256f47448fcd26b204d416892910cd24204145947f0d921b7c05a800f1e25018600580610b3d019600381690b1a40e2029c0450016000c748933d30f1005e00b80030026011400580530e46038c1424053802e004c005869700c24dea00bc013008a0cfc1a1803f00060c5400b869710aa1a6433e9715274243acbce858b0a8a18fc2f48582802f000c0228315022a19ac33495bd002e4964b004017808a0d0c96081150d2a0cfc0018315056e00fc2c6858b031e3f340e284cd011e04d416880a109b212142068f2b214e2f1c86e8e891e76) (q (ReplayFast.packedGroup 6 0x34dc12b933b2eca037c20083ff00f6096c0ae852d06ca1acc35786d50dca04240c680d3013503b60228bd481cb0114139804d28a60054072801e808b09cc72c8305008903961398e59060a02dc90a804d075a1f6c0728591100e004c35d8d372cb610141a98fea81cf009c87340e584e63964057830521ce0116bd880b6805702bcb0280e701d219bc07295bd0ce615040708543097e47ac0f9802b282a3422015c0db01ce03a478f80e1019647ac05b84bf1e0e505481192052422466c0158e61008a37841fc811b11d208dc1fd92f3299903967389604816b02d40a040e38106568401340978002025a001c0030875035e001815081ab000c0b540d180062fea067c003167d033600194ac8193000cb8f40c780060e72062c003098d0306001945a817f000cbc640bd80061f9a05dc00330ad02d60018be88167000c9ae40af80061ab2056c003078902ae0018cfa8153000c69a40a58006315a050c0031895027e0018aba812f000c50540958006295a047c003156102360018a6c8117000c567408980062a4a043c003150102160018ad28107000c2c24081800639a203bc00315ad01d60018d4a80df000c6c9406d800631a2035c0031c85019e0018da680cb000c6a340638006380a030c0031bc5016e0018e7480af000c5f6404f8006368a026c0031cb5011e0018e56808b000c6ef403f8006357201dc00316b100ce0018ac88063000c6cc402d80060f0a013c0030b0d00960018b9480432b9457d894f1675007e00183c68037009c9c9401796ea000c5c08b7f16ee4b8491e923316e22dcc32e8b7d01021fdc0f38b6e802b000c05f401380065ce419a800b2df21ab40b583150ba2003c05b859d01b9003e00186ad0289002e0eb80098b1a001644e8003808a00141dd800f00062b8c2c182cb2815000e0048045000a0a7400280450776002c0098003002a0ca40079873001218dc4e6808d002e1a4c33681352141005e00490eb002b004c0de858c80270114002800307760024c0993cf062a19b4763400f808a0014310941307764ecc001866b0cda19a41a38013002a09a41378017001e49d425d805a802f001400a826f008a0eec9d986691b8203dc16289cc802b011400283bb276619b46e092670012000c1c582d72a0a48548504013808a00141dd800b000609b4b7195b52a8e0b5c194400f80060c5400280450776499c08e8009001626f448580dd0abe5fb2004c045000a0eec005804d03ad001600787d32a5e004c002814326960124ade8014800b0014004800f0fa6000c6ce8c13002e03fc00d82e8802f004c0028017001e1f4ca9781d7000607447d896370292005200dc00f0fa654f410f4013800a002400b800f00261f4c0018d9d03ae600c6094005802e003c009952f03ae06b400283ef0c7e49e2002c00b001e075c0d681a30352005c009818f0fa6000c6ce952f003605240ee8049019600843b8954300460fbc224821f056e009400f8e8f1dfa133c002857e803f002c00787d3000636740eb8017034654bc00d8149009200843b895430046087c016801f22ea0e64043402d8016075c0d681a30352063c3e980031b3a0114834831d03060cfc8e0401f8016003c0eb8017034606b400f8f291ef63ddc0c186971ec5007e005800f0fa6000c6ce81d7031e004c00b81a9034606b4a97801b029201240ee80cb00421dc422495430046087c1f782b7004a1174015801f091e01d446c86df0dba1b4c04d830506020b34b4586d0804b02ec8b5901b1ee23c040ff91fd23e644b401586df0272114c5f3401f801e005c0eb80070026160c00f40218016003c3e9952f0036052402481d70346005c0038013008a0094031802120ca3c0419f818323750096007801b07de0adc3e9952f029201240eb81ad0352005c0c780031b3a16049d8866b0cd245d49048f7720423c1418c920c8043003c00d83ef056e05240ee80cb0fa654bc02481d70352005c05d81ad0346001c009818f00063674031916b20363dc4780918f03fe480c0158137046a1b7c08285450d9247f41aa94ce803f018c901401b801e075c0d18003002a52a4a8e95a1001e1f4ca9781d703460054024813301c24d4c0019681003e06b40d480170026063c6ce821f003645ac7b880cf2081006e007800303ae068c00a9681003e1f4c010821f2a5e0384223804902664d4c0d681a9002e004c6ce801b22ea63b48358f772042084c06b82f08037003c022800303ae068c00a9681004254bca5480e1088e4d4ca8e81a9002e06b400984bb042a1a5c1a44015801e005c00581d7000e004c0018f0d1f6a107c34b82c3002a013a004c017001e002c0eb80070026063c3e980031b3a54bc00d8fed22b6018c06b80251ed600b47e18031033e49441a6901123b63bd42218581030a473c9ca877100ee114400486970c7100c60e885cf20c100b600787d32a5e075c160858123b5009600581d7000658dc06d81a12c0a418200dc017001e002c0eb80130fa6000c6ce952f014a600c8ad820502aa07447d896370292418200bc00f0016075c00987d300063674a9793350362162c00b87712a3a25ac018838f004a304c00d974110aa4562012c00f0fa6000c6ce8f9d03ad005e007858b03ae06c499a87d3000636740128017189a002c0a487d32a5e01240018d9d008a4174778818323ae) (ReplayFast.packedGroup 6 0xf240b6882d2acd008630485090ff9006e15b814a8033010400c8b2b004208445888047005a236c1d1801a8043011c0168019165608445a0923302fe198432e83b70041006e02e95ee803300b4023801b15aa390401b80af002e26e401a80190c1e1974a01805f0ff6369498b83b92bda1aa406a401b805a011c00d801702fd006e0168047007a036200cc01b1c52378400c8e6c805b01946998e5907ae39640238039199a198401687fb243a4c7a01cce5900aa36240278b2f00b20fb462a97f1101a1af401c40599cb201546c4804f165e5cdc5e983b5015e03c462a405580fa396469983252ffa00e2027c04f00ca00e2027cd330ff64874a388e58805b006c13d8047271e1a2c7278615005900e600d827b008e4e3ca3d8e4f005b00646e6401b805a011c32f801b1cb2005c1e8868d0ff648749788e608037011c00d802d06e6197c061808c805b011c00b804f02aa0104023865f015e1a3401a87fb243a00e40168055015e011c32f8059177600dc1dc83150ba202dc91980dc80b30354b9c86e2805b5be40164039808e362401c8da4805b01040168b4080ab2ba4bf88b40809f011c32f804f0d1a1fec90e957b1cb1013e023865f2ff61a32021c0af006901060c781d7015e010a016d21d312a2c2a00dc825005a047c2998047031e392404181d7002e5c4c06b81792e6e335c0818f952bf6487c00d402d904a011c08f8bd9304e392200cc2fb009e3fd49db82470852187402d80852b8e079c0fc890700aa00640a4810b005a5eec152829b052a027404c8059018e01cc01b8041205d01660fc861d00b213ac2779271204a1c2204cc155271a1f7c02c803715aa18a4557980d157100b602d81e71fea4edc1238907010a0064085805503f2013cae384290c3a00b404c80590d86137c938817702e6645c33480b0813325a4039402d80b6079c7fa93b7048e241c04c80eb096a021400c810b029207e402784850852033c9778073006e010401640cf89be139c8a38176805b031c016902e810b17649db405ba76e03f40278ff50b8e07ac023805b00ca02146a48d1725ca34ca042c0470cc20c7c19d8737100250ea032c017008d016e6608ccd19ba0ad46534029aa9e3fd40fd93b7048e0434087802903c9013e7fa81fb24aa4edc12384290c3a24a4334866f2d861534014810f01de0064a1590ea808f011c042805b015e058402780cf006e01941eb80f1001e034c9a790ea81e30fb4b7c90c3034a477a067c0af03ae033c87540ef83ce162a076c9b30d45039612281ec81bf005c01a4039802e267401c880d31cd036600b899d2489035eb89940d2169026e01b8072802f026c1d483af071e05c406b82112e4605b400b894f01b200245268ab731b61a9206cc09b07520ebc0b88017129e0e3c06f838b02aa03645598acb2bda4a8ca0140d981360ea41d7817101ae08441d680d9071e037c1c5815507921ef200bc38f075e026c06b8211075a037c1c581552e46005c0b640df875e035c108809b075a0e3cb91816d04c62804506863b13fe3dbc038d23d00e103661c7972302da0e1cb9b8155002f280400b83d313fe245c50640d781ae063c1d783a9013605c41d6838f2816055406c8a01002e28341eb87bc81b3063ca0581552802253c1e48ab70f7a2b2a06bc18f075e026c1c780d7281600240aa94030ff64c5caf68ab281af0f7432e860f28a1026e1d7807280bb4a8c02e4087815e439a039c0af00e6035c04d809500e6026c03b83d10aa2047c91f88110f8a0054045808501b21e5c043808881b3171c2e494470065021e4dd80d9062e021a04dc11f011b023404d8073072e182403d8175218a20144b686bf062e624c54a409b80e602bc304802702ea0ddc541408d80e62b5401c8ab880f702bc00a407394de0234535860900e629749738a6280e7023453180730fee00fa039c073011a29ac03d8a670852079ca0b81d502b101ee046865d020101ce046994514bd007e00f8e252df25d14a86401f803e00dc1c3833f2fce107a00fc14f30821f4c0ee935501b65be40b6821f00e5000e00f80030069013623d94892b4901161dc8158807f33a401f8d5f008a355c32e81011ab501166af803f008a31f4330894d07ae5a7c6ad4045808a357c01f8a6900f60134a2385c71ab618248b098c729e2061c10582f50c7e097cc1a94db05d501ee6af8a6917065f5c40686bd0fb600fa026c3d71abd011652d803f075e357c6a6803f25ca354a004cabd015e026c00480370656011402680e517aa38bc003945321ce039c87083b90106157c92a807a8137011433580e517aa026c004803706560134717945301ce020c1dc92550a6601ea04dc0af013501ee03d8e5081370114873400980120116726804501be394471781d7006e253c6c5952f009a34dc7fe827b1cb202bc92a809b1b9e59042d340df83ae00dc195804d1c5e34dc02280d31b163ff403d40d38a165cda022cbd5015e011203dcd8b009a0ebc9c788070d76201438387fb1c76200c3e388010c1e19742cd899b133e34dc12b933b2eca037c20083ff00f6096c0ae852d046a0d9435886af0dca1c3c08481e3031a5b9c2d580d32cb9026e0eb8037065601341d780350106009c299848f01da09cc1dc92551ca2166c32e938f10021fec40288071c761c1c35d8e2f1b1601341d7899b133e)))) (q (q (ReplayFast.packedGroup 5 0x5c072835d0052037c1ca806f072a41fc06f80ab004a00e405d80b32df6430c408881507de1dec3e286bb04be100c17a981905560ab401880910c4a00fc28695590b4a1262019c029002e010c05795bd006642b406f8f0b072a0fd405590c325a65252019c00b002e56f401480372e4600b41a395070656063c05780431fd642b4a4a908f026e08ac35590430e8603cc377812701be0fd4054891700e900be0b39248805300bc01480170292077406d80cb2a5e1f4c02481d7031e1c5c8668043015e56f401981b1003600f4069820907dd00ce05b83f7254d00be01480170292077406d952f0fa601240eb90cd01ca0aac02180af0036009445982e9005900a6a97801702921f4c02481d7219a00a407282ab0036010c01283852e4609e2014c71724e20d1a00bc029001600dc1548dc1002d00a600580370fa654bc1a4836f26a64d5402480e91b8219c41144017a1ce038c46b400dadf200b4a8f82411165000e1748509016e22cc068819b1871000600c80af00e6002c00083ed02da0494001800d14b2037c05c8044801b000c03980af001600041f6804f0249000e045807300ee4c14407873f0016000404a80af07da04940b6886309c200cc4a781588003002c039804b000201dc316930510221f140068003019a47ec324967d02d90036000808f00ee012c04487970115000e000809f00ee4c1440887c50c5a025c047804b1ab24fa404485e32a920102000c04b00e602bc00b805504d201640cb8003071a05540cc804d01ea00045069181154a003401780291595016603980172e6e05649bb87fb262e075402a805902aa02fa02ccabd00ba2aca02ac04b00e602bc0b681250a725cdc0ac404b80e602bc02d804b02da0494b9b8054809701641c7805b001601ccb7c815500965cdc0ac937703aa1fec5598abd262e01760268a832a92569423e8a94809701cc00596f902e60554ca48059071e016c2e380af032e000c0cc804d01ea012c000819d15950006000807080b701cc03b809704c6023c1c681552c16027a02cc073015e50049e7812480ab05640ea820e809f075402280de808f13dc9428688808347ec0b6403d840e518c1f7403b804e021a01cc09b0015006e0058039007602bc01e801b005900f600d81868077002c1f6807a80730dcc03d402f860a005c9c788030cba00bc2f69590806b02bc9fb402d805a00f401c803501a900e6016803d00da00e401d403dae6e024a01cc03504e6003a01ac019033605b2016c093005a00d4049803907920064963880d0912003cb9c8155014a57b4050403982da01b401b802d006b02bc06f402d877203541dc800f0032) (q (ReplayFast.packedGroup 4 0x153494f8021004e234c212802921d6436c0db81bb0a222402014c0af266a1f4c03c85dd219a4072010c4ad004d00260128017004202bc040806b0052019c01680c9001600dc1dc800900ae5314191830500c6018405b8bf9090a193cb858069008d00b61bf815528aa4cd48ef4029804201d40358155002e0e3cbb2875125d657bc00440218052005c05783eb006e18241c7868f100e1aec3fd8e3b262e055400480212bda34b46f8976504aa360401683b90d124afc5fc823d1b3a5c2c03480e7090a011a014c017000e20940b7940d0069009600b802906fe0094b9b802e804b005cb278025005202bc33e95bd06fe03f41c780af006243140198155061a203438281888067015c03a806b060a014405b823d253236749ef403182aa20143838188805f00dc0054029804a005cb27803906560d0c0568273005202bca408c132b7a19f48ec918b220e04fcc088051225607840f74029802e02b412f8039068602bcade8029005e05240d1807f01fe4334c7b402f81ee00bc49e81b9284d00be07b80ad015e54e401782a121d618fc2c5402f80a64e343a6402983ae00ba012d6570056021a00bc017005200cc0128031007a002c9448155015e5c8c016863100a65cdc05a85d126321f9201ec00b002600da018c6730145009602180af0066) (ReplayFast.packedGroup 3 0x140048673069500260058003002e0a94c91801b039a071c0a3812d0046007493e9275014e03bc738400786960a9400d93ff0181001605780e321cd000e0058005015e000c8734005815e000c99a920e8007020c00380090c5a00842ae80030a060dc2001c0210ae214fc2b990a3000e00dc0c780af004a009c0078005034603fc3e995a7009219cc9cb874109862d0c46f80031ee5003e0138021002e271401480090b1613bc01b862d004a005c1c786a3264a20341a686bd07020ee4862867301de003cb8c80bc805300242c584850376055400b838f09f651dc07680c5101a0244382818a8043001c0c780af004a))) (q (ReplayFast.packedGroup 2 0x55241f78164800f02bc0084005800a001c057800326f5001e0028003015e001cad396690cde2f7a003c0af000a002c01b8003000e0dbc9aa81dd01d219c45ef4007801600dc1a5867d049a001c1008b62800f002c00d8003002e02b400681af003d001600580370006005c00280e12fce001a002c00b006e) (q (ReplayFast.packedGroup 1 0x52486695090362483a003c00b006e005c00180af000a0cfc01581490cfa0d0c04180271fea640c0ee4003801600dc00180af010e00ec0038013002a) (ReplayFast.packedGroup 0 0x10032002c01b8017000a0cfc00180af000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35615 : (runProg 6 (evenMask 217) (s35615,get4 s35615 0) p35615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h78 h91 h96 h109 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35615 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,Z7238,(R u1 Z8 1)⟩,⟨Z908,(R (R Z4760 u78 78) u109 109),(R Z7836 u64 64),Z908⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5207 u127 127),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u117 Z2751 117),(R (R Z5749 u120 120) u127 127),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4108 u120 120),(R Z7412 u16 16),(R u65 Z207 65)⟩,⟨Z1093,(R Z4847 u78 78),Z1093,Z1093⟩,⟨(R u53 Z1888 53),Z5330,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6565 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z456,(R Z4322 u91 91),(R Z7527 u46 46),Z456⟩,⟨(R u32 Z1193 32),(R Z4956 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2029,(R (R Z5445 u91 91) u107 107),Z2029,Z2029⟩,⟨Z3446,(R Z6871 u47 47),Z3446,Z3446⟩⟩,⟨⟨Z658,(R (R Z4618 u107 107) u127 127),Z7699,Z658⟩,⟨Z1481,(R (R Z5101 u91 91) u127 127),Z1481,Z1481⟩,⟨Z2391,(R (R Z5558 u107 107) u127 127),Z2391,Z2391⟩,⟨Z3680,Z7057,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3982 u78 78),(R (R Z7287 u46 46) u47 47),(R u65 Z30 65)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z4778 u78 78),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1744,(R Z5227 u109 109),Z1744,Z1744⟩,⟨(R u117 Z2787 117),(R (R Z5773 u112 112) u127 127),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4157 u109 109),(R Z7435 u16 16),(R Z275 u78 78)⟩,⟨Z1117,(R (R Z4864 u78 78) u120 120),Z1117,Z1117⟩,⟨(R Z1950 u46 46),(R Z5364 u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z3209 u122 122) u125 125),(R Z6761 u47 47),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z514,Z4384,Z7588,Z514⟩,⟨(R u57 Z1242 57),(R Z5014 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5469 u91 91) u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3527,(R Z6917 u16 16),Z3527,Z3527⟩⟩,⟨⟨Z733,(R (R Z4648 u109 109) u127 127),(R Z7732 u64 64),Z733⟩,⟨Z1509,(R Z5131 u112 112),Z1509,Z1509⟩,⟨Z2560,(R (R Z5580 u115 115) u127 127),Z2560,Z2560⟩,⟨Z3726,(R Z7091 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4009 u78 78),Z7323,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4798 u78 78) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1790,(R Z5276 u127 127),Z1790,Z1790⟩,⟨Z2865,(R (R (R Z5813 u107 107) u120 120) u127 127),Z2865,Z2865⟩⟩,⟨⟨Z327,Z4198,(R (R Z7458 u16 16) u47 47),Z327⟩,⟨Z1146,(R (R (R Z4884 u78 78) u112 112) u115 115),Z1146,Z1146⟩,⟨Z1971,(R (R Z5386 u107 107) u120 120),Z1971,Z1971⟩,⟨Z3339,(R Z6791 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z574 68),Z4472,Z7644,(R u68 Z574 68)⟩,⟨Z1328,(R (R Z5053 u120 120) u127 127),Z1328,Z1328⟩,⟨Z2175,(R Z5497 u91 91),Z2175,Z2175⟩,⟨Z3577,(R Z6956 u47 47),Z3577,Z3577⟩⟩,⟨⟨Z749,(R (R Z4695 u115 115) u120 120),(R Z7760 u47 47),Z749⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5156 u127 127),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2634 u59 59),(R Z5674 u107 107),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3775,(R Z7141 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4034 u78 78) u120 120),(R Z7367 u47 47),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),(R (R Z4817 u78 78) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),(R (R Z5297 u112 112) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2953 57),(R (R (R Z5843 u112 112) u115 115) u120 120),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4277 u107 107),(R (R Z7482 u16 16) u64 64),(R u68 Z371 68)⟩,⟨Z1172,(R Z4914 u112 112),Z1172,Z1172⟩,⟨Z2010,(R (R Z5411 u115 115) u127 127),Z2010,Z2010⟩,⟨Z3386,(R Z6836 u47 47),Z3386,Z3386⟩⟩,⟨⟨Z608,Z4548,(R Z7663 u46 46),Z608⟩,⟨Z1396,Z5078,Z1396,Z1396⟩,⟨Z2247,Z5532,Z2247,Z2247⟩,⟨Z3619,(R Z6997 u46 46),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),(R Z4741 u78 78),Z7801,(R u1 Z814 1)⟩,⟨Z1566,(R Z5179 u120 120),Z1566,Z1566⟩,⟨(R u53 Z2722 53),(R (R Z5704 u120 120) u127 127),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3828,(R Z7193 u16 16),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R Z7253 u46 46),(R u1 Z14 1)⟩,⟨Z916,(R (R Z4764 u78 78) u120 120),(R (R Z7843 u46 46) u47 47),Z916⟩,⟨(R u1 Z1663 1),(R Z5212 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2755 53),(R Z5755 u107 107),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4122,(R (R Z7419 u16 16) u46 46),(R u65 Z214 65)⟩,⟨Z1100,(R (R Z4851 u78 78) u109 109),Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R Z5335 u115 115),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6716 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z464,(R (R Z4338 u91 91) u109 109),(R (R Z7563 u46 46) u64 64),Z464⟩,⟨(R u32 Z1200 32),(R Z4960 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2038,(R (R Z5450 u91 91) u120 120),Z2038,Z2038⟩,⟨Z3458,(R (R Z6882 u47 47) u64 64),Z3458,Z3458⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4626 u109 109),Z7703,(R (R Z675 u16 16) u46 46)⟩,⟨(R Z1497 u125 125),(R Z5106 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R Z5562 u109 109) u120 120),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3686,(R Z7068 u16 16),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3986 u78 78),(R Z7293 u16 16),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R (R Z4784 u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1755,(R Z5234 u127 127),Z1755,Z1755⟩,⟨Z2806,(R (R Z5785 u120 120) u127 127),Z2806,Z2806⟩⟩,⟨⟨(R Z280 u78 78),Z4166,(R (R Z7441 u16 16) u47 47),(R Z280 u78 78)⟩,⟨Z1122,(R (R (R Z4869 u78 78) u107 107) u112 112),Z1122,Z1122⟩,⟨Z1957,Z5371,Z1957,Z1957⟩,⟨(R (R Z3235 u47 47) u64 64),Z6777,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z519,(R Z4395 u112 112),(R Z7602 u47 47),Z519⟩,⟨(R u57 Z1251 57),(R (R Z5022 u107 107) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),(R (R (R Z5477 u91 91) u107 107) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3534,(R Z6929 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z737,(R Z4668 u112 112),Z7736,Z737⟩,⟨(R u32 Z1513 32),Z5136,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2582,(R Z5654 u107 107),Z2582,Z2582⟩,⟨Z3735,Z7112,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4016 u78 78) u107 107),(R Z7340 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4803 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z5281 u107 107) u120 120),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R Z2881 u64 64),(R (R (R Z5819 u109 109) u112 112) u120 120),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z332,(R Z4233 u115 115),(R (R Z7465 u16 16) u47 47),Z332⟩,⟨Z1154,(R Z4892 u78 78),Z1154,Z1154⟩,⟨Z1975,(R Z5391 u109 109),Z1975,Z1975⟩,⟨Z3353,Z6798,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z583 68),Z4490,(R Z7648 u46 46),(R u68 Z583 68)⟩,⟨(R (R Z1337 u89 89) u122 122),Z5061,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R Z2184 u105 105),(R (R (R Z5505 u91 91) u120 120) u127 127),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3589,(R Z6968 u47 47),Z3589,Z3589⟩⟩,⟨⟨Z753,(R Z4714 u120 120),(R Z7766 u47 47),Z753⟩,⟨Z1553,(R (R Z5161 u107 107) u120 120),Z1553,Z1553⟩,⟨Z2667,(R (R Z5680 u109 109) u112 112),Z2667,Z2667⟩,⟨Z3786,(R Z7160 u47 47),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4044 u78 78),(R Z7389 u47 47),(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),(R (R Z4821 u78 78) u115 115),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),(R Z5312 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 (R u123 Z3083 123) 124),(R (R Z5852 u112 112) u127 127),(R u124 (R u123 Z3083 123) 124),(R u124 (R u123 Z3083 123) 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4283 u109 109),(R (R Z7486 u16 16) u47 47),(R u68 Z378 68)⟩,⟨Z1176,(R Z4933 u120 120),Z1176,Z1176⟩,⟨Z2014,(R Z5419 u91 91),Z2014,Z2014⟩,⟨Z3415,(R Z6845 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z615,(R Z4569 u115 115),(R Z7674 u46 46),Z615⟩,⟨(R u32 Z1406 32),Z5086,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2264,(R Z5541 u127 127),Z2264,Z2264⟩,⟨Z3635,(R Z7005 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4746 u78 78) u115 115),Z7810,(R u65 Z849 65)⟩,⟨Z1572,(R Z5188 u120 120),Z1572,Z1572⟩,⟨(R u53 Z2727 53),(R Z5713 u120 120),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3832,(R (R Z7199 u16 16) u47 47),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R Z7262 u47 47),(R u65 Z21 65)⟩,⟨Z930,(R (R Z4769 u78 78) u91 91),(R (R Z7851 u46 46) u64 64),Z930⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5216 u91 91),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u53 Z2759 53),(R (R Z5761 u109 109) u112 112),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z4134,(R Z7423 u16 16),Z228⟩,⟨Z1104,(R (R Z4855 u78 78) u120 120),Z1104,Z1104⟩,⟨Z1928,Z5353,Z1928,Z1928⟩,⟨(R Z3183 u46 46),(R Z6733 u16 16),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4349 u91 91) u115 115),Z7569,(R Z487 u78 78)⟩,⟨Z1211,(R Z4975 u120 120),Z1211,Z1211⟩,⟨Z2050,(R (R Z5456 u91 91) u109 109),Z2050,Z2050⟩,⟨Z3489,(R Z6898 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z716,(R (R Z4634 u109 109) u120 120),(R Z7722 u64 64),Z716⟩,⟨(R u32 Z1501 32),(R Z5110 u115 115),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z5568 u112 112) u120 120),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3707,(R Z7073 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3993 u78 78),(R Z7298 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R Z4789 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1763,(R Z5254 u120 120),Z1763,Z1763⟩,⟨(R u53 Z2810 53),(R (R Z5796 u107 107) u112 112),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z303,(R Z4174 u120 120),(R Z7447 u16 16),Z303⟩,⟨Z1126,(R (R Z4874 u78 78) u107 107),Z1126,Z1126⟩,⟨Z1963,(R Z5375 u112 112),Z1963,Z1963⟩,⟨Z3319,(R Z6782 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4405 u120 120),(R Z7624 u47 47),(R (R Z545 u91 91) u107 107)⟩,⟨Z1302,(R (R Z5035 u109 109) u127 127),Z1302,Z1302⟩,⟨(R u57 Z2102 57),(R (R Z5482 u91 91) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3547,(R Z6936 u16 16),Z3547,Z3547⟩⟩,⟨⟨Z741,(R Z4674 u115 115),Z7743,Z741⟩,⟨Z1517,Z5142,Z1517,Z1517⟩,⟨Z2602,(R Z5664 u109 109),Z2602,Z2602⟩,⟨Z3741,Z7120,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4023 u78 78) u112 112),Z7353,(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R (R Z4807 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R Z5286 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2917 57),(R (R Z5827 u109 109) u127 127),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4250 u127 127),(R (R Z7471 u16 16) u47 47),(R u4 Z341 4)⟩,⟨Z1160,(R (R (R Z4897 u78 78) u115 115) u127 127),Z1160,Z1160⟩,⟨(R Z1998 u47 47),(R (R Z5396 u109 109) u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z3372,Z6819,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z590 68),Z4506,Z7652,(R u68 Z590 68)⟩,⟨Z1346,(R Z5066 u112 112),Z1346,Z1346⟩,⟨(R Z2188 u122 122),(R Z5523 u107 107),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3595,Z6976,Z3595,Z3595⟩⟩,⟨⟨Z757,(R Z4730 u127 127),(R Z7784 u47 47),Z757⟩,⟨(R u32 Z1557 32),(R (R Z5167 u109 109) u115 115),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2678,(R Z5687 u112 112),Z2678,Z2678⟩,⟨Z3799,(R (R Z7169 u46 46) u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4048 u78 78) u127 127),(R Z7397 u64 64),(R u68 Z174 68)⟩,⟨Z1070,(R Z4838 u78 78),Z1070,Z1070⟩,⟨(R u68 Z1862 68),(R (R Z5319 u91 91) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 (R u123 Z3087 123) 124),(R (R (R Z5865 u115 115) u120 120) u127 127),(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4294 u115 115),Z7502,(R u1 Z392 1)⟩,⟨Z1180,Z4941,Z1180,Z1180⟩,⟨Z2021,(R (R Z5423 u91 91) u109 109),Z2021,Z2021⟩,⟨Z3424,Z6851,Z3424,Z3424⟩⟩,⟨⟨Z637,(R (R Z4589 u107 107) u109 109),(R Z7679 u47 47),Z637⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5091 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u124 Z2282 124),(R Z5546 u115 115),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3642,(R Z7024 u47 47),Z3642,Z3642⟩⟩,⟨⟨Z887,(R Z4751 u78 78),(R Z7819 u46 46),Z887⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z5194,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u53 Z2732 53),(R (R Z5724 u107 107) u127 127),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3841,(R Z7224 u47 47),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3977 u78 78),(R Z7279 u46 46),(R u65 Z26 65)⟩,⟨Z942,(R Z4774 u78 78),Z942,Z942⟩,⟨Z1735,Z5223,Z1735,Z1735⟩,⟨(R u53 Z2763 53),(R Z5766 u109 109),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z250,Z4143,(R (R Z7430 u16 16) u46 46),Z250⟩,⟨Z1113,(R (R Z4860 u78 78) u109 109),Z1113,Z1113⟩,⟨(R Z1946 u46 46),Z5357,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3204,Z6746,Z3204,Z3204⟩⟩,⟨⟨Z493,(R (R Z4368 u91 91) u127 127),(R Z7577 u64 64),Z493⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4993 u107 107),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2060,(R Z5462 u91 91),Z2060,Z2060⟩,⟨Z3501,Z6910,Z3501,Z3501⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4644 u109 109),(R Z7728 u46 46),(R (R Z728 u16 16) u47 47)⟩,⟨Z1505,Z5127,Z1505,Z1505⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z5575,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3718,(R Z7080 u16 16),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4004 u78 78),(R (R Z7304 u16 16) u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z4793 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1782,(R Z5267 u127 127),Z1782,Z1782⟩,⟨(R u53 Z2820 53),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z316,(R Z4186 u127 127),(R Z7451 u16 16),Z316⟩,⟨Z1132,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1132,Z1132⟩,⟨Z1967,(R Z5381 u127 127),Z1967,Z1967⟩,⟨Z3325,(R Z6787 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z555 4),Z4414,(R Z7640 u47 47),(R u4 Z555 4)⟩,⟨Z1311,(R (R Z5041 u112 112) u127 127),Z1311,Z1311⟩,⟨(R Z2157 u46 46),(R (R Z5488 u91 91) u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3570,(R Z6941 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z745,(R Z4690 u127 127),Z7754,Z745⟩,⟨Z1531,(R Z5150 u112 112),Z1531,Z1531⟩,⟨(R Z2609 u113 113),Z5670,(R Z2609 u113 113),(R Z2609 u113 113)⟩,⟨Z3760,Z7131,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4029 u78 78) u115 115),(R Z7361 u64 64),(R u68 Z162 68)⟩,⟨(R u53 Z1039 53),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1833 4),(R (R Z5291 u109 109) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2928 57),(R (R (R Z5834 u109 109) u120 120) u127 127),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4266,(R (R Z7476 u16 16) u47 47),(R u68 Z361 68)⟩,⟨Z1164,Z4907,Z1164,Z1164⟩,⟨Z2005,(R Z5401 u112 112),Z2005,Z2005⟩,⟨Z3380,(R Z6828 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z602,Z4532,(R Z7656 u46 46),Z602⟩,⟨(R Z1363 u59 59),Z5071,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R (R Z2212 u47 47) u59 59),(R Z5527 u115 115),(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨Z3615,(R Z6981 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4736 u78 78) u91 91),(R Z7790 u64 64),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1561 32),(R (R Z5174 u112 112) u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u124 Z2706 124),(R (R Z5692 u112 112) u127 127),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3806,(R Z7189 u16 16),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4061 u91 91),(R Z7405 u16 16),(R u1 Z186 1)⟩,⟨Z1082,(R (R Z4842 u78 78) u112 112),Z1082,Z1082⟩,⟨(R u53 Z1874 53),(R Z5325 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z3097 124),Z6453,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4307,Z7510,(R u65 Z424 65)⟩,⟨(R u32 Z1184 32),(R Z4945 u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2025,(R (R Z5427 u91 91) u120 120),Z2025,Z2025⟩,⟨Z3430,(R Z6855 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4598 u107 107),(R (R Z7686 u47 47) u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨Z1471,(R (R Z5095 u91 91) u112 112),Z1471,Z1471⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5552 u107 107) u112 112),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3672,(R (R Z7033 u46 46) u64 64),Z3672,Z3672⟩⟩,⟨⟨Z897,(R Z4756 u78 78),(R (R Z7831 u47 47) u64 64),Z897⟩,⟨(R u32 Z1611 32),(R Z5200 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2740 117),(R (R Z5734 u112 112) u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3868,Z7233,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R Z7245 u47 47),(R u1 Z11 1)⟩,⟨Z911,(R (R Z4761 u78 78) u112 112),(R (R Z7837 u46 46) u47 47),Z911⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5208 u91 91),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z5752 u127 127),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u65 Z208 65),Z4116,(R Z7414 u16 16),(R u65 Z208 65)⟩,⟨Z1097,(R (R Z4848 u78 78) u127 127),Z1097,Z1097⟩,⟨(R u53 Z1891 53),(R Z5331 u107 107),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6657 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z459,(R Z4330 u91 91),(R Z7530 u64 64),Z459⟩,⟨(R u32 Z1196 32),(R (R Z4957 u91 91) u107 107),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2030,(R (R Z5446 u91 91) u109 109),Z2030,Z2030⟩,⟨Z3451,(R Z6873 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z660,(R (R Z4620 u107 107) u127 127),Z7700,Z660⟩,⟨Z1487,Z5103,Z1487,Z1487⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R Z5559 u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3682,(R Z7064 u46 46),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3983 u78 78),(R (R Z7289 u46 46) u64 64),(R u65 Z31 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z4780 u78 78) u120 120),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1746,(R Z5228 u112 112),Z1746,Z1746⟩,⟨(R u117 Z2788 117),(R Z5778 u127 127),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4158 u109 109),(R Z7438 u16 16),(R Z276 u78 78)⟩,⟨Z1118,(R Z4866 u78 78),Z1118,Z1118⟩,⟨Z1952,(R Z5365 u109 109),Z1952,Z1952⟩,⟨(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z6764 u16 16),(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩,⟨⟨Z515,(R Z4388 u107 107),(R Z7596 u64 64),Z515⟩,⟨(R u57 Z1244 57),(R Z5016 u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5472 u91 91) u127 127),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3528,Z6919,Z3528,Z3528⟩⟩,⟨⟨Z734,(R Z4650 u112 112),Z7733,Z734⟩,⟨Z1510,Z5132,Z1510,Z1510⟩,⟨Z2575,(R Z5582 u120 120),Z2575,Z2575⟩,⟨Z3729,Z7098,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4010 u78 78),Z7333,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4799 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1813 u107 107),(R (R Z5277 u107 107) u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2869,(R (R Z5816 u107 107) u127 127),Z2869,Z2869⟩⟩,⟨⟨Z328,Z4206,(R (R Z7460 u16 16) u64 64),Z328⟩,⟨Z1150,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1150,Z1150⟩,⟨Z1972,(R Z5388 u107 107),Z1972,Z1972⟩,⟨Z3341,(R (R Z6792 u16 16) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z577 68),(R Z4477 u107 107),Z7645,(R u68 Z577 68)⟩,⟨Z1331,Z5057,Z1331,Z1331⟩,⟨Z2177,(R (R Z5498 u91 91) u127 127),Z2177,Z2177⟩,⟨Z3581,Z6961,Z3581,Z3581⟩⟩,⟨⟨Z750,(R Z4701 u115 115),(R Z7762 u64 64),Z750⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5157 u107 107) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2635 u59 59),(R (R Z5676 u107 107) u120 120),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3776,(R Z7142 u47 47),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4035 u78 78) u120 120),(R Z7369 u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R (R Z4818 u78 78) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R (R Z5303 u115 115) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2954 57),(R (R (R Z5846 u112 112) u115 115) u127 127),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4279 u107 107),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u68 Z372 68)⟩,⟨Z1173,Z4915,Z1173,Z1173⟩,⟨Z2011,(R Z5413 u120 120),Z2011,Z2011⟩,⟨Z3390,Z6839,Z3390,Z3390⟩⟩,⟨⟨Z609,(R Z4550 u127 127),Z7665,Z609⟩,⟨(R u32 Z1399 32),(R Z5081 u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2249,(R Z5534 u109 109),Z2249,Z2249⟩,⟨Z3620,(R Z6998 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4743 u78 78) u109 109),Z7803,(R u1 Z817 1)⟩,⟨Z1568,Z5181,Z1568,Z1568⟩,⟨(R u53 Z2724 53),(R Z5707 u127 127),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3829,(R Z7196 u16 16),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7256 u64 64),(R u1 Z15 1)⟩,⟨Z917,(R Z4766 u78 78),(R (R Z7847 u47 47) u64 64),Z917⟩,⟨(R u65 Z1689 65),(R (R Z5213 u91 91) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2756 53),(R (R Z5756 u107 107) u115 115),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4124,(R (R Z7420 u16 16) u47 47),(R u65 Z218 65)⟩,⟨Z1101,(R (R Z4852 u78 78) u112 112),Z1101,Z1101⟩,⟨(R u117 Z1909 117),(R Z5336 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z3180 u64 64),Z6718,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z470,(R (R Z4339 u91 91) u109 109),(R (R Z7565 u47 47) u64 64),Z470⟩,⟨(R u32 Z1202 32),(R (R Z4962 u91 91) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2039,(R (R Z5453 u91 91) u127 127),Z2039,Z2039⟩,⟨Z3465,(R Z6883 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4628 u109 109),(R Z7704 u64 64),(R (R Z676 u16 16) u46 46)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5107 u109 109),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R Z5565 u109 109) u127 127),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127)⟩,⟨Z3689,(R Z7070 u16 16),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3988 u78 78),(R Z7295 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z4785 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1760,Z5248,Z1760,Z1760⟩,⟨(R u53 Z2807 53),(R (R (R Z5789 u107 107) u109 109) u112 112),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,Z4167,(R Z7442 u16 16),Z281⟩,⟨Z1123,(R (R Z4870 u78 78) u107 107),Z1123,Z1123⟩,⟨Z1959,(R Z5372 u127 127),Z1959,Z1959⟩,⟨(R (R Z3237 u47 47) u59 59),(R Z6779 u16 16),(R (R Z3237 u47 47) u59 59),(R (R Z3237 u47 47) u59 59)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4396 u112 112),(R Z7604 u64 64),(R Z540 u91 91)⟩,⟨Z1288,(R (R Z5025 u107 107) u120 120),Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R (R Z5479 u91 91) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3538,(R Z6933 u16 16),Z3538,Z3538⟩⟩,⟨⟨Z738,(R (R Z4670 u112 112) u127 127),(R Z7737 u46 46),Z738⟩,⟨(R u32 Z1514 32),(R Z5137 u127 127),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2585,(R Z5655 u109 109),Z2585,Z2585⟩,⟨Z3737,(R Z7114 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4018 u78 78) u109 109),(R Z7342 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4804 u78 78) u91 91) u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5283 u107 107),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R Z2883 u64 64),(R (R Z5821 u109 109) u112 112),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z334,(R Z4238 u120 120),(R Z7468 u16 16),Z334⟩,⟨Z1156,(R (R Z4893 u78 78) u127 127),Z1156,Z1156⟩,⟨Z1976,(R (R Z5392 u109 109) u115 115),Z1976,Z1976⟩,⟨Z3355,(R Z6803 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z586 68),(R Z4493 u115 115),(R Z7649 u47 47),(R u68 Z586 68)⟩,⟨(R (R Z1338 u89 89) u122 122),Z5063,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R (R Z2185 u105 105) u122 122),(R (R Z5508 u91 91) u127 127),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨Z3591,(R Z6970 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z754,(R Z4716 u120 120),(R (R Z7767 u47 47) u64 64),Z754⟩,⟨(R u32 Z1554 32),(R (R Z5164 u107 107) u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2670,(R Z5681 u109 109),Z2670,Z2670⟩,⟨Z3787,(R Z7162 u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4045 u78 78) u127 127),(R (R Z7392 u46 46) u47 47),(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),(R (R Z4822 u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1857 68),(R Z5315 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 (R u123 Z3084 123) 124),(R (R Z5853 u115 115) u120 120),(R u124 (R u123 Z3084 123) 124),(R u124 (R u123 Z3084 123) 124)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4286 u112 112),(R (R (R Z7487 u16 16) u47 47) u64 64),(R u68 Z379 68)⟩,⟨Z1177,(R Z4937 u91 91),Z1177,Z1177⟩,⟨Z2016,(R Z5420 u91 91),Z2016,Z2016⟩,⟨Z3417,(R Z6847 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z618,(R Z4574 u120 120),(R Z7675 u47 47),Z618⟩,⟨(R Z1418 u60 60),(R Z5087 u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2266 u60 60),(R Z5542 u107 107),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3637,(R Z7006 u47 47),Z3637,Z3637⟩⟩,⟨⟨Z864,(R (R Z4747 u78 78) u120 120),(R (R Z7814 u46 46) u64 64),Z864⟩,⟨Z1573,(R (R Z5189 u120 120) u127 127),Z1573,Z1573⟩,⟨(R u53 Z2728 53),(R Z5716 u127 127),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3833,(R (R Z7201 u16 16) u64 64),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R Z7264 u64 64),(R u65 Z22 65)⟩,⟨Z935,(R Z4770 u78 78),(R (R Z7852 u47 47) u64 64),Z935⟩,⟨Z1712,(R (R Z5218 u91 91) u120 120),Z1712,Z1712⟩,⟨(R u53 Z2760 53),(R Z5762 u109 109),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z242,Z4136,(R Z7424 u16 16),Z242⟩,⟨Z1105,(R Z4857 u78 78),Z1105,Z1105⟩,⟨Z1931,(R Z5354 u107 107),Z1931,Z1931⟩,⟨Z3198,Z6734,Z3198,Z3198⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4354 u91 91) u120 120),(R Z7574 u46 46),(R Z488 u78 78)⟩,⟨(R Z1229 u96 96),Z4977,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2052,(R (R Z5457 u91 91) u112 112),Z2052,Z2052⟩,⟨Z3493,(R Z6902 u16 16),Z3493,Z3493⟩⟩,⟨⟨Z717,(R (R Z4635 u109 109) u120 120),(R Z7724 u47 47),Z717⟩,⟨(R u32 Z1502 32),(R Z5111 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5570 u112 112),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3710,(R Z7076 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3994 u78 78),(R Z7301 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4790 u78 78) u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1764,(R Z5257 u127 127),Z1764,Z1764⟩,⟨(R u53 Z2817 53),(R (R (R Z5797 u107 107) u112 112) u115 115),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z304,(R Z4175 u120 120),(R Z7448 u16 16),Z304⟩,⟨Z1127,(R (R (R Z4875 u78 78) u107 107) u127 127),Z1127,Z1127⟩,⟨Z1964,Z5376,Z1964,Z1964⟩,⟨Z3321,(R Z6783 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z546,(R Z4406 u120 120),(R (R Z7627 u46 46) u47 47),Z546⟩,⟨Z1305,(R (R Z5037 u112 112) u115 115),Z1305,Z1305⟩,⟨Z2136,(R (R (R Z5484 u91 91) u109 109) u120 120),Z2136,Z2136⟩,⟨Z3550,(R Z6937 u16 16),Z3550,Z3550⟩⟩,⟨⟨Z742,(R Z4678 u120 120),(R Z7747 u64 64),Z742⟩,⟨Z1518,(R Z5147 u127 127),Z1518,Z1518⟩,⟨Z2605,Z5666,Z2605,Z2605⟩,⟨Z3756,Z7122,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4024 u78 78) u112 112),Z7356,(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4808 u78 78) u91 91) u115 115),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R (R Z5287 u109 109) u115 115),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2918 57),(R (R (R Z5828 u109 109) u115 115) u120 120),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4254 u91 91),(R (R Z7473 u16 16) u64 64),(R u4 Z346 4)⟩,⟨Z1161,(R (R Z4899 u78 78) u120 120),Z1161,Z1161⟩,⟨(R Z2001 u47 47),(R Z5397 u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3373,Z6820,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z592 68),(R Z4510 u127 127),Z7653,(R u68 Z592 68)⟩,⟨Z1347,Z5067,Z1347,Z1347⟩,⟨Z2193,(R Z5524 u109 109),Z2193,Z2193⟩,⟨Z3596,Z6977,Z3596,Z3596⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4732 u127 127),Z7785,(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1558 32),(R (R Z5168 u109 109) u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2690 u60 60),(R (R Z5688 u112 112) u115 115),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3800,(R (R Z7171 u47 47) u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z175,Z4052,(R Z7399 u16 16),Z175⟩,⟨Z1076,(R Z4839 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1863 68),(R (R Z5320 u91 91) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 (R u123 Z3088 123) 124),(R (R Z5868 u115 115) u127 127),(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4298 u120 120),Z7503,(R u1 Z398 1)⟩,⟨Z1181,Z4942,Z1181,Z1181⟩,⟨Z2022,(R (R Z5424 u91 91) u112 112),Z2022,Z2022⟩,⟨Z3425,(R Z6852 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z639,(R (R Z4591 u107 107) u109 109),(R Z7681 u64 64),Z639⟩,⟨Z1447,(R Z5092 u91 91),Z1447,Z1447⟩,⟨(R u124 Z2284 124),(R Z5547 u120 120),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3647,(R Z7026 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z888,(R Z4752 u78 78),(R Z7820 u47 47),Z888⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z5196,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u53 Z2735 53),(R (R Z5725 u109 109) u112 112),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3854,(R Z7226 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3978 u78 78),(R Z7280 u47 47),(R u65 Z27 65)⟩,⟨Z944,(R (R Z4775 u78 78) u107 107),Z944,Z944⟩,⟨Z1736,Z5224,Z1736,Z1736⟩,⟨(R u117 Z2784 117),(R (R Z5767 u109 109) u127 127),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z251,Z4148,(R (R Z7431 u16 16) u47 47),Z251⟩,⟨Z1114,(R (R Z4861 u78 78) u112 112),Z1114,Z1114⟩,⟨Z1947,(R Z5359 u120 120),Z1947,Z1947⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z6749 u16 16),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨Z503,Z4374,Z7578,Z503⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4995 u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5465 u91 91) u109 109),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3503,Z6911,Z3503,Z3503⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R (R Z4645 u109 109) u127 127),(R (R Z7729 u46 46) u64 64),(R (R Z729 u16 16) u47 47)⟩,⟨Z1506,Z5128,Z1506,Z1506⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5576 u127 127),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3719,(R (R Z7081 u16 16) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,(R Z4005 u78 78),(R Z7305 u16 16),Z88⟩,⟨(R u68 Z999 68),(R (R Z4794 u78 78) u115 115),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,(R Z5269 u109 109),Z1787,Z1787⟩,⟨(R u53 Z2821 53),(R (R (R Z5807 u107 107) u115 115) u120 120),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z317,Z4190,(R (R Z7452 u16 16) u64 64),Z317⟩,⟨Z1134,(R (R Z4881 u78 78) u109 109),Z1134,Z1134⟩,⟨Z1968,(R (R Z5382 u107 107) u109 109),Z1968,Z1968⟩,⟨Z3326,(R Z6788 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R u4 Z560 4),Z4416,Z7641,(R u4 Z560 4)⟩,⟨Z1313,(R Z5043 u120 120),Z1313,Z1313⟩,⟨(R Z2159 u46 46),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3572,(R (R Z6942 u16 16) u46 46),Z3572,Z3572⟩⟩,⟨⟨Z746,(R Z4692 u127 127),(R Z7756 u47 47),Z746⟩,⟨Z1533,Z5151,Z1533,Z1533⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z5671 u127 127),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3761,(R Z7134 u47 47),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4030 u78 78) u115 115),Z7364,(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),(R Z4814 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1834 4),(R (R Z5293 u112 112) u115 115),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u57 Z2929 57) u59 59),(R (R Z5837 u109 109) u127 127),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u68 Z365 68),Z4267,(R (R Z7478 u16 16) u64 64),(R u68 Z365 68)⟩,⟨Z1165,Z4909,Z1165,Z1165⟩,⟨Z2007,(R (R Z5402 u112 112) u127 127),Z2007,Z2007⟩,⟨Z3382,Z6830,Z3382,Z3382⟩⟩,⟨⟨Z603,(R Z4533 u115 115),(R Z7657 u47 47),Z603⟩,⟨(R Z1364 u59 59),(R Z5072 u127 127),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R (R Z2215 u47 47) u59 59),(R Z5528 u120 120),(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,⟨Z3616,Z6986,Z3616,Z3616⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4737 u78 78),(R (R Z7791 u46 46) u47 47),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1562 32),(R Z5176 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u124 Z2707 124),(R (R Z5698 u115 115) u120 120),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3823,(R Z7190 u16 16),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4068,(R (R Z7407 u16 16) u46 46),(R u1 Z192 1)⟩,⟨Z1087,(R Z4843 u78 78),Z1087,Z1087⟩,⟨(R u53 Z1879 53),(R (R Z5326 u91 91) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z3098 124),Z6457,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4310 u127 127),(R Z7511 u64 64),(R (R Z436 u89 89) u105 105)⟩,⟨Z1186,(R Z4948 u120 120),Z1186,Z1186⟩,⟨Z2026,(R Z5429 u91 91),Z2026,Z2026⟩,⟨Z3441,Z6863,Z3441,Z3441⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4601 u107 107) u115 115),Z7688,(R (R Z649 u78 78) u109 109)⟩,⟨Z1472,(R Z5096 u91 91),Z1472,Z1472⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5553 u107 107),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3675,(R (R Z7035 u47 47) u64 64),Z3675,Z3675⟩⟩,⟨⟨Z899,(R Z4757 u78 78),(R Z7833 u46 46),Z899⟩,⟨(R u32 Z1617 32),(R Z5201 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2741 117),(R (R Z5737 u112 112) u127 127),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3873,(R Z7234 u46 46),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R Z7247 u64 64),(R u1 Z12 1)⟩,⟨Z913,(R Z4762 u78 78),(R (R Z7839 u46 46) u64 64),Z913⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5210 u91 91),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2753,(R (R Z5753 u107 107) u109 109),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),(R Z4118 u127 127),(R Z7416 u16 16),(R u65 Z212 65)⟩,⟨Z1098,(R Z4849 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1900 117),(R Z5332 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6697 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z461,(R (R Z4334 u91 91) u107 107),(R Z7536 u47 47),Z461⟩,⟨(R u32 Z1197 32),(R (R Z4958 u91 91) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2032,(R (R Z5447 u91 91) u112 112),Z2032,Z2032⟩,⟨Z3452,(R (R Z6878 u46 46) u47 47),Z3452,Z3452⟩⟩,⟨⟨Z669,(R (R Z4622 u109 109) u112 112),(R Z7701 u46 46),Z669⟩,⟨(R (R Z1495 u89 89) u125 125),Z5104,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z5560 u109 109),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3683,Z7066,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3984 u78 78),(R Z7290 u47 47),(R u65 Z32 65)⟩,⟨Z970,(R Z4782 u78 78),Z970,Z970⟩,⟨Z1749,(R Z5231 u120 120),Z1749,Z1749⟩,⟨(R u117 Z2789 117),(R (R Z5779 u115 115) u120 120),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z277,(R Z4159 u109 109),(R Z7439 u16 16),Z277⟩,⟨Z1119,(R (R Z4867 u78 78) u127 127),Z1119,Z1119⟩,⟨Z1954,(R Z5366 u112 112),Z1954,Z1954⟩,⟨(R (R Z3233 u59 59) u64 64),Z6768,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨Z517,(R Z4390 u109 109),Z7600,Z517⟩,⟨(R u57 Z1248 57),(R Z5017 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R (R Z5473 u91 91) u107 107) u109 109),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3530,Z6920,Z3530,Z3530⟩⟩,⟨⟨Z735,(R (R Z4660 u112 112) u120 120),Z7734,Z735⟩,⟨(R u32 Z1511 32),(R Z5133 u115 115),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2576,(R (R Z5583 u120 120) u127 127),Z2576,Z2576⟩,⟨Z3732,Z7108,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4011 u78 78),Z7334,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4801 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1814 u115 115),(R (R Z5278 u107 107) u112 112),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2878,(R (R Z5817 u109 109) u112 112),Z2878,Z2878⟩⟩,⟨⟨Z329,Z4214,(R Z7462 u16 16),Z329⟩,⟨Z1151,(R (R Z4887 u78 78) u112 112),Z1151,Z1151⟩,⟨Z1973,(R (R Z5389 u107 107) u127 127),Z1973,Z1973⟩,⟨Z3351,Z6794,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z580 68),(R Z4479 u107 107),Z7646,(R u68 Z580 68)⟩,⟨(R Z1335 u89 89),(R Z5058 u91 91),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2180,(R (R (R Z5499 u91 91) u115 115) u120 120),Z2180,Z2180⟩,⟨Z3585,Z6965,Z3585,Z3585⟩⟩,⟨⟨Z751,(R (R Z4705 u115 115) u127 127),(R (R Z7763 u46 46) u47 47),Z751⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5158 u107 107) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2639 u59 59),(R Z5678 u107 107),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3778,(R Z7144 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4036 u78 78) u120 120),(R Z7385 u47 47),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),(R (R Z4819 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),(R Z5308 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2955 57),(R (R Z5848 u112 112) u120 120),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4281 u109 109),(R (R Z7484 u16 16) u46 46),(R u68 Z373 68)⟩,⟨Z1174,(R Z4917 u120 120),Z1174,Z1174⟩,⟨Z2012,(R (R Z5414 u120 120) u127 127),Z2012,Z2012⟩,⟨Z3412,Z6842,Z3412,Z3412⟩⟩,⟨⟨Z612,(R Z4552 u127 127),(R Z7666 u64 64),Z612⟩,⟨(R u32 Z1400 32),Z5082,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2253,(R Z5535 u112 112),Z2253,Z2253⟩,⟨Z3632,(R Z7000 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4744 u78 78) u112 112),(R Z7805 u47 47),(R u65 Z840 65)⟩,⟨Z1569,(R Z5182 u127 127),Z1569,Z1569⟩,⟨(R u53 Z2725 53),(R Z5708 u107 107),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3830,(R Z7197 u16 16),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7260,(R u1 Z18 1)⟩,⟨Z922,(R (R Z4767 u78 78) u127 127),(R (R Z7849 u46 46) u47 47),Z922⟩,⟨(R u65 Z1692 65),(R (R Z5214 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2757 53),(R (R Z5757 u107 107) u120 120),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4126,(R Z7421 u16 16),(R u65 Z219 65)⟩,⟨Z1102,(R Z4853 u78 78),Z1102,Z1102⟩,⟨(R u117 Z1913 117),Z5338,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6722,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4340 u91 91) u109 109),Z7567,Z476⟩,⟨Z1205,(R (R Z4965 u91 91) u127 127),Z1205,Z1205⟩,⟨Z2044,(R Z5454 u91 91),Z2044,Z2044⟩,⟨Z3467,Z6888,Z3467,Z3467⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4629 u109 109) u115 115),(R Z7708 u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5108 u112 112),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R Z5566 u112 112),(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127)⟩,⟨Z3691,(R Z7071 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3990 u78 78) u91 91),(R Z7296 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z4787 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1761,(R Z5249 u107 107),Z1761,Z1761⟩,⟨(R u53 Z2808 53),(R (R (R Z5792 u107 107) u109 109) u120 120),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z290,(R Z4169 u115 115),(R (R Z7443 u16 16) u64 64),Z290⟩,⟨Z1124,(R (R (R Z4871 u78 78) u107 107) u115 115),Z1124,Z1124⟩,⟨Z1961,(R Z5373 u107 107),Z1961,Z1961⟩,⟨(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127),(R Z6780 u16 16),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4398,(R Z7620 u47 47),(R (R Z543 u91 91) u107 107)⟩,⟨Z1299,(R (R Z5029 u109 109) u112 112),Z1299,Z1299⟩,⟨(R u57 Z2097 57),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3539,(R Z6934 u16 16),Z3539,Z3539⟩⟩,⟨⟨Z739,(R (R Z4672 u112 112) u127 127),(R Z7738 u47 47),Z739⟩,⟨(R u32 Z1515 32),Z5138,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2598,(R Z5662 u127 127),Z2598,Z2598⟩,⟨Z3738,(R Z7117 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4020 u78 78) u109 109),Z7344,(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,(R (R Z5284 u107 107) u127 127),Z1818,Z1818⟩,⟨(R Z2884 u64 64),(R (R (R Z5822 u109 109) u112 112) u127 127),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4240 u120 120),(R Z7469 u16 16),(R u4 Z335 4)⟩,⟨Z1157,(R (R (R Z4894 u78 78) u115 115) u120 120),Z1157,Z1157⟩,⟨Z1977,(R (R Z5393 u109 109) u120 120),Z1977,Z1977⟩,⟨Z3357,(R Z6805 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z587 68),(R Z4498 u120 120),Z7650,(R u68 Z587 68)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z5064 u107 107),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R (R Z2186 u105 105) u122 122),Z5521,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3593,Z6972,Z3593,Z3593⟩⟩,⟨⟨Z755,(R (R Z4718 u120 120) u127 127),(R Z7768 u64 64),Z755⟩,⟨(R u32 Z1555 32),(R (R Z5165 u109 109) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2672,(R (R Z5683 u109 109) u120 120),Z2672,Z2672⟩,⟨Z3789,(R (R Z7167 u46 46) u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4046 u78 78) u127 127),(R (R Z7394 u46 46) u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R Z4824 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),(R Z5317 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 (R u123 Z3085 123) 124),(R (R Z5859 u120 120) u127 127),(R u124 (R u123 Z3085 123) 124),(R u124 (R u123 Z3085 123) 124)⟩⟩,⟨⟨Z387,Z4290,(R (R Z7488 u16 16) u64 64),Z387⟩,⟨Z1178,Z4938,Z1178,Z1178⟩,⟨Z2018,(R Z5421 u91 91),Z2018,Z2018⟩,⟨Z3420,Z6848,Z3420,Z3420⟩⟩,⟨⟨Z619,Z4582,Z7676,Z619⟩,⟨(R u124 Z1435 124),(R Z5088 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2267 u60 60),(R Z5543 u109 109),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3639,(R Z7008 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z882,(R Z4749 u78 78),(R (R Z7816 u47 47) u64 64),Z882⟩,⟨Z1593,(R Z5192 u127 127),Z1593,Z1593⟩,⟨(R u53 Z2729 53),(R (R Z5717 u107 107) u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3835,(R Z7212 u47 47),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R Z7269 u47 47),(R u65 Z24 65)⟩,⟨Z938,(R Z4772 u78 78),Z938,Z938⟩,⟨Z1729,(R Z5220 u91 91),Z1729,Z1729⟩,⟨(R u53 Z2761 53),(R (R Z5763 u109 109) u115 115),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z248,Z4141,(R Z7425 u16 16),Z248⟩,⟨Z1108,(R (R Z4858 u78 78) u127 127),Z1108,Z1108⟩,⟨Z1937,(R Z5355 u109 109),Z1937,Z1937⟩,⟨Z3199,Z6737,Z3199,Z3199⟩⟩,⟨⟨(R Z491 u78 78),(R Z4362 u91 91),(R Z7575 u47 47),(R Z491 u78 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z4978 u127 127),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2053,(R Z5458 u91 91),Z2053,Z2053⟩,⟨Z3495,Z6904,Z3495,Z3495⟩⟩,⟨⟨Z719,(R (R Z4636 u109 109) u120 120),(R Z7726 u64 64),Z719⟩,⟨(R u32 Z1503 32),Z5113,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R Z5571 u112 112) u127 127),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3713,(R (R Z7078 u16 16) u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3995 u78 78),(R Z7302 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4791 u78 78) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,(R Z5260 u109 109),Z1765,Z1765⟩,⟨(R u53 Z2818 53),(R (R (R Z5798 u107 107) u112 112) u120 120),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z306,(R Z4176 u120 120),(R (R Z7449 u16 16) u46 46),Z306⟩,⟨Z1128,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1128,Z1128⟩,⟨Z1965,(R Z5377 u115 115),Z1965,Z1965⟩,⟨Z3322,(R Z6784 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u4 Z548 4),(R Z4407 u120 120),Z7633,(R u4 Z548 4)⟩,⟨Z1309,(R (R Z5038 u112 112) u120 120),Z1309,Z1309⟩,⟨Z2145,(R (R Z5486 u91 91) u109 109),Z2145,Z2145⟩,⟨Z3563,(R Z6939 u16 16),Z3563,Z3563⟩⟩,⟨⟨Z743,(R Z4679 u120 120),(R Z7751 u47 47),Z743⟩,⟨Z1519,(R Z5148 u107 107),Z1519,Z1519⟩,⟨(R (R Z2607 u113 113) u122 122),(R Z5667 u115 115),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨Z3758,(R Z7127 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4026 u78 78),(R Z7358 u46 46),(R u68 Z160 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1828 4),(R (R Z5288 u109 109) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2926 57),(R (R (R Z5831 u109 109) u115 115) u127 127),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4258,(R Z7474 u16 16),(R u4 Z347 4)⟩,⟨Z1162,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1162,Z1162⟩,⟨(R Z2002 u47 47),(R (R Z5398 u112 112) u115 115),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3375,(R Z6825 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4520 u107 107),Z7654,Z599⟩,⟨Z1349,(R Z5068 u115 115),Z1349,Z1349⟩,⟨Z2198,(R Z5525 u112 112),Z2198,Z2198⟩,⟨Z3613,(R Z6978 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4733 u78 78),(R Z7786 u64 64),(R (R Z806 u78 78) u112 112)⟩,⟨(R u32 Z1559 32),(R (R Z5171 u109 109) u127 127),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2691 u60 60),(R (R Z5689 u112 112) u120 120),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3801,(R Z7172 u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4056,(R Z7400 u16 16),(R u1 Z176 1)⟩,⟨Z1077,(R (R Z4840 u78 78) u107 107),Z1077,Z1077⟩,⟨(R u68 Z1864 68),(R Z5321 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z3095 124),(R (R Z5871 u120 120) u127 127),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4305,Z7504,(R u65 Z415 65)⟩,⟨Z1182,(R Z4943 u107 107),Z1182,Z1182⟩,⟨Z2023,(R Z5425 u91 91),Z2023,Z2023⟩,⟨Z3427,(R Z6853 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4594 u107 107) u112 112),(R (R Z7682 u46 46) u47 47),(R Z646 u78 78)⟩,⟨Z1469,(R (R Z5093 u91 91) u107 107),Z1469,Z1469⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z5550 u127 127),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3651,(R Z7028 u47 47),Z3651,Z3651⟩⟩,⟨⟨Z890,(R (R Z4753 u78 78) u91 91),(R Z7824 u47 47),Z890⟩,⟨(R u32 Z1607 32),Z5198,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2736 53),(R (R Z5728 u109 109) u120 120),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3861,Z7228,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u78 78),(R Z7282 u64 64),(R u65 Z28 65)⟩,⟨(R Z966 u115 115),(R (R Z4776 u78 78) u109 109),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1738,Z5225,Z1738,Z1738⟩,⟨(R u117 Z2785 117),(R (R Z5770 u112 112) u120 120),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z264,Z4150,(R (R Z7433 u16 16) u64 64),Z264⟩,⟨Z1115,(R Z4862 u78 78),Z1115,Z1115⟩,⟨(R Z1948 u46 46),Z5361,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z3206 u122 122) u125 125),Z6755,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z509,Z4380,Z7586,Z509⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5005 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2078 u112 112),(R (R Z5466 u91 91) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3505,(R Z6914 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R (R Z4646 u109 109) u127 127),(R Z7730 u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1507,(R Z5129 u107 107),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5577 u115 115) u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3722,Z7084,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4007 u78 78),(R (R Z7306 u16 16) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4795 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,(R Z5270 u112 112),Z1788,Z1788⟩,⟨(R u53 Z2822 53),(R (R (R Z5810 u107 107) u115 115) u127 127),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z322,(R Z4194 u91 91),(R Z7456 u16 16),Z322⟩,⟨Z1135,(R (R (R Z4882 u78 78) u109 109) u127 127),Z1135,Z1135⟩,⟨Z1969,(R (R Z5383 u107 107) u112 112),Z1969,Z1969⟩,⟨Z3331,(R (R Z6789 u16 16) u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z561 4),(R Z4418 u127 127),(R Z7642 u64 64),(R u4 Z561 4)⟩,⟨Z1325,(R (R Z5047 u115 115) u120 120),Z1325,Z1325⟩,⟨(R Z2161 u46 46),(R (R Z5492 u91 91) u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3574,(R (R Z6943 u16 16) u47 47),Z3574,Z3574⟩⟩,⟨⟨Z747,(R (R Z4693 u115 115) u120 120),(R Z7758 u64 64),Z747⟩,⟨Z1535,(R Z5152 u115 115),Z1535,Z1535⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R Z5672 u107 107) u109 109),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨Z3762,(R Z7136 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4032 u78 78) u115 115),Z7365,(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),(R Z4815 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1836 4),(R (R Z5294 u112 112) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2951 57),(R (R Z5839 u112 112) u120 120),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4270,(R (R Z7479 u16 16) u46 46),(R u68 Z366 68)⟩,⟨Z1167,Z4911,Z1167,Z1167⟩,⟨Z2008,(R (R Z5408 u115 115) u120 120),Z2008,Z2008⟩,⟨Z3384,Z6831,Z3384,Z3384⟩⟩,⟨⟨Z605,(R Z4538 u120 120),(R Z7659 u64 64),Z605⟩,⟨Z1394,Z5074,Z1394,Z1394⟩,⟨Z2242,Z5530,Z2242,Z2242⟩,⟨Z3617,(R Z6989 u47 47),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4739 u78 78),(R (R Z7793 u46 46) u64 64),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1563 32),(R (R Z5177 u112 112) u127 127),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2715 u115 115) u120 120),(R (R Z5701 u115 115) u127 127),(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,⟨Z3826,(R Z7191 u16 16),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4088 u107 107),(R (R Z7408 u16 16) u47 47),(R u65 Z202 65)⟩,⟨Z1088,(R (R Z4844 u78 78) u115 115),Z1088,Z1088⟩,⟨(R u53 Z1885 53),Z5328,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z6489 u64 64),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z440,(R Z4314 u91 91),Z7514,Z440⟩,⟨(R u32 Z1191 32),(R Z4951 u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2027,(R (R Z5430 u91 91) u127 127),Z2027,Z2027⟩,⟨Z3443,(R Z6866 u47 47),Z3443,Z3443⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4606 u107 107) u120 120),(R Z7693 u46 46),(R (R Z650 u78 78) u109 109)⟩,⟨Z1473,(R (R Z5098 u91 91) u120 120),Z1473,Z1473⟩,⟨(R Z2320 u46 46),(R (R Z5554 u107 107) u115 115),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3677,(R Z7038 u16 16),Z3677,Z3677⟩⟩,⟨⟨Z901,(R Z4758 u78 78),(R Z7834 u47 47),Z901⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5204 u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2744 117),(R (R Z5746 u115 115) u127 127),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3874,(R Z7235 u47 47),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3879,Z7248,(R u1 Z13 1)⟩,⟨Z914,(R (R Z4763 u78 78) u115 115),(R (R Z7841 u47 47) u64 64),Z914⟩,⟨Z1659,(R Z5211 u91 91),Z1659,Z1659⟩,⟨(R u53 Z2754 53),(R (R Z5754 u107 107) u112 112),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4120 u127 127),(R Z7417 u16 16),(R u65 Z213 65)⟩,⟨Z1099,(R (R Z4850 u78 78) u107 107),Z1099,Z1099⟩,⟨(R u117 Z1903 117),(R Z5333 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3158,(R (R Z6705 u47 47) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z462,(R (R Z4337 u91 91) u109 109),(R Z7538 u64 64),Z462⟩,⟨Z1198,(R (R Z4959 u91 91) u112 112),Z1198,Z1198⟩,⟨Z2033,(R Z5448 u91 91),Z2033,Z2033⟩,⟨Z3456,(R (R Z6880 u46 46) u64 64),Z3456,Z3456⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4624 u109 109) u112 112),(R Z7702 u47 47),(R (R Z674 u16 16) u46 46)⟩,⟨(R (R Z1496 u89 89) u125 125),Z5105,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z5561 u109 109) u115 115),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3684,(R Z7067 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3985 u78 78),(R (R Z7291 u47 47) u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R (R Z4783 u78 78) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1750,Z5233,Z1750,Z1750⟩,⟨(R Z2805 u120 120),(R (R Z5782 u115 115) u127 127),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4165,(R (R Z7440 u16 16) u46 46),(R Z279 u78 78)⟩,⟨Z1121,(R (R (R Z4868 u78 78) u107 107) u109 109),Z1121,Z1121⟩,⟨Z1955,(R Z5369 u120 120),Z1955,Z1955⟩,⟨(R (R (R Z3234 u47 47) u59 59) u64 64),Z6773,(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩,⟨⟨Z518,(R Z4393 u112 112),(R Z7601 u46 46),Z518⟩,⟨(R u57 Z1250 57),(R Z5020 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),(R (R (R Z5474 u91 91) u107 107) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3531,Z6923,Z3531,Z3531⟩⟩,⟨⟨Z736,(R Z4666 u112 112),Z7735,Z736⟩,⟨(R u32 Z1512 32),(R Z5134 u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2581,(R Z5586 u127 127),Z2581,Z2581⟩,⟨Z3733,Z7109,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4012 u78 78),Z7337,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4802 u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z5280 u107 107) u115 115),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R Z2880 u64 64),(R (R (R Z5818 u109 109) u112 112) u115 115),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z330,Z4230,(R (R Z7464 u16 16) u46 46),Z330⟩,⟨Z1153,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1153,Z1153⟩,⟨Z1974,(R (R Z5390 u109 109) u112 112),Z1974,Z1974⟩,⟨Z3352,Z6796,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z581 68),(R Z4486 u112 112),Z7647,(R u68 Z581 68)⟩,⟨(R (R Z1336 u89 89) u122 122),Z5059,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R Z2183 u105 105) u122 122),(R (R Z5504 u91 91) u120 120),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3586,(R Z6967 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z752,(R (R Z4706 u115 115) u127 127),(R (R Z7765 u46 46) u64 64),Z752⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5159 u107 107),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2666,(R (R Z5679 u107 107) u127 127),Z2666,Z2666⟩,⟨Z3780,(R Z7148 u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4042 u78 78),(R Z7387 u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),(R Z4820 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),(R (R Z5309 u120 120) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2956 57),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4282 u109 109),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u68 Z377 68)⟩,⟨Z1175,Z4923,Z1175,Z1175⟩,⟨Z2013,(R Z5417 u127 127),Z2013,Z2013⟩,⟨Z3413,(R Z6844 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z614,Z4566,(R Z7672 u64 64),Z614⟩,⟨(R u32 Z1405 32),(R Z5084 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2255,(R Z5538 u120 120),Z2255,Z2255⟩,⟨Z3633,Z7004,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z843 65),(R Z4745 u78 78),Z7806,(R u65 Z843 65)⟩,⟨Z1571,(R (R Z5183 u115 115) u120 120),Z1571,Z1571⟩,⟨(R u53 Z2726 53),(R Z5709 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3831,(R (R Z7198 u16 16) u46 46),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R Z7261 u46 46),(R u65 Z20 65)⟩,⟨Z928,(R Z4768 u78 78),(R (R (R Z7850 u46 46) u47 47) u64 64),Z928⟩,⟨(R u65 Z1698 65),(R (R Z5215 u91 91) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2758 53),(R (R Z5760 u107 107) u127 127),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,(R Z4130 u91 91),(R (R Z7422 u16 16) u64 64),Z225⟩,⟨Z1103,(R (R Z4854 u78 78) u115 115),Z1103,Z1103⟩,⟨Z1924,(R Z5339 u127 127),Z1924,Z1924⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6728 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z482,(R Z4346 u91 91),Z7568,Z482⟩,⟨Z1209,(R Z4972 u112 112),Z1209,Z1209⟩,⟨Z2047,(R (R Z5455 u91 91) u107 107),Z2047,Z2047⟩,⟨Z3488,Z6892,Z3488,Z3488⟩⟩,⟨⟨Z705,(R (R Z4633 u109 109) u120 120),(R Z7720 u47 47),Z705⟩,⟨Z1500,Z5109,Z1500,Z1500⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R Z5567 u112 112) u115 115),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3696,(R Z7072 u16 16),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3992 u78 78) u91 91),(R Z7297 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z4788 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1762,(R Z5251 u112 112),Z1762,Z1762⟩,⟨(R u53 Z2809 53),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z302,(R Z4170 u115 115),(R Z7444 u16 16),Z302⟩,⟨Z1125,(R (R (R Z4872 u78 78) u107 107) u120 120),Z1125,Z1125⟩,⟨Z1962,(R Z5374 u109 109),Z1962,Z1962⟩,⟨Z3317,(R Z6781 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4400,(R Z7622 u64 64),(R (R Z544 u91 91) u107 107)⟩,⟨Z1300,(R (R Z5032 u109 109) u120 120),Z1300,Z1300⟩,⟨(R u57 Z2100 57),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3540,(R Z6935 u16 16),Z3540,Z3540⟩⟩,⟨⟨Z740,(R Z4673 u115 115),(R Z7740 u64 64),Z740⟩,⟨(R u32 Z1516 32),(R Z5141 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2599,(R Z5663 u107 107),Z2599,Z2599⟩,⟨Z3739,Z7119,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4021 u78 78) u112 112),(R Z7349 u46 46),(R u4 Z154 4)⟩,⟨Z1023,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R (R Z5285 u109 109) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2885 u64 64),(R (R Z5824 u109 109) u120 120),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4246,(R (R Z7470 u16 16) u46 46),(R u4 Z340 4)⟩,⟨Z1158,(R (R Z4896 u78 78) u115 115),Z1158,Z1158⟩,⟨Z1984,(R Z5395 u109 109),Z1984,Z1984⟩,⟨Z3359,Z6809,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z589 68),(R Z4499 u120 120),(R Z7651 u64 64),(R u68 Z589 68)⟩,⟨Z1344,(R Z5065 u109 109),Z1344,Z1344⟩,⟨(R (R Z2187 u105 105) u122 122),Z5522,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3594,Z6973,Z3594,Z3594⟩⟩,⟨⟨Z756,(R (R Z4720 u120 120) u127 127),(R Z7779 u47 47),Z756⟩,⟨(R u32 Z1556 32),(R Z5166 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2673,(R (R Z5686 u109 109) u127 127),Z2673,Z2673⟩,⟨Z3794,(R Z7168 u46 46),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4047 u78 78) u127 127),(R (R Z7396 u47 47) u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),(R (R Z4825 u78 78) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),(R (R Z5318 u91 91) u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 (R u123 Z3086 123) 124),(R (R Z5864 u115 115) u120 120),(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4293 u115 115),Z7501,(R u1 Z389 1)⟩,⟨Z1179,Z4940,Z1179,Z1179⟩,⟨Z2020,(R (R Z5422 u91 91) u107 107),Z2020,Z2020⟩,⟨Z3422,Z6850,Z3422,Z3422⟩⟩,⟨⟨Z620,(R Z4586 u127 127),(R Z7677 u64 64),Z620⟩,⟨(R u124 Z1436 124),(R Z5090 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2268 u60 60),(R Z5544 u112 112),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3641,(R Z7021 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z885,(R (R Z4750 u78 78) u127 127),(R Z7817 u64 64),Z885⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5193 u91 91),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u53 Z2731 53),(R (R Z5721 u107 107) u120 120),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3837,Z7217,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3976 u78 78),(R Z7275 u47 47),(R u65 Z25 65)⟩,⟨Z940,(R Z4773 u78 78),Z940,Z940⟩,⟨Z1734,(R (R Z5221 u91 91) u127 127),Z1734,Z1734⟩,⟨(R u53 Z2762 53),(R (R Z5764 u109 109) u120 120),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z249,Z4142,(R Z7428 u16 16),Z249⟩,⟨Z1110,(R (R Z4859 u78 78) u107 107),Z1110,Z1110⟩,⟨(R Z1945 u46 46),(R Z5356 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3200,(R Z6745 u47 47),Z3200,Z3200⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4366 u91 91) u127 127),Z7576,(R Z492 u78 78)⟩,⟨(R Z1231 u120 120),Z4992,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2057,(R (R Z5460 u91 91) u120 120),Z2057,Z2057⟩,⟨Z3498,Z6907,Z3498,Z3498⟩⟩,⟨⟨Z722,(R Z4642 u109 109),(R (R Z7727 u46 46) u47 47),Z722⟩,⟨(R u32 Z1504 32),(R Z5114 u127 127),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z5573 u120 120),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3715,(R (R Z7079 u16 16) u47 47),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3996 u78 78),(R (R Z7303 u16 16) u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4792 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1770,Z5266,Z1770,Z1770⟩,⟨(R u53 Z2819 53),(R (R Z5800 u107 107) u112 112),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z307,Z4182,(R (R Z7450 u16 16) u47 47),Z307⟩,⟨Z1129,(R (R Z4877 u78 78) u109 109),Z1129,Z1129⟩,⟨Z1966,(R Z5378 u120 120),Z1966,Z1966⟩,⟨Z3323,(R Z6786 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z554 4),(R Z4408 u120 120),Z7634,(R u4 Z554 4)⟩,⟨Z1310,(R Z5040 u112 112),Z1310,Z1310⟩,⟨Z2151,(R (R (R Z5487 u91 91) u109 109) u127 127),Z2151,Z2151⟩,⟨Z3566,(R Z6940 u16 16),Z3566,Z3566⟩⟩,⟨⟨Z744,Z4686,(R Z7753 u64 64),Z744⟩,⟨Z1520,(R Z5149 u109 109),Z1520,Z1520⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z5668 u120 120),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨Z3759,Z7128,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4028 u78 78),(R Z7359 u47 47),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R (R Z4811 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),(R Z5290 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2927 57),(R (R Z5833 u109 109) u120 120),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4265,(R (R Z7475 u16 16) u46 46),(R u4 Z353 4)⟩,⟨Z1163,(R (R Z4903 u78 78) u127 127),Z1163,Z1163⟩,⟨Z2004,(R (R Z5399 u112 112) u120 120),Z2004,Z2004⟩,⟨Z3376,(R Z6826 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z601,Z4530,Z7655,Z601⟩,⟨Z1358,(R Z5069 u120 120),Z1358,Z1358⟩,⟨(R (R Z2210 u47 47) u59 59),Z5526,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨Z3614,(R Z6979 u47 47),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4735 u78 78),(R Z7787 u46 46),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1560 32),(R Z5172 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2692 u60 60),(R Z5691 u112 112),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3803,(R Z7173 u16 16),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4060,(R Z7401 u16 16),(R u1 Z180 1)⟩,⟨Z1079,(R (R Z4841 u78 78) u109 109),Z1079,Z1079⟩,⟨Z1871,(R (R Z5323 u91 91) u120 120),Z1871,Z1871⟩,⟨(R u124 Z3096 124),Z6129,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R Z7508 u46 46),(R u65 Z418 65)⟩,⟨Z1183,(R Z4944 u109 109),Z1183,Z1183⟩,⟨Z2024,(R (R Z5426 u91 91) u115 115),Z2024,Z2024⟩,⟨Z3428,Z6854,Z3428,Z3428⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4596 u107 107) u112 112),(R (R Z7684 u46 46) u64 64),(R (R Z647 u78 78) u109 109)⟩,⟨Z1470,(R (R Z5094 u91 91) u109 109),Z1470,Z1470⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5551 u107 107) u109 109),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3671,(R (R Z7031 u46 46) u47 47),Z3671,Z3671⟩⟩,⟨⟨Z895,(R Z4754 u78 78),(R (R Z7827 u46 46) u47 47),Z895⟩,⟨(R u32 Z1608 32),(R Z5199 u107 107),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2737 117),(R (R Z5731 u109 109) u127 127),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3866,Z7229,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3981 u78 78),(R Z7284 u47 47),(R u65 Z29 65)⟩,⟨(R (R Z967 u91 91) u115 115),(R (R Z4777 u78 78) u112 112),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1743,(R Z5226 u107 107),Z1743,Z1743⟩,⟨(R u117 Z2786 117),(R Z5772 u112 112),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z270,(R Z4154 u107 107),(R Z7434 u16 16),Z270⟩,⟨Z1116,(R (R Z4863 u78 78) u115 115),Z1116,Z1116⟩,⟨(R Z1949 u46 46),(R Z5362 u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z3207 u122 122) u125 125),Z6758,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z512,Z4382,(R Z7587 u64 64),Z512⟩,⟨(R u57 Z1239 57),(R Z5013 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u120 120),(R Z5467 u91 91),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3506,(R Z6916 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z732,(R (R Z4647 u109 109) u127 127),(R (R Z7731 u47 47) u64 64),Z732⟩,⟨Z1508,(R Z5130 u109 109),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5579 u115 115),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3725,Z7087,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4008 u78 78),Z7320,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4797 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R Z5273 u120 120),Z1789,Z1789⟩,⟨(R u117 Z2848 117),(R (R Z5812 u107 107) u120 120),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z323,(R Z4196 u91 91),(R (R Z7457 u16 16) u46 46),Z323⟩,⟨Z1137,(R (R Z4883 u78 78) u112 112),Z1137,Z1137⟩,⟨Z1970,(R (R Z5385 u107 107) u115 115),Z1970,Z1970⟩,⟨Z3337,(R (R Z6790 u16 16) u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z566 4),(R Z4420 u127 127),Z7643,(R u4 Z566 4)⟩,⟨Z1326,(R Z5052 u120 120),Z1326,Z1326⟩,⟨Z2173,(R (R (R Z5493 u91 91) u112 112) u127 127),Z2173,Z2173⟩,⟨Z3575,(R (R Z6945 u16 16) u64 64),Z3575,Z3575⟩⟩,⟨⟨Z748,(R (R Z4694 u115 115) u120 120),(R Z7759 u46 46),Z748⟩,⟨Z1544,(R Z5153 u120 120),Z1544,Z1544⟩,⟨Z2623,(R (R Z5673 u107 107) u112 112),Z2623,Z2623⟩,⟨Z3763,Z7139,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4033 u78 78) u120 120),(R Z7366 u46 46),(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R Z4816 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),(R Z5296 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2952 57),(R (R Z5842 u112 112) u127 127),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4274,(R (R Z7480 u16 16) u47 47),(R u68 Z367 68)⟩,⟨Z1169,(R Z4913 u109 109),Z1169,Z1169⟩,⟨Z2009,(R Z5410 u115 115),Z2009,Z2009⟩,⟨Z3385,(R Z6835 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z4540 u120 120),Z7661,Z606⟩,⟨(R u32 Z1395 32),Z5076,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2243,(R Z5531 u127 127),Z2243,Z2243⟩,⟨Z3618,Z6992,Z3618,Z3618⟩⟩,⟨⟨Z811,(R Z4740 u78 78),(R (R Z7795 u47 47) u64 64),Z811⟩,⟨Z1564,(R Z5178 u115 115),Z1564,Z1564⟩,⟨(R u53 Z2721 53),(R Z5703 u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3827,(R Z7192 u16 16),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4092 u109 109),(R (R Z7410 u16 16) u64 64),(R u65 Z206 65)⟩,⟨Z1090,(R (R Z4845 u78 78) u120 120),Z1090,Z1090⟩,⟨(R u53 Z1887 53),Z5329,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6553 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z453,(R Z4316 u91 91),Z7520,Z453⟩,⟨Z1192,(R Z4952 u91 91),Z1192,Z1192⟩,⟨Z2028,(R Z5444 u91 91),Z2028,Z2028⟩,⟨Z3445,Z6869,Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z4616 u107 107),(R Z7696 u64 64),Z657⟩,⟨Z1476,(R Z5100 u91 91),Z1476,Z1476⟩,⟨(R Z2321 u47 47),(R (R Z5555 u107 107) u120 120),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3679,(R Z7053 u16 16),Z3679,Z3679⟩⟩,⟨⟨Z903,(R (R Z4759 u78 78) u107 107),Z7835,Z903⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5206,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u117 Z2745 117),(R Z5748 u120 120),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3875,(R Z7237 u64 64),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35615 ok35615)
